import SparseLayer
import RelayRealise

/-! # Grouping proportional observations

An entire class uses one layer. Once the class of the head is handled
it is removed. A sample has no consistency checks against unrelated
classes because the pumping lemma inserts those independently.
-/
open GridCode.Board RelayBoard
namespace FiniteBoard

variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {m d : I → ℕ} {q : ℕ} {c : Catalogue T}

def tied (m d : I → ℕ) (i j : I) := decide (d i * m j = d j * m i)

@[simp] theorem tied_ok (i j : I) : tied m d i j = true ↔ Parallel m d i j := decide_eq_true_iff

def block (m d : I → ℕ) (i : I) (l : List I) := (i::l).filter (tied m d i)
def rest (m d : I → ℕ) (i : I) (l : List I) := l.filter fun j => !tied m d i j

theorem in_block {i j : I} {l : List I} :
    j ∈ block m d i l ↔ j ∈ i::l ∧ Parallel m d i j := by simp only [block,List.mem_filter,tied_ok]

theorem in_rest {i j : I} {l : List I} :
    j ∈ rest m d i l ↔ j ∈ l ∧ ¬Parallel m d i j := by
  simp only [rest,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,tied_ok]

def combine (q : ℕ) (m d : I → ℕ) (i : I) (a : Layer T) (z : I → Shade T) :=
  fun j => if tied m d i j then a.draw q (m j) else z j

def assign (js : List J) (k : J → ℕ) (edge : J → T → T → Bool) (c : Catalogue T)
    (q : ℕ) (m d : I → ℕ) : List I → Sweep (I → Shade T)
  | [] => .give (fun _ => default)
  | i::l =>
    (Layer.candidates js k edge c (Layer.keys q m (block m d i l))).bind fun a =>
      (assign js k edge c q m d (rest m d i l)).map (combine q m d i a)
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def FeasibleOn (q : ℕ) (k : J → ℕ) (r : Rules J T) (m d : I → ℕ)
    (l : List I) (x : I → Cell T) :=
  ∀ i ∈ l, ∃ s : Sheet k r, s.simple ∧ (∃ M, s.bounded M) ∧
    ∀ j ∈ l, Parallel m d i j → s.draw q (m j) = x j

theorem other {i j : I} {l : List I} (u : j ∈ i::l) (p : ¬ Parallel m d i j) :
    j ∈ rest m d i l :=
  in_rest.mpr ⟨(List.mem_cons.mp u).resolve_left (by rintro rfl; exact p rfl),p⟩

@[elab_as_elim]
theorem shorter {motive : List I → Prop} (l : List I)
    (ind : ∀ l, (∀ w : List I, w.length < l.length → motive w) → motive l) : motive l :=
  ind l fun w _hw => shorter w ind
termination_by l.length

theorem assign_sound (h : Law js edge r) {l : List I} {y : I → Shade T}
    (hp : ∀ i ∈ l, 0 < m i) (u : y ∈ assign js k edge c q m d l) :
    FeasibleOn q k r m d l (Shade.read ∘ y) := by
  induction l using shorter generalizing y with
  | ind l ih =>
    cases l with
    | nil => simp [FeasibleOn]
    | cons i l =>
      rw [assign,Sweep.mem_bind] at u
      obtain ⟨a,b,v⟩ := u
      obtain ⟨z,f,rfl⟩ := Sweep.mem_map.mp v
      intro j t
      by_cases p : Parallel m d i j
      · obtain ⟨s,e,w,g⟩ := Layer.sound h b
        refine ⟨s,e,w,fun o _ e' => ?_⟩
        have r0 := (tied_ok ..).mpr (p.trans e' (hp j t))
        rw [Function.comp_apply,combine,if_pos r0]
        exact (Layer.drawn (g _) (g _) (g _)).symm
      have r0 : (rest m d i l).length < (i::l).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have y0 := ih _ r0 (fun _ b => hp _ (List.mem_cons_of_mem i (in_rest.mp b).1)) f
      obtain ⟨s,e,w,g⟩ := y0 j (other t p)
      refine ⟨s,e,w,fun o b t0 => ?_⟩
      have w0 : ¬ Parallel m d i o := fun m0 => p (m0.trans t0.symm (hp _ b))
      rw [Function.comp_apply,combine,if_neg (mt (tied_ok ..).mp w0)]
      exact g _ (other b w0) t0

end FiniteBoard
#print axioms FiniteBoard.assign_sound

/-! # Every feasible sample is emitted by the grouped search -/
open GridCode.Board RelayBoard
namespace FiniteBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {m d : I → ℕ} {q : ℕ}

theorem assign_full (h : Law js edge r) (c : Catalogue T) {l : List I} {x : I → Cell T}
    (g : FeasibleOn q k r m d l x) :
    ∃ y ∈ assign js k edge c q m d l, ∀ i ∈ l, (y i).read = x i := by
  induction l using shorter with
  | ind l ih =>
    cases l with
    | nil => exact ⟨fun _ => default,by rw [assign]; rfl,by simp⟩
    | cons i l =>
      obtain ⟨s,u,_,t⟩ := g i List.mem_cons_self
      obtain ⟨a,b,v⟩ := Layer.complete h c q m (block m d i l) s u
      have e : (rest m d i l).length < (i::l).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have sub (j) (j0 : j ∈ rest m d i l) := List.mem_cons_of_mem i (in_rest.mp j0).1
      have f : FeasibleOn q k r m d (rest m d i l) x := by
        intro j j0
        obtain ⟨w,y,z,r0⟩ := g j (sub _ j0)
        exact ⟨w,y,z,fun o y0 => r0 o (sub _ y0)⟩
      obtain ⟨z,p,d0⟩ := ih _ e f
      rw [assign]
      refine ⟨_,Sweep.mem_bind.mpr ⟨a,b,Sweep.mem_map.mpr ⟨z,p,rfl⟩⟩,fun j j0 => ?_⟩
      by_cases y : Parallel m d i j
      · rw [combine,if_pos ((tied_ok ..).mpr y)]
        exact (v _ (in_block.mpr ⟨j0,y⟩)).trans (t _ j0 y)
      rw [combine,if_neg (mt (tied_ok ..).mp y)]
      exact d0 _ (other j0 y)

def sub {U : Set I} {A : Type} (f : I → A) : U → A := fun i => f i.val

theorem feasible_iff {l : List I} {U : Set I} {x : I → Cell T} (e : ∀ i, i ∈ l ↔ i ∈ U) :
    Feasible q k r (sub (U := U) m) (sub d) (sub x) ↔ FeasibleOn q k r m d l x := by
  constructor
  · intro b i u
    obtain ⟨s,w,z,p⟩ := b ⟨i,(e i).mp u⟩
    exact ⟨s,w,z,fun j v => p ⟨j,(e j).mp v⟩⟩
  intro b i
  obtain ⟨s,w,z,p⟩ := b i.val ((e _).mpr i.property)
  exact ⟨s,w,z,fun j => p _ ((e _).mpr j.property)⟩

end FiniteBoard
#print axioms FiniteBoard.assign_full
#print axioms FiniteBoard.feasible_iff

