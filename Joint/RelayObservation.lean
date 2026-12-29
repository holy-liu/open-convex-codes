import RelayCover

/-! # Selection of a single saturated exterior by finite tests

An observation system separates the geometry of a word from its
requested cell values. An empty set of active probes has its own test.
For nonempty observations we require an upper bound on the size of a
box that captures a small sample, and a bound on samples inside a box.
-/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}

structure Observation (P W : Type) (q : ℕ) (k : J → ℕ) (r : Rules J T) (H : ℕ) where
  seen : ℕ → Layout q k r → Set W
  cold : ℕ → Set W
  accepts : ∀ U : Set P, (U → ℕ) → (U → Cell T) → W → Prop
  capture : ℕ → ℕ
  limit : ℕ → ℕ
  fixed : ∀ N L, cold N ⊆ seen N L
  cover : ∀ B N, capture B ≤ N → ∀ L w, w ∈ seen N L → w ∉ cold N →
    ∃ (U : Set P) (_ : Nonempty U) (n : U → ℕ), (∀ i, B < n i) ∧
      Comparable q k H n ∧ accepts U n (fun i => (L.which (n i)).draw q (n i)) w
  sound : ∀ N (U : Set P), Nonempty U → ∀ n x w, accepts U n x w →
    (∀ i, limit N < n i) → ∀ L, (∀ i, (L.which (n i)).draw q (n i) = x i) →
      w ∈ seen N L

abbrev Frames (P W T : Type) (q H : ℕ) :=
  Σ U : Set P, (U → Fin (startBound q H + 1)) ×
    (U → Fin (strideBound q H + 1)) × (U → Cell T) × W

def farBound (q H C : ℕ) :=
  threshold q H + startBound q H + C * strideBound q H

namespace Observation
variable (a : Observation P W q k r H)

def Stable (C : ℕ) :=
  ∀ (U : Set P) (m d : U → ℕ) (x : U → Cell T) (w : W),
    Regular q k H m d → ∀ t, C ≤ t →
      (a.accepts U (along m d t) x w ↔ a.accepts U (along m d C) x w)

theorem uniform [Finite P] [Finite W] [Finite T]
    (z : ∀ (U : Set P) (m d : U → ℕ) (x : U → Cell T) (w : W),
      ∃ b, ∀ t, b ≤ t → (a.accepts U (along m d t) x w ↔ a.accepts U (along m d b) x w)) :
    ∃ C, a.Stable C := by
  choose f g using fun y : Frames P W T q H =>
    z y.1 (fun i => (y.2.1 i).val) (fun i => (y.2.2.1 i).val) y.2.2.2.1 y.2.2.2.2
  obtain ⟨C,l⟩ := uniform_bound f
  refine ⟨C,?_⟩
  intro U m d x w e t ht
  let y : Frames P W T q H :=
    ⟨U,fun i => ⟨m i,Nat.lt_succ_of_le (e.small i)⟩,
      fun i => ⟨d i,Nat.lt_succ_of_le (e.step i)⟩,x,w⟩
  exact (g y t ((l y).trans ht)).trans (g y C (l y)).symm

/-- The test uses finite index sets, bounded integer vectors and the
finite tables in `feasible_iff_tables`. -/
def table (C N : ℕ) : Set W := {w | w ∈ a.cold N ∨
  ∃ (U : Set P) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
    Regular q k H m d ∧ Feasible q k r m d x ∧ a.accepts U (along m d C) x w}

theorem finite_formula (C N : ℕ) (w : W) :
    w ∈ a.table C N ↔ w ∈ a.cold N ∨
      ∃ (U : Set P) (_ : Nonempty U)
        (m : U → Fin (startBound q H+1)) (d : U → Fin (strideBound q H+1))
        (x : U → Cell T),
        Regular q k H (fun i => m i) (fun i => d i) ∧
        (∀ i, ∃ t : Table k r (startBound q H),
          ∀ j, Parallel (fun l => m l) (fun l => d l) i j → t.sheet.draw q (m j) = x j) ∧
        a.accepts U (along (fun i => m i) (fun i => d i) C) x w := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨U,e,m,d,x,f,g,y⟩
    exact ⟨U,e,fun i => ⟨m i,Nat.lt_succ_of_le (f.small i)⟩,
      fun i => ⟨d i,Nat.lt_succ_of_le (f.step i)⟩,x,f,
      (feasible_iff_tables f.small).mp g,y⟩
  rintro ⟨U,e,m,d,x,f,g,y⟩
  exact ⟨U,e,_,_,x,f,(feasible_iff_tables f.small).mpr g,y⟩

theorem upper [Finite P] (h : Separate q k) {C N : ℕ} (s : a.Stable C)
    (l : a.capture (farBound q H C) ≤ N) (L : Layout q k r) :
    a.seen N L ⊆ a.table C N := by
  intro w hw
  by_cases u : w ∈ a.cold N
  · exact Or.inl u
  obtain ⟨U,v,n,b,p,g⟩ := a.cover _ _ l L w hw u
  have big (i) : threshold q H < n i := by have t := b i; unfold farBound at t; omega
  obtain ⟨m,d,t,e,eq⟩ := progression_cover h p big
  have ct : C ≤ t := by
    by_contra! z
    obtain ⟨i⟩ := v
    have f : n i ≤ startBound q H + C*strideBound q H := by
      rw [eq]
      exact Nat.add_le_add (e.small i) (Nat.mul_le_mul z.le (e.step i))
    have r0 := b i
    unfold farBound at r0
    omega
  let x := fun i => (L.run h).val (n i)
  have links (i j) (a0 : Parallel n d i j) : Linked q k (n i) (n j) :=
    (e.link i j).parallel (e.pos i) a0
  have g1 : Feasible q k r n d x :=
    feasible_of_links h L n d (fun i => Nat.zero_lt_of_lt (big i)) links
  have g2 : a.accepts U n x w := g
  rw [eq] at g1 g2
  exact Or.inr ⟨U,v,m,d,x,e,(feasible_progression h e.above e.period t).mp g1,
    (s U m d x w e t ct).mp g2⟩

theorem force_one [Finite P] [Finite J] (h : Separate q k) {C N : ℕ} (s : a.Stable C)
    {w : W} (y : w ∈ a.table C N) (L : Layout q k r) (B : ℕ) :
    ∃ V D, Extension h L V ∧ Keeps L V B ∧
      ∀ Z, Keeps V Z D → w ∈ a.seen N Z := by
  rcases y with y | ⟨U,f,m,d,x,e,g,z⟩
  · exact ⟨L,0,.refl,fun _ _ => rfl,fun Z _ => a.fixed _ Z y⟩
  obtain ⟨t,V,b,u,v,j⟩ := realise h L e.above e.pos g (B+C+a.limit N)
  obtain ⟨D,rD⟩ := uniform_bound (along m d t)
  refine ⟨V,D,u,fun n hn => v n (by omega),?_⟩
  intro Z fz
  apply a.sound N U f (along m d t) x w ((s U m d x w e t (by omega)).mpr z) _ Z
  · intro i
    exact (fz.same h (rD i)).trans (j i)
  · intro i
    exact lt_of_lt_of_le (by omega : a.limit N < t)
      ((Nat.le_mul_of_pos_right _ (e.pos i)).trans (Nat.le_add_left ..))

theorem force_many [Finite P] [Finite J] (h : Separate q k) {C N : ℕ} (s : a.Stable C)
    (L : Layout q k r) (B : ℕ) (F : Finset W) (y : ∀ w ∈ F, w ∈ a.table C N) :
    ∃ V D, Extension h L V ∧ Keeps L V B ∧
      ∀ Z, Keeps V Z D → ∀ w ∈ F, w ∈ a.seen N Z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L,0,.refl,fun _ _ => rfl,by simp⟩
  | @insert w F _ ih =>
    obtain ⟨V,D,u,v,z⟩ := ih (fun x i => y x (Finset.mem_insert_of_mem i))
    obtain ⟨A,E,p,g,b⟩ := a.force_one h s (y _ (Finset.mem_insert_self ..)) V (B+D)
    refine ⟨A,D+E,u.trans p,v.trans g (by omega),?_⟩
    intro U e x hx
    rcases Finset.mem_insert.mp hx with rfl|f
    · exact b U (fun n hn => e n (by omega))
    exact z U (fun n hn => (e n (by omega)).trans (g n (by omega))) x f

/-- All chosen words occur simultaneously, including witnesses for
mutually incompatible local pieces of the original board. -/
theorem exact_table [Finite P] [Finite J] [Finite W] (h : Separate q k)
    {C N : ℕ} (s : a.Stable C) (l : a.capture (farBound q H C) ≤ N)
    (L : Layout q k r) (B : ℕ) :
    ∃ V, Extension h L V ∧ Keeps L V B ∧ a.seen N V = a.table C N := by
  let g := (a.table C N).toFinite
  obtain ⟨V,D,p,u,v⟩ := a.force_many h s L B g.toFinset (fun _ f => g.mem_toFinset.mp f)
  exact ⟨V,p,u,Subset.antisymm (a.upper h s l V)
    (fun w hw => v V (fun _ _ => rfl) w (g.mem_toFinset.mpr hw))⟩

end Observation
end RelayBoard
end

#print axioms RelayBoard.Observation.upper
#print axioms RelayBoard.Observation.finite_formula
#print axioms RelayBoard.Observation.uniform
#print axioms RelayBoard.Observation.exact_table

