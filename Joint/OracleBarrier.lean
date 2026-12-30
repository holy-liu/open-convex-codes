import OracleTests

/-! # Finite obstructions to a fixed program

For each program and starting prefix, existence of answers at
arbitrary extensions for every request would give a computable
oracle satisfying the program. A finite witness records a common
extension even when the observed part is shorter than the input.
-/
open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

def zero : Oracle := fun _ => 0

def ExcludesZero (R : Query X → Prop) (x : X) :=
  ∀ Y, Total zero Y → ¬Satisfies R x Y

theorem task_excludes {p : RecognitionMode.Task} (a : ¬RecognitionMode.computableModel p) :
    ExcludesZero gridTest p := by
  intro Y h q
  have v := (uniform.2 p Y).mpr q
  have m : TuringReducible (answer Y) (answer zero) := RecursiveIn.iff_nat.mpr h
  apply a
  apply (SpectrumIndex.zero p.1 p.2).mp
  have j {d : ℕ} (t : WithOracle Y d p.2) : WithOracle zero d p.2 := by
    obtain ⟨f,b,s⟩ := t
    exact ⟨f,b.trans m,s⟩
  unfold Spectrum RecognitionMode.test at v
  unfold RecognitionMode.test
  by_cases z : p.1 = 0
  · rw [if_pos z] at v ⊢
    obtain ⟨d,t⟩ := v
    exact ⟨d,j t⟩
  rw [if_neg z] at v ⊢
  exact j v

abbrev Record := Seq × Seq × ℕ

def tape (k : ℕ) : Seq := (parseN (A := Record) k).1

def Hit (R : Query X → Prop) (x : X) (e n : ℕ) (v : Seq) (k : ℕ) :=
  let w := parseN (A := Record) k
  v <+: w.1 ∧ n < w.1.length ∧ w.2.1 <+: w.1 ∧ R (x,e,n,w.2.1,w.2.2)

theorem hit_of_answer {Y : Oracle} (a : Along Y v)
    (h : ∃ l m, Along Y l ∧ R (x,e,n,l,m)) : ∃ k, Hit R x e n v k := by
  obtain ⟨l,m,t,r⟩ := h
  let j := v.length + l.length + n + 1
  have s := cut_along Y j
  refine ⟨packN (cut Y j,l,m),?_⟩
  simp only [Hit,parse_pack]
  exact ⟨a.comparable s (by simp [j]; omega),by simp [j],t.comparable s (by simp [j]; omega),r⟩

end OracleBarrier
end
#print axioms OracleBarrier.task_excludes

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

theorem prefix_pr {D A : Type} [Primcodable D] [Primcodable A]
    {f g : D → List A} (a : Primrec f) (b : Primrec g) :
    PrimrecPred fun x => f x <+: g x :=
  (Primrec.eq.comp a (Primrec.list_take.comp (Primrec.list_length.comp a) b)).of_eq
    fun _ => List.prefix_iff_eq_take.symm

theorem hit_pr [Primcodable X] {D : Type} [Primcodable D] (a : PrimrecPred R)
    {F : D → X} {E N K : D → ℕ} {V : D → Seq}
    (f : Primrec F) (e : Primrec E) (n : Primrec N) (v : Primrec V) (k : Primrec K) :
    PrimrecPred fun z => Hit R (F z) (E z) (N z) (V z) (K z) := by
  have t := (parseN_pr (A := Record)).comp k
  have h := Primrec.fst.comp t
  have s := Primrec.snd.comp t
  exact (prefix_pr v h).and ((Primrec.nat_lt.comp n (Primrec.list_length.comp h)).and
    ((prefix_pr (Primrec.fst.comp s) h).and (a.comp (f.pair (e.pair (n.pair s))))))

def Possible (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) :=
  ∀ v, u <+: v → ∀ n, ∃ k, Hit R x e n v k

theorem Possible.sequence [Primcodable X] (a : PrimrecPred R) (h : Possible R x e u) :
    ∃ s : ℕ → ℕ, Total zero s ∧ tape (s 0) = u ∧
      ∀ n, Hit R x e n (tape (s n)) (s (n+1)) := by
  let H := fun z : ℕ × Stage × Stage =>
    ¬u <+: tape z.2.1.1 ∨ Hit R x e z.1 (tape z.2.1.1) z.2.2.1
  have w := Primrec.snd (α := ℕ) (β := Stage × Stage)
  have v := Primrec.fst.comp ((parseN_pr (A := Record)).comp (Primrec.fst.comp (Primrec.fst.comp w)))
  have p : PrimrecPred H := (prefix_pr (.const u) v).not.or
    (hit_pr a (.const x) (.const e) .fst v (Primrec.fst.comp (Primrec.snd.comp w)))
  have m (n i : ℕ) : ∃ j, H (n,(i,initial zero i),j,initial zero j) := by
    by_cases d : u <+: tape i
    · obtain ⟨k,b⟩ := h _ d n
      exact ⟨k,Or.inr b⟩
    exact ⟨0,Or.inl d⟩
  obtain ⟨s,g,l,r⟩ := chain p m (packN (u,([] : Seq),(0:ℕ)))
  have y : tape (s 0) = u := by rw [l,tape,parse_pack]
  have t : ∀ n, u <+: tape (s n) := by
    intro n
    induction n with
    | zero => simp [y]
    | succ n ih => exact ih.trans (((r n).resolve_left (not_not.mpr ih)).1)
  exact ⟨s,g,y,fun n => (r n).resolve_left (not_not.mpr (t n))⟩

end OracleBarrier
end
#print axioms OracleBarrier.Possible.sequence

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

def unionOf (w : ℕ → Seq) : Oracle := fun i => (w (i+1)).getD i 0

theorem along_union {w : ℕ → Seq} (step : ∀ n, w n <+: w (n+1))
    (sizes : ∀ i, i < (w (i+1)).length) (n : ℕ) : Along (unionOf w) (w n) := by
  have b {i j : ℕ} (h : i ≤ j) : w i <+: w j := by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (step _)
  intro i t
  rcases le_total (i+1) n with a | a
  · exact prefix_get (b a) 0 (sizes i)
  exact (prefix_get (b a) 0 t).symm

theorem union_total {Y : Oracle} {w : ℕ → Seq} (t : Value Y w) :
    Total Y (unionOf w) := by
  have d := (t.pre (.prim Primrec.succ)).pair (Value.of_pr Primrec.id)
  exact Value.nat.mp (d.map (Primrec.list_getD 0))

theorem Possible.computable [Primcodable X] (a : PrimrecPred R) (h : Possible R x e u) :
    ∃ Y, Total zero Y ∧ Along Y u ∧ Satisfies R x Y := by
  obtain ⟨s,g,l,r⟩ := h.sequence a
  have t : Value zero (fun n => tape (s n)) :=
    (Value.nat.mpr g).map (Primrec.fst.comp (parseN_pr (A := Record)))
  have v := along_union (w := fun n => tape (s n)) (fun n => (r n).1) (fun n => (r n).2.1)
  refine ⟨_,union_total t,l ▸ v 0,e,fun n => ?_⟩
  exact ⟨_,_,(v (n+1)).prefix (r n).2.2.1,(r n).2.2.2⟩

def Blocks (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) (v : Seq) (n : ℕ) :=
  u <+: v ∧ ∀ k, ¬Hit R x e n v k

theorem Blocks.refutes {Y : Oracle} (a : Blocks R x e u v n) (t : Along Y v) :
    ¬∃ l m, Along Y l ∧ R (x,e,n,l,m) := by
  intro h
  obtain ⟨k,b⟩ := hit_of_answer t h
  exact a.2 k b

theorem ExcludesZero.barrier [Primcodable X] (a : PrimrecPred R)
    (b : ExcludesZero R x) (e : ℕ) (u : Seq) :
    ∃ v n, Blocks R x e u v n := by
  have h : ¬Possible R x e u := by
    intro p
    obtain ⟨Y,t,_,s⟩ := p.computable a
    exact b Y t s
  unfold Possible at h
  push Not at h
  obtain ⟨v,t,n,q⟩ := h
  exact ⟨v,n,t,q⟩

end OracleBarrier
end
#print axioms OracleBarrier.Possible.computable
#print axioms OracleBarrier.ExcludesZero.barrier

