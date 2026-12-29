import GraphRecursion

/-! # Any computation relative to a Σ⁰₂ predicate has a Σ⁰₃ graph -/
open ConvexRecognition RealDec
open scoped Classical
noncomputable section
namespace OracleLevel

theorem inductive_graph {O : Set (ℕ →. ℕ)} (a : ∀ g ∈ O, Graph g)
    {f : ℕ →. ℕ} (h : Nat.RecursiveIn O f) : Graph f := by
  induction h with
  | zero => exact Graph.total (Primrec.const 0)
  | succ => exact Graph.total Primrec.succ
  | left => exact Graph.total (Primrec.fst.comp Primrec.unpair)
  | right => exact Graph.total (Primrec.snd.comp Primrec.unpair)
  | oracle g m => exact a g m
  | pair _ _ g k => exact g.pair k
  | comp _ _ g k => exact g.comp k
  | prec _ _ g k => exact g.recursion k
  | rfind _ g => exact g.search

/-- A standard characteristic oracle, returning 1 for membership and
0 for nonmembership. -/
def characteristic (P : ℕ → Prop) : ℕ →. ℕ :=
  fun x => Part.some (if P x then 1 else 0)

theorem Graph.characteristic {P : ℕ → Prop} (h : Two P) :
    Graph (OracleLevel.characteristic P) := by
  have p := h.pre (Computable.fst (α := ℕ) (β := ℕ))
  have k (i : ℕ) : ComputablePred (fun z : ℕ × ℕ => z.2 = i) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const i)).computablePred
  apply ((p.up.or_test (k 0)).and ((Three.test (k 1)).or_compl p)).congr
  intro z
  by_cases v : P z.1 <;> simp [OracleLevel.characteristic,v]

theorem relative_graph {P : ℕ → Prop} (h : Two P) {f : ℕ →. ℕ}
    (k : TuringReducible f (characteristic P)) : Graph f := by
  apply inductive_graph _ (RecursiveIn.iff_nat.mp k)
  rintro g (rfl : g = _)
  exact Graph.characteristic h

theorem universal_not_pi : ¬Three (fun n => ¬universal n) := by
  intro h
  obtain ⟨i,j⟩ := column h
  exact not_iff_self (j 0).symm

#print axioms relative_graph
#print axioms universal_not_pi
end OracleLevel
end
