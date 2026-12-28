import Complete

/-!
# Public statements without the internal names for the grid, the machines or the reduction

This file spells out the input convention and the quantifiers in the result.
Only the proofs refer to the earlier construction.
-/

namespace OpenConvexCodes

abbrev Input := ℕ × List (List ℕ)

def realizable (d : ℕ) (p : Input) : Prop :=
  ∃ U : Fin p.1 → Set (EuclideanSpace ℝ (Fin d)),
    ((∀ i, IsOpen (U i)) ∧ ∀ w : Finset (Fin p.1),
      (w = ∅ ∨ ∃ a ∈ p.2, w = Finset.univ.filter (fun i : Fin p.1 => i.val ∈ a)) ↔
        ∃ x, ∀ i, x ∈ U i ↔ i ∈ w) ∧
    ∀ i, Convex ℝ (U i)

theorem three_undecidable : ¬ ComputablePred (realizable 3) :=
  OMA.S_neural_code_convexity_decidable.undecidable_in_three

theorem neither_enumerable {d : ℕ} (hd : 3 ≤ d) :
    (¬ REPred (realizable d)) ∧ (¬ REPred (fun p => ¬ realizable d p)) :=
  ⟨OMA.S_neural_code_convexity_decidable.fixed_not_RE hd,
   OMA.S_neural_code_convexity_decidable.fixed_complement_not_RE hd⟩

/-- A single primitive recursive matrix works uniformly in the dimension. -/
theorem uniform_upper :
    ∃ P : (ℕ × Input × ℕ) × ℕ → Prop, PrimrecPred P ∧
      ∀ d x, realizable d x ↔ ∃ u, ∀ v, P ((d,x,u),v) := by
  have a := Primrec.fst (α := ℕ × Input × ℕ) (β := ℕ)
  have b := Primrec.snd.comp a
  have t := Primrec.unpair.comp (Primrec.snd.comp b)
  have s := Primrec.unpair.comp (Primrec.snd.comp t)
  have i := Primrec.fst.comp b
  exact ⟨_,RatTest.matrix_pr (Primrec.fst.comp i) (Primrec.fst.comp a)
    (Primrec.fst.comp t) Primrec.snd (Primrec.fst.comp s) (Primrec.snd.comp s)
    (Primrec.snd.comp i),RatTest.as_run⟩

/-- Each positive input gives a list with a three-dimensional realization.
On a negative input no member has a realization in any finite dimension. -/
theorem uniform_lower (P : ℕ → Prop)
    (h : ∃ A : (ℕ × ℕ) × ℕ → Prop, ComputablePred A ∧ ∀ e, P e ↔ ∃ a, ∀ b, A ((e,a),b)) :
    ∃ f : ℕ → List Input, Primrec f ∧ ∀ e,
      (P e → ∃ x ∈ f e, realizable 3 x) ∧
      (¬ P e → ∀ x ∈ f e, ∀ d : ℕ, ¬ realizable d x) := by
  obtain ⟨f,t,g⟩ := GridCode.Board.universal (by decide : 3 ≤ 3) h
  exact ⟨f,t,fun e => ⟨(g e).1,fun a x m d v => a ((g e).2 ⟨x,m,d,v⟩)⟩⟩

/-- Completeness for computable disjunctive truth-table reductions.
In the lower bound the list-producing function is even primitive recursive. -/
def CompleteUnderFiniteOr (Q : Input → Prop) : Prop :=
  (∃ R : (Input × ℕ) × ℕ → Prop, ComputablePred R ∧ ∀ p, Q p ↔ ∃ a, ∀ b, R ((p,a),b)) ∧
  (∀ P : ℕ → Prop,
    (∃ A : (ℕ × ℕ) × ℕ → Prop, ComputablePred A ∧ ∀ e, P e ↔ ∃ a, ∀ b, A ((e,a),b)) →
      ∃ f : ℕ → List Input, Primrec f ∧ ∀ e, P e ↔ ∃ p ∈ f e, Q p)

theorem classification {d : ℕ} (hd : 3 ≤ d) : CompleteUnderFiniteOr (realizable d) :=
  OMA.S_neural_code_convexity_decidable.fixed_sigma_two_complete hd

theorem three : CompleteUnderFiniteOr (realizable 3) := classification (by decide)

theorem unrestricted : CompleteUnderFiniteOr (fun p => ∃ d, realizable d p) :=
  OMA.S_neural_code_convexity_decidable.unrestricted_sigma_two_complete

#print axioms three_undecidable
#print axioms neither_enumerable
#print axioms uniform_upper
#print axioms uniform_lower
#print axioms classification
#print axioms three
#print axioms unrestricted

end OpenConvexCodes
