import TapeBridge

/-!
# No decision algorithm for open convex codes

This is the negation of the proposed statement. Dimension is existential,
indices outside the given range are ignored and the empty word is added.
-/
namespace OMA.S_neural_code_convexity_decidable

theorem not_re : ¬ REPred
    (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2)) :=
  GridCode.Tape.not_enumerable

theorem main : ¬ ComputablePred
    (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2)) :=
  fun h => not_re h.to_re

#print axioms not_re
#print axioms main
end OMA.S_neural_code_convexity_decidable
