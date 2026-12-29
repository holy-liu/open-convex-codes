import ExtractForms
import CurveNames
import OrdinaryComplete

/-! # Many-one completeness for recognition of single exact neural codes

These theorems quantify over all problems in the indicated arithmetical
classes. The reduction outputs a single input, with arbitrary computable
running time. Ordinary recognition has no effectiveness restriction on
the open convex realizing sets. Effective recognition uses c.e. open
sets as specified by CEBalls.realizes. -/
open GridCode GridCode.Board EffectiveBoard TransferCE FieldProgram
open scoped Classical
noncomputable section
namespace ConvexRecognition

/-- Ordinary exact recognition is Σ⁰₂-complete, both without a dimension
bound and for each fixed dimension at least three. -/
theorem ordinary : ManyTwo target ∧ ∀ d ≥ 3, ManyTwo (GridCode.Board.fixed d) :=
  ordinary_complete

/-- Recognition by c.e. open convex sets is Σ⁰₃-complete, in each fixed
dimension at least three and without a dimension bound. -/
theorem effective : (∀ d ≥ 3, Many (CEBalls.effective d)) ∧
    Many (fun z => ∃ d, CEBalls.effective d z) := by
  obtain ⟨u⟩ := kit
  let _ := Fintype.ofFinite u.T
  exact (SliceField.classification unbounded_computable u RealDec.computes (RealDec.extract u)).2

theorem both : (ManyTwo target ∧ ∀ d ≥ 3, ManyTwo (GridCode.Board.fixed d)) ∧
    ((∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z)) :=
  ⟨ordinary,effective⟩

#print axioms ordinary
#print axioms effective
#print axioms both
end ConvexRecognition
end
