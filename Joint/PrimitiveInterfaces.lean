import NormalCompiler
import PrimitiveCompiler

/-! # Primitive recursion for the normalized and budgeted interfaces -/
open NeuralCode PathCheck
namespace ExactCompiler

theorem preview_pr : Primrec₂ preview :=
  TracePR.iteB (silent_pr.comp .fst) (.const (some NC.yesCode))
    (TracePR.iteB survives_pr (.const none) (.const (some NC.noCode)))

theorem strong_pr : Primrec₂ strong :=
  TracePR.iteB survives_pr (generate_pr.comp .fst) (.const _)

theorem compact_pr : Primrec₂ compact :=
  TracePR.iteB (silent_pr.comp .fst) (.const NC.yesCode) strong_pr

theorem tryEmit_pr : Primrec₂ tryEmit :=
  TracePR.iteB check_pr (.const (some NC.yesCode)) preview_pr

theorem attempt_pr : Primrec₂ PathCheck.attempt := tryEmit_pr

theorem compile_pr : Primrec₂ compile :=
  TracePR.iteB check_pr (.const NC.yesCode) compact_pr

theorem tidy_pr : Primrec tidy := Incidence.reduce_pr.comp generate_pr

theorem tidyAt_pr : Primrec₂ tidyAt := Incidence.reduce_pr.comp compile_pr

theorem primitive_normal :
    Primrec tidy ∧ ∀ j, Normal (tidy j) ∧ ExactBoard.Correct j (tidy j) :=
  ⟨tidy_pr,total_normal.2⟩

theorem primitive_budgeted :
    Primrec₂ tidyAt ∧ ∀ j t, Normal (tidyAt j t) ∧ Spectrum j (tidyAt j t) :=
  ⟨tidyAt_pr,fun j t => ⟨normalized _,tidyAt_ok j t⟩⟩

end ExactCompiler
#print axioms ExactCompiler.attempt_pr
#print axioms ExactCompiler.compile_pr
#print axioms ExactCompiler.primitive_normal
#print axioms ExactCompiler.primitive_budgeted

