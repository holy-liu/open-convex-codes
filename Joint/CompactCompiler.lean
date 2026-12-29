import ComputableCompiler
import UniformStage
import QuietPrograms

/-! # Exact spectra with and without the additional geometry promise -/
open NeuralCode PositiveInfo RealizationDegrees
namespace ExactCompiler
open PathCheck

def Spectrum (j : ℕ) (p : Instance) : Prop :=
  (∀ d, Ordinary d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f) ∧
  (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt j)) ∧
  ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt j)

theorem basic (j : ℕ) : Spectrum j (generate j) := realization_spectrum j

theorem short_code {j : ℕ} {b : Bool}
    (h : b = true ↔ ∃ f, Branch (allowedAt j) f)
    (v : ∀ Y, b = true ↔ ComputesBranch Y (allowedAt j)) :
    Spectrum j (NC.generate b) := by
  have o (Y : ℕ → ℕ) (d : ℕ) : WithOracle Y d (NC.generate b) ↔
      3 ≤ d ∧ ComputesBranch Y (allowedAt j) :=
    (Generator.oracle_generate b Y).trans (and_congr_right fun _ => v Y)
  exact ⟨fun _ => (Generator.ordinary_generate b).trans (and_congr_right fun _ => h),
    fun _ => zero_oracle.symm.trans (o _ _),o⟩

theorem full_spectrum {j : ℕ} (h : silent j = true) :
    Spectrum j NC.yesCode := by
  have a : Branch (allowedAt j) (fun _ => false) :=
    fun _ => quiet h _
  apply short_code (b := true) (iff_of_true rfl ⟨_,a⟩)
  intro Y
  exact iff_of_true rfl ⟨_,a,(bool_palette Y _).mp (Palette.const _ _)⟩

theorem none_spectrum {j : ℕ} (h : ¬∃ f, Branch (allowedAt j) f) :
    ExactBoard.Correct j NC.noCode := by
  refine ⟨fun v => (h v).elim,?_⟩
  apply short_code (b := false) (iff_of_false (by decide) h)
  exact fun _ => iff_of_false (by decide) (fun ⟨g,v,_⟩ => h ⟨g,v⟩)

theorem negative {j t : ℕ} (h : NC.survivesAt j t = false) :
    ExactBoard.Correct j NC.noCode :=
  none_spectrum ((NC.runtime_negative j).mpr ⟨t,h⟩)

end ExactCompiler
#print axioms ExactCompiler.full_spectrum
#print axioms ExactCompiler.negative

/-! # A bounded preview and two total emitters

The preview can return no answer. Both emitters are total. Neither of
them interprets survival of a finite test as an infinite path.
-/
open NeuralCode PositiveInfo
namespace ExactCompiler
open PathCheck

def preview (j t : ℕ) : Option Instance :=
  if silent j then some NC.yesCode
  else if NC.survivesAt j t then none else some NC.noCode

def strong (j t : ℕ) : Instance :=
  if NC.survivesAt j t then generate j else NC.noCode

def compact (j t : ℕ) : Instance :=
  if silent j then NC.yesCode else strong j t

theorem preview_comp : Computable₂ preview :=
  TraceComp.iteB (silent_pr.to_comp.comp .fst)
    (.const (some NC.yesCode)) (TraceComp.iteB survives_pr.to_comp
      (.const none) (.const (some NC.noCode)))

theorem strong_comp : Computable₂ strong :=
  TraceComp.iteB survives_pr.to_comp (generate_comp.comp .fst) (.const _)

theorem compact_comp : Computable₂ compact :=
  TraceComp.iteB (silent_pr.to_comp.comp .fst) (.const NC.yesCode) strong_comp

theorem strong_ok (j t : ℕ) : ExactBoard.Correct j (strong j t) := by
  unfold strong
  split
  · exact correct _
  next h => exact negative (j := j) (t := t) (by simpa using h)

theorem compact_ok (j t : ℕ) : Spectrum j (compact j t) := by
  unfold compact
  split
  next h => exact full_spectrum h
  exact (strong_ok _ _).2

theorem preview_eq (j t : ℕ) :
    (preview j t).getD (generate j) = compact j t := by
  unfold preview compact strong
  split
  · rfl
  split <;> rfl

theorem preview_ok {j t : ℕ} {p : Instance} (h : preview j t = some p) :
    Spectrum j p := by
  have v := preview_eq j t
  rw [h] at v
  exact (show p = compact j t from v).symm ▸ compact_ok j t

theorem preview_fallback {j t : ℕ} (h : preview j t = none) :
    compact j t = generate j := by
  rw [← preview_eq,h]
  rfl

theorem detects_empty (j : ℕ) :
    (¬∃ f, Branch (allowedAt j) f) ↔ ∃ t, preview j t = some NC.noCode := by
  rw [NC.runtime_negative]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    have b : silent j ≠ true := by
      intro a
      exact ((NC.runtime_negative j).mpr ⟨t,h⟩)
        ⟨fun _ => false,fun _ => quiet a _⟩
    simp [preview,b,h]
  rintro ⟨t,h⟩
  refine ⟨t,?_⟩
  unfold preview at h
  split at h
  · have d := congrArg Prod.fst (Option.some.inj h)
    exact (show (4:ℕ) ≠ 3 by decide) d |>.elim
  split at h
  · contradiction
  next v => simpa using v

end ExactCompiler
#print axioms ExactCompiler.preview_comp
#print axioms ExactCompiler.strong_comp
#print axioms ExactCompiler.compact_comp
#print axioms ExactCompiler.strong_ok
#print axioms ExactCompiler.compact_ok
#print axioms ExactCompiler.preview_ok
#print axioms ExactCompiler.detects_empty

