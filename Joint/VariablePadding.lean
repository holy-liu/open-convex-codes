import ExplicitSpectrum

/-! # Exact spectra at any valid padded address -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}

open FieldProgram OracleLevel
variable {p : Instance} {A : ℕ → Prop}

variable (g : Calibrated s S D R) (st : (shape s S D R).Stable C)

include g st in
theorem models_at (j : ℕ) (pos : 4 ≤ e) (pad : padding C ≤ radius e) (eq : e.unpair.1 = j) (z : Print (words s S D R C e) p) :
    CurveSplit.Rigid p ∧
    ∀ A d, ModelIn A d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f ∧ Palette A f := by
  have a := atlas st pos pad
  have l := z.rigid a g
  refine ⟨l,fun A d => ?_⟩
  constructor
  · intro v
    have b := z.necessary a g v
    rw [eq] at b
    exact ⟨l.lower (by rw [← ordinary_eq]; exact v.ordinary),b⟩
  rintro ⟨big,f,h,v⟩
  rw [← eq] at h
  obtain ⟨u,k,t⟩ := realize st pos pad h v
  exact z.present g big u k t

include g st in
theorem correct_at (j : ℕ) (pos : 4 ≤ e) (pad : padding C ≤ radius e) (eq : e.unpair.1 = j) (z : Print (words s S D R C e) p) : Correct j p := by
  obtain ⟨l,w⟩ := models_at g st j pos pad eq z
  have v (Y : ℕ → ℕ) (d) : WithOracle Y d p ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt j) := by
    rw [oracle_iff,w]
    exact and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => bool_palette Y f
  have h (d) : Ordinary d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f := by
    constructor
    · intro a
      obtain ⟨Y,u⟩ := some_oracle
      obtain ⟨m,f,t,_⟩ := (v Y d).mp (oracle_threshold.mpr u d _ a)
      exact ⟨m,f,t⟩
    rintro ⟨m,f,t⟩
    let Y := fun n => (f n).toNat
    exact (oracle_iff.mp ((v Y d).mpr ⟨m,f,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun b => geometry_of_rigid ?_ l,h,fun d => zero_oracle.symm.trans (v _ d),v⟩
  rw [← ordinary_eq]
  exact (h 3).mpr ⟨le_rfl,b⟩

end ExactBoard
end
#print axioms ExactBoard.models_at
#print axioms ExactBoard.correct_at

