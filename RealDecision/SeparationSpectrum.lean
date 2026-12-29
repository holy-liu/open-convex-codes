import ExactSeparation
import ProgramSpectrum
import OracleModels

/-! # Realization spectra of disjoint computably enumerable pairs -/
open PositiveInfo RealizationDegrees OracleLevel
open scoped Classical
noncomputable section
namespace NeuralCode

def CanSeparate (Y : ℕ → ℕ) (P T : ℕ → Prop) :=
  ∃ L : ℕ → Prop, Separates P T L ∧ TuringReducible (characteristic L) (answer Y)

theorem separation_spectrum {P T : ℕ → Prop} (p : REPred P) (t : REPred T)
    (dis : ∀ j, P j → ¬T j) :
    ∃ q : Instance, Geometry q ∧
      ∀ Y d, WithOracle Y d q ↔ 3 ≤ d ∧ CanSeparate Y P T := by
  obtain ⟨c,u⟩ := predicates p t dis
  obtain ⟨q,g,v⟩ := spectrum c
  refine ⟨q,g,fun Y d => ?_⟩
  rw [oracle_iff,v,u]
  exact and_congr_right fun _ => exists_congr fun L => and_congr_right fun _ => character_iff.symm

#print axioms separation_spectrum
end NeuralCode
end
