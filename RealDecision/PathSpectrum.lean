import ClosedClass
import OracleModels

/-! # Path spectra in standard Turing reducibility

A closed class is presented by a c.e. list of forbidden prefixes.
We require no prefix closure of the list of allowed strings.
-/
open PositiveInfo RealizationDegrees OracleLevel
open scoped Classical
noncomputable section
namespace NeuralCode

def Branch (P : List Bool → Prop) (g : ℕ → Bool) :=
  ∀ n, P (List.ofFn (fun i : Fin n => g i.val))

def ComputesBranch (Y : ℕ → ℕ) (P : List Bool → Prop) :=
  ∃ g : ℕ → Bool, Branch P g ∧
    TuringReducible (fun n => Part.some (g n).toNat) (fun n => Part.some (Y n))

theorem initial_eq (g : ℕ → Bool) (n : ℕ) :
    PathCodes.initial g n = List.ofFn (fun i : Fin n => g i.val) := by
  induction n with
  | zero => simp [PathCodes.initial,history]
  | succ n ih =>
    rw [PathCodes.initial_succ,ih,List.ofFn_succ',List.concat_eq_append]
    rfl

theorem branch_iff {P : List Bool → Prop} {g : ℕ → Bool} :
    PathCodes.Path P g ↔ Branch P g := by
  simp only [PathCodes.Path,Branch,initial_eq]

theorem bool_palette (Y : ℕ → ℕ) (g : ℕ → Bool) :
    Palette (supply Y) g ↔
      TuringReducible (fun n => Part.some (g n).toNat) (fun n => Part.some (Y n)) := by
  have eq : (fun n => Part.some (g n).toNat) = characteristic (fun n => g n = true) := by
    funext n
    cases h : g n <;> simp [characteristic,h]
  rw [eq]
  refine Iff.trans ?_ character_iff.symm
  constructor
  · exact fun h => ⟨h true,(h false).congr (by intro; simp)⟩
  rintro ⟨a,b⟩ (_|_)
  · exact b.congr (by intro; simp)
  exact a

theorem branch_oracle {P : List Bool → Prop} {Y : ℕ → ℕ} :
    PathCodes.HasPath (supply Y) P ↔ ComputesBranch Y P :=
  exists_congr (fun g => and_congr branch_iff (bool_palette _ g))

/-- One finite code encodes the upward Turing closure of any nonempty
effectively closed class. The dimension and degree conditions separate. -/
theorem path_spectrum {P : List Bool → Prop} (neg : REPred (fun L => ¬P L))
    (ne : ∃ g, Branch P g) :
    ∃ p : Instance, Geometry p ∧
      ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ ComputesBranch Y P := by
  obtain ⟨g,h⟩ := ne
  obtain ⟨p,t,k⟩ := PathCodes.closed_class neg ⟨g,branch_iff.mpr h⟩
  refine ⟨p,t,fun Y d => ?_⟩
  rw [oracle_iff,k,branch_oracle]

#print axioms path_spectrum
end NeuralCode
end
