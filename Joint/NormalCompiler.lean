import ProperInput
import SemanticGrowth

/-! # Normalized total compilers -/
open NeuralCode PathSplice
namespace ExactCompiler

theorem normalize_spectrum {p : Instance} {j : ℕ} (h : Spectrum j p) :
    Spectrum j (Incidence.reduce p) :=
  let q := Incidence.quotient p
  ⟨fun d => (q.ordinary d).symm.trans (h.1 d),
    fun d => (q.effective d).symm.trans (h.2.1 d),
    fun Y d => (q.oracle Y d).symm.trans (h.2.2 Y d)⟩

theorem normalize_correct {p : Instance} {j : ℕ} (h : ExactBoard.Correct j p) :
    ExactBoard.Correct j (Incidence.reduce p) :=
  ⟨fun u => (Incidence.quotient p).geometry (h.1 u),normalize_spectrum h.2⟩

def tidy (j : ℕ) := Incidence.reduce (generate j)
def tidyAt (j t : ℕ) := Incidence.reduce (compile j t)

theorem tidy_comp : Computable tidy :=
  Incidence.reduce_pr.to_comp.comp generate_comp

theorem tidyAt_comp : Computable₂ tidyAt :=
  Incidence.reduce_pr.to_comp.comp compile_comp

theorem tidy_ok (j : ℕ) : ExactBoard.Correct j (tidy j) :=
  normalize_correct (correct j)

theorem tidyAt_ok (j t : ℕ) : Spectrum j (tidyAt j t) :=
  normalize_spectrum (compile_ok j t)

def Normal (p : Instance) :=
  p.2.Nodup ∧ (∀ L ∈ p.2, L.Pairwise (· < ·)) ∧
    (∀ L ∈ p.2, ∀ i ∈ L, i < p.1) ∧ Function.Injective (Incidence.incidence p)

theorem normalized (p : Instance) : Normal (Incidence.reduce p) :=
  ⟨Incidence.unique_rows p,fun _ => Incidence.row_bound p,fun _ => Incidence.bounded p,
    Incidence.unique_columns p⟩

theorem total_normal : Computable tidy ∧ ∀ j, Normal (tidy j) ∧ ExactBoard.Correct j (tidy j) :=
  ⟨tidy_comp,fun j => ⟨normalized _,tidy_ok j⟩⟩

theorem necessary_size (t : ℕ) {i : ℕ} (a : Live i) (N : ℕ) :
    ∃ j, allowedAt j = allowedAt i ∧
      N < Incidence.columns (tidyAt j t) ∧ N < Incidence.rows (tidyAt j t) := by
  refine Incidence.semantic_growth (F := fun j => tidyAt j t)
    (tidyAt_comp.comp Computable.id (.const t)) ?_ a N
  intro j _
  have g := (tidyAt_ok j t).2.1 3
  exact g.trans (and_iff_right le_rfl)

end ExactCompiler
#print axioms ExactCompiler.total_normal
#print axioms ExactCompiler.tidyAt_ok
#print axioms ExactCompiler.necessary_size

