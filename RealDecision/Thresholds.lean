import SpecifiedLimits
import RelativeOpen

/-! # Weak threshold constraints on rounded realization tables -/
open QuantCover QuantCover.Lattice RatTest Filter Topology Set
open CEBalls RealDec
open scoped Classical
noncomputable section
namespace Threshold
variable {l d R M K n : ℕ} {C : Set (Set (Fin l))} {F : Fin l → Space d → ℝ}

/-- A test specifies a label, a rational centre and a positive reciprocal. -/
abbrev Probe := ℕ × CEBalls.B
def request (j : ℕ) : Probe := parseN j
def discrepancy (b : Bool) (r x : ℝ) := if b then r - x else x - r

def Says (F : Fin l → Space d → ℝ) (j : ℕ) (b : Bool) :=
  let w := request j
  ∀ i : Fin l, i.val = w.1 →
    discrepancy b (rad w.2.2.2) (F i (NeuralCode.center d w.2)) ≤ 0

def Agrees (d R n : ℕ) (v : Fin l → Space d → ℝ) (j : ℕ) (b : Bool) :=
  let w := request j
  ∀ i : Fin l, i.val = w.1 → ∀ y ∈ (mesh d R).grid n,
    discrepancy b (rad w.2.2.2) (v i y) ≤ (mesh d R).ε n + dist (NeuralCode.center d w.2) y

theorem rounded (a : Data F C R M K) {j : ℕ} {b : Bool} (h : Says F j b) (n : ℕ) :
    Agrees d R n (fun i x => (mesh d R).round n (F i x)) j b := by
  intro i t y _
  let x := NeuralCode.center d (request j).2
  have z := (mesh d R).approx n _ (a.bounded i y)
  have m : |F i x - F i y| ≤ dist x y := by
    simpa [Real.dist_eq] using (a.lipschitz i).dist_le_mul x y
  have u := h i t
  change discrepancy b _ (F i x) ≤ 0 at u
  change discrepancy b (rad (request j).2.2.2) _ ≤ _ + dist x y
  cases b <;> simp only [discrepancy,Bool.false_eq_true,if_false,if_true] at u ⊢ <;>
    linarith [(abs_le.mp z).1,(abs_le.mp z).2,(abs_le.mp m).1,(abs_le.mp m).2]

theorem passed {v : ℕ → Fin l → Space d → ℝ}
    (h : ∀ i x, Tendsto (fun n => v n i ((mesh d R).snap n x)) seqF (𝓝 (F i x)))
    {j : ℕ} {b : Bool} (a : ∀ᶠ n in seqF, Agrees d R n (v n) j b) : Says F j b := by
  intro i t
  let x := NeuralCode.center d (request j).2
  let r := rad (request j).2.2.2
  have m : Tendsto (fun n => discrepancy b r (v n i ((mesh d R).snap n x)))
      seqF (𝓝 (discrepancy b r (F i x))) := by
    cases b
    · exact (h i x).sub_const _
    exact tendsto_const_nhds.sub (h i x)
  have k := (van (mesh d R)).add
    ((tendsto_const_nhds (x := x)).dist (snap (mesh d R) x))
  rw [dist_self,add_zero] at k
  exact le_of_tendsto_of_tendsto m k
    (a.mono fun n u => u i t _ ((mesh d R).member n x))

def possible (d R M K : ℕ) (C : Set (Set (Fin l))) (L : List Bool) :=
  ∃ F : Fin l → Space d → ℝ, Data F C R M K ∧
    ∀ j ∈ List.range L.length, Says F j (L.getD j false)

def at_stage (d R M K : ℕ) (C : Set (Set (Fin l))) (L : List Bool) (n : ℕ) :=
  ∃ v : Fin l → Space d → ℝ, QuantCover.Stage (mesh d R) C M K n v ∧
    ∀ j ∈ List.range L.length, Agrees d R n v j (L.getD j false)

theorem possible_iff {L : List Bool} (empty : ∅ ∈ C) (hm : 0 < M) (hk : 0 < K) :
    possible d R M K C L ↔ ∀ n, at_stage d R M K C L n := by
  constructor
  · rintro ⟨f,t,h⟩ n
    exact ⟨_,round_stage _ t n,fun j a => rounded t (h j a) n⟩
  intro g
  choose v hv t using g
  obtain ⟨f,u,b⟩ := limit_with_values _ empty hm hk hv
  exact ⟨f,b,fun j a => passed u (Eventually.of_forall fun n => t n j a)⟩

#print axioms possible_iff
end Threshold
end
