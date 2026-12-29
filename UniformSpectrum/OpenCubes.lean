import DisjointModels

/-! # Fitting a model into an open cube by a rational affine map

Finitely many witnesses suffice to preserve every word. Clipping can
only add the empty word. All the faces of the cube are excluded. -/
open Filter Set SampleAccess RealDec
open scoped Classical
noncomputable section
namespace NeuralCode.Cube
variable {d : ℕ} {p : Instance} {U : Fin p.1 → Set (Point d)} {W : Set (Point d)}

def zone (d b : ℕ) := {x : Point d | ∀ i, (b:ℝ) < x i ∧ x i < (b:ℝ)+2}
def pivot (d b : ℕ) : Point d := WithLp.toLp 2 (fun _ => (b:ℝ)+1)
def push (b n : ℕ) (x : Point d) := pivot d b + ((n:ℝ)+1)⁻¹ • x
def pull (b n : ℕ) (x : Point d) := ((n:ℝ)+1) • (x - pivot d b)
def fit (b n : ℕ) (W : Set (Point d)) := zone d b ∩ pull b n ⁻¹' W

theorem open_zone (d b : ℕ) : IsOpen (zone d b) := by
  rw [zone,ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
    (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

theorem convex_zone (d b : ℕ) : Convex ℝ (zone d b) := by
  rw [zone,ofPred_forall]
  apply convex_iInter
  intro i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear
  exact (convex_halfSpace_gt h _).inter (convex_halfSpace_lt h _)

theorem open_fit (b n : ℕ) (h : IsOpen W) : IsOpen (fit b n W) :=
  (open_zone _ _).inter (h.preimage (show Continuous (pull b n (d := d)) by unfold pull; fun_prop))

theorem convex_fit (b n : ℕ) (h : Convex ℝ W) : Convex ℝ (fit b n W) := by
  apply (convex_zone d b).inter
  have e : pull b n ⁻¹' W = (fun x => pivot d b + x) ''
      ((fun x => ((n:ℝ)+1) • x) ⁻¹' W) := by
    ext x
    constructor
    · exact fun t => ⟨x - pivot d b,t,add_sub_cancel _ _⟩
    rintro ⟨y,h,rfl⟩
    change ((n:ℝ)+1) • (pivot d b + y - pivot d b) ∈ W
    rw [add_sub_cancel_left]
    exact h
  rw [e]
  exact (h.smul_preimage _).translate _

theorem inverse (b n : ℕ) (x : Point d) : pull b n (push b n x) = x := by
  simp [pull,push,smul_inv_smul₀ (show (n:ℝ)+1 ≠ 0 by positivity)]

theorem inside (b : ℕ) (x : Point d) : ∀ᶠ n in atTop, push b n x ∈ zone d b := by
  apply eventually_all.mpr
  intro i
  obtain ⟨u,hu⟩ := exists_nat_gt |x i|
  filter_upwards [eventually_ge_atTop u] with n hn
  have t : |x i| < (n:ℝ)+1 := by
    have : (u:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have a := (abs_lt.mp t)
  have v : 0 < (n:ℝ)+1 := by positivity
  have h := (div_lt_iff₀ v).mpr (show x i < (1:ℝ) * ((n:ℝ)+1) by linarith)
  have k := (lt_div_iff₀ v).mpr (show (-1:ℝ)*((n:ℝ)+1) < x i by linarith)
  change (b:ℝ) < (b:ℝ)+1+((n:ℝ)+1)⁻¹ * x i ∧ (b:ℝ)+1+((n:ℝ)+1)⁻¹ * x i < (b:ℝ)+2
  rw [← div_eq_inv_mul]
  constructor <;> linarith

theorem fits (b : ℕ) (r : Realizes p U) :
    ∀ᶠ n in atTop, Realizes p (fun i => fit b n (U i)) := by
  obtain ⟨o,c,a,t⟩ := exact_iff.mp r
  have w : ∀ᶠ n in atTop, ∀ W : {Z // Allowed p Z},
      ∃ x, seen (fun i => fit b n (U i)) x = W.val := by
    apply eventually_all.mpr
    rintro ⟨W,h⟩
    obtain ⟨x,rfl⟩ := t _ h
    filter_upwards [inside b x] with n m
    refine ⟨push b n x,Set.ext fun i => ?_⟩
    change push b n x ∈ zone d b ∧ pull b n (push b n x) ∈ U i ↔ x ∈ U i
    rw [inverse,and_iff_right m]
  filter_upwards [w] with n h
  refine exact_iff.mpr ⟨fun _ => open_fit b n (o _),fun _ => convex_fit b n (c _),
    fun x => ?_,fun Z g => h ⟨Z,g⟩⟩
  by_cases z : x ∈ zone d b
  · have e : seen (fun i => fit b n (U i)) x = seen U (pull b n x) :=
      Set.ext fun _ => and_iff_right z
    rw [e]
    exact a _
  have e : seen (fun i => fit b n (U i)) x = ∅ := by
    ext i
    change x ∈ zone d b ∧ pull b n x ∈ U i ↔ False
    simp [z]
  rw [e]
  exact empty_allowed _

#print axioms fits
end NeuralCode.Cube
end
