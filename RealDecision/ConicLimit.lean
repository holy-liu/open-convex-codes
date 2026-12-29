import OrbitRead

/-! # The two traces accumulate at the same finite point -/
open Filter Topology QuantCover.Lattice GridCode.Board.Drawing OrbitRead
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} (v x y : Space d × ℝ)

def scaled (r : ℝ) : Space d × ℝ :=
  (r^2) • v + (r-r^2) • x + (1-r^2) • y

theorem param {n : ℕ} (hn : 0 < n) :
    down (scaled v x y (n:ℝ)⁻¹) = down (curve v x y n) := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  have e : scaled v x y (n:ℝ)⁻¹ = (n:ℝ)⁻¹ ^ 2 • curve v x y n := by
    rw [scaled,curve,smul_add,smul_add,smul_smul,smul_smul]
    congr 2
    · congr 1
      field_simp
    all_goals field_simp
  rw [e,down,down]
  let r := (n:ℝ)⁻¹ ^ 2
  let p := curve v x y n
  change (r*p.2)⁻¹ • (r • p.1) = _
  rw [mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (by unfold r; positivity),mul_one]

theorem convergence (hy : 0 < y.2) :
    Tendsto (fun n : ℕ => down (curve v x y n)) atTop (𝓝 (down y)) := by
  have y0 : scaled v x y 0 = y := by simp [scaled]
  have h : ContinuousAt (fun r => down (scaled v x y r)) (0:ℝ) := by
    have hc : Continuous (scaled v x y) := by unfold scaled; fun_prop
    exact (hc.snd.continuousAt.inv₀ (by simpa only [y0] using hy.ne')).smul hc.fst.continuousAt
  have k : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have t := h.tendsto.comp k
  rw [y0] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact param v x y hn

theorem progression {a q : ℕ} (ha : 0 < a) (hq : 1 < q) :
    Tendsto (fun t : ℕ => q^t*a) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ ha)
    (tendsto_pow_atTop_atTop_of_one_lt hq)

#print axioms convergence
end CurveSplit
end
