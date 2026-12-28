import GridCone

/-!
# Arithmetic along the homogeneous parabola

The same three displacement vectors work for every step.
Both orders of the two dilations give literally the same point.
-/
namespace GridCode
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Seed (f : Frame E) (G : Set E) where
  p : E
  start : p ∈ G
  x : f.x p = 1
  y : f.y p = 1
  w : f.w p = 1
  z : f.z p = 0

namespace Seed
variable {f : Frame E} {G : Set E} (s : Seed f G)

def X (n : ℝ) := s.p + (n-1) • f.vx + (n^2-1) • f.vy
@[simp] theorem xX (n : ℝ) : f.x (s.X n) = n := by simp [X,s.x]
@[simp] theorem yX (n : ℝ) : f.y (s.X n) = n^2 := by simp [X,s.y]
@[simp] theorem wX (n : ℝ) : f.w (s.X n) = 1 := by simp [X,s.w]
@[simp] theorem zX (n : ℝ) : f.z (s.X n) = 0 := by simp [X,s.z]
@[simp] theorem X1 : s.X 1 = s.p := by simp [X]

theorem translation {M : Set E} (fy : Pass f G M f.byy (fun x _ w => 2*x+w))
    (fx : Pass f M G f.bx (fun _ _ w => w))
    (n : ℝ) (hn : 0 ≤ n) (hp : s.X n ∈ G) : s.X (n+1) ∈ G := by
  have h1 := fy.run f.zby hp (s.zX n) (show 0 ≤ 2*n+1 by positivity) (by simp)
  rw [← Frame.vy] at h1
  have h2 := fx.run f.zbx h1 (by simp) (show (0:ℝ) ≤ 1 by norm_num) (by simp)
  rw [show s.X (n+1) = s.X n + (2*n+1) • (f.a + f.byy) + (1:ℝ) • (f.a + f.bx) by
    unfold X Frame.vx Frame.vy; module]
  exact h2

theorem walk {M : Set E} (fy : Pass f G M f.byy (fun x _ w => 2*x+w))
    (fx : Pass f M G f.bx (fun _ _ w => w))
    (n : ℕ) (hn : 0 < n) : s.X n ∈ G := by
  induction n, hn using Nat.le_induction with
  | base => simpa using s.start
  | succ n _ ih =>
    rw [Nat.cast_succ]
    exact s.translation fy fx n (by positivity) ih

theorem dilation {A M P : Set E} {k : ℝ}
    (fy : Pass f A M f.byy (fun _ y _ => (k^2-1)*y))
    (fx : Pass f M P f.bx (fun x _ _ => (k-1)*x))
    (hk : 1 ≤ k) (n : ℝ) (hn : 0 ≤ n) (hp : s.X n ∈ A) :
    s.X (k*n) ∈ P := by
  have h1 := fy.run f.zby hp (s.zX n)
    (mul_nonneg (show 0 ≤ k^2-1 by nlinarith) (sq_nonneg n)) (by simp)
  rw [← Frame.vy] at h1
  have h2 := fx.run f.zbx h1 (by simp)
    (mul_nonneg (sub_nonneg.mpr hk) hn) (by simp)
  rw [show s.X (k*n) = s.X n + ((k^2-1)*n^2) • (f.a + f.byy) +
      ((k-1)*n) • (f.a + f.bx) by
    unfold X Frame.vx Frame.vy; module]
  exact h2

theorem limit : Tendsto (fun n : ℕ => ((1 : ℝ) / n)^2 • s.X n) atTop (𝓝 f.vy) := by
  have tr := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have tp := ((tr.pow 2).smul (tendsto_const_nhds (x := s.p))).add
    (((tr.sub (tr.pow 2)).smul (tendsto_const_nhds (x := f.vx))).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tr.pow 2)).smul
      (tendsto_const_nhds (x := f.vy))))
  have e : (fun n : ℕ => ((1 : ℝ) / n)^2 • s.X n) =ᶠ[atTop]
      fun n => ((1 : ℝ) / n)^2 • s.p + (((1 : ℝ)/n-((1 : ℝ)/n)^2) • f.vx +
        (1-((1 : ℝ)/n)^2) • f.vy) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h : (n : ℝ) ≠ 0 := by positivity
    simp only [X, smul_add, smul_smul, add_assoc]
    rw [show ((1 : ℝ)/n)^2*((n : ℝ)-1)=1/(n : ℝ)-(1/(n : ℝ))^2 by field_simp,
      show ((1 : ℝ)/n)^2*((n : ℝ)^2-1)=1-(1/(n : ℝ))^2 by field_simp]
  apply Tendsto.congr' e.symm
  simpa using tp

theorem tail {H : Set E} (hc : OpenCone H) (hv : f.vy ∈ H) :
    ∀ᶠ n : ℕ in atTop, s.X n ∈ H := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), s.limit.eventually (hc.op.mem_nhds hv)] with n hn hx
  have nz : ((1 : ℝ) / n)^2 ≠ 0 := by positivity
  have ht := hc.mul hx (show 0 < (((1 : ℝ) / n)^2)⁻¹ by positivity)
  change (((1 : ℝ) / n)^2)⁻¹ • ((1 : ℝ) / n)^2 • s.X n ∈ H at ht
  rwa [inv_smul_smul₀ nz] at ht

end Seed

#print axioms Seed.walk
#print axioms Seed.dilation
#print axioms Seed.tail
end GridCode
