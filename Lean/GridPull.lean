import GridCone

/-! # The inverse updates exclude the exceptional label on the selected grid. -/

namespace GridCode
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Frame E} {B : Set E}

structure Back (f : Frame E) (B : Set E) (k : ℝ) where
  mid : Set E
  fx : Pass f B mid f.bx (fun x _ _ => (k-1)*x)
  fw : Pass f mid B f.bw (fun _ _ w => (k^2-1)*w)

theorem Back.push {k : ℝ} (b : Back f B k)
    (hk : 1 ≤ k) {n r : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    {p : E} (hp : p ∈ B)
    (hx : f.x p = r*(k*n)) (hy : f.y p = r*(k*n)^2) (hw : f.w p = r) (hz : f.z p = 0) :
    ∃ q ∈ B, f.x q = (r*k^2)*n ∧ f.y q = (r*k^2)*n^2 ∧ f.w q = r*k^2 ∧ f.z q = 0 := by
  have kp : 0 < k := by linarith
  have h1 := b.fx.run f.zbx hp hz
    (mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ r*(k*n) by positivity)) (by rw [hx])
  rw [← Frame.vx] at h1
  have h2 := b.fw.run f.zbw h1 (by simp [hz])
    (mul_nonneg (show (0 : ℝ) ≤ k^2-1 by nlinarith) hr.le) (by simp [hw])
  rw [← Frame.vw] at h2
  exact ⟨_,h2,by simp [hx];ring, by simp [hy];ring,by simp [hw];ring,by simp [hz]⟩

def Avoid (f : Frame E) (B : Set E) (n : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ p ∈ B, f.x p = r*n → f.y p = r*n^2 → f.w p = r → f.z p = 0 → False

theorem Avoid.step {k n : ℝ} (hn : 0 ≤ n) (hk : 1 ≤ k)
    (b : Back f B k) (h : Avoid f B n) : Avoid f B (k*n) := by
  intro r hr p hp hx hy hw hz
  obtain ⟨q,hq,ax,ay,aw,az⟩ := b.push hk hn hr hp hx hy hw hz
  have : 0 < k := by linarith
  exact h (r*k^2) (by positivity) q hq ax ay aw az

theorem Avoid.grid
    (side : ∀ p ∈ B, 0 < f.y p + f.w p - 2 * f.x p)
    (b2 : Back f B 2) (b3 : Back f B 3) (i j : ℕ) :
    Avoid f B (2^i * 3^j) := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul]
    induction j with
    | zero =>
      rw [pow_zero]
      intro r _ p hp hx hy hw _
      have t := side p hp
      rw [hy,hw,hx] at t
      linarith
    | succ j ih =>
      rw [pow_succ']
      exact Avoid.step (by positivity) (by norm_num) b3 ih
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact Avoid.step (by positivity) (by norm_num) b2 ih

#print axioms Avoid.grid
end GridCode
