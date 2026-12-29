import ActiveStrip

/-! # Projection invariants approximate integral multiples of addresses -/
open GridCode GridCode.Pen LocalSamples
noncomputable section
namespace ExteriorGeometry

def Near (K n : ℕ) (r : ℝ) : Prop :=
  (n:ℝ) - 10*K ≤ r ∧ r ≤ n + 10*(K:ℝ)

variable {K a d h : ℕ} {x y z r e f : ℝ}

theorem Near.close {n m : ℕ} (l : Near K n r) (u : Near K m r) :
    Nat.dist n m ≤ 20*K := by
  have c : n ≤ m + 20*K := by
    have t : (n:ℝ) ≤ m + 20*(K:ℝ) := by linarith only [l.1,u.2]
    exact_mod_cast t
  have g : m ≤ n + 20*K := by
    have t : (m:ℝ) ≤ n + 20*(K:ℝ) := by linarith only [l.2,u.1]
    exact_mod_cast t
  unfold Nat.dist
  omega

theorem estimate (hx : 1/2 < x) (l : (h:ℝ)*(x-3) ≤ r) (u : r ≤ (h:ℝ)*(x+8))
    (c : h ≤ K) : Near K (h * nearest x) r := by
  have d : (h:ℝ) ≤ K := by exact_mod_cast c
  have g := Nat.cast_nonneg (α := ℝ) h
  obtain ⟨_,b,w⟩ := rounding hx
  unfold Near
  push_cast
  constructor
  · linarith only [l,d,g,mul_le_mul_of_nonneg_left b g]
  linarith only [u,d,g,mul_le_mul_of_nonneg_left w.le g]

theorem estimate_square (t : strip x y) (pa : 1 ≤ a) (sa : a ≤ d^2) (hd : d ≤ K)
    (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    Near K (d * nearest x) (Real.sqrt ((d:ℝ)^2*y + e*((a:ℝ)*x))) := by
  obtain ⟨hx,yl,yu⟩ := t
  have xp : 0 ≤ x := by linarith
  have av : (1:ℝ) ≤ a := by exact_mod_cast pa
  have ad : (a:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast sa
  have dp := Nat.cast_nonneg (α := ℝ) d
  have low : 0 ≤ e*((a:ℝ)*x) := by positivity
  have high : e*((a:ℝ)*x) ≤ (d:ℝ)^2*x :=
    (mul_le_of_le_one_left (by positivity) e1).trans (mul_le_mul_of_nonneg_right ad xp)
  apply estimate hx _ _ hd
  · by_cases b : x ≤ 3
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos dp (by linarith)) (Real.sqrt_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : (x-3)^2 ≤ y) (sq_nonneg _))
      (le_add_of_nonneg_right low)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow]
    apply (add_le_add le_rfl high).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem estimate_ratio (t : strip x y) (pa : 1 ≤ a) (ph : 1 ≤ h) (hd : h ≤ K)
    (rel : a*h = d^2) (e0 : 0 ≤ e) (e1 : e ≤ 1) (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    Near K (h * nearest x) (((d:ℝ)^2*y+e) / ((a:ℝ)*x+f)) := by
  obtain ⟨hx,yl,yu⟩ := t
  have ap : (1:ℝ) ≤ a := by exact_mod_cast pa
  have hp : (1:ℝ) ≤ h := by exact_mod_cast ph
  have hp0 : (0:ℝ) ≤ h := by positivity
  have ah : (a:ℝ)*(h:ℝ) = (d:ℝ)^2 := by exact_mod_cast rel
  have den : 0 < (a:ℝ)*x+f := by nlinarith
  have dp : (1:ℝ) ≤ (d:ℝ)^2 := by rw [← ah]; nlinarith
  have hf : (h:ℝ)*f ≤ (d:ℝ)^2 := by
    rw [← ah,mul_comm (a:ℝ)]
    exact mul_le_mul_of_nonneg_left (f1.trans ap) hp0
  apply estimate hx _ _ hd
  · apply (le_div_iff₀ den).mpr
    have lf : (h:ℝ)*f*(x-3) ≤ (d:ℝ)^2*x := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ x))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have la := mul_le_mul_of_nonneg_left
      (show (x-3)*x+x ≤ y by nlinarith) (sq_nonneg (d:ℝ))
    rw [mul_add] at la
    rw [mul_add,show (h:ℝ)*(x-3)*((a:ℝ)*x) = (d:ℝ)^2*((x-3)*x) by rw [← ah]; ring]
    rw [mul_right_comm (h:ℝ) (x-3) f]
    linarith only [la,lf,e0]
  · apply (div_le_iff₀ den).mpr
    have la := mul_le_mul_of_nonneg_left
      (show y+1 ≤ (x+8)*x by nlinarith) (sq_nonneg (d:ℝ))
    rw [mul_add,mul_one] at la
    rw [mul_add,show (h:ℝ)*(x+8)*((a:ℝ)*x) = (d:ℝ)^2*((x+8)*x) by rw [← ah]; ring]
    exact le_trans (add_le_add le_rfl (e1.trans dp)) (la.trans (le_add_of_nonneg_right (by positivity)))

end ExteriorGeometry
end

#print axioms ExteriorGeometry.estimate_square
#print axioms ExteriorGeometry.estimate_ratio

