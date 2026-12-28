import WidePlane

namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

def Step (P Q : Field) (i : Shift) (H : Coord) : Prop :=
  ∀ p, shade P .base p → (Z - H) p = 0 → shade Q i p

theorem from_beam {P : Field} {m n : ℕ} (h : P m n) {p : Space} {i : Shift}
    (b : i.Beam m n p) : shade P i p := by
  refine ⟨b.1,?_⟩
  rwa [b.2.1,b.2.2,mul_div_cancel_right₀ _ b.1.ne',mul_div_cancel_right₀ _ b.1.ne']

theorem base_of_zero {p : Space} {i : Shift} {P : Field} (h : shade P i p)
    (e : Z p = 0) : shade P .base p := by
  cases i <;> simpa [shade,Shift.ww,Shift.xx,Shift.yy,show p.2.2.2 = 0 from e] using h

noncomputable def plus : Coord := (2:ℝ) • X + W
noncomputable def moveX (k : ℕ) : Coord := ((k : ℝ)-1) • X
noncomputable def moveY (k : ℕ) : Coord := ((k : ℝ)^2-1) • Y
noncomputable def moveW (k : ℕ) : Coord := ((k : ℝ)^2-1) • W
noncomputable def bound : Coord := Y + W - (2:ℝ) • X

theorem exactPlus : Exact plus := by
  have h := (exactX.times 2).add exactW
  norm_num at h
  exact h

theorem exactBound : Exact bound := by
  have h := (exactY.add exactW).sub (exactX.times 2)
  norm_num at h
  exact h

theorem exactTimes {u : Coord} (h : Exact u) (k : ℕ) : Exact (((k:ℝ)^2-1) • u) := by
  rw [sub_smul ((k:ℝ)^2) 1 u,one_smul,← Nat.cast_pow]
  exact (h.times (k^2)).sub h
theorem exactMoveX (k : ℕ) : Exact (moveX k) := by
  rw [moveX,sub_smul (k:ℝ) 1 X,one_smul]
  exact (exactX.times k).sub exactX

theorem plus_step (d : Width) : Step (Thin d) (Tmid d) .sy plus := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Thin d (x/w) (y/w) at h
  simp only [LinearMap.sub_apply,plus,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Xat,Wat,Zat,sub_eq_zero] at e
  refine ⟨hw,?_⟩
  change Thin d (x/w) ((y+z)/w-2*(x/w)-1)
  rwa [show (y+z)/w-2*(x/w)-1 = y/w by rw [e];field_simp;ring]

theorem next_step (d : Width) : Step (Tmid d) (Thin d) .sx W := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Thin d (x/w) (y/w-2*(x/w)-1) at h
  have ez : z = w := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Thin d ((x+z)/w) (y/w)
  have t := thin_step d h
  rwa [show y/w-2*(x/w)-1 + 2*(x/w)+1 = y/w by ring,
    show x/w+1 = (x+z)/w by rw [ez]; field_simp] at t

theorem rise_step (Q : Field) (k : ℕ) (kp : (0 : ℝ) < k) :
    Step Q (rise k Q) .sy (moveY k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Q (x/w) (y/w) at h
  have ez : z = ((k:ℝ)^2-1)*y := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Q (x/w) (((y+z)/w)/(k:ℝ)^2)
  rwa [show ((y+z)/w)/(k:ℝ)^2 = y/w by rw [ez];field_simp;ring]

theorem across {P Q : Field} (k : ℕ)
    (incl : ∀ x y, P x y → Q ((x*k)/k) y) :
    Step P (fun x y => Q (x/k) y) .sx (moveX k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change P (x/w) (y/w) at h
  have ez : z = ((k:ℝ)-1)*x := sub_eq_zero.mp e
  refine ⟨hw,?_⟩
  change Q (((x+z)/w)/k) (y/w)
  rw [show (x+z)/w = x/w*k by rw [ez]; ring]
  exact incl _ _ h

theorem across_self (P : Field) (k : ℕ) (kp : (0:ℝ) < k) :
    Step P (fun x y => P (x/k) y) .sx (moveX k) :=
  across k (fun x y h => by rwa [mul_div_cancel_right₀ _ kp.ne'])

theorem drop_step (k : ℕ) (kp : (0:ℝ) < k) :
    Step (Emid k) Exceptional .sw (moveW k) := by
  rintro ⟨x,y,w,z⟩ ⟨(hw : 0 < w),h⟩ e
  change Exceptional (x/w/k) (y/w) at h
  have ez : z = ((k:ℝ)^2-1)*w := sub_eq_zero.mp e
  have t := reroute h kp
  change 0 < w+z ∧ Exceptional (x/(w+z)) (y/(w+z))
  rw [show w+z = w*(k:ℝ)^2 by rw [ez];ring]
  refine ⟨by positivity,?_⟩
  rwa [show x/w/k/k = x/(w*(k:ℝ)^2) by field_simp,
      show y/w/(k:ℝ)^2 = y/(w*(k:ℝ)^2) by field_simp] at t

end GridCode.Board
