import ProjectionBounds

/-! # Pairwise comparison for all four shifted charts -/
open GridCode GridCode.Pen LocalSamples
noncomputable section
namespace ExteriorGeometry

def Shared (s t : Shift) (p : Space) : Prop :=
  rawX s p = rawX t p ∨
  (∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ rawY s p + e*rawX s p = rawY t p + e*rawX t p) ∨
  (∃ e f : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ f ∧ f ≤ 1 ∧
    (rawY s p + e)/(rawX s p + f) = (rawY t p + e)/(rawX t p + f))

theorem Shared.flip {s t : Shift} {p : Space} (h : Shared s t p) : Shared t s p := by
  rcases h with h|⟨e,a,b,h⟩|⟨e,f,a,b,c,d,h⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨e,a,b,h.symm⟩)
  exact Or.inr (Or.inr ⟨e,f,a,b,c,d,h.symm⟩)

theorem against_weight {s : Shift} {p : Space} (a : 0 < s.ww p) (b : 0 < Shift.sw.ww p) :
    Shared s .sw p := by
  cases s with
  | sw => exact Or.inl rfl
  | base =>
    refine Or.inr (Or.inr ⟨0,0,le_rfl,zero_le_one,le_rfl,zero_le_one,?_⟩)
    simp only [rawX,rawY,add_zero,div_div_div_cancel_right₀ a.ne',
      div_div_div_cancel_right₀ b.ne']
    rfl
  | sx =>
    refine Or.inr (Or.inr ⟨0,1,le_rfl,zero_le_one,zero_le_one,le_rfl,?_⟩)
    simp only [rawX,rawY,add_zero,div_add_one a.ne',div_add_one b.ne',
      div_div_div_cancel_right₀ a.ne',div_div_div_cancel_right₀ b.ne']
    simp only [Shift.xx,Shift.yy,Shift.ww,LinearMap.add_apply]
    rw [add_right_comm (X p) (Z p) (W p),add_assoc]
  | sy =>
    refine Or.inr (Or.inr ⟨1,0,zero_le_one,le_rfl,le_rfl,zero_le_one,?_⟩)
    simp only [rawX,rawY,add_zero,div_add_one a.ne',div_add_one b.ne',
      div_div_div_cancel_right₀ a.ne',div_div_div_cancel_right₀ b.ne']
    simp only [Shift.xx,Shift.yy,Shift.ww,LinearMap.add_apply]
    rw [add_right_comm (Y p) (Z p) (W p),add_assoc]

theorem common {s t : Shift} {p : Space} (a : 0 < s.ww p) (b : 0 < t.ww p) :
    Shared s t p := by
  have bx : Shared .base .sx p := Or.inr (Or.inl
    ⟨0,le_rfl,zero_le_one,by simp [rawY,Shift.yy,Shift.ww]⟩)
  have xy : Shared .sx .sy p := by
    refine Or.inr (Or.inl ⟨1,zero_le_one,le_rfl,?_⟩)
    simp only [one_mul,rawX,rawY,Shift.xx,Shift.yy,Shift.ww,LinearMap.add_apply,← add_div]
    rw [add_assoc,add_comm (X p) (Z p)]
  cases s <;> cases t <;>
    first | exact Or.inl rfl | exact bx | exact bx.flip | exact xy | exact xy.flip
          | exact against_weight a b | exact (against_weight b a).flip

variable {J : Type} {k : J → ℕ} {K q : ℕ} {p : Space} {a : Probe J}

theorem active.x_near (l : Bounds k K) (u : active k p a) :
    Near K (ax k a.1 * addr k p a) (rawX a.2 p) := by
  obtain ⟨_,b,c,d⟩ := l.axis a.1
  rw [(u.coordinates l).1]
  exact estimate u.2.1
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (b.trans (c.trans d))

theorem active.y_near (l : Bounds k K) (u : active k p a) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    Near K (dy k a.1 * addr k p a) (Real.sqrt (rawY a.2 p + e*rawX a.2 p)) := by
  obtain ⟨h,b,c,d⟩ := l.axis a.1
  rw [(u.coordinates l).1,(u.coordinates l).2]
  exact estimate_square u.2 h (b.trans c) (c.trans d) e0 e1

theorem active.slope_near (l : Bounds k K) (u : active k p a) {e f : ℝ}
    (e0 : 0 ≤ e) (e1 : e ≤ 1) (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    Near K (slope k a.1 * addr k p a) ((rawY a.2 p+e)/(rawX a.2 p+f)) := by
  obtain ⟨h,b⟩ := l.ratio a.1
  rw [(u.coordinates l).1,(u.coordinates l).2]
  exact estimate_ratio u.2 (l.axis a.1).1 h b (factor k a.1) e0 e1 f0 f1

theorem compare_active (l : Bounds (RelayBoard.axis q k) K)
    {i j : Probe (Option J)} (u : active (RelayBoard.axis q k) p i)
    (v : active (RelayBoard.axis q k) p j) :
    RelayBoard.ComparableAt q k (20*K)
      (addr (RelayBoard.axis q k) p i) (addr (RelayBoard.axis q k) p j) := by
  obtain ⟨i1,i2,i3⟩ := scales q k i.1
  obtain ⟨j1,j2,j3⟩ := scales q k j.1
  obtain ⟨_,ia,id',ik⟩ := l.axis i.1
  obtain ⟨_,ja,jd,jk⟩ := l.axis j.1
  have m : K ≤ 20*K := Nat.le_mul_of_pos_left _ (by decide)
  rcases common u.1 v.1 with e|⟨e,e0,e1,g⟩|⟨e,f,e0,e1,f0,f1,g⟩
  · refine ⟨_,_,i1,j1,ia.trans (id'.trans (ik.trans m)),ja.trans (jd.trans (jk.trans m)),?_⟩
    exact (u.x_near l).close (e.symm ▸ v.x_near l)
  · refine ⟨_,_,i2,j2,id'.trans (ik.trans m),jd.trans (jk.trans m),?_⟩
    apply (u.y_near l e0 e1).close
    rw [g]
    exact v.y_near l e0 e1
  · refine ⟨_,_,i3,j3,(l.ratio i.1).2.trans m,(l.ratio j.1).2.trans m,?_⟩
    apply (u.slope_near l e0 e1 f0 f1).close
    rw [g]
    exact v.slope_near l e0 e1 f0 f1

end ExteriorGeometry
end

#print axioms ExteriorGeometry.compare_active

