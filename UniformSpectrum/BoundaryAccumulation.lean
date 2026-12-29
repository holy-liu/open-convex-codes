import SwapArc
import BasedGauge

/-! # Infinitely many common boundary points around the oscillation -/
open Filter Topology Set QuantCover.Lattice
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {w : Space d} {A B : Set (Space d)} {g : ℝ → Space d}

theorem Swap.equal_cost (h : Swap g A B) (c : AnalyticAt ℝ g 0)
    (a : Based w A) (b : Based w B) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), cost w A (g t) = cost w B (g t) := by
  intro e
  have k : ∀ᶠ z in 𝓝[>] (0:ℝ), ContinuousAt g z :=
    (c.eventually_analyticAt.mono fun _ v => v.continuousAt).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (e.and k)
  have hc : ContinuousOn g (Ioo 0 r) := fun t ht => (m ht).2.continuousWithinAt
  have u := eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < r from hr))
  obtain ⟨t,i,ht⟩ := (Frequently.and_eventually h.1 u).exists
  obtain ⟨s,j,hs⟩ := (Frequently.and_eventually h.2 u).exists
  obtain ⟨z,hz,eq⟩ := isPreconnected_Ioo.intermediate_value₂ ht hs
    (a.cont.comp_continuousOn hc) (b.cont.comp_continuousOn hc)
    (a.less b i).le (b.less a j).le
  exact (m hz).1 eq

/-- Near zero the arc cannot lie on any ray from a common interior
point to its limit. Otherwise the two gauges agree on that ray. -/
theorem Swap.off_ray (h : Swap g A B) (c : AnalyticAt ℝ g 0)
    (a : Based w A) (b : Based w B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, g t - w ≠ s • (g 0 - w) := by
  have pa := a.front.mpr (h.boundary c)
  have pb := b.front.mpr (h.symm.boundary c)
  have out : g 0 ∉ A := fun m => (a.inside.mpr m).ne pa
  obtain ⟨f,lt⟩ := geometric_hahn_banach_open_point a.cv a.op out
  have pos : 0 < f (g 0 - w) := by rw [map_sub]; exact sub_pos.mpr (lt _ a.base)
  let u := fun t => g t - w
  let r := fun t => f (u t) / f (u 0)
  have r0 : r 0 = 1 := div_self pos.ne'
  have hu : AnalyticAt ℝ u 0 := c.sub (analyticAt_const (v := w))
  have hr : AnalyticAt ℝ r 0 := ((f.analyticAt _).comp hu).div
    (analyticAt_const (v := f (u 0))) pos.ne'
  let v := fun t => u t - r t • u 0
  have hv : AnalyticAt ℝ v 0 := hu.sub (hr.smul (analyticAt_const (v := u 0)))
  have nv : ∀ᶠ t in 𝓝[≠] (0:ℝ), v t ≠ 0 := by
    apply hv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro z
    have p : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r t := hr.continuousAt.eventually
      (lt_mem_nhds (show 0 < r 0 by rw [r0]; norm_num))
    obtain ⟨t,m,e,k⟩ := (Frequently.and_eventually h.1
      ((z.and p).filter_mono nhdsWithin_le_nhds)).exists
    have eq : g t = r t • (g 0-w) + w := sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)
    have ne := a.less b m
    rw [eq,Based.radial k.le,Based.radial k.le,pa,pb] at ne
    exact lt_irrefl _ ne
  filter_upwards [nv.filter_mono (nhdsGT_le_nhdsNE 0)] with t hn
  intro s e
  have k : r t = s := by
    unfold r u
    rw [e,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ pos.ne']
  apply hn
  exact sub_eq_zero.mpr (by rw [k]; exact e)

theorem Swap.accumulate (h : Swap g A B) (c : AnalyticAt ℝ g 0)
    (ca : Convex ℝ A) (oa : IsOpen A) (cb : Convex ℝ B) (ob : IsOpen B) :
    AccPt (g 0) (𝓟 (frontier A ∩ frontier B)) := by
  obtain ⟨w,i,j⟩ := h.overlap c ca oa cb
  have a : Based w A := ⟨ca,oa,i⟩
  have b : Based w B := ⟨cb,ob,j⟩
  let r := fun t => cost w A (g t)
  have r0 : r 0 = 1 := a.front.mpr (h.boundary c)
  have hr : ContinuousAt r 0 := a.cont.continuousAt.comp c.continuousAt
  have pos : 0 < r 0 := by rw [r0]; norm_num
  let z := fun t => (r t)⁻¹ • (g t-w) + w
  have cont : ContinuousAt z 0 :=
    ((hr.inv₀ pos.ne').smul (c.continuousAt.sub continuousAt_const)).add continuousAt_const
  have eq : z 0 = g 0 := by simp [z,r0]
  have lim := cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [eq] at lim
  have plus : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < r t :=
    (hr.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds
  rw [accPt_iff_frequently]
  intro k
  obtain ⟨t,e,p,off,m⟩ := ((h.equal_cost c a b).and_eventually
    (plus.and ((h.off_ray c a b).and (lim.eventually k)))).exists
  apply m
  refine ⟨?_,a.normal p (z := g t) rfl,b.normal p (z := g t) e.symm⟩
  intro same
  apply off (r t)
  have r1 : (r t)⁻¹ • (g t-w) = g 0-w := eq_sub_of_add_eq same
  rw [← r1,smul_smul,mul_inv_cancel₀ p.ne',one_smul]

#print axioms Swap.off_ray
#print axioms Swap.accumulate
end CurveSplit
end
