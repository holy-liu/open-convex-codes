import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import EventualSigns
import ConicLimit

/-! # Obstruction to a finite local description by real analytic signs -/
open Filter Topology QuantCover.Lattice GridCode.Board.Drawing OrbitRead RealDec Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {v x y : Space d × ℝ}

/-- A semianalytic germ. Each defining function need only be analytic at
the common point. The last rule allows arbitrary changes away from it. -/
inductive SemianalyticAt (p : Space d) : Set (Space d) → Prop
  | pos (f : Space d → ℝ) : AnalyticAt ℝ f p → SemianalyticAt p {x | 0 < f x}
  | inter {A B} : SemianalyticAt p A → SemianalyticAt p B → SemianalyticAt p (A ∩ B)
  | union {A B} : SemianalyticAt p A → SemianalyticAt p B → SemianalyticAt p (A ∪ B)
  | compl {A} : SemianalyticAt p A → SemianalyticAt p Aᶜ
  | germ {A B} : SemianalyticAt p A → (∀ᶠ x in 𝓝 p, x ∈ A ↔ x ∈ B) → SemianalyticAt p B

theorem analytic_arc (hy : 0 < y.2) :
    AnalyticAt ℝ (fun r => down (scaled v x y r)) (0:ℝ) := by
  have idr : AnalyticAt ℝ id (0:ℝ) := analyticAt_id
  have g : AnalyticAt ℝ (scaled v x y) (0:ℝ) := by
    exact (((idr.pow 2).smul (analyticAt_const (v := v))).add
      ((idr.sub (idr.pow 2)).smul (analyticAt_const (v := x)))).add
        (((analyticAt_const (v := (1:ℝ))).sub (idr.pow 2)).smul (analyticAt_const (v := y)))
  have f := ((ContinuousLinearMap.fst ℝ (Space d) ℝ).analyticAt _).comp g
  have h := ((ContinuousLinearMap.snd ℝ (Space d) ℝ).analyticAt _).comp g
  have nz : ((ContinuousLinearMap.snd ℝ (Space d) ℝ) ∘ scaled v x y) 0 ≠ 0 := by
    simpa [scaled] using hy.ne'
  exact (h.inv nz).smul f

theorem analytic_sign {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ b : Prop, ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r ↔ b := by
  have t : Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  by_cases z : ∀ᶠ x in 𝓝 (0:ℝ), f x = 0
  · refine ⟨False,?_⟩
    filter_upwards [t.eventually z] with _ e
    simp [e]
  obtain ⟨k,g,hg,g0,eq⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr z
  refine ⟨0 < g 0,?_⟩
  have e : ∀ᶠ x in 𝓝 (0:ℝ), 0 < g x ↔ 0 < g 0 := by
    rcases g0.lt_or_gt with a|a
    · exact (hg.continuousAt.eventually (gt_mem_nhds a)).mono fun _ b => by
        simp [not_lt.mpr b.le,not_lt.mpr a.le]
    exact (hg.continuousAt.eventually (lt_mem_nhds a)).mono fun _ b => by simp [a,b]
  filter_upwards [t.eventually e,t.eventually eq,self_mem_nhdsWithin] with n he w hn
  change 0 < n at hn
  rw [w,sub_zero,smul_eq_mul,mul_pos_iff_of_pos_left (by positivity)]
  exact he

theorem SemianalyticAt.arc {A : Set (Space d)} {g : ℝ → Space d}
    (h : SemianalyticAt (g 0) A) (hg : AnalyticAt ℝ g 0) :
    ∃ b : Prop, ∀ᶠ r in 𝓝[>] (0:ℝ), g r ∈ A ↔ b := by
  induction h with
  | pos f a => exact analytic_sign (a.comp hg)
  | inter _ _ g k =>
    obtain ⟨b,e⟩ := g
    obtain ⟨c,r⟩ := k
    exact ⟨b ∧ c,(e.and r).mono fun _ h => and_congr h.1 h.2⟩
  | union _ _ g k =>
    obtain ⟨b,e⟩ := g
    obtain ⟨c,r⟩ := k
    exact ⟨b ∨ c,(e.and r).mono fun _ h => or_congr h.1 h.2⟩
  | compl _ g =>
    obtain ⟨b,e⟩ := g
    exact ⟨¬b,e.mono fun _ h => not_congr h⟩
  | germ _ s g =>
    obtain ⟨b,e⟩ := g
    exact ⟨b,(e.and ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually s)).mono fun _ h => h.2.symm.trans h.1⟩

theorem SemianalyticAt.stable {A : Set (Space d)} (h : SemianalyticAt (down y) A)
    (hy : 0 < y.2) : Stable (fun n : ℕ => down (curve v x y n) ∈ A) := by
  let g := fun r => down (scaled v x y r)
  have a : SemianalyticAt (g 0) A := by simpa [g,scaled] using h
  obtain ⟨b,k⟩ := a.arc (g := g) (analytic_arc hy)
  have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨b,?_⟩
  filter_upwards [t.eventually k,eventually_gt_atTop 0] with n e hn
  rw [← param v x y hn]
  exact e

#print axioms SemianalyticAt.arc
#print axioms SemianalyticAt.stable
end CurveSplit
end
