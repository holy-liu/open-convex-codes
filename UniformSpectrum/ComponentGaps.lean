import OrbitRead

/-! # Unbounded image and unbounded omissions force infinitely many components -/
open Filter Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {E : Type} [TopologicalSpace E]

def Fragmented (A : Set E) : Prop := (connectedComponentIn A '' A).Infinite

theorem gaps {A : Set E} {f : E → ℝ} (h : ContinuousOn f A)
    (hits : ∃ᶠ n : ℕ in atTop, (n:ℝ) ∈ f '' A)
    (miss : ∃ᶠ n : ℕ in atTop, (n:ℝ) ∉ f '' A) :
    Fragmented A := by
  intro fin
  have bound : BddAbove (⋃ K ∈ connectedComponentIn A '' A, f '' K) := by
    apply fin.bddAbove_biUnion.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,e,l⟩ := (miss.and_eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x)))).exists
    refine ⟨(n:ℝ),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    by_contra! high
    apply e
    have sub := connectedComponentIn_subset A x
    exact Set.image_mono sub (isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx) hy (h.mono sub) ⟨l,high.le⟩)
  obtain ⟨r,hr⟩ := bound
  obtain ⟨n,⟨x,hx,eq⟩,high⟩ := (hits.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r))).exists
  exact high.not_ge (hr (mem_biUnion ⟨x,hx,rfl⟩ ⟨x,mem_connectedComponentIn hx,eq⟩))

#print axioms gaps
end CurveSplit
end
