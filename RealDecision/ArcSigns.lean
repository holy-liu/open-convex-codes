import AnalyticSigns

/-! # One-sided oscillation of an analytic arc at two boundaries -/
open Filter Topology QuantCover.Lattice GridCode.Board.Drawing OrbitRead RealDec Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n : ℕ} {v x y : Space d × ℝ} {U : Fin n → Set (Space d)}
  {A B : Set (Space d)} {g : ℝ → Space d}

def Hits (g : ℝ → Space d) (A : Set (Space d)) :=
  ∃ᶠ r in 𝓝[>] (0:ℝ), g r ∈ A

theorem Hits.mono (a : Hits g A) (h : A ⊆ B) : Hits g B :=
  Frequently.mono a fun _ => @h _

theorem lift_hits (h : ∃ᶠ n in atTop, down (curve v x y n) ∈ A) :
    Hits (fun t => down (scaled v x y t)) A := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  intro e
  obtain ⟨n,a,b,c⟩ := (h.and_eventually ((t.eventually e).and (eventually_gt_atTop 0))).exists
  exact b (by simpa only [param v x y c] using a)

theorem Hits.front (a : Hits g A) (b : Hits g Aᶜ) (h : AnalyticAt ℝ g 0) :
    Hits g (frontier A) := by
  intro e
  have c : ∀ᶠ z in 𝓝[>] (0:ℝ), ContinuousAt g z :=
    (h.eventually_analyticAt.mono fun _ v => v.continuousAt).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (e.and c)
  have hc : ContinuousOn g (Ioo 0 r) := fun t ht => (k ht).2.continuousWithinAt
  have conn := isPreconnected_Ioo.image _ hc
  have cover : g '' Ioo 0 r ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases w : g t ∈ interior A
    · exact Or.inl w
    exact Or.inr (fun z => (k ht).1 ⟨z,w⟩)
  have dis : g '' Ioo 0 r ∩ (interior A ∩ (closure A)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun _ s => s.2.2 (subset_closure (interior_subset s.2.1))
  rcases isPreconnected_iff_subset_of_disjoint.mp conn _ _ isOpen_interior
      isClosed_closure.isOpen_compl cover dis with l|l
  · obtain ⟨t,m,i⟩ := (Frequently.and_eventually b (eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show 0 < r from hr)))).exists
    exact m (interior_subset (l ⟨t,i,rfl⟩))
  obtain ⟨t,m,i⟩ := (Frequently.and_eventually a (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < r from hr)))).exists
  exact l ⟨t,i,rfl⟩ (subset_closure m)

theorem Hits.wild (a : Hits g A) (b : Hits g Aᶜ) (h : AnalyticAt ℝ g 0) :
    ¬SemianalyticAt (g 0) A := by
  intro s
  obtain ⟨_,e⟩ := s.arc h
  obtain ⟨_,m,t⟩ := (Frequently.and_eventually a e).exists
  obtain ⟨_,l,v⟩ := (Frequently.and_eventually b e).exists
  exact l (v.mpr (t.mp m))

theorem Hits.both (a : Hits g A) (b : Hits g Aᶜ) (h : AnalyticAt ℝ g 0) (o : IsOpen A) :
    ¬SemianalyticAt (g 0) A ∧ ¬SemianalyticAt (g 0) (frontier A) := by
  refine ⟨a.wild b h,(a.front b h).wild (a.mono ?_) h⟩
  intro u hu he
  exact he.2 (o.interior_eq.symm ▸ hu)

#print axioms Hits.both
end CurveSplit
end
