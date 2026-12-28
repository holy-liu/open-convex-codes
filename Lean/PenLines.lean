import PenBase

namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All fields concern only a single triangle and six linear separators.
    The sets R indicate ray words on the corresponding separator. -/
structure Lines (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : Set E
  cv : Convex ℝ P
  f : I → E →ₗ[ℝ] ℝ
  Z : Set E
  cl : IsClosed Z
  R : I → Bool → Set E
  pt : I → Bool → E
  mem : ∀ i b, pt i b ∈ R i b
  data : ∀ {i b x}, x ∈ R i b → x ∈ P ∧ f i x = 0 ∧ x ∉ Z
  ray : ∀ {i x}, x ∈ P → f i x = 0 → x ∉ Z → ∃ b, x ∈ R i b
  opposite : ∀ {i j b c x y}, i ≠ j → b ≠ c → x ∈ R i b → y ∈ R i c → f j x * f j y < 0
  bridge : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → Same j k → ∀ b, ∃ c d, ∃ W : Set E,
    Convex ℝ W ∧ Disjoint W Z ∧ R i b ⊆ W ∧ R j c ⊆ W ∧ R k d ⊆ W ∧
      ∀ x ∈ R j c, ∀ y ∈ R k d, f i x * f i y < 0
  pin : ∀ {i j x y}, i ≠ j → x ∈ P → y ∈ P → f i x = f i y → f j x = f j y → x = y
  col : ∀ {i x y z}, x ∈ P → y ∈ P → z ∈ P → f i x = 0 → f i y = 0 →
    f i z = 0 → x ≠ y → ∃ t : ℝ, z = (1-t) • x + t • y

namespace Lines
variable (L : Lines E)

def track (i : I) := segment ℝ (L.pt i false) (L.pt i true)
def K : Set E := ⋃ i, L.track i ∩ L.Z

theorem compact : IsCompact L.K := by
  apply isCompact_iUnion
  intro i
  refine IsCompact.inter_right ?_ L.cl
  rw [track,segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem point (i : I) (b : Bool) : L.pt i b ∈ L.track i := by
  cases b
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem trace {i : I} {x : E} (h : x ∈ L.track i) : x ∈ L.P ∧ L.f i x = 0 := by
  have a := L.data (L.mem i false)
  have b := L.data (L.mem i true)
  exact ⟨L.cv.segment_subset a.1 b.1 h,on_segment a.2.1 b.2.1 h⟩

theorem inside {x : E} (hx : x ∈ L.K) : x ∈ L.P ∧ x ∈ L.Z := by
  obtain ⟨_,g,h⟩ := mem_iUnion.mp hx
  exact ⟨(L.trace g).1,h⟩

theorem ray_ne {i j : I} (ij : i ≠ j) {x : E} {b : Bool} (h : x ∈ L.R i b) :
    L.f j x ≠ 0 :=
  (mul_ne_zero_iff.mp (L.opposite ij (by cases b <;> decide : b ≠ !b) h
    (L.mem i (!b))).ne).1

theorem both {i j : I} {x : E} (ij : i ≠ j) (p : x ∈ L.P)
    (hi : L.f i x = 0) (hj : L.f j x = 0) : x ∈ L.Z := by
  by_contra e
  obtain ⟨b,r⟩ := L.ray p hi e
  exact L.ray_ne ij r hj

theorem cross {i j : I} (ij : i ≠ j) :
    ∃ z ∈ L.track i, z ∈ L.K ∧ L.f j z = 0 := by
  obtain ⟨z,h,hj⟩ := crossing (L.f j)
    (L.opposite ij (by decide : false ≠ true) (L.mem i false) (L.mem i true))
  have g := L.trace (i := i) h
  exact ⟨z,h,mem_iUnion.mpr ⟨i,h,L.both ij g.1 g.2 hj⟩,hj⟩

theorem ne : L.K.Nonempty := by
  obtain ⟨z,_,hz,_⟩ := L.cross (by decide : (0:I) ≠ 1)
  exact ⟨z,hz⟩

theorem side {i j : I} (ij : i ≠ j) {b : Bool} {x z : E}
    (zx : z ∈ L.track i) (jz : L.f j z = 0)
    (hx : x ∈ segment ℝ z (L.pt i b)) (hn : x ∉ L.Z) : x ∈ L.R i b := by
  have g := L.trace ((convex_segment (L.pt i false) (L.pt i true)).segment_subset
    zx (L.point i b) hx)
  obtain ⟨c,hc⟩ := L.ray g.1 g.2 hn
  by_cases e : c = b
  · exact e ▸ hc
  exact False.elim ((L.opposite ij e hc (L.mem i b)).not_ge
    (toward jz (L.ray_ne ij (L.mem i b)) hx (by rintro rfl; exact L.ray_ne ij hc jz)).le)

variable [FiniteDimensional ℝ E]

theorem low {i : I} {a : E} {g : E →ₗ[ℝ] ℝ}
    (max : ∀ q ∈ L.K, q ≠ a → g q < g a)
    (hi : L.f i a ≠ 0) (b : Bool) : ∃ p ∈ L.R i b, g p < g a := by
  obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  obtain ⟨z,hz,kz,jz⟩ := L.cross hj
  have below : ∀ q ∈ L.track i, q ∈ L.Z → g q < g a := by
    intro q tq d
    exact max q (mem_iUnion.mpr ⟨i,tq,d⟩) (by rintro rfl; exact hi (L.trace tq).2)
  have gz := below z hz (L.inside kz).2
  by_cases e : g (L.pt i b) < g a
  · exact ⟨_,L.mem i b,e⟩
  obtain ⟨y,sy,gy⟩ := (convex_segment z (L.pt i b)).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    g.continuous_of_finiteDimensional.continuousOn
    (show g a ∈ Icc _ _ from ⟨gz.le,le_of_not_gt e⟩)
  have cy := (convex_segment (L.pt i false) (L.pt i true)).segment_subset hz (L.point i b) sy
  have nz : y ∉ L.Z := fun h => (below y cy h).ne gy
  have yy : y ∈ closure (openSegment ℝ z y) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ z y)
  obtain ⟨q,nq,sq⟩ := mem_closure_iff.mp yy _ L.cl.isOpen_compl nz
  have hq := (convex_segment z (L.pt i b)).segment_subset (left_mem_segment ℝ _ _) sy
    (openSegment_subset_segment _ _ _ sq)
  exact ⟨q,L.side hj hz jz hq nq,gy ▸ lower_open (gy.symm ▸ gz) sq⟩

end Lines
end GridCode.Pen
