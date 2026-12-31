import OutletRooms

/-! # A common directed mesh for both sides of a realization -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}

def guide (F : Family I) (a b d : ℝ) :=
  ∀ i j, (F.l i < b ∧ a < F.r i) → (F.l j < b ∧ a < F.r j) →
    F.f i d ≤ F.f j d → F.f i a ≤ F.f j a ∧ F.f i b ≤ F.f j b

def arranged (F : Family I) (s : Finset ℝ) :=
  ∀ a b, Gap s a b → ∃ d, (d = a ∨ d = b) ∧ guide F a b d

theorem pick_both {c d : ℝ} (h : fine P a b c d)
    (p : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) :
    guide (botF P) a b d ∧ guide (topF P) a b d := by
  have assemble {i j : ℝ → ℝ} (e : i d ≤ j d) (f : i c ≤ j c) :
      i a ≤ j a ∧ i b ≤ j b := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨f,e⟩
    exact ⟨e,f⟩
  constructor
  · intro i j m l g
    apply assemble (i := (P i).f) (j := (P j).f) g
    by_contra! u
    exact g.not_gt (h.2 (j,false) (i,false) (h.1 j l) (h.1 i m) u)
  intro i j m l g
  apply assemble (i := (P i).g) (j := (P j).g) g
  by_contra! u
  exact (neg_lt_neg_iff.mp
    (h.2 (i,true) (j,true) (h.1 i m) (h.1 j l) (neg_lt_neg u))).not_ge g

theorem directed_guide (h : CompactSweep.directed P R a b) :
    ∃ d, d ∉ R ∧ (d = a ∨ d = b) ∧ guide (botF P) a b d ∧ guide (topF P) a b d := by
  rcases h.2 with ⟨n,t⟩|⟨n,t⟩
  · exact ⟨b,n,.inr rfl,pick_both t (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨a,n,.inl rfl,pick_both t (.inr ⟨rfl,rfl⟩)⟩

omit [Fintype I] in
theorem guide_mesh (h : Allowed F T D u) (e : endsIn F R)
    (rs : R ⊆ s) (aq : inRooms R Q)
    (ga : ∀ a b, Gap s a b →
      ∃ d, d ∉ R ∧ (d = a ∨ d = b) ∧ guide (change h) a b d) :
    mesh_agrees F Q s u := by
  intro a b g x k
  obtain ⟨d,n,c,j⟩ := ga a b g
  have y : d ∈ Icc a b := by
    rcases c with rfl|rfl
    · exact ⟨le_rfl,g.2.2.1.le⟩
    exact ⟨g.2.2.1.le,le_rfl⟩
  have r := room_gap g rs k y n
  have live' (i) (m : x ∈ F.dom i) : F.l i < b ∧ a < F.r i :=
    ⟨m.1.trans_lt k.2,k.1.trans_le m.2⟩
  exact ⟨d,r.same_dom e,aq r.symm,fun i l m p => j i l (live' i m) (live' l p)⟩


omit [Fintype I] in
theorem ordered_gap (ed : endsIn F s) (f : straight F s F.f) (g : Gap s a b)
    (d : ℝ) (z : d = a ∨ d = b) (ord : guide F a b d)
    (k : x ∈ Ioo a b) (m : x ∈ F.dom i) (p : x ∈ F.dom j)
    (v : F.f i x ≤ F.f j x) :
    F.f i a ≤ F.f j a ∧ F.f i b ≤ F.f j b ∧
    ∀ y ∈ Ioo a b, F.f i y ≤ F.f j y := by
  have il : F.l i < b ∧ a < F.r i := ⟨m.1.trans_lt k.2,k.1.trans_le m.2⟩
  have jl : F.l j < b ∧ a < F.r j := ⟨p.1.trans_lt k.2,k.1.trans_le p.2⟩
  have e : F.f i d ≤ F.f j d := by
    by_contra! u
    obtain ⟨l,r⟩ := ord j i jl il u.le
    rw [←f _ _ g _ _ k m,←f _ _ g _ _ k p] at v
    apply v.not_gt
    apply mix_order k.1 k.2 _ _ _ _ l r
    rcases z with rfl|rfl
    · exact .inl u
    exact .inr u
  obtain ⟨l,r⟩ := ord i j il jl e
  refine ⟨l,r,?_⟩
  intro y t
  rw [←f _ _ g _ _ t (across ed g k m t),←f _ _ g _ _ t (across ed g k p t)]
  exact mix_mono t.1 t.2 l r

theorem next_in (g : Gap L a b) (m : a ∈ T ∨ b ∈ T) (h : Restore.enlarge L T ⊆ R) :
    a ∈ R ∧ b ∈ R := by
  have k : (a,b) ∈ gaps L := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨g.1,g.2.1⟩,g⟩
  rcases m with m|m
  · exact ⟨h (Finset.mem_union_left _ (Finset.mem_union_left _ m)),
      h (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_filter.mpr ⟨k,m⟩,rfl⟩))⟩
  exact ⟨h (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨k,m⟩,rfl⟩))),
    h (Finset.mem_union_left _ (Finset.mem_union_left _ m))⟩

theorem close_gap (rs : R ⊆ L) (h : Restore.enlarge L T ⊆ R) (g : Gap R a b)
    (m : a ∈ T ∨ b ∈ T) : Gap L a b := by
  have l := rs g.1
  have r := rs g.2.1
  refine ⟨l,r,g.2.2.1,?_⟩
  intro z p k
  rcases m with u|v
  · obtain ⟨t,ht,w⟩ := Restore.next_gap l p k
    exact (g.2.2.2 t (next_in ht (.inl u) h).2 ht.2.2.1).trans w
  by_contra! y
  obtain ⟨t,ht,w⟩ := Restore.prev_gap r p y
  exact ht.2.2.1.not_ge (g.2.2.2 t (next_in ht (.inr v) h).1 (k.trans_le w))

omit [Fintype I] in
theorem aligned (e : endsIn F L) (f : straight F L F.f) (v : arranged F L)
    (rs : R ⊆ L) (h : Restore.enlarge L T ⊆ R) : consistent F R T := by
  intro a b g m i j x k t p d
  have w := close_gap rs h g m
  obtain ⟨z,b,c⟩ := v _ _ w
  exact ordered_gap e f w z b c k t p d


theorem mesh_pair {U V : ℝ → Set (Fin n) → Prop} {u v : Fin n → ℝ → ℝ}
    (f : Allowed (botF P) T D u) (g : Allowed (topF P) T D v)
    (e : endsIn (botF P) R) (h : inRooms R U) (k : inRooms R V)
    (L : Finset ℝ) (ne : L.Nonempty) :
    ∃ s, R ⊆ s ∧ L ⊆ s ∧ mesh_agrees (botF P) U s u ∧ mesh_agrees (topF P) V s v := by
  obtain ⟨s,x,a⟩ := CompactSweep.subdivide (revise f g) (R ∪ L) (ne.mono Finset.subset_union_right)
  have rs : R ⊆ s := Finset.subset_union_left.trans x
  refine ⟨s,rs,Finset.subset_union_right.trans x,guide_mesh f e rs h ?_,guide_mesh g e rs k ?_⟩
  · intro b c p
    obtain ⟨y,r,m,l,_⟩ := directed_guide (a b c p)
    exact ⟨y,fun z => r (Finset.mem_union_left _ z),m,l⟩
  intro b c p
  obtain ⟨y,r,m,_,l⟩ := directed_guide (a b c p)
  exact ⟨y,fun z => r (Finset.mem_union_left _ z),m,l⟩

theorem enlarged_sub (ts : T ⊆ s) : Restore.enlarge s T ⊆ s := by
  intro x h
  rcases Finset.mem_union.mp h with e|e
  · rcases Finset.mem_union.mp e with w|w
    · exact ts w
    obtain ⟨a,k,rfl⟩ := Finset.mem_image.mp w
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp k).1).2.1
  obtain ⟨a,k,rfl⟩ := Finset.mem_image.mp e
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp k).1).2.2.1
end Outlet
end

#print axioms Outlet.directed_guide
#print axioms Outlet.aligned
#print axioms Outlet.mesh_pair
