import TraceBound

/-! # Restricting regular witnesses to a slab and a subset of labels -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Reach

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}

/-- Restrict the labels and keep only the samples between two walls. -/
def part (F : Family I) (A : Set I) : Family A :=
  ⟨fun i => F.l i,fun i => F.r i,fun i => F.f i,fun i => F.cv i,fun i => F.ct i⟩

def pane (s : Finset ℝ) (a b : ℝ) := s.filter (· ∈ Icc a b)

def chosen (E : Finset I) (A : Set I) : Finset A := Finset.univ.filter fun i => i.val ∈ E

omit [Fintype I] in
theorem outside_dip (g : Group F s a b A) (ia : i ∈ A) (xs : x ∈ s) (hx : x ∈ Ioo a b)
    (ix : x ∈ F.dom i) (y₀ : F.atK s i y) (l : value F p i y < value F p i x) :
    ∃ z, (part F A).atK (pane s a b) ⟨i,ia⟩ z ∧
      value F p i z < value F p i x := by
  rcases lt_or_ge y a with e|e
  · have h := g.left i ia
    exact ⟨a,⟨Finset.mem_filter.mpr ⟨h.1,le_rfl,(hx.1.trans hx.2).le⟩,h.2⟩,
      closer ⟨xs,ix⟩ y₀ l (.inr ⟨e,hx.1⟩)⟩
  rcases le_or_gt y b with f|f
  · exact ⟨y,⟨Finset.mem_filter.mpr ⟨y₀.1,e,f⟩,y₀.2⟩,l⟩
  have h := g.right i ia
  exact ⟨b,⟨Finset.mem_filter.mpr ⟨h.1,(hx.1.trans hx.2).le,le_rfl⟩,h.2⟩,
    closer ⟨xs,ix⟩ y₀ l (.inl ⟨hx.2,f⟩)⟩

/-- The restricted regular slope need not be regular on the full family.
Perturb it while preserving all strict comparisons on the finite sample. -/
theorem transfer {k : ↥A} {Z : Set ↥A}
    (g : Group F s a b A) (hx : x ∈ Ioo a b)
    (r : regular (part F A) (pane s a b) p)
    (win : Wins (part F A) (pane s a b) Z x p k) :
    ∃ p', regular F s p' ∧ Wins F s {k.val} x p' k.val ∧
      ∀ j, escape F s x p' k.val j →
        ∃ c : j ∈ A, escape (part F A) (pane s a b) x p k ⟨j,c⟩ := by
  obtain ⟨p',rp,tr⟩ := perturb F s p
  have xs := (Finset.mem_filter.mp win.2.1.1).1
  have m : F.atK s k.val x := ⟨xs,win.2.1.2⟩
  refine ⟨p',rp,⟨rfl,m,?_⟩,?_⟩
  · intro j hj y hy
    have eq : j = k.val := hj
    subst j
    by_contra! u
    obtain ⟨z,hz,d⟩ := outside_dip g k.property xs hx m.2 hy u
    have n : x ≠ z := fun z' => d.ne (congrArg _ z'.symm)
    have pos := (win.2.2 k win.1 z hz).lt_of_ne (r k x k z win.2.1 hz n)
    exact d.not_ge (tr _ _ _ _ xs (Finset.mem_filter.mp hz.1).1 pos).le
  rintro j ⟨w,t,y,hy,l⟩
  have ja := g.tied x xs hx _ k.property j w.2 t
  obtain ⟨z,hz,d⟩ := outside_dip g ja xs hx w.2 hy l
  have n : x ≠ z := fun z' => d.ne (congrArg _ z'.symm)
  have xm : (part F A).atK (pane s a b) ⟨j,ja⟩ x := ⟨win.2.1.1,w.2⟩
  refine ⟨ja,xm,t,z,hz,?_⟩
  apply lt_of_not_ge
  intro h
  exact d.not_ge (tr j x j z xs (Finset.mem_filter.mp hz.1).1
    (h.lt_of_ne (r _ _ _ _ xm hz n))).le

theorem localized (g : Group F s a b A) (gap : Gap D a b)
    (k : alternatives F s D T E) :
    alternatives (part F A) (pane s a b) {a,b} T (chosen E A) := by
  have inside (x) (m : x ∈ pane s a b) (t : x ∉ ({a,b} : Finset ℝ)) :
      x ∈ Ioo a b ∧ x ∉ D := by
    have s' := (Finset.mem_filter.mp m).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t
    have c : x ∈ Ioo a b := ⟨s'.1.lt_of_ne (Ne.symm t.1),s'.2.lt_of_ne t.2⟩
    exact ⟨c,fun m => c.2.not_ge (gap.2.2.2 x m c.1)⟩
  constructor
  · intro Z x p i d reg w
    have u := inside _ w.2.1.1 d
    obtain ⟨z,r,m,b⟩ := transfer g u.1 reg w
    obtain ⟨j,y,h,t,f,l⟩ := k.1 _ _ _ _ u.2 r m
    obtain ⟨c,e,a,y,q,v⟩ := b j ⟨h,t,y,f,l⟩
    exact ⟨⟨j,c⟩,y,e,a,q,v⟩
  intro Z x p i d t reg w
  have u := inside _ w.2.1.1 d
  obtain ⟨z,r,m,b⟩ := transfer g u.1 reg w
  rcases k.2 _ _ _ _ u.2 t r m with ⟨j,o,f⟩|⟨j,l,o,f,y⟩
  · obtain ⟨c,g⟩ := b j f
    exact .inl ⟨⟨j,c⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩,g⟩
  obtain ⟨c,g⟩ := b j f
  obtain ⟨h,z⟩ := b l y
  exact .inr ⟨⟨j,c⟩,⟨l,h⟩,fun w => o (congrArg Subtype.val w),g,z⟩

theorem include_corner (ia : i ∈ A) :
    Width.piece F s i a b ⊆ corners (part F A) (pane s a b) := by
  intro x k
  obtain ⟨m,hx⟩ := Finset.mem_filter.mp k
  obtain ⟨y,_,p,j,r,_,e,g⟩ := Finset.mem_filter.mp m
  have w : x ∈ pane s a b := Finset.mem_filter.mpr ⟨y,hx.1.le,hx.2.le⟩
  apply Finset.mem_filter.mpr
  refine ⟨w,⟨i,ia⟩,?_⟩
  apply lift_slope
  refine Finset.mem_filter.mpr ⟨w,(),p,(),?_,rfl,⟨w,e.2⟩,?_⟩
  · intro _ l _ t u v z
    exact r j l j t ⟨(Finset.mem_filter.mp u.1).1,u.2⟩ ⟨(Finset.mem_filter.mp v.1).1,v.2⟩ z
  intro _ _ t u
  exact g j rfl t ⟨(Finset.mem_filter.mp u.1).1,u.2⟩
end Reach
end

#print axioms Reach.outside_dip
#print axioms Reach.transfer
#print axioms Reach.localized
#print axioms Reach.include_corner
