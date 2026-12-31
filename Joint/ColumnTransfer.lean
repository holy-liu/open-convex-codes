import ColumnLift

/-! # Transporting slope witnesses through a representative system -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}
variable {X : Type} {g : I → X}

/-- Identical columns really coincide on the full closed interval. -/
def matchesOn (g : I → X) (F : Family I) (A : Set I) (a b : ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, g i = g j → EqOn (F.f i) (F.f j) (Icc a b)

omit [Fintype I] in
theorem within (G : Group F s a b A) (m : i ∈ A) : Icc a b ⊆ F.dom i :=
  fun _ l => ⟨(G.left i m).2.1.trans l.1,l.2.trans (G.right i m).2.2⟩

theorem transfer {k : ↥S} {Z : Set ↥S}
    (G : Group F s a b A) (pick : Picks g A S) (eq : matchesOn g F A a b) (hx : x ∈ Ioo a b)
    (r : regular (part F S) (pane s a b) p)
    (win : Wins (part F S) (pane s a b) Z x p k) :
    ∃ p', regular F s p' ∧ Wins F s {k.val} x p' k.val ∧
      ∀ j, escape F s x p' k.val j →
        j ∈ A ∧ ∃ l : ↥S, g l = g j ∧ escape (part F S) (pane s a b) x p k l := by
  obtain ⟨p',rp,tr⟩ := perturb F s p
  have xs := (Finset.mem_filter.mp win.2.1.1).1
  have m : F.atK s k.val x := ⟨xs,win.2.1.2⟩
  refine ⟨p',rp,⟨rfl,m,?_⟩,?_⟩
  · intro j hj y hy
    have eq : j = k.val := hj
    subst j
    by_contra! u
    obtain ⟨z,hz,d⟩ := outside_dip G (pick.sub k.property) xs hx m.2 hy u
    have n : x ≠ z := fun z' => d.ne (congrArg _ z'.symm)
    have pos := (win.2.2 k win.1 z ⟨hz.1,hz.2⟩).lt_of_ne (r k x k z win.2.1 ⟨hz.1,hz.2⟩ n)
    exact d.not_ge (tr _ _ _ _ xs (Finset.mem_filter.mp hz.1).1 pos).le
  rintro j ⟨w,t,y,hy,l⟩
  have ja := G.tied x xs hx _ (pick.sub k.property) j w.2 t
  obtain ⟨z,hz,d⟩ := outside_dip G ja xs hx w.2 hy l
  have n : x ≠ z := fun z' => d.ne (congrArg _ z'.symm)
  obtain ⟨l,ls,e⟩ := pick.covers j ja
  have left := eq _ (pick.sub ls) _ ja e (show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩)
  have right := eq _ (pick.sub ls) _ ja e (Finset.mem_filter.mp hz.1).2
  let r0 : ↥S := ⟨l,ls⟩
  have xm : (part F S).atK (pane s a b) r0 x :=
    ⟨win.2.1.1,within G (pick.sub ls) ⟨hx.1.le,hx.2.le⟩⟩
  have zm : (part F S).atK (pane s a b) r0 z :=
    ⟨hz.1,within G (pick.sub ls) (Finset.mem_filter.mp hz.1).2⟩
  refine ⟨ja,r0,e,xm,left.trans t,z,zm,?_⟩
  apply lt_of_not_ge
  intro u
  have v : value F p l x < value F p l z :=
    u.lt_of_ne (r _ _ _ _ xm zm n)
  have u' := tr _ _ _ _ xs (Finset.mem_filter.mp hz.1).1 v
  unfold value at u' d
  rw [left,right] at u'
  exact d.not_ge u'.le

theorem localized (G : Group F s a b A) (pick : Picks g A S)
    (eq : matchesOn g F A a b) (inc : A ⊆ M) (gap : Gap D a b)
    (k : strong F s D T E) :
    alternatives (part F S) (pane s a b) {a,b} T (tags g E M S) := by
  have inside (x) (m : x ∈ pane s a b) (t : x ∉ ({a,b} : Finset ℝ)) :
      x ∈ Ioo a b ∧ x ∉ D := by
    have s' := (Finset.mem_filter.mp m).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t
    have c : x ∈ Ioo a b := ⟨s'.1.lt_of_ne (Ne.symm t.1),s'.2.lt_of_ne t.2⟩
    exact ⟨c,fun m => c.2.not_ge (gap.2.2.2 x m c.1)⟩
  constructor
  · intro Z x p i d reg w
    have u := inside _ w.2.1.1 d
    obtain ⟨z,r,m,b⟩ := transfer G pick eq u.1 reg w
    obtain ⟨j,y,h,t,f,l⟩ := k.1 _ _ _ _ u.2 r m
    obtain ⟨_,l,_,e,a,y,q,v⟩ := b j ⟨h,t,y,f,l⟩
    exact ⟨l,y,e,a,q,v⟩
  intro Z x p i d t reg w
  have u := inside _ w.2.1.1 d
  obtain ⟨z,r,m,send⟩ := transfer G pick eq u.1 reg w
  rcases k.2 _ _ _ _ u.2 t r m with ⟨j,o,f⟩|⟨j,l,o,f,y⟩
  · obtain ⟨ja,c,h,v⟩ := send j f
    exact .inl ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,⟨inc ja,o⟩,h.symm⟩,v⟩
  obtain ⟨ja,c,h,v⟩ := send j f
  obtain ⟨la,e,t,z⟩ := send l y
  refine .inr ⟨c,e,?_,v,z⟩
  intro h'
  subst e
  have q := eq j ja l la (h.symm.trans t)
  exact o (Filter.eventually_of_mem (Ioo_mem_nhds u.1.1 u.1.2)
    fun a e => q (Ioo_subset_Icc_self e))

end Columns
end

#print axioms Columns.within
#print axioms Columns.transfer
#print axioms Columns.localized
