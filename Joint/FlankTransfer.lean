import FlankLift

/-! # Preserving both directions on local membership classes -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}

omit [Fintype I] in
theorem same_side {r : Bool} (a : y ∈ F.dom j) (b : z ∈ F.dom j)
    (d : value F p j y < value F p j x) (e : value F p j z < value F p j x)
    (f : side r x y) : side r x z := by
  have n : z ≠ x := fun h => e.ne (congrArg _ h)
  have k : ¬((y < x ∧ x < z) ∨ (z < x ∧ x < y)) := by
    intro u
    rcases u with ⟨m,q⟩|⟨m,q⟩
    · have w := (F.cv j).secant_mono_aux1 a b m q
      have v := mul_lt_mul_of_pos_left e (sub_pos.mpr m)
      have r := mul_lt_mul_of_pos_left d (sub_pos.mpr q)
      unfold value at v r
      linarith only [w,v,r]
    have w := (F.cv j).secant_mono_aux1 b a m q
    have v := mul_lt_mul_of_pos_left d (sub_pos.mpr m)
    have r := mul_lt_mul_of_pos_left e (sub_pos.mpr q)
    unfold value at v r
    linarith only [w,v,r]
  cases r
  · exact (lt_or_gt_of_ne n).resolve_right fun l => k (.inl ⟨f,l⟩)
  exact (lt_or_gt_of_ne n).resolve_left fun l => k (.inr ⟨l,f⟩)

omit [Fintype I] in
theorem side.disjoint {r : Bool} (a : side r x y) (b : side (!r) x y) : False := by
  cases r
  · exact (show y < x from a).not_ge (show x < y from b).le
  exact (show x < y from a).not_ge (show y < x from b).le

omit [Fintype I] in
theorem dip.excludes {r : Bool} (e : dip F s x p i j r) (a : side (!r) x z)
    (k : z ∈ F.dom j) : value F p j x ≤ value F p j z := by
  obtain ⟨_,_,y,w,d,c⟩ := e
  exact le_of_not_gt fun l => (same_side w.2 k d l c).disjoint a

variable {X : Type} {g : I → X}
theorem transfer {k : ↥S} {Z : Set ↥S}
    (G : Group F s a b A) (pick : Picks g A S) (eq : matchesOn g F A a b) (hx : x ∈ Ioo a b)
    (r : regular (part F S) (pane s a b) p)
    (win : Wins (part F S) (pane s a b) Z x p k) :
    ∃ p', regular F s p' ∧ Wins F s {k.val} x p' k.val ∧
      ∀ j r, dip F s x p' k.val j r →
        j ∈ A ∧ ∃ l : ↥S, g l = g j ∧ dip (part F S) (pane s a b) x p k l r := by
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
  rintro j r' ⟨w,t,y,hy,dl,sg⟩
  have ja := G.tied x xs hx _ (pick.sub k.property) j w.2 t
  obtain ⟨z,hz,d⟩ := outside_dip G ja xs hx w.2 hy dl
  have n : x ≠ z := fun z' => d.ne (congrArg _ z'.symm)
  obtain ⟨l,ls,e⟩ := pick.covers j ja
  have left := eq _ (pick.sub ls) _ ja e (show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩)
  have right := eq _ (pick.sub ls) _ ja e (Finset.mem_filter.mp hz.1).2
  let r0 : ↥S := ⟨l,ls⟩
  have xm : (part F S).atK (pane s a b) r0 x :=
    ⟨win.2.1.1,within G (pick.sub ls) ⟨hx.1.le,hx.2.le⟩⟩
  have zm : (part F S).atK (pane s a b) r0 z :=
    ⟨hz.1,within G (pick.sub ls) (Finset.mem_filter.mp hz.1).2⟩
  refine ⟨ja,r0,e,xm,left.trans t,z,zm,?_,same_side hy.2 hz.2 dl d sg⟩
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
    (k : two F s D T E) :
    two (part F S) (pane s a b) {a,b} T (tags g E M S) := by
  have inside (x) (m : x ∈ pane s a b) (t : x ∉ ({a,b} : Finset ℝ)) :
      x ∈ Ioo a b ∧ x ∉ D := by
    have s' := (Finset.mem_filter.mp m).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t
    have c : x ∈ Ioo a b := ⟨s'.1.lt_of_ne (Ne.symm t.1),s'.2.lt_of_ne t.2⟩
    exact ⟨c,fun m => c.2.not_ge (gap.2.2.2 x m c.1)⟩
  constructor
  · intro Z x p i d reg w
    have u := inside _ w.2.1.1 d
    obtain ⟨z,r,m,b⟩ := Flank.transfer G pick eq u.1 reg w
    obtain ⟨j,y,h,t,f,l⟩ := k.1 _ _ _ _ u.2 r m
    have m : ∃ j r, dip F s x z i.val j r := by
      rcases Flank.split (show escape F s x z i.val j from ⟨h,t,y,f,l⟩) with g|g
      · exact ⟨j,false,g⟩
      exact ⟨j,true,g⟩
    obtain ⟨j,a,f⟩ := m
    obtain ⟨_,l,_,e⟩ := b j a f
    obtain ⟨g,t,y,w,d⟩ := e.to_escape
    exact ⟨l,y,g,t,w,d⟩
  intro Z x p i d t reg w
  have u := inside _ w.2.1.1 d
  obtain ⟨z,r,m,send⟩ := Flank.transfer G pick eq u.1 reg w
  rcases k.2 _ _ _ _ u.2 t r m with ⟨j,o,f⟩|a
  · obtain ⟨l,u⟩ : ∃ l, dip F s x z i.val j l := by
      rcases Flank.split f with g|g
      · exact ⟨false,g⟩
      exact ⟨true,g⟩
    obtain ⟨ja,c,h,v⟩ := send j l u
    exact .inl ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,⟨inc ja,o⟩,h.symm⟩,v.to_escape⟩
  right
  intro l
  obtain ⟨j,e⟩ := a l
  obtain ⟨_,c,_,g⟩ := send j l e
  exact ⟨c,g⟩

end Flank
end

#print axioms Flank.same_side
#print axioms Flank.side.disjoint
#print axioms Flank.dip.excludes
#print axioms Flank.transfer
#print axioms Flank.localized
