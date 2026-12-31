import ExpCharge
import SweepStrip

/-! # Maximal simultaneous raises on a finite knot set -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep

variable {I : Type} {F : Family I} {s D : Finset ℝ}
structure Allowed (F : Family I) (s D : Finset ℝ) (u : I → ℝ → ℝ) : Prop where
  cv : ∀ i, ConvexOn ℝ (F.dom i) (u i)
  ct : ∀ i, ContinuousOn (u i) (F.dom i)
  ge : ∀ i x, x ∈ F.dom i → F.f i x ≤ u i x
  fix : ∀ i x, x ∈ D → x ∈ F.dom i → u i x = F.f i x
  ord : ∀ i j x, F.atK s i x → F.atK s j x → F.f i x ≤ F.f j x → u i x ≤ u j x

def change {u : I → ℝ → ℝ} (h : Allowed F s D u) : Family I :=
  ⟨F.l,F.r,u,h.cv,h.ct⟩

theorem greatest (edges : ∀ i, F.l i ∈ D ∧ F.r i ∈ D) (s : Finset ℝ) :
    ∃ u, Allowed F s D u ∧ ∀ v, Allowed F s D v → ∀ i x, x ∈ F.dom i → v i x ≤ u i x := by
  let E := fun i x => {z | ∃ v, Allowed F s D v ∧ v i x = z}
  let u := fun i x => sSup (E i x)
  have base : Allowed F s D F.f :=
    ⟨F.cv,F.ct,fun _ _ _ => le_rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ h => h⟩
  have ne (i : I) (x : ℝ) : (E i x).Nonempty := ⟨_,F.f,base,rfl⟩
  have bd (i : I) (x : ℝ) (hx : x ∈ F.dom i) : BddAbove (E i x) := by
    refine ⟨max (F.f i (F.l i)) (F.f i (F.r i)),?_⟩
    rintro _ ⟨v,h,rfl⟩
    have lr := hx.1.trans hx.2
    have l : F.l i ∈ F.dom i := left_mem_Icc.mpr lr
    have r : F.r i ∈ F.dom i := right_mem_Icc.mpr lr
    rw [←h.fix i _ (edges i).1 l,←h.fix i _ (edges i).2 r]
    exact (h.cv i).le_on_segment l r (by rw [segment_eq_Icc lr]; exact hx)
  have hi (v) (h : Allowed F s D v) (i x) (hx : x ∈ F.dom i) : v i x ≤ u i x :=
    le_csSup (bd i x hx) ⟨v,h,rfl⟩
  have cv (i) : ConvexOn ℝ (F.dom i) (u i) := by
    refine ⟨(F.cv i).1,?_⟩
    intro x hx y hy a b ha hb hab
    apply csSup_le (ne i _)
    rintro _ ⟨v,h,rfl⟩
    exact ((h.cv i).2 hx hy ha hb hab).trans (add_le_add
      (smul_le_smul_of_nonneg_left (hi _ h i x hx) ha)
      (smul_le_smul_of_nonneg_left (hi _ h i y hy) hb))
  refine ⟨u,⟨cv,?_,hi _ base,?_,?_⟩,hi⟩
  · intro i x hx
    refine tendsto_order.mpr ⟨?_,fun _ hb => SweepAxis.from_above (cv i) hx hb⟩
    intro a ha
    obtain ⟨_,⟨v,h,rfl⟩,k⟩ := exists_lt_of_lt_csSup (ne i x) ha
    filter_upwards [(tendsto_order.mp (h.ct i x hx)).1 a k,self_mem_nhdsWithin]
      with y hy h' using hy.trans_le (hi _ h i y h')
  · intro i x dx hx
    refine le_antisymm (csSup_le (ne i x) ?_) (hi _ base i x hx)
    rintro _ ⟨v,h,rfl⟩
    exact (h.fix i x dx hx).le
  intro i j x a b k
  apply csSup_le (ne i x)
  rintro _ ⟨v,h,rfl⟩
  exact (h.ord _ _ _ a b k).trans (hi _ h _ _ b.2)
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type} [Fintype I]

variable {F : Family I} {s D : Finset ℝ} {u : I → ℝ → ℝ}

theorem pin (ds : D ⊆ s) (h : Allowed F s D u)
    (top : ∀ v, Allowed F s D v → ∀ i x, x ∈ F.dom i → v i x ≤ u i x) :
    Pinned (change h) s D := by
  intro A x p i nx reg win
  by_contra! bad
  let t := u i x
  let tied := fun j => x ∈ F.dom j ∧ u j x = t
  let L := fun y => t + p * (y-x)
  have Lx : L x = t := by simp [L]
  have strict (j y) (a : tied j) (b : F.atK s j y) (n : y ≠ x) : L y < u j y := by
    have d : (change h).atK s j x := ⟨win.2.1.1,a.1⟩
    have e := (bad j y d a.2 b).lt_of_ne (reg _ _ _ _ d b n.symm)
    change u j x - p*x < u j y - p*y at e
    unfold L
    linarith only [e,a.2]
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ y ∈ s, L y < u j y → L y + δ < u j y := by
    refine eventually_all.mpr fun j => (s.eventually_all).mpr fun y _ => ?_
    by_cases b : L y < u j y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr b))]
        with z hz
      exact fun _ => by rw [add_comm]; exact lt_sub_iff_add_lt.mp hz
    exact Eventually.of_forall fun _ a => (b a).elim
  obtain ⟨δ,d,k⟩ := (small.and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin)).exists
  let v := fun j y => if tied j then max (u j y) (L y + δ) else u j y
  have ge (j y) : u j y ≤ v j y := by unfold v; split; exact le_max_left _ _; exact le_rfl
  have eq (j y) (b : F.atK s j y) (n : y ≠ x) : v j y = u j y := by
    unfold v
    split
    · rename_i hj
      exact max_eq_left (d _ _ b.1 (strict _ _ hj b n)).le
    rfl
  have ok : Allowed F s D v := by
    constructor
    · intro j
      by_cases a : tied j
      · simp only [v,if_pos a]
        apply (h.cv j).sup
        refine ⟨(h.cv j).1,?_⟩
        intro y _ z _ b c _ _ e
        simp only [L,smul_eq_mul]
        apply le_of_eq
        linear_combination -(t - p*x + δ) * e
      simpa only [v,if_neg a] using h.cv j
    · intro j
      by_cases a : tied j
      · simp only [v,if_pos a]
        exact (h.ct j).sup (by unfold L; fun_prop)
      simpa only [v,if_neg a] using h.ct j
    · exact fun j y b => (h.ge j y b).trans (ge j y)
    · intro j y b c
      exact (eq j y ⟨ds b,c⟩ (by rintro rfl; contradiction)).trans (h.fix _ _ b c)
    intro j m y b c o
    have le := h.ord _ _ _ b c o
    by_cases n : y = x
    · subst y
      by_cases a : tied j
      · rw [show v j x = max (u j x) (L x + δ) from if_pos a]
        refine max_le (le.trans (ge m x)) ?_
        rcases le.eq_or_lt with e|e
        · have f : tied m := ⟨c.2,e.symm.trans a.2⟩
          exact (le_max_right _ _).trans_eq (if_pos f).symm
        exact (d _ _ c.1 (Lx.trans_lt (a.2.symm.trans_lt e))).le.trans (ge m x)
      exact (show v j x = u j x from if_neg a).trans_le (le.trans (ge m x))
    rw [eq j y b n,eq m y c n]
    exact le
  have hit := top _ ok i x win.2.1.2
  have a : tied i := ⟨win.2.1.2,rfl⟩
  simp only [v,if_pos a,max_le_iff,Lx,t] at hit
  exact (lt_add_of_pos_right _ k).not_ge hit.2
end ExpSweep
end
#print axioms ExpSweep.pin
#print axioms ExpSweep.greatest
