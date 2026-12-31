import Mathlib

/-! # Vertical bounds of compact convex sets

Continuity at a projection endpoint uses compactness from below and
a secant inequality from above. Vertical sides are allowed.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

section
variable {l r : ℝ} {f : ℝ → ℝ}

theorem from_above (h : ConvexOn ℝ (Icc l r) f)
    {x b : ℝ} (hx : x ∈ Icc l r) (e : f x < b) :
    ∀ᶠ y in 𝓝[Icc l r] x, f y < b := by
  have t : ∀ᶠ y in 𝓝 x, l ≤ y → y < x → f y < b := by
    rcases hx.1.eq_or_lt with a|a
    · exact Eventually.of_forall fun _ i j => (j.not_ge (a.ge.trans i)).elim
    have z : (x-x)*f l + (x-l)*f x < (x-l)*b := by
      simpa using mul_lt_mul_of_pos_left e (sub_pos.mpr a)
    have d : ∀ᶠ y in 𝓝 x, (x-y)*f l + (y-l)*f x < (x-l)*b :=
      (show Continuous (fun y => (x-y)*f l + (y-l)*f x) by fun_prop).continuousAt.eventually
        (gt_mem_nhds z)
    filter_upwards [d] with y p i j
    rcases i.eq_or_lt with k|k
    · subst y
      simp only [sub_self,zero_mul,add_zero] at p
      exact lt_of_mul_lt_mul_left p (sub_nonneg.mpr a.le)
    exact lt_of_mul_lt_mul_left
      ((h.secant_mono_aux1 (left_mem_Icc.mpr (hx.1.trans hx.2)) hx k j).trans_lt p)
      (sub_nonneg.mpr a.le)
  have u : ∀ᶠ y in 𝓝 x, y ≤ r → x < y → f y < b := by
    rcases hx.2.eq_or_lt with a|a
    · exact Eventually.of_forall fun _ i j => (j.not_ge (i.trans a.ge)).elim
    have z : (r-x)*f x + (x-x)*f r < (r-x)*b := by
      simpa using mul_lt_mul_of_pos_left e (sub_pos.mpr a)
    have d : ∀ᶠ y in 𝓝 x, (r-y)*f x + (y-x)*f r < (r-x)*b :=
      (show Continuous (fun y => (r-y)*f x + (y-x)*f r) by fun_prop).continuousAt.eventually
        (gt_mem_nhds z)
    filter_upwards [d] with y p i j
    rcases i.eq_or_lt with k|k
    · subst y
      simp only [sub_self,zero_mul,zero_add] at p
      exact lt_of_mul_lt_mul_left p (sub_nonneg.mpr a.le)
    exact lt_of_mul_lt_mul_left
      ((h.secant_mono_aux1 hx (right_mem_Icc.mpr (hx.1.trans hx.2)) j k).trans_lt p)
      (sub_nonneg.mpr a.le)
  filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds,
    u.filter_mono nhdsWithin_le_nhds] with y j k m
  rcases lt_trichotomy y x with i|i|i
  · exact k j.1 i
  · rwa [i]
  exact m j.2 i

abbrev Pt := EuclideanSpace ℝ (Fin 2)
def X : Pt →L[ℝ] ℝ := EuclideanSpace.proj 0
def Y : Pt →L[ℝ] ℝ := EuclideanSpace.proj 1

variable {K : Set Pt}

theorem envelope (c : IsCompact K) (g : Convex ℝ K) (d : X '' K = Icc l r)
    (F : Pt →L[ℝ] ℝ) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc l r) f ∧ ContinuousOn f (Icc l r) ∧
      (∀ x ∈ Icc l r, ∃ p ∈ K, X p = x ∧ F p = f x) ∧
      ∀ p ∈ K, f (X p) ≤ F p := by
  have ex (x : ℝ) : ∃ v, x ∈ Icc l r →
      (∃ p ∈ K, X p = x ∧ F p = v) ∧ ∀ p ∈ K, X p = x → v ≤ F p := by
    by_cases h : x ∈ Icc l r
    · obtain ⟨a,b,e⟩ := show x ∈ X '' K by rwa [d]
      have t := c.inter_right (isClosed_eq X.continuous (continuous_const (y := x)))
      obtain ⟨p,⟨i,j⟩,m⟩ := t.exists_isMinOn ⟨a,b,e⟩ F.continuous.continuousOn
      exact ⟨F p,fun _ => ⟨⟨p,i,j,rfl⟩,fun _ u v => m ⟨u,v⟩⟩⟩
    exact ⟨0,fun u => (h u).elim⟩
  choose f k using ex
  have v (p) (hp : p ∈ K) : f (X p) ≤ F p :=
    (k _ (by rw [← d];exact ⟨p,hp,rfl⟩)).2 p hp rfl
  have cv : ConvexOn ℝ (Icc l r) f := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b i j s
    obtain ⟨p,hp,u,t⟩ := (k _ hx).1
    obtain ⟨q,hq,o,m⟩ := (k _ hy).1
    simpa only [map_add,map_smul,u,t,o,m] using v _ (g hp hq i j s)
  refine ⟨f,cv,?_,fun x a => (k x a).1,v⟩
  intro x hx
  apply tendsto_order.mpr
  refine ⟨fun a e => ?_,fun _ e => from_above cv hx e⟩
  have s := ((c.inter_right (isClosed_le F.continuous
    (continuous_const (y := a)))).image X.continuous).isClosed
  have z : x ∈ (X '' (K ∩ {p | F p ≤ a}))ᶜ := by
    rintro ⟨p,⟨i,j⟩,b⟩
    exact e.not_ge (((k x hx).2 _ i b).trans j)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (s.isOpen_compl.mem_nhds z)] with y hy e'
  obtain ⟨p,i,j,t⟩ := (k y hy).1
  exact lt_of_not_ge fun h => e' ⟨p,⟨i,t.trans_le h⟩,j⟩

end
end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

structure Strip where
  l : ℝ
  r : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  fg : ConvexOn ℝ (Icc l r) f
  gg : ConvexOn ℝ (Icc l r) g
  fc : ContinuousOn f (Icc l r)
  gc : ContinuousOn g (Icc l r)

def Strip.active (s : Strip) (x : ℝ) := s.l < x ∧ x < s.r
def Strip.inside (s : Strip) (x y : ℝ) := s.active x ∧ s.f x < y ∧ y < -s.g x

def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x,y]

theorem unique_pt {p q : Pt} (a : X p = X q) (b : Y p = Y q) : p = q := by
  ext i
  fin_cases i
  · exact a
  exact b

theorem vertical (x : ℝ) : Continuous (pt x) := by
  unfold pt
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun y => ![x,y])
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  exact continuous_id

theorem describe {U : Set Pt} (o : IsOpen U) (c : IsCompact (closure U)) (h : Convex ℝ U) :
    ∃ s : Strip, ∀ p, p ∈ U ↔ s.inside (X p) (Y p) := by
  rcases U.eq_empty_or_nonempty with e|ne
  · refine ⟨⟨0,0,fun _ => 0,fun _ => 0,convexOn_const _ (convex_Icc _ _),
      convexOn_const _ (convex_Icc _ _),continuousOn_const,continuousOn_const⟩,?_⟩
    intro p
    simp [e,Strip.inside,Strip.active]
    grind
  have d := h.closure
  obtain ⟨a,ha,minx⟩ := c.exists_isMinOn ne.closure X.continuous.continuousOn
  obtain ⟨b,hb,maxx⟩ := c.exists_isMaxOn ne.closure X.continuous.continuousOn
  have e : X '' closure U = Icc (X a) (X b) := by
    apply Subset.antisymm
    · rintro _ ⟨p,i,rfl⟩
      exact ⟨minx i,maxx i⟩
    exact (d.linear_image X.toLinearMap).ordConnected.out ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨f,fg,fc,u,m⟩ := envelope c d e Y
  obtain ⟨g,gg,gc,v,n⟩ := envelope c d e (-Y)
  let s : Strip := ⟨X a,X b,f,g,fg,gg,fc,gc⟩
  refine ⟨s,fun p => ?_⟩
  constructor
  · intro i
    have k : X p ∈ interior (Icc (X a) (X b)) := by
      rw [← e]
      have surj : Function.Surjective X := fun x => ⟨pt x 0,rfl⟩
      exact interior_maximal (image_mono subset_closure) (X.isOpenMap surj _ o) ⟨p,i,rfl⟩
    rw [interior_Icc] at k
    have t : pt (X p) (Y p) = p := unique_pt rfl rfl
    have z : Y p ∈ pt (X p) ⁻¹' U := show pt (X p) (Y p) ∈ U by rwa [t]
    obtain ⟨i,j,⟨l,r⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((o.preimage (vertical (X p))).mem_nhds z)
    obtain ⟨x,hx,xx⟩ := exists_between l
    obtain ⟨y,yy,hy⟩ := exists_between r
    have lo : f (X p) ≤ x := m _ (subset_closure (w ⟨hx,xx.trans r⟩))
    have up : g (X p) ≤ -y := n _ (subset_closure (w ⟨l.trans yy,hy⟩))
    exact ⟨k,lo.trans_lt xx,yy.trans_le (le_neg.mpr up)⟩
  rintro ⟨⟨l,r⟩,lo,up⟩
  have t : Icc (X a) (X b) ∈ 𝓝 (X p) := Icc_mem_nhds l r
  have q := X.continuous.continuousAt (x := p)
  have z := Y.continuous.continuousAt (x := p)
  have fc' := ((fc (X p) ⟨l.le,r.le⟩).continuousAt t).comp q
  have gc' := ((gc (X p) ⟨l.le,r.le⟩).continuousAt t).comp q
  have inU : interior (closure U) = U :=
    (h.interior_closure_eq_interior_of_nonempty_interior (by rwa [o.interior_eq])).trans
      o.interior_eq
  rw [← inU,mem_interior_iff_mem_nhds]
  filter_upwards [q t,fc'.eventually_lt z lo,z.eventually_lt gc'.neg up] with y hy l' r'
  obtain ⟨i,hi,xi,yi⟩ := u _ hy
  obtain ⟨j,hj,xj,yj⟩ := v _ hy
  have x : Y i ≤ Y y := yi.trans_le (le_of_lt l')
  have y' : Y y ≤ Y j := (le_of_lt r').trans (neg_le.mpr yj.le)
  have a' := d.inter (convex_singleton (X y) |>.linear_preimage X.toLinearMap)
  have b' := (a'.linear_image Y.toLinearMap).ordConnected.out
    (x := Y i) (y := Y j) ⟨i,⟨hi,xi⟩,rfl⟩ ⟨j,⟨hj,xj⟩,rfl⟩
  obtain ⟨w,⟨hw,wx⟩,wy⟩ := b' (show Y y ∈ Icc (Y i) (Y j) from ⟨x,y'⟩)
  exact (unique_pt (p := w) (q := y) wx wy) ▸ hw

end SweepAxis
end
#print axioms SweepAxis.envelope
#print axioms SweepAxis.describe
