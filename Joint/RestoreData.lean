import WidthDepth

/-! # Restoring strict comparisons by perturbations at marked abscissas -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

/-- The numerator of the vertical gap below a secant. -/
def bend (f : ℝ → ℝ) (a x b : ℝ) :=
  (b-x)*f a + (x-a)*f b - (b-a)*f x

def convexAt (s : Finset ℝ) (f : ℝ → ℝ) :=
  ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, a < x → x < b → 0 ≤ bend f a x b

theorem from_convex {A : Set ℝ} {f : ℝ → ℝ} (cv : ConvexOn ℝ A f) (ha : a ∈ A)
    (hb : b ∈ A) (l : a < x) (r : x < b) : 0 ≤ bend f a x b := by
  have k := cv.secant_mono_aux1 ha hb l r
  unfold bend
  linarith only [k]

theorem no_bend {f : ℝ → ℝ} (l : a < x) (r : x < b) :
    bend f a x b = 0 ↔ chord f a b x = f x := by
  unfold chord mix bend
  rw [div_eq_iff (sub_pos.mpr (l.trans r)).ne']
  constructor <;> intro h <;> linarith only [h]

def hinge (t x : ℝ) := |x-t|

theorem hinge_flat (l : a < x) (r : x < b) (k : t ≤ a ∨ b ≤ t) :
    bend (hinge t) a x b = 0 := by
  unfold bend hinge
  rcases k with h|h
  · have i := h.trans l.le
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr i),
      abs_of_nonneg (sub_nonneg.mpr (i.trans r.le))]
    ring
  have i := r.le.trans h
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr i),
    abs_of_nonpos (sub_nonpos.mpr (l.le.trans i))]
  ring

theorem hinge_kink (l : a < x) (r : x < b) : 0 < bend (hinge x) a x b := by
  unfold bend hinge
  rw [sub_self,abs_zero,mul_zero,sub_zero,abs_of_neg (sub_neg.mpr l),neg_sub,
    abs_of_pos (sub_pos.mpr r)]
  have k := mul_pos (sub_pos.mpr r) (sub_pos.mpr l)
  linarith only [k]

theorem hinge_nonneg (l : a < x) (r : x < b) (t : ℝ) : 0 ≤ bend (hinge t) a x b := by
  unfold bend hinge
  have h := mul_le_mul_of_nonneg_left (le_abs_self (a-t)) (sub_nonneg.mpr r.le)
  have k := mul_le_mul_of_nonneg_left (le_abs_self (b-t)) (sub_nonneg.mpr l.le)
  rcases le_total t x with i|i
  · rw [abs_of_nonneg (sub_nonneg.mpr i)]
    linarith only [h,k]
  have j := mul_le_mul_of_nonneg_left (neg_le_abs (a-t)) (sub_nonneg.mpr r.le)
  have e := mul_le_mul_of_nonneg_left (neg_le_abs (b-t)) (sub_nonneg.mpr l.le)
  rw [abs_of_nonpos (sub_nonpos.mpr i)]
  linarith only [j,e]
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def base (s T : Finset ℝ) (x : ℝ) :=
  (∑ t ∈ T, hinge t x) - ((∑ y ∈ s, ∑ t ∈ T, hinge t y) + 1)

theorem base_neg (hx : x ∈ s) (T : Finset ℝ) : base s T x < 0 := by
  have z (y : ℝ) (_ : y ∈ s) : 0 ≤ ∑ t ∈ T, hinge t y :=
    Finset.sum_nonneg fun t _ => abs_nonneg _
  exact sub_neg.mpr ((Finset.single_le_sum z hx).trans_lt (lt_add_one _))

theorem bend_base (s T : Finset ℝ) (a x b : ℝ) :
    bend (base s T) a x b = ∑ t ∈ T, bend (hinge t) a x b := by
  unfold bend base
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum]
  ring

theorem base_kink (s : Finset ℝ) (l : a < x) (r : x < b) (k : x ∈ T) :
    0 < bend (base s T) a x b := by
  rw [bend_base]
  exact (hinge_kink l r).trans_le (Finset.single_le_sum (fun t _ => hinge_nonneg l r t) k)

theorem base_flat (s : Finset ℝ) (l : a < x) (r : x < b)
    (e : ∀ t ∈ T, a < t → b ≤ t) : bend (base s T) a x b = 0 := by
  rw [bend_base]
  apply Finset.sum_eq_zero
  intro t m
  exact hinge_flat l r (or_iff_not_imp_left.mpr fun j => e t m (lt_of_not_ge j))

theorem base_convex (s T : Finset ℝ) : convexAt s (base s T) := by
  intro a _ x _ b _ l r
  rw [bend_base]
  exact Finset.sum_nonneg fun t _ => hinge_nonneg l r t
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def slide (f g : ℝ → ℝ) (e x : ℝ) := f x + e * g x

theorem slide_bend (f g : ℝ → ℝ) (e a x b : ℝ) :
    bend (slide f g e) a x b = bend f a x b + e * bend g a x b := by
  unfold bend slide
  ring

theorem near_lt {p q : ℝ} (h : p < q) (u v : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, p + e*u < q + e*v := by
  have m : ContinuousWithinAt (fun e : ℝ => p + e*u) (Ioi 0) 0 := by fun_prop
  have n : ContinuousWithinAt (fun e : ℝ => q + e*v) (Ioi 0) 0 := by fun_prop
  exact m.eventually_lt n (by simpa using h)

theorem bend_open {f : ℝ → ℝ} (h : 0 < bend f a x b) (g : ℝ → ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < bend (slide f g e) a x b := by
  filter_upwards [near_lt h 0 (bend g a x b)] with e t
  simpa [slide_bend] using t

def spike (F : Family I) (T : Finset ℝ) (i : I) (x : ℝ) :=
  if x ∈ T then Real.exp (F.f i x) else 0

omit [Fintype I] in
theorem spike_nonneg (F : Family I) (T : Finset ℝ) (i : I) (x : ℝ) :
    0 ≤ spike F T i x := by
  unfold spike
  split
  · exact (Real.exp_pos _).le
  exact le_rfl

theorem choose_profile (F : Family I) (s T : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, (∀ x ∈ s, slide (base s T) (spike F T i) δ x < 0) ∧
      convexAt s (slide (base s T) (spike F T i) δ) := by
  have n : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ s, slide (base s T) (spike F T i) δ x < 0 := by
    refine eventually_all.mpr fun i => s.eventually_all.mpr fun x hx => ?_
    filter_upwards [near_lt (base_neg hx T) (spike F T i x) 0] with e t
    simpa [slide] using t
  have b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, convexAt s (slide (base s T) (spike F T i) δ) := by
    refine eventually_all.mpr fun i => s.eventually_all.mpr fun a ha =>
      s.eventually_all.mpr fun x hx => s.eventually_all.mpr fun b hb => ?_
    by_cases k : a < x ∧ x < b
    · by_cases m : x ∈ T
      · filter_upwards [bend_open (base_kink s k.1 k.2 m) (spike F T i)] with _ t
        exact fun _ _ => t.le
      have p : 0 ≤ bend (spike F T i) a x b := by
        have z : spike F T i x = 0 := if_neg m
        unfold bend
        rw [z,mul_zero,sub_zero]
        exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr k.2.le) (spike_nonneg _ _ _ _))
          (mul_nonneg (sub_nonneg.mpr k.1.le) (spike_nonneg _ _ _ _))
      filter_upwards [self_mem_nhdsWithin] with e (t : 0 < e)
      intro l r
      rw [slide_bend]
      exact add_nonneg (base_convex s T _ ha _ hx _ hb l r) (mul_nonneg t.le p)
    exact Eventually.of_forall fun _ h l => (k ⟨h,l⟩).elim
  obtain ⟨δ,⟨h,e⟩,z⟩ := ((n.and b).and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from
    self_mem_nhdsWithin)).exists
  exact ⟨δ,z,fun i => ⟨h i,e i⟩⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def moveBy (F : Family I) (u K : I → ℝ → ℝ) (i : I) (x : ℝ) :=
  if F.f i x < u i x then K i x else 0

theorem middle_fixed {f g : ℝ → ℝ} (a₀ : f a ≤ g a) (b₀ : f b ≤ g b)
    (m : f x = g x) (l : a < x) (r : x < b)
    (h : 0 ≤ bend f a x b) (e : bend g a x b = 0) : f a = g a ∧ f b = g b := by
  unfold bend at h e
  rw [m] at h
  constructor
  · by_contra t
    have q := mul_lt_mul_of_pos_left (a₀.lt_of_ne t) (sub_pos.mpr r)
    have k := mul_le_mul_of_nonneg_left b₀ (sub_nonneg.mpr l.le)
    linarith only [q,k,h,e]
  · by_contra t
    have q := mul_lt_mul_of_pos_left (b₀.lt_of_ne t) (sub_pos.mpr l)
    have k := mul_le_mul_of_nonneg_left a₀ (sub_nonneg.mpr r.le)
    linarith only [q,k,h,e]

omit [Fintype I] in
theorem fixed_across (h : Allowed F s D u) (i : I)
    (l : a < x) (r : x < b) (ha : a ∈ F.dom i) (hb : b ∈ F.dom i)
    (e : bend (u i) a x b = 0) (m : F.f i x = u i x) :
    F.f i a = u i a ∧ F.f i b = u i b :=
  middle_fixed (h.ge _ _ ha) (h.ge _ _ hb) m l r (from_convex (F.cv i) ha hb l r) e

variable {K : I → ℝ → ℝ}

omit [Fintype I] in
theorem flat_shifts (h : Allowed F s D u) (i : I)
    (hn : ∀ y ∈ s, K i y < 0) (c : convexAt s (K i))
    (l : a < x) (r : x < b) (ha : F.atK s i a) (hx : F.atK s i x) (hb : F.atK s i b)
    (e : bend (u i) a x b = 0) : 0 ≤ bend (moveBy F u K i) a x b := by
  rcases (h.ge i x hx.2).eq_or_lt with z|z
  · obtain ⟨i₁,i₂⟩ := fixed_across h i l r ha.2 hb.2 e z
    simp [bend,moveBy,i₁,z,i₂]
  have lo (y) (sy : y ∈ s) : K i y ≤ moveBy F u K i y := by
    unfold moveBy
    split
    · exact le_rfl
    exact (hn y sy).le
  have m : moveBy F u K i x = K i x := if_pos z
  have b₀ := c _ ha.1 _ hx.1 _ hb.1 l r
  unfold bend at *
  rw [m]
  exact b₀.trans (sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left (lo a ha.1) (sub_nonneg.mpr r.le))
    (mul_le_mul_of_nonneg_left (lo b hb.1) (sub_nonneg.mpr l.le))) _)
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def dataConvex (F : Family I) (s : Finset ℝ) (v : I → ℝ → ℝ) :=
  ∀ i a x b, F.atK s i a → F.atK s i x → F.atK s i b →
    a < x → x < b → 0 ≤ bend (v i) a x b

variable {K : I → ℝ → ℝ}

theorem small_bends (h : Allowed F s D u)
    (kn : ∀ i, (∀ y ∈ s, K i y < 0) ∧ convexAt s (K i)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), dataConvex F s (fun i => slide (u i) (moveBy F u K i) e) := by
  have z : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s,
      0 < bend (u i) a x b → 0 < bend (slide (u i) (moveBy F u K i) e) a x b := by
    refine eventually_all.mpr fun i => s.eventually_all.mpr fun a _ =>
      s.eventually_all.mpr fun x _ => s.eventually_all.mpr fun b _ => ?_
    by_cases c : 0 < bend (u i) a x b
    · filter_upwards [bend_open c (moveBy F u K i)] with _ t
      exact fun _ => t
    exact Eventually.of_forall fun _ w => (c w).elim
  filter_upwards [z,self_mem_nhdsWithin] with e t (m : 0 < e)
  intro i a x b ha hx hb l r
  rcases (from_convex (h.cv i) ha.2 hb.2 l r).eq_or_lt with a₀|a₀
  · rw [slide_bend,←a₀,zero_add]
    exact mul_nonneg m.le (flat_shifts h i (kn i).1 (kn i).2 l r ha hx hb a₀.symm)
  exact (t i a ha.1 x hx.1 b hb.1 a₀).le

theorem small_motion (h : Allowed F s D u)
    (kn : ∀ i, ∀ y ∈ s, K i y < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ s, x ∈ F.dom i →
      F.f i x ≤ slide (u i) (moveBy F u K i) e x ∧
      slide (u i) (moveBy F u K i) e x ≤ u i x := by
  refine eventually_all.mpr fun i => s.eventually_all.mpr fun x hx => ?_
  by_cases k : F.f i x < u i x
  · filter_upwards [near_lt k 0 (K i x),self_mem_nhdsWithin] with e t (m : 0 < e)
    intro _
    have le := mul_neg_of_pos_of_neg m (kn i x hx)
    simp only [slide,moveBy,if_pos k]
    exact ⟨by simpa using t.le,le_of_lt (by linarith only [le])⟩
  exact Eventually.of_forall fun _ a => by simpa [slide,moveBy,k] using h.ge i x a

theorem distinct (u Z : I → ℝ → ℝ) (s : Finset ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, ∀ x ∈ s, u i x < u j x →
      slide (u i) (Z i) e x < slide (u j) (Z j) e x := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    s.eventually_all.mpr fun x _ => ?_
  by_cases t : u i x < u j x
  · filter_upwards [near_lt t (Z i x) (Z j x)] with _ m
    exact fun _ => m
  exact Eventually.of_forall fun _ m => (t m).elim
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

omit [Fintype I] in
/-- At a marked knot, the order within a previously tied group is fully restored. -/
theorem tie_rule (h : Allowed F s D u) {δ : ℝ} (d : 0 < δ)
    {K : I → ℝ → ℝ} (k : ∀ i, K i = slide (base s T) (spike F T i) δ)
    (kn : ∀ i, ∀ y ∈ s, K i y < 0)
    {i j : I} (hi : F.atK s i x) (hj : F.atK s j x) (v : u i x = u j x)
    (le : F.f i x ≤ F.f j x) :
    moveBy F u K i x ≤ moveBy F u K j x ∧
    (x ∈ T → F.f i x < F.f j x → moveBy F u K i x < moveBy F u K j x) := by
  rcases (h.ge j x hj.2).eq_or_lt with eq|r
  · rw [show moveBy F u K j x = 0 from if_neg eq.not_lt]
    rcases (h.ge i x hi.2).eq_or_lt with e|e
    · rw [show moveBy F u K i x = 0 from if_neg e.not_lt]
      exact ⟨le_rfl,fun _ z => (z.ne (e.trans (v.trans eq.symm))).elim⟩
    rw [show moveBy F u K i x = K i x from if_pos e]
    exact ⟨(kn _ _ hi.1).le,fun _ _ => kn _ _ hi.1⟩
  have a : F.f i x < u i x := (le.trans_lt r).trans_eq v.symm
  rw [show moveBy F u K i x = K i x from if_pos a,
    show moveBy F u K j x = K j x from if_pos r,k i,k j]
  by_cases t : x ∈ T
  · simp only [slide,spike,if_pos t]
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) d.le),
      fun _ l => add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr l) d)⟩
  simp [slide,spike,t]

structure Data (F : Family I) (s D T : Finset ℝ) (u w : I → ℝ → ℝ) : Prop where
  cv : dataConvex F s w
  box : ∀ i x, F.atK s i x → F.f i x ≤ w i x ∧ w i x ≤ u i x
  weak : ∀ i j x, F.atK s i x → F.atK s j x → F.f i x ≤ F.f j x → w i x ≤ w j x
  strict : ∀ i j x, F.atK s i x → F.atK s j x → x ∈ T → F.f i x < F.f j x → w i x < w j x
  flat : ∃ e : ℝ, ∀ i x, x ∈ s → x ∉ T →
    w i x = u i x + e * (if F.f i x < u i x then base s T x else 0)

theorem samples (h : Allowed F s D u) (T : Finset ℝ) :
    ∃ w, Data F s D T u w := by
  obtain ⟨δ,d,kn⟩ := choose_profile F s T
  let K := fun i => slide (base s T) (spike F T i) δ
  let Z := moveBy F u K
  have n : ∀ i, ∀ y ∈ s, K i y < 0 := fun i => (kn i).1
  obtain ⟨e,⟨⟨c,b⟩,t⟩,m⟩ := ((((small_bends (K := K) h kn).and (small_motion h n)).and
    (distinct u Z s)).and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin)).exists
  let w := fun i => slide (u i) (Z i) e
  refine ⟨w,c,fun i x a => b i x a.1 a.2,?_,?_,e,?_⟩
  · intro i j x a g l
    rcases (h.ord _ _ _ a g l).eq_or_lt with r|r
    · have p := (tie_rule h d (K := K) (fun _ => rfl) n a g r l).1
      exact add_le_add r.le (mul_le_mul_of_nonneg_left p m.le)
    exact (t i j x a.1 r).le
  · intro i j x a g q l
    rcases (h.ord _ _ _ a g l.le).eq_or_lt with r|r
    · have p := (tie_rule h d (K := K) (fun _ => rfl) n a g r l.le).2 q l
      exact add_lt_add_of_le_of_lt r.le (mul_lt_mul_of_pos_left p m)
    exact t i j x a.1 r
  intro i x _ h
  simp [w,slide,Z,moveBy,K,spike,h]
end Restore
end

#print axioms Restore.base_kink
#print axioms Restore.base_flat
#print axioms Restore.choose_profile
#print axioms Restore.flat_shifts
#print axioms Restore.tie_rule
#print axioms Restore.samples
