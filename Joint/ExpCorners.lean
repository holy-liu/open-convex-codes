import ExpRaise
import SweepLines

/-! # Removing all singleton knots without a regular exposing slope -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis
variable {I : Type} [Fintype I]

variable {F : Family I} {s r : Finset ℝ} {a b x y : ℝ}

theorem perturb (F : Family I) (s : Finset ℝ) (p : ℝ) :
    ∃ q, regular F s q ∧ ∀ i x j y, x ∈ s → y ∈ s →
      value F p i x < value F p j y → value F q i x < value F q j y := by
  have keep : ∀ᶠ q : ℝ in 𝓝[>] p, ∀ i j, ∀ x ∈ s, ∀ y ∈ s,
      value F p i x < value F p j y → value F q i x < value F q j y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      s.eventually_all.mpr fun x _ => s.eventually_all.mpr fun y _ => ?_
    by_cases e : value F p i x < value F p j y
    · have l : Continuous fun q => value F q i x := by unfold value; fun_prop
      have r : Continuous fun q => value F q j y := by unfold value; fun_prop
      exact ((l.continuousWithinAt).eventually_lt r.continuousWithinAt e).mono fun _ k _ => k
    exact Eventually.of_forall fun _ h => (e h).elim
  obtain ⟨q,k,h⟩ := (keep.and (show ∀ᶠ q : ℝ in 𝓝[>] p, p < q from self_mem_nhdsWithin)).exists
  refine ⟨q,?_,fun i x j y a b => k i j x a y b⟩
  intro i x j y u v n
  rcases lt_trichotomy (value F p i x) (value F p j y) with a|a|a
  · exact (k i j x u.1 y v.1 a).ne
  · intro e
    apply (mul_ne_zero (sub_ne_zero.mpr h.ne') (sub_ne_zero.mpr n))
    unfold value at e a
    linarith only [e,a]
  exact (k j i y v.1 x u.1 a).ne'

theorem straight (cr : corners F s ⊆ r) (rs : r ⊆ s)
    (i : I) (g : Gap r a b) (ha : a ∈ F.dom i) (hb : b ∈ F.dom i)
    (hx : x ∈ s) (ax : a ≤ x) (xb : x ≤ b) :
    chord (F.f i) a b x = F.f i x := by
  have ab := g.2.2.1
  rcases ax.eq_or_lt with e|l
  · rw [←e,chord_left _ ab]
  rcases xb.eq_or_lt with e|t
  · rw [e,chord_right _ ab]
  have v := (F.cv i).secant_mono_aux1 ha hb l t
  have pos := sub_pos.mpr ab
  apply le_antisymm _ ((le_div_iff₀ pos).mpr (by linarith only [v]))
  by_contra! bad
  have w := (lt_div_iff₀ pos).mp bad
  let p := (F.f i b - F.f i a)/(b-a)
  have pv : p * (b-a) = F.f i b - F.f i a := div_mul_cancel₀ _ pos.ne'
  have left : value F p i x < value F p i a := by
    apply lt_of_mul_lt_mul_left _ pos.le
    unfold value
    linarith only [w,congrArg (fun z => z*(x-a)) pv]
  have right : value F p i x < value F p i b := by unfold value at *; linarith only [left,pv]
  obtain ⟨q,reg,k⟩ := perturb F s p
  have xm : F.atK s i x := ⟨hx,ha.1.trans ax,xb.trans hb.2⟩
  obtain ⟨z,hz,m⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom i)) (value F q i)
    ⟨x,Finset.mem_filter.mpr xm⟩
  have zz : F.atK s i z := Finset.mem_filter.mp hz
  have zm := m x (Finset.mem_filter.mpr xm)
  have zr : z ∈ r := by
    apply cr
    refine Finset.mem_filter.mpr ⟨zz.1,i,q,i,reg,rfl,zz,?_⟩
    rintro _ (rfl : _ = i) y hy
    exact m y (Finset.mem_filter.mpr hy)
  have f := k _ _ _ _ hx (rs g.1) left
  have d := k _ _ _ _ hx (rs g.2.1) right
  rcases lt_trichotomy z a with e|e|e
  · exact no_between xm.2 zz.2 (zm.lt_of_ne (reg _ _ _ _ zz xm (e.trans l).ne)) f.le (.inr ⟨e,l⟩)
  · exact (zm.trans_lt f).ne (by rw [e])
  rcases (g.2.2.2 z zr e).eq_or_lt with e'|e'
  · exact (zm.trans_lt d).ne (by rw [e'])
  exact no_between xm.2 zz.2 (zm.lt_of_ne (reg _ _ _ _ zz xm (t.trans e').ne')) d.le (.inl ⟨t,e'⟩)
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis
variable {I : Type} [Fintype I]

theorem compress {F : Family I} {s r : Finset ℝ} (cr : corners F s ⊆ r) (rs : r ⊆ s)
    (i : I) (T : Strip) (hl : T.l = F.l i) (hr : T.r = F.r i)
    (u : T.l ∈ r) (v : T.r ∈ r) {x y : ℝ} (h : T.active x) :
    lower r T (F.f i) x y ↔ lower s T (F.f i) x y := by
  have cv : ConvexOn ℝ (Icc T.l T.r) (F.f i) := by rw [hl,hr]; exact F.cv i
  by_cases n : x ∈ r
  · rw [lower_at cv v n h,lower_at cv (rs v) (rs n) h]
  obtain ⟨a,b,g,l,t⟩ := neighbours u v h.1 h.2 n
  have j : T.l ≤ a := le_of_not_gt fun z => (h.1.trans t).not_ge (g.2.2.2 _ u z)
  have k := g.2.2.2 _ v (l.trans h.2)
  have ha : a ∈ F.dom i := by rw [Family.dom,←hl,←hr]; exact ⟨j,g.2.2.1.le.trans k⟩
  have hb : b ∈ F.dom i := by rw [Family.dom,←hl,←hr]; exact ⟨j.trans g.2.2.1.le,k⟩
  rw [lower_between cv g j k l t]
  by_cases m : x ∈ s
  · rw [lower_at cv (rs v) m h,straight cr rs i g ha hb m l.le t.le]
  obtain ⟨c,d,e,p,q⟩ := neighbours (rs u) (rs v) h.1 h.2 m
  have ac : a ≤ c := le_of_not_gt fun z => (l.trans q).not_ge (e.2.2.2 _ (rs g.1) z)
  have db := e.2.2.2 _ (rs g.2.1) (p.trans t)
  rw [lower_between cv e (j.trans ac) (db.trans k) p q,←affine_chord _ g.2.2.1 p q,
    straight cr rs i g ha hb e.1 ac (p.trans t).le,
    straight cr rs i g ha hb e.2.1 (l.trans q).le db]
  rfl
end ExpSweep
end
#print axioms ExpSweep.straight
#print axioms ExpSweep.compress

/-! # Transferring cuts and protecting pairwise comparisons -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type} [Fintype I]

variable {J : I → Prop} {f g u v : I → ℝ}

theorem drop_cut (y : ℝ) (sh : ∀ i, J i → g i ≤ v i)
    (ord : ∀ i j, J i → J j → f i ≤ f j → u i ≤ u j)
    (cross : ∀ i j, J i → J j → f i + g j < 0 → u i + v j < 0)
    (b : ∃ j, J j ∧ y ≤ u j ∧ f j < y) :
    ∃ z, ∀ i, J i → (u i < y ↔ f i < z) ∧ (v i < -y ↔ g i < -z) := by
  obtain ⟨j,k,a,e⟩ := b
  obtain ⟨l,m,r⟩ := Finset.exists_min_image (Finset.univ.filter fun i => J i ∧ y ≤ u i)
    f ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩⟩
  obtain ⟨_,d,t⟩ := Finset.mem_filter.mp m
  have h := (r j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩)).trans_lt e
  refine ⟨f l,fun i p => ⟨⟨fun w => lt_of_not_ge fun n =>
    w.not_ge (t.trans (ord _ _ d p n)),fun z => lt_of_not_ge fun n =>
    z.not_ge (r i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,n⟩))⟩,?_,?_⟩⟩
  · exact fun w => ((sh i p).trans_lt w).trans (neg_lt_neg h)
  intro w
  have o := cross _ _ d p (by linarith only [w])
  linarith only [o,t]

theorem cut (y : ℝ) (lo : ∀ i, J i → f i ≤ u i) (hi : ∀ i, J i → g i ≤ v i)
    (a : ∀ i j, J i → J j → f i ≤ f j → u i ≤ u j)
    (b : ∀ i j, J i → J j → g i ≤ g j → v i ≤ v j)
    (cross : ∀ i j, J i → J j → f i + g j < 0 → u i + v j < 0) :
    ∃ z, ∀ i, J i → (u i < y ↔ f i < z) ∧ (v i < -y ↔ g i < -z) := by
  by_cases m : ∃ i, J i ∧ y ≤ u i ∧ f i < y
  · exact drop_cut y hi a cross m
  by_cases n : ∃ i, J i ∧ -y ≤ v i ∧ g i < -y
  · obtain ⟨z,t⟩ := drop_cut (-y) lo b (fun i j c d h => by
      rw [add_comm]; exact cross j i d c ((add_comm _ _).trans_lt h)) n
    refine ⟨-z,fun i c => ?_⟩
    simpa only [neg_neg,and_comm] using t i c
  exact ⟨y,fun i c => ⟨⟨fun h => (lo i c).trans_lt h,fun h => lt_of_not_ge fun w =>
    m ⟨i,c,w,h⟩⟩,⟨fun h => (hi i c).trans_lt h,fun h => lt_of_not_ge fun w =>
    n ⟨i,c,w,h⟩⟩⟩⟩
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep

theorem brackets {B : Type} [Fintype B] (s : Finset ℝ) (p : B → ℝ → Prop) :
    ∃ d : Finset ℝ, d ⊆ s ∧ d.card ≤ 2 * Fintype.card B ∧
      ∀ i, ∀ x ∈ s, p i x → ∃ a ∈ d, ∃ b ∈ d, a ≤ x ∧ x ≤ b ∧ p i a ∧ p i b := by
  have pair (i) : ∃ u : Finset ℝ, u ⊆ s ∧ u.card ≤ 2 ∧
      ∀ x ∈ s, p i x → ∃ a ∈ u, ∃ b ∈ u, a ≤ x ∧ x ≤ b ∧ p i a ∧ p i b := by
    let t := s.filter (p i)
    by_cases ne : t.Nonempty
    · obtain ⟨a,l,k⟩ := Finset.exists_min_image t id ne
      obtain ⟨b,r,m⟩ := Finset.exists_max_image t id ne
      obtain ⟨u,v⟩ := Finset.mem_filter.mp l
      obtain ⟨y,z⟩ := Finset.mem_filter.mp r
      refine ⟨{a,b},by simp [Finset.insert_subset_iff,u,y],(Finset.card_insert_le _ _).trans (by simp),?_⟩
      intro x w h
      have e : x ∈ t := Finset.mem_filter.mpr ⟨w,h⟩
      exact ⟨a,by simp,b,by simp,k x e,m x e,v,z⟩
    exact ⟨∅,by simp,by simp,fun x w h =>
      (ne ⟨x,Finset.mem_filter.mpr ⟨w,h⟩⟩).elim⟩
  choose u h k w using pair
  refine ⟨Finset.univ.biUnion u,Finset.biUnion_subset.mpr (fun i _ => h i),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ => k i)).trans
      (by simp [mul_comm]))
  intro i x a b
  obtain ⟨l,m,r,t,o⟩ := w i x a b
  exact ⟨l,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩,
    r,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,t⟩,o⟩

def signTest (strict : Bool) (z : ℝ) := if strict then z < 0 else z ≤ 0

theorem below {a b x : ℝ} {W : Set ℝ} {f : ℝ → ℝ} {w : Bool}
    (cv : ConvexOn ℝ W f) (ha : a ∈ W) (hb : b ∈ W)
    (ax : a ≤ x) (xb : x ≤ b) (sa : signTest w (f a)) (sb : signTest w (f b)) :
    signTest w (f x) := by
  have t := cv.le_on_segment ha hb (show x ∈ segment ℝ a b by
    rw [segment_eq_Icc (ax.trans xb)]; exact ⟨ax,xb⟩)
  cases w
  · exact t.trans (max_le sa sb)
  exact t.trans_lt (max_lt sa sb)
end ExpSweep
end
#print axioms ExpSweep.cut
#print axioms ExpSweep.brackets
