import OutletStart

/-! # A common convex profile with a local correction at the witnesses -/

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
open Restore
variable {f g : ℝ → ℝ} {δ ε : ℝ}

def linearBetween (s : Finset ℝ) (f : ℝ → ℝ) :=
  ∀ a b, Gap s a b → ∀ x ∈ Ioo a b, chord f a b x = f x

theorem sample_line (cv : convexAt s f) (g : Gap s a b) (z : ℝ)
    (hz : z ∈ s) : chord f a b z ≤ f z := by
  have ha := g.1
  have hb := g.2.1
  have k := g.2.2.1
  rcases lt_trichotomy z a with l|l|l
  · have t := cv z hz a ha b hb l k
    unfold bend at t
    apply (div_le_iff₀ (sub_pos.mpr k)).mpr
    linarith only [t]
  · rw [l,chord_left _ k]
  rcases (g.2.2.2 _ hz l).eq_or_lt with r|r
  · rw [←r,chord_right _ k]
  have t := cv a ha b hb z hz k r
  unfold bend at t
  apply (div_le_iff₀ (sub_pos.mpr k)).mpr
  linarith only [t]

theorem line_envelope (ne : s.Nonempty) (cv : convexAt s f)
    (M : Finset (ℝ × ℝ)) :
    ∃ w, ConvexOn ℝ univ w ∧ Continuous w ∧ (∀ x ∈ s, w x ≤ f x) ∧
      ∀ a b, (a,b) ∈ M → Gap s a b → ∀ x, chord f a b x ≤ w x := by
  induction M using Finset.induction_on with
  | empty =>
    obtain ⟨x,_,z⟩ := Finset.exists_min_image s f ne
    exact ⟨fun _ => f x,convexOn_const _ convex_univ,continuous_const,z,
      fun _ _ t => (Finset.notMem_empty _ t).elim⟩
  | @insert k M _ ih =>
    obtain ⟨w,c,t,h,l⟩ := ih
    by_cases z : Gap s k.1 k.2
    · have cc : Continuous (chord f k.1 k.2) := by unfold chord mix; fun_prop
      refine ⟨w ⊔ chord f k.1 k.2,c.sup (chord_convex _ _ _ convex_univ),
        t.sup cc,fun y m => max_le (h y m) (sample_line cv z y m),?_⟩
      intro a b m p y
      rcases Finset.mem_insert.mp m with rfl|e
      · exact le_max_right _ _
      exact (l _ _ e p y).trans (le_max_left _ _)
    refine ⟨w,c,t,h,?_⟩
    intro a b m p
    rcases Finset.mem_insert.mp m with rfl|e
    · exact (z p).elim
    exact l _ _ e p


theorem convex_chord {S : Set ℝ} (h : ConvexOn ℝ S f) (l : a ∈ S)
    (r : b ∈ S) (k : x ∈ Ioo a b) : f x ≤ chord f a b x := by
  apply (le_div_iff₀ (sub_pos.mpr (k.1.trans k.2))).mpr
  rw [mul_comm]
  exact h.secant_mono_aux1 l r k.1 k.2

theorem interpolate_data (ne : s.Nonempty) (cv : convexAt s f) :
    ∃ w, ConvexOn ℝ univ w ∧ Continuous w ∧ (∀ x ∈ s, w x = f x) ∧
      linearBetween s w := by
  by_cases simple : ∀ a ∈ s, ∀ b ∈ s, a = b
  · obtain ⟨x,e⟩ := ne
    refine ⟨fun _ => f x, convexOn_const _ convex_univ,continuous_const,
      fun y m => congrArg f (simple x e y m),?_⟩
    exact fun a b g => (g.2.2.1.ne (simple _ g.1 _ g.2.1)).elim
  obtain ⟨w,c,t,r,h⟩ := line_envelope ne cv (gaps s)
  have z (a b) (g : Gap s a b) : ∀ x, chord f a b x ≤ w x :=
    h _ _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨g.1,g.2.1⟩,g⟩) g
  have m : ∀ x ∈ s, w x = f x := by
    intro x v
    apply (r x v).antisymm
    by_cases l : ∃ a ∈ s, a < x
    · obtain ⟨a,d,j⟩ := l
      obtain ⟨y,g,_⟩ := prev_gap v d j
      exact (chord_right _ g.2.2.1).symm.le.trans (z _ _ g x)
    by_cases b : ∃ b ∈ s, x < b
    · obtain ⟨a,d,j⟩ := b
      obtain ⟨y,g,_⟩ := next_gap v d j
      exact (chord_left _ g.2.2.1).symm.le.trans (z _ _ g x)
    exfalso
    apply simple
    have t (a) (h : a ∈ s) : a = x := le_antisymm
      (le_of_not_gt fun u => b ⟨a,h,u⟩) (le_of_not_gt fun u => l ⟨a,h,u⟩)
    exact fun a i b j => (t a i).trans (t b j).symm
  refine ⟨w,c,t,m,?_⟩
  intro a b g x k
  apply le_antisymm _ (convex_chord c (mem_univ _) (mem_univ _) k)
  unfold chord
  rw [m _ g.1,m _ g.2.1]
  exact z _ _ g x


structure Profile (F : Family I) (T R : Finset ℝ) (K : I → ℝ → ℝ) : Prop where
  cv : ∀ i, ConvexOn ℝ univ (K i)
  ct : ∀ i, Continuous (K i)
  neg : ∀ i, ∀ x ∈ R, K i x < 0
  linear : ∀ i, linearBetween R (K i)
  away : ∀ i j, ∀ x ∈ R, x ∉ T → K i x = K j x
  code : ∀ i j, ∀ x ∈ T, F.f i x < F.f j x ↔ K i x < K j x

theorem profiles (F : Family I) (tr : T ⊆ R) (ne : R.Nonempty) :
    ∃ K, Profile F T R K := by
  obtain ⟨δ,d,p⟩ := choose_profile F R T
  choose K a b h z using fun i => interpolate_data ne (p i).2
  refine ⟨K,a,b,fun i x m => (h i x m).trans_lt ((p i).1 _ m),z,?_,?_⟩
  · intro i j x m n
    rw [h i x m,h j x m]
    simp [Restore.slide,spike,n]
  intro i j x m
  rw [h i x (tr m),h j x (tr m)]
  simp [Restore.slide,spike,m,mul_lt_mul_iff_right₀ d]

variable {K : I → ℝ → ℝ}

omit [Fintype I] in
theorem Profile.negative (k : Profile F T R K) (e : endsIn F R) (m : x ∈ F.dom i) :
    K i x < 0 :=
  below (w := true) (k.cv i) (mem_univ _) (mem_univ _) m.1 m.2
    (k.neg i _ (e i).1) (k.neg i _ (e i).2)

omit [Fintype I] in
theorem Profile.weak (k : Profile F T R K) (m : x ∈ R)
    (le : F.f i x ≤ F.f j x) : K i x ≤ K j x := by
  by_cases h : x ∈ T
  · exact le_of_not_gt fun l => le.not_gt ((k.code j i x h).mpr l)
  exact (k.away i j _ m h).le
end Outlet
end

#print axioms Outlet.interpolate_data
#print axioms Outlet.profiles
#print axioms Outlet.Profile.negative
