import SweepOrder

/-! # One system of strict linear inequalities for the entire sweep -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {r : Finset ℝ} {s : Strip} {a b x y : ℝ} {f : ℝ → ℝ}

def chord (f : ℝ → ℝ) (a b x : ℝ) := mix a b x (f a) (f b)

theorem chord_left (f : ℝ → ℝ) (l : a < b) : chord f a b a = f a := by
  unfold chord mix
  field_simp [sub_ne_zero.mpr l.ne']
  ring

theorem chord_right (f : ℝ → ℝ) (l : a < b) : chord f a b b = f b := by
  unfold chord mix
  field_simp [sub_ne_zero.mpr l.ne']
  ring

theorem affine_chord (f : ℝ → ℝ) {c d : ℝ} (u : c < d) (l : a < x) (t : x < b) :
    mix a b x (chord f c d a) (chord f c d b) = chord f c d x := by
  unfold chord mix
  have v := l.trans t
  field_simp [sub_ne_zero.mpr v.ne',sub_ne_zero.mpr u.ne']
  ring

theorem outside_bound (h : ConvexOn ℝ (Icc s.l s.r) f)
    (e : Gap r a b) (i : s.l ≤ a) (j : b ≤ s.r)
    (p : x ∈ r) (q : x ∈ Icc s.l s.r) : chord f a b x ≤ f x := by
  have z := e.2.2.1
  rcases lt_trichotomy x a with l|l|l
  · have t := h.secant_mono_aux1 q ⟨i.trans z.le,j⟩ l z
    apply (div_le_iff₀ (sub_pos.mpr z)).mpr
    linarith only [t]
  · rw [l,chord_left _ z]
  rcases (e.2.2.2 x p l).eq_or_lt with m|m
  · rw [← m,chord_right _ z]
  have t := h.secant_mono_aux1 ⟨i,z.le.trans j⟩ q z m
  apply (div_le_iff₀ (sub_pos.mpr z)).mpr
  linarith only [t]

def lower (r : Finset ℝ) (s : Strip) (f : ℝ → ℝ) (x y : ℝ) :=
  ∀ a b, Gap r a b → s.l ≤ a → b ≤ s.r → chord f a b x < y

def polygon (r : Finset ℝ) (s : Strip) (x y : ℝ) :=
  s.active x ∧ lower r s s.f x y ∧ lower r s s.g x (-y)

theorem lower_at (h : ConvexOn ℝ (Icc s.l s.r) f) (k : s.r ∈ r)
    (p : x ∈ r) (q : s.active x) :
    lower r s f x y ↔ f x < y := by
  constructor
  · intro t
    obtain ⟨b,u,m⟩ := Finset.exists_min_image (r.filter (x < ·)) id
      ⟨s.r,Finset.mem_filter.mpr ⟨k,q.2⟩⟩
    obtain ⟨v,l⟩ := Finset.mem_filter.mp u
    have j : Gap r x b :=
      ⟨p,v,l,fun z w o => m z (Finset.mem_filter.mpr ⟨w,o⟩)⟩
    simpa only [chord_left _ l] using t x b j q.1.le (m _ (Finset.mem_filter.mpr ⟨k,q.2⟩))
  exact fun t _ _ e i j => (outside_bound h e i j p ⟨q.1.le,q.2.le⟩).trans_lt t

theorem knot (k : s.r ∈ r) (p : x ∈ r) :
    polygon r s x y ↔ s.inside x y := by
  unfold polygon Strip.inside
  exact and_congr_right fun q => and_congr (lower_at s.fg k p q)
    ((lower_at s.gg k p q).trans (by constructor <;> intro t <;> linarith))

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {r : Finset ℝ} {s : Strip} {a b x y : ℝ} {f : ℝ → ℝ}

theorem lower_between (h : ConvexOn ℝ (Icc s.l s.r) f)
    (e : Gap r a b) (i : s.l ≤ a) (j : b ≤ s.r) (l : a < x) (t : x < b) :
    lower r s f x y ↔ chord f a b x < y := by
  refine ⟨fun p => p a b e i j,?_⟩
  intro k c d g m n
  have z := l.trans t
  have u := outside_bound h g m n e.1 ⟨i,z.le.trans j⟩
  have v := outside_bound h g m n e.2.1 ⟨i.trans z.le,j⟩
  rw [← affine_chord f g.2.2.1 l t]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr t.le))
      (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr l.le))) (sub_nonneg.mpr z.le)) k

theorem within_gap (e : Gap r a b) (l : a < x) (t : x < b) (u : s.l ∈ r) (v : s.r ∈ r) :
    s.active x ↔ s.l < b ∧ a < s.r := by
  refine ⟨fun h => ⟨h.1.trans t,l.trans h.2⟩,fun h => ?_⟩
  exact ⟨(le_of_not_gt fun z => h.1.not_ge (e.2.2.2 _ u z)).trans_lt l,
    t.trans_le (e.2.2.2 _ v h.2)⟩

theorem polygon_between {n : ℕ} (P : Fin n → Strip) (i : Fin n)
    (e : Gap r a b) (l : a < x) (t : x < b) (u : (P i).l ∈ r) (v : (P i).r ∈ r) :
    polygon r (P i) x y ↔ Between P a b x y i := by
  unfold polygon Between
  rw [within_gap e l t u v]
  apply and_congr_right
  intro m
  have j : (P i).l ≤ a := le_of_not_gt fun z => m.1.not_ge (e.2.2.2 _ u z)
  have k := e.2.2.2 _ v m.2
  rw [lower_between (P i).fg e j k l t,lower_between (P i).gg e j k l t]
  have g : levels P a b x (i,true) = -chord (P i).g a b x := by
    change mix a b x (-(P i).g a) (-(P i).g b) = _
    unfold chord mix
    ring
  rw [g]
  exact and_congr Iff.rfl (by constructor <;> intro t <;> linarith)

theorem projected {n : ℕ} (P : Fin n → Strip)
    (u : ∀ i, (P i).l ∈ r) (v : ∀ i, (P i).r ∈ r)
    {s : Finset ℝ} (h : ∀ a b, Gap r a b → edge P s a b)
    (x y : ℝ) : ∃ z w, ∀ i, polygon r (P i) x y ↔ (P i).inside z w := by
  by_cases k : x ∈ r
  · exact ⟨x,y,fun i => knot (v i) k⟩
  by_cases p : ∃ i, (P i).active x
  · obtain ⟨i,t⟩ := p
    obtain ⟨a,b,g,l,j⟩ := neighbours (u i) (v i) t.1 t.2 k
    obtain ⟨z,w,c⟩ := match_slice l j y (h a b g)
    exact ⟨z,w,fun i => (polygon_between P i g l j (u i) (v i)).trans (c i)⟩
  exact ⟨x,y,fun i => iff_of_false (fun a => p ⟨i,a.1⟩) (fun a => p ⟨i,a.1⟩)⟩

end SweepAxis
end
#print axioms SweepAxis.knot
#print axioms SweepAxis.projected

open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

/-- A Boolean for the two vertical cuts and one Boolean per knot
for the two families of secants. Unused positions give 0 < 1. -/
structure Wall where
  a : ℝ
  b : ℝ
  c : ℝ

def Wall.ok (w : Wall) (x y : ℝ) := w.a * x + w.b * y < w.c
def blank : Wall := ⟨0,0,1⟩

theorem blank_ok (x y : ℝ) : blank.ok x y := by simp [blank,Wall.ok]

def line (f : ℝ → ℝ) (a b : ℝ) (side : Bool) : Wall :=
  ⟨f b - f a,if side then b-a else a-b,a*f b - b*f a⟩

theorem line_test (f : ℝ → ℝ) {a b : ℝ} (z : a < b) (x y : ℝ) (side : Bool) :
    (line f a b side).ok x y ↔ chord f a b x < (if side then -y else y) := by
  unfold chord mix
  rw [div_lt_iff₀ (sub_pos.mpr z)]
  cases side <;> simp only [Wall.ok,line,if_true,Bool.false_eq_true,if_false] <;>
    constructor <;> intro t <;> linarith only [t]

def wallAt (r : Finset ℝ) (s : Strip) (f : ℝ → ℝ) (side : Bool) (a : ℝ) : Wall :=
  if h : ∃ b, Gap r a b ∧ s.l ≤ a ∧ b ≤ s.r then line f a h.choose side else blank

theorem wallAt_test (r : Finset ℝ) (s : Strip) (f : ℝ → ℝ) (side : Bool) (x y : ℝ) :
    (∀ a : r, (wallAt r s f side a.val).ok x y) ↔
      lower r s f x (if side then -y else y) := by
  constructor
  · intro h a b e i j
    have t := h ⟨a,e.1⟩
    have k : ∃ d, Gap r a d ∧ s.l ≤ a ∧ d ≤ s.r := ⟨b,e,i,j⟩
    have m := k.choose_spec.1
    have z : k.choose = b := le_antisymm (m.2.2.2 _ e.2.1 e.2.2.1) (e.2.2.2 _ m.2.1 m.2.2.1)
    change (wallAt r s f side a).ok x y at t
    rw [wallAt,dif_pos k,z] at t
    exact (line_test _ e.2.2.1 x y side).mp t
  intro h a
  unfold wallAt
  split
  · rename_i k
    obtain ⟨e,i,j⟩ := k.choose_spec
    exact (line_test _ e.2.2.1 _ _ _).mpr (h _ _ e i j)
  exact blank_ok _ _

abbrev Index (r : Finset ℝ) := Bool ⊕ (Bool × r)

def wall (r : Finset ℝ) (s : Strip) : Index r → Wall
  | .inl false => ⟨-1,0,-s.l⟩
  | .inl true => ⟨1,0,s.r⟩
  | .inr (false,a) => wallAt r s s.f false a.val
  | .inr (true,a) => wallAt r s s.g true a.val

theorem walls (r : Finset ℝ) (s : Strip) (x y : ℝ) :
    (∀ i, (wall r s i).ok x y) ↔ polygon r s x y := by
  have a := wallAt_test r s s.f false x y
  have b := wallAt_test r s s.g true x y
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,a.mp (fun i => h (.inr (false,i))),b.mp (fun i => h (.inr (true,i)))⟩
    · simpa [wall,Wall.ok] using h (.inl false)
    simpa [wall,Wall.ok] using h (.inl true)
  rintro ⟨⟨l,u⟩,p,q⟩ (i|⟨i,j⟩)
  · cases i
    · simpa [wall,Wall.ok] using l
    simpa [wall,Wall.ok] using u
  cases i
  · exact a.mpr p j
  exact b.mpr q j

end SweepAxis
end
#print axioms SweepAxis.walls
