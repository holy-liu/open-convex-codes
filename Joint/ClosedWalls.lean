import ClosedAxis

/-! # Closed polygons presented by weak half-planes -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}

variable {S : Strip} {f : ℝ → ℝ}

def floorAt (s : Finset ℝ) (S : Strip) (f : ℝ → ℝ) (x y : ℝ) :=
  (S.l = S.r → f S.l ≤ y) ∧ ∀ a b, Gap s a b → S.l ≤ a → b ≤ S.r → chord f a b x ≤ y

def poly (s : Finset ℝ) (S : Strip) (x y : ℝ) :=
  x ∈ Icc S.l S.r ∧ floorAt s S S.f x y ∧ floorAt s S S.g x (-y)

theorem at_sample (cv : ConvexOn ℝ (Icc S.l S.r) f) (L : S.l ∈ s) (R : S.r ∈ s)
    (t : x ∈ s) (h : x ∈ Icc S.l S.r) : floorAt s S f x y ↔ f x ≤ y := by
  constructor
  · rintro ⟨e,m⟩
    rcases h.2.eq_or_lt with k|k
    · rcases h.1.eq_or_lt with u|u
      · rw [←u]
        exact e (u.trans k)
      obtain ⟨a,b,d⟩ := Finset.exists_max_image (s.filter (· < x)) id
        ⟨S.l,Finset.mem_filter.mpr ⟨L,u⟩⟩
      obtain ⟨w,l⟩ := Finset.mem_filter.mp b
      have g : Gap s a x := ⟨w,t,l,fun z v i => le_of_not_gt fun r =>
        i.not_ge (d _ (Finset.mem_filter.mpr ⟨v,r⟩))⟩
      simpa only [chord_right _ l] using
        m a x g (d S.l (Finset.mem_filter.mpr ⟨L,u⟩)) h.2
    obtain ⟨b,u,d⟩ := Finset.exists_min_image (s.filter (x < ·)) id
      ⟨S.r,Finset.mem_filter.mpr ⟨R,k⟩⟩
    obtain ⟨v,l⟩ := Finset.mem_filter.mp u
    have g : Gap s x b := ⟨t,v,l,fun z w o => d z (Finset.mem_filter.mpr ⟨w,o⟩)⟩
    simpa only [chord_left _ l] using m x b g h.1 (d _ (Finset.mem_filter.mpr ⟨R,k⟩))
  intro e
  refine ⟨fun k => ?_,fun _ _ g i j => (outside_bound cv g i j t h).trans e⟩
  rwa [le_antisymm h.1 (h.2.trans_eq k.symm)]

theorem sample (L : S.l ∈ s) (R : S.r ∈ s) (t : x ∈ s) :
    poly s S x y ↔ inside S x y :=
  and_congr_right fun h => and_congr (at_sample S.fg L R t h) (at_sample S.gg L R t h)

theorem active_test (h : S.active x) :
    floorAt s S f x y ↔ ∀ z, y < z → lower s S f x z := by
  constructor
  · exact fun m _ l a b g i j => (m.2 a b g i j).trans_lt l
  intro t
  refine ⟨fun k => ((h.1.trans h.2).ne k).elim,fun a b g i j => le_of_not_gt fun e => ?_⟩
  exact (lt_irrefl _ (t _ e a b g i j))

theorem inside_floor (cv : ConvexOn ℝ (Icc S.l S.r) f)
    (g : Gap s a b) (i : S.l ≤ a) (j : b ≤ S.r) (l : a < x) (t : x < b) :
    floorAt s S f x y ↔ chord f a b x ≤ y := by
  refine ⟨fun h => h.2 _ _ g i j,fun h => (active_test ⟨i.trans_lt l,t.trans_le j⟩).mpr ?_⟩
  exact fun z k => (lower_between cv g i j l t).mpr (h.trans_lt k)

theorem shrink (L : S.l ∈ s) (R : S.r ∈ s) (m : poly s S x y) : inside S x y := by
  by_cases p : x ∈ s
  · exact (sample L R p).mp m
  have h : S.active x := ⟨lt_of_le_of_ne m.1.1 (by rintro rfl; contradiction),
    lt_of_le_of_ne m.1.2 (by rintro rfl; contradiction)⟩
  obtain ⟨a,b,g,l,t⟩ := neighbours L R h.1 h.2 p
  have i : S.l ≤ a := le_of_not_gt fun q => (h.1.trans t).not_ge (g.2.2.2 _ L q)
  have j := g.2.2.2 _ R (l.trans h.2)
  have le {f} (cv : ConvexOn ℝ (Icc S.l S.r) f) : f x ≤ chord f a b x := by
    have d := cv.secant_mono_aux1 ⟨i,g.2.2.1.le.trans j⟩ ⟨i.trans g.2.2.1.le,j⟩ l t
    exact (le_div_iff₀ (sub_pos.mpr g.2.2.1)).mpr (by linarith only [d])
  exact ⟨m.1,(le S.fg).trans (m.2.1.2 _ _ g i j),(le S.gg).trans (m.2.2.2 _ _ g i j)⟩
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}

def holds (w : Wall) (x y : ℝ) := w.a*x + w.b*y ≤ w.c

def region (H : Finset Wall) : Set Pt := {z | ∀ w ∈ H, holds w (X z) (Y z)}

theorem line_le (f : ℝ → ℝ) {a b : ℝ} (z : a < b) (x y : ℝ) (side : Bool) :
    holds (line f a b side) x y ↔ chord f a b x ≤ (if side then -y else y) := by
  unfold chord mix
  rw [div_le_iff₀ (sub_pos.mpr z)]
  cases side <;> simp only [holds,line,if_true,Bool.false_eq_true,if_false] <;>
    constructor <;> intro t <;> linarith only [t]

theorem side_le (r : Finset ℝ) (s : Strip) (f : ℝ → ℝ) (side : Bool) (x y : ℝ) :
    (∀ a : r, holds (wallAt r s f side a.val) x y) ↔
      (∀ a b, Gap r a b → s.l ≤ a → b ≤ s.r → chord f a b x ≤ (if side then -y else y)) := by
  constructor
  · intro h a b e i j
    have t := h ⟨a,e.1⟩
    have k : ∃ d, Gap r a d ∧ s.l ≤ a ∧ d ≤ s.r := ⟨b,e,i,j⟩
    have m := k.choose_spec.1
    have z : k.choose = b := le_antisymm (m.2.2.2 _ e.2.1 e.2.2.1) (e.2.2.2 _ m.2.1 m.2.2.1)
    change holds (wallAt r s f side a) x y at t
    rw [wallAt,dif_pos k,z] at t
    exact (line_le _ e.2.2.1 x y side).mp t
  intro h a
  unfold wallAt
  split
  · rename_i k
    obtain ⟨e,i,j⟩ := k.choose_spec
    exact (line_le _ e.2.2.1 _ _ _).mpr (h _ _ e i j)
  exact (blank_ok _ _).le


def extra (S : Strip) (u : Bool) : Wall :=
  if S.l = S.r then
    if u then ⟨0,1,-S.g S.l⟩ else ⟨0,-1,-S.f S.l⟩
  else blank

def boundary (s : Finset ℝ) (S : Strip) : Finset Wall :=
  Finset.univ.image (Sum.elim (wall s S) (extra S))

theorem size (s : Finset ℝ) (S : Strip) : (boundary s S).card ≤ 4+2*s.card :=
  Finset.card_image_le.trans (by simp [Index]; omega)

theorem represent (s : Finset ℝ) (S : Strip) (z : Pt) :
    z ∈ region (boundary s S) ↔ poly s S (X z) (Y z) := by
  let x := X z
  let y := Y z
  have m : z ∈ region (boundary s S) ↔
      (∀ i, holds (wall s S i) x y) ∧ (∀ u, holds (extra S u) x y) := by
    refine ⟨fun h => ⟨fun i => h _ (Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩),
      fun u => h _ (Finset.mem_image.mpr ⟨.inr u,Finset.mem_univ _,rfl⟩)⟩,?_⟩
    rintro ⟨h,k⟩ w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact Sum.rec (motive := fun i => holds (Sum.elim (wall s S) (extra S) i) x y) h k i
  rw [m]
  have a := side_le s S S.f false x y
  have b := side_le s S S.g true x y
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨?_,?_⟩,⟨?_,a.mp (fun i => h (.inr (false,i)))⟩,?_,b.mp (fun i => h (.inr (true,i)))⟩
    · simpa [wall,holds,x] using h (.inl false)
    · simpa [wall,holds,x] using h (.inl true)
    · intro e
      simpa [extra,e,holds,y] using k false
    intro e
    have d := k true
    simp only [extra,if_pos e,if_true,holds,zero_mul,one_mul,zero_add,y] at d
    linarith only [d]
  rintro ⟨⟨l,r⟩,⟨f,p⟩,g,q⟩
  constructor
  · rintro (i|⟨i,j⟩)
    · cases i <;> simp [wall,holds,x,l,r]
    cases i
    · exact a.mpr p j
    exact b.mpr q j
  intro u
  by_cases e : S.l = S.r
  · cases u <;> simp only [extra,if_pos e,if_true,Bool.false_eq_true,if_false,holds,y] <;>
      linarith only [f e,g e]
  rw [extra,if_neg e]
  exact (blank_ok _ _).le
end CompactSweep
end
#print axioms CompactSweep.shrink
#print axioms CompactSweep.represent
