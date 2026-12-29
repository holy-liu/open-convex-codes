import Locality

/-! # Simultaneous locality for all four projections and all input slots -/
open Filter GridCode GridCode.Board GridCode.Model GridCode.Pen LocalReadout Set
open scoped Classical
noncomputable section
namespace CrossReadout

/-- A point is captured as soon as one of its four projections lies
in the indicated rectangle. The other projections need not be bounded. -/
def Box (n : ℕ) (p : Space) : Prop :=
  ∃ i : Shift, 0 < i.ww p ∧ i.ww p ≤ 2 * i.xx p ∧
    i.xx p ≤ (n:ℝ) * i.ww p ∧ i.yy p ≤ (n:ℝ) * i.ww p

theorem grows {m n : ℕ} (h : m ≤ n) {p : Space} (b : Box m p) : Box n p := by
  obtain ⟨i,w,x,a,c⟩ := b
  have l := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast h) w.le
  exact ⟨i,w,x,a.trans l,c.trans l⟩

/-- Comparisons involving the weight shift require controlling a ratio,
not the absolute coordinates in the second projection. -/
theorem cross {p : Space} {n : ℕ} (b : Box n p) (j : Shift)
    (w : 0 < j.ww p) (x : 0 < j.xx p) :
    j.xx p ≤ (n:ℝ) * j.ww p ∨
    j.yy p ≤ (2*((n:ℝ)+1)) * (j.xx p + j.ww p) := by
  obtain ⟨i,h,a,r,s⟩ := b
  have z := Nat.cast_nonneg (α := ℝ) n
  have u := mul_nonneg z x.le
  have v := mul_nonneg z w.le
  have q := mul_le_mul_of_nonneg_left a z
  have t := mul_nonneg z h.le
  cases i <;> cases j <;>
    simp only [Shift.xx,Shift.yy,Shift.ww,LinearMap.add_apply] at * <;>
    first | (left; linarith only [r]) | (right; linarith)

theorem slope {n : ℕ} {x y : ℝ} (h : Carrier x y)
    (l : y ≤ 2*((n:ℝ)+1)*(x+1)) : x ≤ 2*((n:ℝ)+2) := by
  have q := h.2 (2*(n+1))
  simp only [chord,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at q
  by_contra! t
  nlinarith [mul_pos (by positivity : 0 < 2*((n:ℝ)+1)+1) (sub_pos.mpr t)]

/-- Scaling horizontal coordinates by a and vertical ones by b
can only improve the slope bound when 1 ≤ a ≤ b. -/
theorem limit {n : ℕ} {p : Space} (h : Box n p) (j : Shift) (w : 0 < j.ww p)
    {a b x y : ℝ} (ha : 1 ≤ a) (hb : a ≤ b)
    (hx : j.xx p / j.ww p / a = x) (hy : y ≤ j.yy p / j.ww p / b)
    (q : Carrier x y) : x ≤ 2*((n:ℝ)+2) := by
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hb
  have px := (Model.pos q).1
  have eq := (div_eq_iff pa.ne').mp hx
  have xp := (div_pos_iff_of_pos_right w).mp (eq.symm ▸ mul_pos px pa : 0 < j.xx p / j.ww p)
  rcases cross h j w xp with lo | hi
  · have l := (div_le_iff₀ w).mpr lo
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply slope q
  apply hy.trans
  apply (div_le_iff₀ pb).mpr
  have z : j.yy p / j.ww p ≤ 2*((n:ℝ)+1)*(j.xx p / j.ww p + 1) := by
    apply (div_le_iff₀ w).mpr
    rw [mul_assoc _ _ (j.ww p),add_mul,div_mul_cancel₀ _ w.ne',one_mul]
    exact hi
  rw [eq] at z
  apply z.trans
  rw [mul_assoc _ _ b]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

variable {J T : Type} {k : J → ℕ} {r : Rules J T}

def test (d : Width) (a b : ℝ) (c : ℕ → T) (t : T) (x y : ℝ) :=
  Hue d c t (x/a) (y/b)

theorem bounded {p : Space} {n : ℕ} (h : Box n p) (j : Shift)
    (d : Width) (c : ℕ → T) (t : T) {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    shade (test d a b c t) j p ↔
      0 < j.ww p ∧ j.xx p / j.ww p / a ≤ 2*((n:ℝ)+2) ∧
      test d a b c t (j.xx p / j.ww p) (j.yy p / j.ww p) := by
  refine ⟨fun q => ⟨q.1,?_,q.2⟩,fun q => ⟨q.1,q.2.2⟩⟩
  exact limit h j q.1 ha hb rfl (by linarith [d.small]) q.2.1

theorem reads {p : Space} {n : ℕ} (h : Box n p) (j : Shift) (d : Width)
    {c c' : ℕ → T} (eq : ∀ m ≤ budget n, c m = c' m) (t : T)
    {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    shade (test d a b c t) j p ↔ shade (test d a b c' t) j p := by
  rw [bounded h j d c t ha hb,bounded h j d c' t ha hb]
  exact and_congr_right fun _ => and_congr_right fun l => same_colour t l eq

theorem square {z : ℕ} (h : 1 ≤ z) :
    (1:ℝ) ≤ z ∧ (z:ℝ) ≤ (z:ℝ)^2 ∧ (1:ℝ) ≤ (z:ℝ)^2 := by
  have u : (1:ℝ) ≤ z := by exact_mod_cast h
  exact ⟨u,by nlinarith,by nlinarith⟩

theorem panel (scale : ∀ j, 1 ≤ k j) (s : Size k)
    (a b : Run k r) {n : ℕ} (eq : ∀ m ≤ budget n, a.val m = b.val m)
    {p : Space} (h : Box n p) (i : Shift) :
    ∀ l, shade (mainField s a l) i p ↔ shade (mainField s b l) i p
  | .inl (.inl false) => Iff.rfl
  | .inl (.inl true) => Iff.rfl
  | .inl (.inr none) => Iff.rfl
  | .inl (.inr (some _)) => Iff.rfl
  | .inr (t,none) => by
    simpa only [shade,test,div_one,mainField,rise] using reads h i s.d eq t le_rfl le_rfl
  | .inr (t,some (j,false)) => by
    simpa only [shade,test,div_one,mainField,rise] using reads h i s.d eq t le_rfl (square (scale j)).2.2
  | .inr (t,some (j,true)) =>
    reads h i s.d eq t (square (scale j)).1 (square (scale j)).2.1

def span (k j : ℕ) := k^2 * (2*(k^j+1)^2+2)

theorem increase (z : ℕ) (hz : 1 ≤ z) : Monotone (span z) := by
  intro i j h
  unfold span
  gcongr

theorem localize {z e : ℕ} {d : Width} {x y : ℝ} (h : Thin d x y)
    (t : y-1/100+d.e ≤ tangent (z^e) x) :
    x ≤ 2*(((z:ℝ)^e)+1)^2+2 ∧ y ≤ 2*(((z:ℝ)^e)+1)^2+2 := by
  have l := h.2 (z^e)
  simp only [chord,tangent,Nat.cast_pow] at l t
  have a : x ≤ (z:ℝ)^e + 1 := by linarith
  have b : 0 ≤ (z:ℝ)^e := by positivity
  constructor
  · nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a b,d.pos]

theorem capture {p : Space} {i : Shift} {d : Width} {a b : ℝ} {z e : ℕ}
    (w : 0 < i.ww p) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (z:ℝ)^2)
    (h : Thin d (i.xx p / i.ww p / a) (i.yy p / i.ww p / b))
    (t : i.yy p / i.ww p / b - 1/100 + d.e ≤ tangent (z^e) (i.xx p / i.ww p / a)) :
    Box (span z e) p := by
  obtain ⟨r,s⟩ := localize h t
  have pa : 0 < a := by linarith
  have pb := pa.trans_le hab
  refine ⟨i,w,?_,(div_le_iff₀ w).mp ?_,(div_le_iff₀ w).mp ?_⟩
  · have u : 1/2 < i.xx p / i.ww p := by linarith [(lt_div_iff₀ pa).mp h.1]
    linarith [(lt_div_iff₀ w).mp u]
  · simp only [span,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow]
    rw [mul_comm]
    exact ((div_le_iff₀ pa).mp r).trans (mul_le_mul_of_nonneg_left (hab.trans hb) (by positivity))
  · simp only [span,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow]
    rw [mul_comm]
    exact ((div_le_iff₀ pb).mp s).trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem neutral {p : Space} {n : ℕ} (o : ¬Box n p) (i : Shift)
    (d : Width) (l : J) (e : ℕ) (bnd : span (k l) e ≤ n)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (k l:ℝ)^2) :
    shade (test d a b (flag k l e) true) i p ↔
    shade (test d a b (fun _ => false) true) i p := by
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,fun m hm _ => h.2.2 m hm (by simp)⟩⟩
  intro m hm _
  by_cases eq : m = k l ^ e
  · subst m
    by_contra! bad
    exact o (grows bnd (capture h.1 ha hab hb h.2.1 bad))
  exact h.2.2 m hm (by simp [flag,eq])

def off (s : Size k) (i : J) : Option Bool → Board.Field
  | none => Hue s.d (fun _ => false) true
  | some false => rise (k i) (Hue s.d (fun _ => false) true)
  | some true => arrive (k i) (Hue s.d (fun _ => false) true)

def dark (s : Size k) (i : J) (p : Large) : Word Slot :=
  fun l => shade (off s i l.1) l.2 p.1.1

/-- All slots, including every copy of every shifted incoming panel,
are identical off the same rectangle union. -/
theorem outside (s : Size k) (i : J) (hi : 1 ≤ k i) {n j : ℕ} (b : span (k i) j ≤ n)
    {p : Large} (o : ¬Box n p.1.1) : slotWord s i j p = dark s i p := by
  funext l
  apply propext
  have h := square hi
  rcases l with ⟨_|(_|_),u⟩
  · simpa only [slotWord,dark,slotField,off,shade,test,div_one] using
      neutral o u s.d i j b le_rfl le_rfl h.2.2
  · simpa only [slotWord,dark,slotField,off,shade,test,div_one,rise] using
      neutral o u s.d i j b le_rfl h.2.2 le_rfl
  exact neutral o u s.d i j b h.1 h.2.1 le_rfl

#print axioms cross
#print axioms panel
#print axioms outside
end CrossReadout
end

