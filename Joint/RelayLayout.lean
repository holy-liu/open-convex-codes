import RelayBoard

/-! # Full runs with independent choices on multiplicative components -/
open GridCode.Board
open scoped Classical
noncomputable section
namespace RelayBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {q n : ℕ}

/-- The new multiplier need not be prime. -/
structure Separate (q : ℕ) (k : J → ℕ) : Prop where
  large : 1 < q
  pos : ∀ i, 0 < k i
  cop : ∀ i, Nat.Coprime q (k i)

def band (q d n : ℕ) : Prop := q ^ d ∣ n ∧ ¬ q ^ (d+1) ∣ n

@[simp] theorem band_zero (q n : ℕ) : band q 0 n ↔ ¬ q ∣ n := by simp [band]

theorem band_step (hq : 0 < q) (d n : ℕ) :
    band q (d+1) (q*n) ↔ band q d n := by
  unfold band
  rw [pow_succ' q (d+1),pow_succ' q d]
  simp only [Nat.mul_dvd_mul_iff_left hq]

theorem band_scale {c : ℕ} (h : Nat.Coprime q c) (d n : ℕ) :
    band q d (c*n) ↔ band q d n := by
  simp only [band,(h.pow_left d).dvd_mul_left,(h.pow_left (d+1)).dvd_mul_left]

theorem band_pos {d : ℕ} (h : band q d n) : 0 < n / q ^ d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    intro e
    exact h.2 (e ▸ (dvd_zero _)))) h.1) (by
    by_contra! e
    have hn : n = 0 := by simpa [Nat.eq_zero_of_le_zero e] using h.1
    exact h.2 (by simp [hn]))

structure Sheet (k : J → ℕ) (r : Rules J T) where
  bottom : Prop
  roof : Prop
  paint : ℕ → Option T
  legal : ∀ i n, 0 < n → ∀ a b, paint n = some a → paint (k i * n) = some b →
    r.edge i a b
  total : bottom → roof → ∀ n, 0 < n → ∃ a, paint n = some a

def live (a : Run k r) : Sheet k r where
  bottom := True
  roof := True
  paint n := some (a.val n)
  legal := by
    intro i n hn x y hx hy
    cases hx
    cases hy
    exact a.next i n hn
  total _ _ n _ := ⟨a.val n,rfl⟩

def Sheet.signal (s : Sheet k r) (n : ℕ) := s.roof ∨ ∃ a, s.paint n = some a

def Sheet.draw (s : Sheet k r) (q n : ℕ) : Cell T where
  root := n = 1
  first := n = q
  second := n = q*q
  base := band q 0 n ∧ s.bottom
  low := band q 1 n ∧ s.signal (n / q)
  high := band q 2 n ∧ s.signal (n / (q*q))
  top := band q 3 n ∧ s.roof
  data := if band q 0 n then s.paint n else none

theorem Sheet.right (s : Sheet k r) (h : Separate q k) (i : J) (hn : 0 < n) :
    horiz r i (s.draw q n) (s.draw q (k i*n)) := by
  simp only [horiz,draw,band_scale (h.cop i)]
  refine ⟨id,id,?_⟩
  split
  · exact s.legal i n hn
  · simp

theorem Sheet.up (s : Sheet k r) (h : Separate q k) (ht : n = q*q → s.roof) :
    RelayBoard.up (s.draw q n) (s.draw q (q*n)) := by
  have hp : 0 < q := lt_trans Nat.zero_lt_one h.large
  have h1 : band q 0 1 := (band_zero ..).2 (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one h.large)
  have h2 : band q 2 (q*q) := (band_step hp 1 q).2 (by
    simpa using (band_step hp 0 1).2 h1)
  simp only [RelayBoard.up,draw,band_step hp 2,band_step hp 1,band_step hp 0,
    Nat.mul_div_mul_left n q hp,Nat.mul_div_cancel_left n hp]
  refine ⟨by intro e; simp [e],by intro e; rw [e],?_,?_,id,?_⟩
  · intro e
    exact ⟨e.symm ▸ h2,ht e⟩
  · rintro ⟨b,f⟩
    exact ⟨b,Or.inl f⟩
  · rintro ⟨b,f⟩ ⟨_,z⟩
    rw [if_pos b]
    rcases z with g|g
    · exact s.total f g n (by simpa using band_pos b)
    exact g

structure Layout (q : ℕ) (k : J → ℕ) (r : Rules J T) where
  which : ℕ → Sheet k r
  same : ∀ i n, which (axis q k i * n) = which n
  start : (which 1).bottom ∧ (which 1).roof ∧ ∃ t, (which 1).paint 1 = some t ∧ r.start t

def main (q : ℕ) (a : Run k r) : Layout q k r where
  which _ := live a
  same _ _ := rfl
  start := ⟨trivial,trivial,a.val 1,rfl,a.init⟩

def Layout.run (L : Layout q k r) (h : Separate q k) : Run (axis q k) (rules r) where
  val n := (L.which n).draw q n
  init := by
    have h1 : band q 0 1 := (band_zero ..).2 (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one h.large)
    exact ⟨rfl,⟨h1,L.start.1⟩,by simpa only [Sheet.draw,if_pos h1] using L.start.2.2⟩
  next i n hn := by
    rw [L.same]
    cases i with
    | some i => exact Sheet.right _ h i hn
    | none =>
      apply Sheet.up _ h
      intro e
      have he : L.which (q*q) = L.which 1 := by
        have a : L.which q = L.which 1 := by simpa [axis] using L.same none 1
        exact (L.same none q).trans a
      rw [e,he]
      exact L.start.2.1

theorem main_goal (h : Separate q k) (a : Run k r) {i : J} {e : ℕ}
    (g : r.goal (a.val (k i ^ e))) :
    (rules r).goal (((main q a).run h).val ((axis q k (some i)) ^ e)) := by
  have b : band q 0 (k i ^ e) := (band_zero ..).2 (by
    intro d
    exact (h.large.ne (Nat.eq_one_of_dvd_coprimes (h.cop i |>.pow_right e) (dvd_refl _) d).symm))
  exact ⟨a.val (k i ^ e),by simp only [Layout.run,main,Sheet.draw,axis,if_pos b,live],g⟩

end RelayBoard
end

#print axioms RelayBoard.Layout.run
#print axioms RelayBoard.main_goal

