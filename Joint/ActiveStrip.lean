import RelayObservation
import ExteriorCertificate

/-! # The coordinate panels and a common active strip

Every carrier, colour label and neutral slot at a panel is constant
or determined by an address in this strip. The translated carrier
uses the same address as the ordinary carrier.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Model LocalSamples
noncomputable section
namespace ExteriorGeometry
variable {J : Type} {k : J → ℕ} {q K : ℕ}

abbrev Panel (J : Type) := Option (J × Bool)
abbrev Probe (J : Type) := Panel J × Shift

def ax (k : J → ℕ) : Panel J → ℕ
  | some (j,true) => k j
  | _ => 1

def dy (k : J → ℕ) : Panel J → ℕ
  | some (j,_) => k j
  | _ => 1

def slope (k : J → ℕ) : Panel J → ℕ
  | some (j,true) => k j
  | some (j,false) => (k j)^2
  | none => 1

theorem factor (k : J → ℕ) (a : Panel J) : ax k a * slope k a = (dy k a)^2 := by
  rcases a with _|⟨j,_|_⟩ <;> simp [ax,dy,slope,sq]

structure Bounds (k : J → ℕ) (K : ℕ) : Prop where
  one : 1 ≤ K
  pos : ∀ j, 0 < k j
  max : ∀ j, (k j)^2 ≤ K

theorem Bounds.axis (b : Bounds k K) (a : Panel J) :
    1 ≤ ax k a ∧ ax k a ≤ dy k a ∧ dy k a ≤ (dy k a)^2 ∧ (dy k a)^2 ≤ K := by
  rcases a with _|⟨j,e⟩
  · simpa [ax,dy] using b.one
  have p := b.pos j
  have l : k j ≤ k j ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ p
  cases e
  · exact ⟨le_rfl,p,l,b.max _⟩
  exact ⟨p,le_rfl,l,b.max _⟩

theorem Bounds.ratio (b : Bounds k K) (a : Panel J) :
    1 ≤ slope k a ∧ slope k a ≤ K := by
  have e := b.axis a
  rw [← factor] at e
  have p : 0 < slope k a := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at e
    omega
  exact ⟨p,(Nat.le_mul_of_pos_left _ e.1).trans e.2.2.2⟩

theorem scales (q : ℕ) (k : J → ℕ) (a : Panel (Option J)) :
    RelayBoard.scale q k (ax (RelayBoard.axis q k) a) ∧
    RelayBoard.scale q k (dy (RelayBoard.axis q k) a) ∧
    RelayBoard.scale q k (slope (RelayBoard.axis q k) a) := by
  rcases a with _|⟨j,_|_⟩
  · exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨Or.inl rfl,Or.inr ⟨j,Or.inl rfl⟩,Or.inr ⟨j,Or.inr rfl⟩⟩
  exact ⟨Or.inr ⟨j,Or.inl rfl⟩,Or.inr ⟨j,Or.inl rfl⟩,Or.inr ⟨j,Or.inl rfl⟩⟩

def rawX (s : Shift) (p : Space) := s.xx p / s.ww p
def rawY (s : Shift) (p : Space) := s.yy p / s.ww p
def xx (k : J → ℕ) (a : Probe J) (p : Space) := rawX a.2 p / (ax k a.1 : ℝ)
def yy (k : J → ℕ) (a : Probe J) (p : Space) := rawY a.2 p / (dy k a.1 : ℝ)^2

def strip (x y : ℝ) := 1/2 < x ∧ x^2 - 1 ≤ y ∧ y ≤ x^2 + 2*x + 2

def active (k : J → ℕ) (p : Space) (a : Probe J) :=
  0 < a.2.ww p ∧ strip (xx k a p) (yy k a p)

def addr (k : J → ℕ) (p : Space) (a : Probe J) := nearest (xx k a p)

variable {x y : ℝ} {p : Space} {a : Probe J}

theorem rounding (hx : 1/2 < x) : 1 ≤ nearest x ∧
    (nearest x:ℝ) ≤ x+1/2 ∧ x-1/2 < (nearest x:ℝ) := by
  have u := Nat.floor_le (by linarith : 0 ≤ x + 1/2)
  have v := Nat.lt_floor_add_one (x+1/2)
  refine ⟨?_,u,?_⟩
  · exact Nat.le_floor (by push_cast; linarith)
  unfold nearest
  linarith

theorem thin_low {d : Width} (t : Thin d x y) : x^2 - 1 ≤ y := by
  have a := t.2 ⌊x⌋₊
  have b := Nat.floor_le (by linarith [t.1] : 0 ≤ x)
  have c := Nat.lt_floor_add_one x
  unfold chord at a
  nlinarith [d.small,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c.le)]

theorem active.coordinates (b : Bounds k K) (_h : active k p a) :
    rawX a.2 p = (ax k a.1 : ℝ)*xx k a p ∧
    rawY a.2 p = (dy k a.1 : ℝ)^2*yy k a p := by
  have e := b.axis a.1
  have x0 : (0:ℝ) < ax k a.1 := by exact_mod_cast (show 0 < ax k a.1 from e.1)
  have y0 : (0:ℝ) < dy k a.1 := by exact_mod_cast (show 0 < dy k a.1 by omega)
  exact ⟨(mul_div_cancel₀ _ x0.ne').symm,(mul_div_cancel₀ _ (pow_ne_zero 2 y0.ne')).symm⟩

theorem active.positive (b : Bounds k K) (h : active k p a) : 0 < a.2.xx p := by
  have l : 0 < rawX a.2 p := by
    rw [(h.coordinates b).1]
    have e := (b.axis a.1).1
    exact mul_pos (by exact_mod_cast e) (by linarith [h.2.1])
  exact (div_pos_iff_of_pos_right h.1).mp l

def cap (K n : ℕ) := K * ((n+1)^2 + 2*(n+1) + 2)
def lim (N : ℕ) := 2*(N+1)+2

theorem active.capture (b : Bounds k K) (h : active k p a) {n : ℕ} (r : addr k p a ≤ n) :
    CrossReadout.Box (cap K n) p := by
  obtain ⟨c,_,d⟩ := h.2
  have l := (rounding c).2.2
  have u : (nearest (xx k a p):ℝ) ≤ n := by exact_mod_cast r
  have e : xx k a p ≤ n+1 := by linarith
  have v : yy k a p ≤ ((n:ℝ)+1)^2+2*(n+1)+2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨g,f,j,k0⟩ := b.axis a.1
  have m : (1:ℝ) ≤ ax k a.1 := by exact_mod_cast g
  have w := h.1
  obtain ⟨s,t⟩ := h.coordinates b
  refine ⟨a.2,w,?_,(div_le_iff₀ w).mp ?_,(div_le_iff₀ w).mp ?_⟩
  · have x0 : 1/2 < rawX a.2 p := by rw [s]; nlinarith
    unfold rawX at x0
    linarith [(lt_div_iff₀ w).mp x0]
  · change rawX _ _ ≤ _
    rw [s]
    unfold cap
    push_cast
    exact mul_le_mul (by exact_mod_cast f.trans (j.trans k0))
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) (by positivity)
  · change rawY _ _ ≤ _
    rw [t]
    unfold cap
    push_cast
    exact (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast k0) (by positivity))

theorem active.limit (b : Bounds k K) (h : active k p a) {N : ℕ}
    (inside : CrossReadout.Box N p) : addr k p a ≤ lim N := by
  have c := h.2.1
  have d := h.2.2.1
  have u := (rounding c).2.1
  have w := h.1
  obtain ⟨s,t⟩ := h.coordinates b
  obtain ⟨g,f,j,_⟩ := b.axis a.1
  have m : (1:ℝ) ≤ ax k a.1 := by exact_mod_cast g
  have o : (ax k a.1:ℝ) ≤ (dy k a.1:ℝ)^2 := by exact_mod_cast f.trans j
  have x0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have high : xx k a p ≤ 2*((N:ℝ)+1)+1 := by
    rcases CrossReadout.cross inside a.2 w (h.positive b) with l|l
    · have z : rawX a.2 p ≤ N := (div_le_iff₀ w).mpr l
      rw [s] at z
      nlinarith
    have z : rawY a.2 p ≤ 2*((N:ℝ)+1)*(rawX a.2 p+1) := by
      apply (div_le_iff₀ w).mpr
      unfold rawX
      rw [mul_assoc _ _ (a.2.ww p),add_mul,div_mul_cancel₀ _ w.ne',one_mul]
      exact l
    rw [s,t] at z
    have bound : yy k a p ≤ 2*((N:ℝ)+1)*(xx k a p+1) := by
      apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < (dy k a.1:ℝ)^2)
      apply le_trans z
      rw [mul_left_comm ((dy k a.1:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : (0:ℝ) ≤ xx k a p))
      (by norm_num : (0:ℝ) ≤ 1)]
  have l : (addr k p a:ℝ) ≤ (lim N:ℝ) := by
    unfold addr lim
    push_cast
    linarith
  exact_mod_cast l

end ExteriorGeometry
end

#print axioms ExteriorGeometry.active.capture
#print axioms ExteriorGeometry.active.limit

