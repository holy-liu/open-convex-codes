import ExplicitAxes

/-! # A uniformly hidden input and finite evidence for each tested edge -/
namespace PrefixMachine

def radius (e : ℕ) := 64 * 4^e
def limit (e : ℕ) := 4 * (radius e + 2) + 3

theorem room (e : ℕ) : e ≤ radius e := by
  have l : e < (4 : ℕ)^e := Nat.lt_pow_self (by decide)
  exact l.le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))

theorem clear {e : ℕ} (g : 4 ≤ e) : limit e < 17^e := by
  induction e, g using Nat.le_induction with
  | base => decide
  | succ e _ ih =>
    unfold limit radius at *
    rw [pow_succ 4,pow_succ 17]
    omega

theorem early {e m : ℕ} (g : 4 ≤ e) (b : m ≤ limit e) : locate m lock ≠ e := by
  intro h
  by_cases z : m = 0
  · simp [z,locate] at h
    omega
  have d : 17^e ∣ m := ((prime lock).pow_dvd_iff_le_factorization z).mpr h.ge
  exact (clear g).not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero z) d).trans b)

def mock (e m : ℕ) := blank e (locate m)
def write (e : ℕ) (g : ℕ → Bool) (m : ℕ) := draw e (exactTable g) (locate m)

theorem conceal {e m : ℕ} (p : 4 ≤ e) (b : m ≤ limit e) (g : ℕ → Bool) :
    write e g m = mock e m := hidden e _ _ (fun _ => early p b)

theorem mock_start (e : ℕ) : (mock e 1).First := by
  rw [mock,start_loc]
  exact Gauge.first

theorem mock_goal (e : ℕ) : (mock e (scale row ^ e)).Goal := by
  rw [row_scale,← root_address,mock,located]
  exact decide_eq_true rfl

theorem mock_next {e : ℕ} (p : 4 ≤ e) (i : Ax) (m : ℕ)
    (g : 1 ≤ m) (b : scale i*m ≤ limit e) :
    Tile.Next i (mock e m) (mock e (scale i*m)) := by
  rw [mock,mock,bump_loc _ _ g]
  exact blank_step e _ (fun _ => early p ((Nat.le_mul_of_pos_left m (prime i).pos).trans b)) i

end PrefixMachine
#print axioms PrefixMachine.conceal
#print axioms PrefixMachine.mock_next
