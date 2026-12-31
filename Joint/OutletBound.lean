import OutletBudget

/-! # An explicit exponent discount and a sublinear overhead for sparse codebooks -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep
open scoped Classical
noncomputable section
namespace Outlet

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}

theorem simplify {z : ℕ} (a : 2^n ≤ z) (b : 2^t*m ≤ 9*z) :
    budget n m t ≤ 13628*n^6*z := by
  by_cases k : n = 0
  · simp [k,budget]
  have u : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr k
  have l : 1 ≤ z := (Nat.one_le_pow _ _ (by decide)).trans a
  have g : guardCost n ≤ 5*n^2 := by unfold guardCost; nlinarith
  have w : n+1 ≤ 2*n := by omega
  have p : 1 ≤ n^3 := Nat.one_le_pow _ _ u
  have v : 1+3*((n+1)*guardCost n) ≤ 31*n^3 := by
    have q := Nat.mul_le_mul w g
    linarith only [q,p]
  have f : n*(n+1)*(1+3*((n+1)*guardCost n))*(2^t*m) ≤ 558*n^5*z := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ w) v) b).trans
    exact le_of_eq (by ring)
  have d : n^2 ≤ n^5 := Nat.pow_le_pow_right u (by decide)
  have c : 2^n * guardCost n ≤ 5*n^5*z := by
    apply (Nat.mul_le_mul a (g.trans (Nat.mul_le_mul_left 5 d))).trans
    exact le_of_eq (by ring)
  have h : unitCost n (guardCost n) m t ≤ 563*n^5*z := by
    unfold unitCost
    linarith only [f,c]
  have z₁ : z ≤ n^5*z := Nat.le_mul_of_pos_left _ (by positivity)
  have r : m ≤ 9*n^5*z := (Nat.le_mul_of_pos_left m (by positivity : 0 < 2^t)).trans
    (b.trans (by linarith only [z₁]))
  have y := l.trans z₁
  unfold budget coarseCost
  have eq : 13628*n^6*z = n*(13628*n^5*z) := by ring
  rw [eq]
  apply Nat.mul_le_mul_left
  linarith only [y,h,r]

theorem trade {a : ℕ} (me : localMeet (Occurs p)) (b : words p ≤ 2^a)
    (n : p.1 ≤ 2^a) (l : p.1 ≤ a+t) (c : 3^p.1 ≤ 3^t * 2^a) :
    both p (13628*p.1^6*2^(a+t)) := by
  have x : marks p ≤ 9*2^a := by unfold marks; omega
  have y : 3^p.1 ≤ 3^t*(9*2^a) := c.trans (Nat.mul_le_mul_left _ (by omega))
  apply (bound me x y).mono
  apply simplify (Nat.pow_le_pow_right (by decide) l)
  rw [pow_add]
  exact le_of_eq (by ring)


theorem discount (me : localMeet (Occurs p)) (k : ℕ) (h : 3^k ≤ 2^p.1) :
    both p (13628*p.1^6*2^(p.1+(p.1-k))) := by
  apply trade me (Restore.word_bound p) (Nat.lt_two_pow_self).le (Nat.le_add_right _ _)
  apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show p.1 ≤ p.1-k+k by omega)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ h

theorem base (me : localMeet (Occurs p)) :
    both p (13628*p.1^6*2^(p.1+(p.1-Nat.log 3 (2^p.1)))) :=
  discount me _ (Nat.pow_log_le_self 3 (by positivity))

theorem ratio (me : localMeet (Occurs p)) :
    both p (13628*p.1^6*2^(p.1+(p.1-94*p.1/149))) := by
  apply discount me
  have e : ((3:ℕ)^(94*p.1/149))^149 ≤ ((2:ℕ)^p.1)^149 := by
    rw [←pow_mul,←pow_mul,mul_comm p.1]
    apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 94*p.1/149*149 ≤ 94*p.1 by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! t
  exact (Nat.pow_lt_pow_left t (by decide : (149:ℕ) ≠ 0)).not_ge e

theorem bit_cost (n : ℕ) : 13628*n^6 ≤ 2^(extra n + extra n) := by
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul (Restore.bit_estimate n) (Restore.bit_estimate n))
  calc
    _ ≤ 55696*n^6 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem few (me : localMeet (Occurs p)) (v : words p ≤ 2^d) :
    both p (2^(p.1+(d+extra p.1+extra p.1+extra p.1))) := by
  let a := d+extra p.1
  have h : 2^d ≤ 2^a := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have j : p.1 ≤ 2^a := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by unfold a; omega : extra p.1 ≤ a))
    apply le_trans _ (Restore.bit_estimate p.1)
    have k : p.1 ≤ p.1^3 := Nat.le_self_pow (by decide) _
    omega
  have o := trade (t := p.1) me (v.trans h) j (Nat.le_add_left _ _)
    (Nat.le_mul_of_pos_right _ (by positivity))
  apply o.mono
  apply (Nat.mul_le_mul_right _ (bit_cost p.1)).trans
  rw [←pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by unfold a; omega))

theorem sublinear_words {r : ℕ → ℕ} (h : sublinear r) :
    ∃ e : ℕ → ℕ, sublinear e ∧ ∀ p : Instance, localMeet (Occurs p) →
      words p ≤ 2^(r p.1) → both p (2^(p.1+e p.1)) :=
  ⟨fun n => r n+extra n+extra n+extra n,
    ((h.add extra_small).add extra_small).add extra_small,fun _ m k => few m k⟩
end Outlet
end

#print axioms Outlet.simplify
#print axioms Outlet.trade
#print axioms Outlet.discount
#print axioms Outlet.base
#print axioms Outlet.ratio
#print axioms Outlet.few
#print axioms Outlet.sublinear_words
