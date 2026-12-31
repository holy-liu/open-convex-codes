import ReachBudget

/-! # Combining the word count and the local corner estimate -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
namespace Reach

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}

theorem max_marks {a : ℕ} (d₀ : 1 ≤ n) :
    need n a ≤ 39*n^3*2^a := by
  have z : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
  have f : 1 ≤ n^3 := Nat.one_le_pow _ _ d₀
  have g : guardCost n ≤ 5*n^2 := by unfold guardCost; nlinarith
  have l := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) n
  have m : 1 ≤ n^3*2^a := one_le_mul_of_one_le_of_one_le f z
  have q : n ≤ n^3*2^a := l.trans (Nat.le_mul_of_pos_right _ z)
  have w : 2*guardCost n*n*2^a ≤ 10*n^3*2^a := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 g))).trans
    exact le_of_eq (by ring)
  unfold need nameCost
  linarith only [m,q,w]

theorem max_unit {a : ℕ} (o : 1 ≤ n) (l : d ≤ n) (h : d ≤ a+t)
    (k : m ≤ 39*n^3*2^a) :
    Outlet.unitCost d 2 m t ≤ 1016*n^6*2^(a+t) := by
  have p : d*(d+1)*(1+3*((d+1)*2)) ≤ 26*n^3 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul l (show d+1 ≤ 2*n by omega))
      (show 1+3*((d+1)*2) ≤ 13*n by omega)).trans
    exact le_of_eq (by ring)
  have v : d*(d+1)*(1+3*((d+1)*2))*(2^t*m) ≤ 1014*n^6*2^(a+t) := by
    apply (Nat.mul_le_mul p (Nat.mul_le_mul_left (2^t) k)).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  have w : 2^d*2 ≤ 2*n^6*2^(a+t) := by
    rw [mul_comm _ 2,mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.le_mul_of_pos_left _
      (Nat.one_le_pow _ _ o))
  unfold Outlet.unitCost
  linarith only [v,w]

theorem simplify {a : ℕ} (l : d ≤ n) (h : d ≤ a+t)
    (k : m ≤ 39*n^3*2^a) :
    Reach.total n d z m t ≤ 123000*n^10*2^(a+t+z) := by
  by_cases c : n = 0
  · simp [c,Reach.total]
  have o : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr c
  have g : guardCost n ≤ 5*n^2 := by unfold guardCost; nlinarith
  let Z : ℕ := 2^(a+t+z)
  have v : each d z m t ≤ 1016*n^6*Z := by
    apply (Nat.mul_le_mul_right (2^z) (max_unit o l h k)).trans
    unfold Z
    rw [pow_add (2:ℕ) (a+t)]
    exact le_of_eq (by ring)
  have hi (b) : 1 ≤ n^b*Z :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ o) (by unfold Z; exact Nat.one_le_pow _ _ (by decide))
  have q : 1 + each d z m t ≤ 1017*n^6*Z := by linarith only [v,hi 6]
  have r : whole n d z (guardCost n) m t ≤ 5085*n^9*Z := by
    apply (Nat.mul_le_mul_left n (Nat.mul_le_mul g q)).trans
    exact le_of_eq (by ring)
  have j : m ≤ 39*n^9*Z := by
    apply k.trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 39 (Nat.pow_le_pow_right o (by decide)))
      (Nat.pow_le_pow_right (by decide) (by omega : a ≤ a+t+z))
  have e : 123000*n^10*Z = n*(123000*n^9*Z) := by ring
  unfold Reach.total storeCost
  rw [show 123000*n^10*2^(a+t+z) = n*(123000*n^9*Z) from e]
  apply Nat.mul_le_mul_left
  linarith only [hi 9,r,j]

/-- A common estimate for the original witness count and the one supplied
by local overlap. -/
theorem trade {a : ℕ} (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (h : d ≤ a+t)
    (c : 3^d ≤ 3^t*2^a) (names : words p ≤ 2^a ∨ d = a) :
    both p (123000*p.1^10*2^(a+t+z)) := by
  let r := 39*p.1^3*2^a
  by_cases u : p.1 = 0
  · apply (Restore.universal p).mono
    simp [u]
  have o := Nat.one_le_iff_ne_zero.mpr u
  have e : 2^a ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have b : marks p ≤ r ∨ need p.1 d ≤ r := by
    rcases names with v|v
    · have f := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) p.1).trans
        (Nat.le_mul_of_pos_right (p.1^3) (by positivity : 0 < 2^a))
      left
      have k : 2^a ≤ p.1^3*2^a := Nat.le_mul_of_pos_left _ (by positivity)
      unfold marks r
      linarith only [v,f,k]
    exact .inr (v.symm ▸ max_marks (a := a) o)
  apply (Reach.result cap me b (c.trans (Nat.mul_le_mul_left _ e))).mono
  exact Reach.simplify l h le_rfl
end Reach
end

#print axioms Reach.max_marks
#print axioms Reach.max_unit
#print axioms Reach.simplify
#print axioms Reach.trade
