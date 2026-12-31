import ReachScale

/-! # Base two with sublinear overhead from depth and local trace size -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
namespace Reach

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}

theorem discount (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (k : ℕ) (b : 3^k ≤ 2^d) :
    both p (123000*p.1^10*2^(d+(d-k)+z)) := by
  apply Reach.trade cap me l (Nat.le_add_right _ _) _ (.inr rfl)
  apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show d ≤ d-k+k by omega)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ b

theorem rate (cap : profile d z E (Occurs p)) (me : meets E (Occurs p)) (l : d ≤ p.1) :
    both p (123000*p.1^10*2^(d+(d-Nat.log 3 (2^d))+z)) :=
  Reach.discount cap me l _ (Nat.pow_log_le_self 3 (by positivity))

theorem local_rate (cap : depth p d) (me : localMeet (Occurs p)) (l : d ≤ p.1) :
    both p (123000*p.1^10*2^(d+(d-Nat.log 3 (2^d)))) := by
  have t : profile d 0 ∅ (Occurs p) :=
    fun W o => ⟨cap W o,(chosen_global ∅ W).trans (by simp)⟩
  exact rate t (from_local me _) l

def margin (n : ℕ) := extra n + extra n + extra n + extra n

theorem margin_small : sublinear margin :=
  ((extra_small.add extra_small).add extra_small).add extra_small

theorem charge (n : ℕ) : 123000*n^10 ≤ 2^margin n := by
  by_cases v : n = 0
  · simp [v]
  have b : n^10 ≤ n^12 := Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr v) (by decide)
  unfold margin
  rw [pow_add, pow_add, pow_add]
  have w := Restore.bit_estimate n
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul w w) w) w)
  apply (Nat.mul_le_mul (show 123000 ≤ 236^4 by decide) b).trans
  exact le_of_eq (by ring)

theorem ratio {r : ℕ} (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (g : 204*d+149*z ≤ 149*(p.1+r)) :
    both p (2^(p.1+(r+margin p.1))) := by
  have e : ((3:ℕ)^(94*d/149))^149 ≤ ((2:ℕ)^d)^149 := by
    rw [←pow_mul,←pow_mul,mul_comm d]
    apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 94*d/149*149 ≤ 94*d by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : 3^(94*d/149) ≤ 2^d := by
    by_contra! t
    exact (Nat.pow_lt_pow_left t (by decide : (149:ℕ) ≠ 0)).not_ge e
  apply (Reach.discount cap me l _ b).mono
  apply (Nat.mul_le_mul_right _ (charge p.1)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ratio_73 (cap : depth p d) (me : localMeet (Occurs p))
    (l : 100*d ≤ 73*p.1) : both p (2^(p.1+margin p.1)) := by
  have t : profile d 0 ∅ (Occurs p) :=
    fun W o => ⟨cap W o,(chosen_global ∅ W).trans (by simp)⟩
  simpa only [zero_add] using Reach.ratio (r := 0) t (from_local me _) (by omega) (by omega)

theorem limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d z : ℕ) (E : Finset (Fin p.1)),
      profile d z E (Occurs p) → meets E (Occurs p) → d ≤ p.1 →
      204*d + 149*z ≤ 149*(p.1+r p.1) → both p (2^(p.1+b p.1)) :=
  ⟨fun n => r n+margin n, w.add margin_small,fun _ _ _ _ a b c d => Reach.ratio a b c d⟩

theorem local_limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d : ℕ),
      depth p d → localMeet (Occurs p) → d ≤ p.1 →
      204*d ≤ 149*(p.1+r p.1) → both p (2^(p.1+b p.1)) := by
  obtain ⟨b,l,k⟩ := Reach.limit w
  refine ⟨b,l,?_⟩
  intro p d cap me c g
  exact k p d 0 ∅ (fun W o => ⟨cap W o,(chosen_global ∅ W).trans (by simp)⟩)
    (from_local me _) c (by simpa using g)
end Reach
end

#print axioms Reach.discount
#print axioms Reach.rate
#print axioms Reach.local_rate
#print axioms Reach.margin_small
#print axioms Reach.charge
#print axioms Reach.ratio
#print axioms Reach.ratio_73
#print axioms Reach.limit
#print axioms Reach.local_limit
