import FlankBudget

/-! # Explicit exponents and base two at 79.6 percent local width -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
open Columns
namespace Flank

variable {n m j d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}


open Real

theorem log_bound (d : ℕ) : 149*loss d ≤ 55*d+148 := by
  have e : ((3:ℕ)^(94*d/149))^149 ≤ ((2:ℕ)^d)^149 := by
    rw [←pow_mul,←pow_mul,mul_comm d]
    apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 94*d/149*149 ≤ 94*d by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : 3^(94*d/149) ≤ 2^d := by
    by_contra! t
    exact (Nat.pow_lt_pow_left t (by decide : (149:ℕ) ≠ 0)).not_ge e
  have h := Nat.le_log_of_pow_le (by decide : 1 < 3) b
  unfold loss
  omega

theorem golden_power : goldenRatio^157 ≤ (2:ℝ)^109 := by
  have h : goldenRatio ≤ (1618034:ℝ)/1000000 := by
    nlinarith only [goldenRatio_sq,one_lt_goldenRatio]
  exact (pow_le_pow_left₀ goldenRatio_pos.le h 157).trans (by norm_num)

theorem golden_ceiling (t : ℕ) :
    ⌈goldenRatio^t⌉₊ ≤ 2^((109*t+156)/157) := by
  rw [Nat.ceil_le]
  push_cast
  apply le_of_pow_le_pow_left₀ (n := 157) (by decide) (by positivity)
  rw [←pow_mul, mul_comm t, pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg goldenRatio_pos.le _) golden_power t).trans
  rw [←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

set_option exponentiation.threshold 1024 in
theorem tariff_ceiling (t z : ℕ) :
    ⌈(5/3:ℝ)^t * (9/5:ℝ)^z⌉₊ ≤ 2^((737*t+848*z+999)/1000) := by
  have l : (5/3:ℝ)^1000 ≤ 2^737 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show (5:ℕ)^1000 ≤ 2^737*3^1000 by decide)
  have r : (9/5:ℝ)^1000 ≤ 2^848 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show (9:ℕ)^1000 ≤ 2^848*5^1000 by decide)
  rw [Nat.ceil_le]
  push_cast
  apply le_of_pow_le_pow_left₀ (n := 1000) (by decide) (by positivity)
  rw [mul_pow,←pow_mul,mul_comm t,pow_mul,←pow_mul (9/5:ℝ),mul_comm z,pow_mul (9/5:ℝ)]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) l t) (pow_le_pow_left₀ (by positivity) r z)
    (by positivity) (by positivity)).trans
  rw [←pow_mul,←pow_mul (2:ℝ) 848,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem overhead (n : ℕ) : 1128000*n^10 ≤ 2^margin n := by
  by_cases v : n = 0
  · simp [v]
  have b : n^10 ≤ n^12 := Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr v) (by decide)
  unfold margin
  rw [pow_add, pow_add, pow_add]
  have w := Restore.bit_estimate n
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul w w) w) w)
  apply (Nat.mul_le_mul (show 1128000 ≤ 236^4 by decide) b).trans
  exact le_of_eq (by ring)
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
open Columns
namespace Flank

variable {n m j d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}


open Real

theorem from_depth (a : depth p d) : width d (Occurs p) := fun M m =>
  (Fintype.card_le_of_surjective _ Set.imageFactorization_surjective).trans (a M m)

theorem planar (me : localMeet (Occurs p)) :
    both p (282000*p.1^10*(2^p.1 * ⌈goldenRatio^loss p.1⌉₊)) := by
  apply Flank.local_rate _ me le_rfl
  apply Flank.from_depth
  intro M _
  exact (Fintype.card_le_of_injective (fun i : ↥M => i.val) Subtype.val_injective).trans (by simp)

theorem absorb {r b M : ℕ} (a : both p (282000*p.1^10*(2^d*M))) (g : M ≤ 2^b)
    (h : d+b ≤ p.1+r+2) : both p (2^(p.1+(r+margin p.1))) := by
  apply a.mono
  calc
    _ ≤ 282000*p.1^10 * 2^(p.1+r+2) := by
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul_left _ g).trans
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) h
    _ = 1128000*p.1^10 * 2^(p.1+r) := by rw [pow_add _ _ 2]; ring
    _ ≤ 2^margin p.1 * 2^(p.1+r) := Nat.mul_le_mul_right _ (overhead _)
    _ = _ := by rw [←pow_add]; congr 1; omega

theorem ratio {r : ℕ} (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (g : 189535*d+126352*z ≤ 149000*(p.1+r)) :
    both p (2^(p.1+(r+margin p.1))) := by
  apply absorb (Flank.rate cap me l) (tariff_ceiling _ _)
  have h := log_bound d
  omega

theorem local_ratio {r : ℕ} (cap : width d (Occurs p)) (me : localMeet (Occurs p))
    (l : d ≤ p.1) (g : 29388*d ≤ 23393*(p.1+r)) :
    both p (2^(p.1+(r+margin p.1))) := by
  apply absorb (Flank.local_rate cap me l) (golden_ceiling _)
  have h := log_bound d
  omega

/-- The integer condition is 79.6 percent. -/
theorem ratio_796 (cap : width d (Occurs p)) (me : localMeet (Occurs p))
    (l : 250*d ≤ 199*p.1) : both p (2^(p.1+margin p.1)) := by
  simpa only [zero_add] using Flank.local_ratio (r := 0) cap me (by omega) (by omega)

theorem depth_796 (cap : depth p d) (me : localMeet (Occurs p))
    (l : 250*d ≤ 199*p.1) : both p (2^(p.1+margin p.1)) :=
  ratio_796 (from_depth cap) me l

theorem limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d z : ℕ) (E : Finset (Fin p.1)),
      size d z E (Occurs p) → meets E (Occurs p) → d ≤ p.1 →
      189535*d+126352*z ≤ 149000*(p.1+r p.1) → both p (2^(p.1+b p.1)) :=
  ⟨fun n => r n+margin n, w.add margin_small,fun _ _ _ _ a b c d => Flank.ratio a b c d⟩

theorem local_limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d : ℕ),
      width d (Occurs p) → localMeet (Occurs p) → d ≤ p.1 →
      29388*d ≤ 23393*(p.1+r p.1) → both p (2^(p.1+b p.1)) :=
  ⟨fun n => r n+margin n, w.add margin_small,fun _ _ a b c d => Flank.local_ratio a b c d⟩
end Flank
end

#print axioms Flank.log_bound
#print axioms Flank.golden_power
#print axioms Flank.golden_ceiling
#print axioms Flank.tariff_ceiling
#print axioms Flank.overhead
#print axioms Flank.from_depth
#print axioms Flank.planar
#print axioms Flank.absorb
#print axioms Flank.ratio
#print axioms Flank.local_ratio
#print axioms Flank.ratio_796
#print axioms Flank.depth_796
#print axioms Flank.limit
#print axioms Flank.local_limit
