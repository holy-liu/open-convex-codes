import TapeHalt
import Mathlib.Data.Nat.Factorization.Basic

namespace GridCode.Tape
open Filter
open scoped Classical

open Board

noncomputable def primes := Set.Infinite.natEmbedding _ Nat.infinite_setOfPred_prime
noncomputable def factor (i : ℕ) : ℕ := (primes i).val
theorem prime (i : ℕ) : (factor i).Prime := (primes i).property
theorem inject : Function.Injective factor :=
  fun _ _ h => primes.injective (Subtype.ext h)

noncomputable def point (m : ℕ) : Point :=
  Finsupp.comapDomain factor m.factorization inject.injOn

theorem point_at (m i : ℕ) : point m i = m.factorization (factor i) := rfl

@[simp] theorem point_one : point 1 = 0 := by
  ext i
  rw [point_at,Nat.factorization_one]; rfl

theorem point_mul (i m : ℕ) (hm : 0 < m) : point (factor i * m) = bump i (point m) := by
  ext j
  rw [point_at,Nat.factorization_mul (prime i).ne_zero hm.ne',(prime i).factorization,
    Finsupp.add_apply,bump,Finsupp.add_apply,point_at,add_comm,Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [inject.eq_iff]

theorem point_pow (i e : ℕ) : point (factor i ^ e) = Finsupp.single i e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',point_mul _ _ (pow_pos (prime i).pos _),bump,ih,Finsupp.single_add]

variable {d : ℕ}

noncomputable def addr (k : Fin d → ℕ) (x : Point) : ℕ := ∏ i, k i ^ (x i.val)

theorem addr_zero (k : Fin d → ℕ) : addr k 0 = 1 := by simp [addr]

theorem addr_step (k : Fin d → ℕ) (x : Point) (i : Fin d) :
    addr k (bump i.val x) = k i * addr k x := by
  have a (j : Fin d) : k j ^ (bump i.val x j.val) = (if i = j then k j else 1) * k j ^ x j.val := by
    by_cases e : i = j
    · subst j; simp [pow_succ']
    rw [away (fun u => e (Fin.ext u.symm)),if_neg e,one_mul]
  simp only [addr,a,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]

theorem addr_skip (k : Fin d → ℕ) (x : Point) {i : ℕ} (h : d ≤ i) :
    addr k (bump i x) = addr k x :=
  Finset.prod_congr rfl fun j _ => by rw [away (j.isLt.trans_le h).ne]

theorem addr_reach (k : Fin d → ℕ) (x : Point) : Reach k (addr k x) := by
  apply walk (fun y => Reach k (addr k y)) _ _ x
  · rw [addr_zero]; exact .start
  intro i y h
  by_cases e : i < d
  · rw [addr_step _ _ (⟨i,e⟩ : Fin d)]
    exact .step _ h
  · rwa [addr_skip k _ (le_of_not_gt e)]

theorem addr_pow (k : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    addr k (Finsupp.single i.val n) = k i ^ n := by
  induction n with
  | zero => simp [addr_zero]
  | succ n ih =>
    rw [Finsupp.single_add,← bump,addr_step,ih,pow_succ']

#print axioms point_mul
#print axioms addr_reach
end GridCode.Tape
