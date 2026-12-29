import PolySize
import SignIndex

/-! # A division-free Cauchy index algorithm

Reduce only the numerator, using a positive pseudo-division multiplier.
When its degree is smaller than the denominator's, apply reciprocity and
exchange the polynomials. A single natural number bounds both types of step. -/
open Polynomial Filter Topology
open scoped Classical
noncomputable section
namespace RealDec

theorem pole.rescale {p q : Pol} {x c : ℝ} (h : pole p q x) (hc : c ≠ 0) :
    pole p (C c * q) x := by
  obtain ⟨t,a,b,k,rfl,rfl,u,v⟩ := h
  exact ⟨t,a,C c * b,k,rfl,by ring,u,by simp [v,hc]⟩

theorem index_rescale (p q : Pol) {c : ℝ} (h : 0 < c) : index p (C c * q) = index p q := by
  apply Finset.sum_congr rfl
  intro x _
  have v : pole p (C c * q) x ↔ pole p q x := by
    constructor
    · intro g
      have t := g.rescale (inv_ne_zero h.ne')
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h.ne',map_one,one_mul] at t
    exact fun g => g.rescale h.ne'
  have j : jump (p * (C c * q)) x = jump (p*q) x := by
    apply jump_congr
    filter_upwards with y
    simp only [atP,eval_mul,eval_C,sg_mul,sg_pos h,one_mul]
  simp only [changeAt,v,j]

def cancelTop (p q : Pol) :=
  C (p.leadingCoeff * p.leadingCoeff) * q -
    C (q.leadingCoeff * p.leadingCoeff) * (X^(q.natDegree - p.natDegree) * p)

theorem cancel_index {p : Pol} (q : Pol) (hp : p ≠ 0) :
    index p (cancelTop p q) = index p q := by
  have h := leadingCoeff_ne_zero.mpr hp
  unfold cancelTop
  rw [show C (p.leadingCoeff * p.leadingCoeff) * q -
       C (q.leadingCoeff * p.leadingCoeff) * (X^(q.natDegree - p.natDegree) * p) =
       C (p.leadingCoeff * p.leadingCoeff) * q +
       p * (-(C (q.leadingCoeff * p.leadingCoeff) * X^(q.natDegree - p.natDegree))) by ring,
    index_add,index_rescale _ _ (mul_self_pos.mpr h)]

theorem cancel_len {p q : Pol} (hp : p ≠ 0) (le : len p ≤ len q) :
    len (cancelTop p q) < len q := by
  have hq : q ≠ 0 := by
    intro e
    rw [e,len_zero,len_ne hp] at le
    omega
  rw [len_ne hp,len_ne hq] at le
  have u := leadingCoeff_ne_zero.mpr hp
  have v := leadingCoeff_ne_zero.mpr hq
  let a := C (p.leadingCoeff * p.leadingCoeff) * q
  let b := C (q.leadingCoeff * p.leadingCoeff) * (X^(q.natDegree - p.natDegree) * p)
  have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero u u)) hq
  have hb : b ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero v u))
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp)
  have na : a.natDegree = q.natDegree := natDegree_C_mul (mul_ne_zero u u)
  have nb : b.natDegree = q.natDegree := by
    unfold b
    rw [natDegree_C_mul (mul_ne_zero v u),natDegree_mul (pow_ne_zero _ X_ne_zero) hp,
      natDegree_X_pow]
    omega
  have hd : a.degree = b.degree := by
    rw [degree_eq_natDegree ha,degree_eq_natDegree hb,na,nb]
  have hl : a.leadingCoeff = b.leadingCoeff := by
    simp only [a,b,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow]
    ring
  have drop := degree_sub_lt_left hd ha hl
  change len (a-b) < len q
  rw [len_ne hq]
  by_cases h : a-b = 0
  · simp [h]
  have := natDegree_lt_natDegree h drop
  rw [len_ne h]
  omega

abbrev State (A : Type) := A × A × ℤ × ℤ

def update (z : State Pol) : State Pol :=
  let (p,q,a,b) := z
  if p = 0 then z
  else if len p ≤ len q then (p,cancelTop p q,a,b)
  else (q,p,a+b*(posEnd p * posEnd q - negEnd p * negEnd q),-b)

def cost (p q : Pol) : ℕ := 2*(len p + len q) + if len p ≤ len q then 0 else 1

theorem run_index (n : ℕ) (p q : Pol) (a b : ℤ) (h : cost p q ≤ n) :
    (update^[n] (p,q,a,b)).2.2.1 = a + b * index p q := by
  induction n generalizing p q a b with
  | zero =>
    have hp : p = 0 := by
      rw [← len_eq]
      unfold cost at h
      omega
    simp [hp]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hp : p = 0
    · subst p
      have m : update^[n] (0,q,a,b) = (0,q,a,b) :=
        Function.iterate_fixed (by simp [update]) n
      simp [update,m]
    by_cases le : len p ≤ len q
    · have d : cost p (cancelTop p q) ≤ n := by
        have v := cancel_len hp le
        unfold cost at *
        split <;> omega
      rw [show update (p,q,a,b) = (p,cancelTop p q,a,b) by simp [update,hp,le],
        ih _ _ _ _ d,cancel_index _ hp]
    · have d : cost q p ≤ n := by
        unfold cost at *
        rw [if_pos (le_of_not_ge le)]
        rw [if_neg le] at h
        omega
      rw [show update (p,q,a,b) =
        (q,p,a+b*(posEnd p * posEnd q - negEnd p * negEnd q),-b) by simp [update,hp,le],
        ih _ _ _ _ d,← reciprocity]
      ring

#print axioms cancel_len
#print axioms run_index
end RealDec
end
