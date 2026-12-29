import PolyLists
import AccessLoop

/-! # Computing the actual degree after parameter specialization -/
open Polynomial
open scoped Classical
noncomputable section
namespace RealDec

def len (p : Pol) : ℕ := if p = 0 then 0 else p.natDegree + 1

@[simp] theorem len_zero : len 0 = 0 := by simp [len]
@[simp] theorem len_eq {p : Pol} : len p = 0 ↔ p = 0 := by simp [len]
theorem len_ne {p : Pol} (h : p ≠ 0) : len p = p.natDegree + 1 := if_neg h
theorem len_pred (p : Pol) : len p - 1 = p.natDegree := by
  by_cases h : p = 0
  · simp [h]
  rw [len_ne h,Nat.add_sub_cancel]

theorem len_step (d : ℝ) (p : Pol) :
    len (C d + X * p) = if sg d = 0 ∧ len p = 0 then 0 else len p + 1 := by
  by_cases h : p = 0
  · by_cases q : d = 0
    · simp [q,h]
    simp [h,len,q]
  have v := natDegree_X_mul h
  have e : natDegree (C d + X * p) = p.natDegree+1 :=
    (natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,v]; omega)).trans v
  have g : C d + X * p ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at e
    omega
  rw [len_ne g,len_ne h,e,if_neg (by simp)]

variable {D Ω α : Type} [Primcodable D] [Primcodable α]

namespace RingData
variable (M : RingData D Ω)

theorem len_bound (w : Ω) (l : List D) : len (M.pol w l) ≤ l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [pol_cons,len_step,List.length_cons]
    split <;> omega

theorem size_access : Access M (fun l w => len (M.pol w l)) := by
  let g := fun z : D × ℕ => fun w =>
    if sg (M.ev w z.1) = 0 ∧ z.2 = 0 then 0 else z.2+1
  have step : Access M g := by
    have p := (Access.read M).pre (Primrec.fst (α := D) (β := ℕ))
    have q := Access.pure M (Primrec.snd (α := D) (β := ℕ))
    exact ((p.eq (Access.const M 0)).both (q.eq (Access.const M 0))).branch (Access.const M 0)
      (q.bin (Access.const M 1) Primrec.nat_add)
  apply ((Access.pure M Primrec.id).fold (Access.const M 0) step).congr
  intro l w
  induction l with
  | nil => exact len_zero.symm
  | cons d l ih =>
    simp only [id_eq] at ih ⊢
    rw [List.foldr_cons,ih,pol_cons,len_step]

theorem deg_access : Access M (fun l w => (M.pol w l).natDegree) :=
  (M.size_access.bin (Access.const M 1) Primrec.nat_sub).congr (fun _ _ => len_pred _)

theorem zero_access : Access M (fun l w => decide (M.pol w l = 0)) :=
  (M.size_access.eq (Access.const M 0)).congr (by intros; simp)

def lead (l : List D) (w : Ω) := l.getD (M.pol w l).natDegree M.z

theorem lead_access : Access M M.lead :=
  (Access.pure M Primrec.id).bin M.deg_access (getD_pr M.z)

@[simp] theorem ev_lead (l : List D) (w : Ω) :
    M.ev w (M.lead l w) = (M.pol w l).leadingCoeff := by
  rw [lead,← pol_coeff,coeff_natDegree]

theorem pos_access : Access M (fun l w => posEnd (M.pol w l)) :=
  M.lead_access.readAt.congr (by intros; simp [posEnd])

theorem neg_access : Access M (fun l w => negEnd (M.pol w l)) :=
  M.pos_access.bin ((Access.const M (-1:ℤ)).bin M.deg_access intPow) intMul

#print axioms size_access
#print axioms neg_access
end RingData
end RealDec
end
