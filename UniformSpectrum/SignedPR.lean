import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.LinearCombination

/-! # Primitive recursive signed arithmetic -/
open Encodable
open scoped Classical
namespace RealDec

theorem enc_pos (n : ℕ) : encode (n : ℤ) = 2*n := rfl
theorem enc_neg (n : ℕ) : encode (Int.negSucc n) = 2*n+1 := rfl

theorem intCast : Primrec (fun n : ℕ => (n : ℤ)) := by
  apply ((Primrec.ofNat ℤ).comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq
  intro n
  exact Denumerable.ofNat_encode (n:ℤ)

theorem intDiff : Primrec₂ (fun n m : ℕ => (n:ℤ) - m) := by
  have x := Primrec.fst (α := ℕ) (β := ℕ)
  have y := Primrec.snd (α := ℕ) (β := ℕ)
  apply Primrec₂.mk
  have h := Primrec.ite (Primrec.nat_le.comp y x)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp x y))
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.pred.comp (Primrec.nat_sub.comp y x))))
  apply ((Primrec.ofNat ℤ).comp h).of_eq
  rintro ⟨n,m⟩
  dsimp
  split
  · next a =>
    rw [← Int.natCast_sub a,← enc_pos,Denumerable.ofNat_encode]
  · next a =>
    have e : (n:ℤ) - m = Int.negSucc (m-n-1) := by omega
    rw [e,← enc_neg,Denumerable.ofNat_encode]

theorem toN : Primrec Int.toNat := by
  have a := Primrec.encode (α := ℤ)
  apply (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp a (Primrec.const 2))
    (Primrec.const 0)) (Primrec.nat_div.comp a (Primrec.const 2)) (Primrec.const 0)).of_eq
  intro z
  cases z with
  | ofNat n =>
    change (if encode (n:ℤ) % 2 = 0 then encode (n:ℤ) / 2 else 0) = Int.toNat n
    rw [enc_pos]
    split <;> omega
  | negSucc n => rw [enc_neg]; split <;> omega

theorem negN : Primrec (fun z : ℤ => (-z).toNat) := by
  have a := Primrec.encode (α := ℤ)
  apply (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp a (Primrec.const 2))
    (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_div.comp a (Primrec.const 2)))).of_eq
  intro z
  cases z with
  | ofNat n =>
    change (if encode (n:ℤ) % 2 = 0 then 0 else (encode (n:ℤ) / 2).succ) = (- (n:ℤ)).toNat
    rw [enc_pos]
    split <;> omega
  | negSucc n => rw [enc_neg]; split <;> omega

theorem intNeg : Primrec (fun z : ℤ => -z) :=
  (intDiff.comp negN toN).of_eq (by intro x; omega)

theorem intAdd : Primrec₂ (fun x y : ℤ => x+y) := by
  apply Primrec₂.mk
  apply (intDiff.comp (Primrec.nat_add.comp (toN.comp Primrec.fst) (toN.comp Primrec.snd))
    (Primrec.nat_add.comp (negN.comp Primrec.fst) (negN.comp Primrec.snd))).of_eq
  intro v
  omega

theorem intSub : Primrec₂ (fun x y : ℤ => x-y) := by
  apply Primrec₂.mk
  exact (intAdd.comp Primrec.fst (intNeg.comp Primrec.snd)).of_eq fun _ => (sub_eq_add_neg _ _).symm

theorem intMul : Primrec₂ (fun x y : ℤ => x*y) := by
  have x := Primrec.fst (α := ℤ) (β := ℤ)
  have y := Primrec.snd (α := ℤ) (β := ℤ)
  have a := toN.comp x
  have b := negN.comp x
  have c := toN.comp y
  have d := negN.comp y
  apply Primrec₂.mk
  apply (intDiff.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp a c) (Primrec.nat_mul.comp b d))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp b c))).of_eq
  rintro ⟨i,j⟩
  have e (z : ℤ) : (z.toNat:ℤ) - (-z).toNat = z := by omega
  push_cast
  linear_combination ((j.toNat:ℤ) - (-j).toNat) * e i + i * e j

theorem intPos : PrimrecPred (fun x : ℤ => 0 < x) :=
  (Primrec.nat_lt.comp (Primrec.const 0) toN).of_eq (by intro x; omega)

theorem intPow : Primrec₂ (fun x : ℤ => fun n : ℕ => x^n) := by
  have g : Primrec₂ (fun x : ℤ => fun v : ℕ × ℤ => v.2*x) :=
    Primrec₂.mk (intMul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  apply (Primrec.nat_rec (Primrec.const 1) g).of_eq
  intro x n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← ih]

theorem intSum : Primrec (fun a : List ℤ => a.sum) := by
  have g : Primrec₂ (fun _ : List ℤ => fun v : ℤ × ℤ => v.1+v.2) :=
    Primrec₂.mk (intAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0) g).of_eq
  intro l
  induction l with
  | nil => simp
  | cons a l ih => exact congrArg (a + ·) ih

#print axioms intMul
#print axioms intPow
end RealDec

