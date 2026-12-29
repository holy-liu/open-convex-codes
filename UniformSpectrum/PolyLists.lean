import SignAccess
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.GetD

/-! # A primitive recursive polynomial presentation over a ring of parameters

Coefficients are stored in increasing degree. There is no requirement that
the last coefficient be nonzero after evaluation at the parameters. -/
open Polynomial
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α β : Type} [Primcodable D] [Primcodable α] [Primcodable β]

theorem getD_pr (d : α) : Primrec₂ (fun l : List α => fun i : ℕ => l.getD i d) :=
  Primrec₂.mk (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const d))

namespace RingData
variable (M : RingData D Ω) (w : Ω)

def pol : List D → Pol
  | [] => 0
  | d::l => C (M.ev w d) + X * pol l

@[simp] theorem pol_nil : M.pol w [] = 0 := rfl
theorem pol_cons (d : D) (l : List D) :
    M.pol w (d::l) = C (M.ev w d) + X * M.pol w l := rfl

@[simp] theorem pol_single (d : D) : M.pol w [d] = C (M.ev w d) := by
  rw [pol_cons,pol_nil,mul_zero,add_zero]

@[simp] theorem pol_z (l : List D) : M.pol w (M.z::l) = X * M.pol w l := by
  rw [pol_cons,M.ez,map_zero,zero_add]

theorem pol_coeff (l : List D) (i : ℕ) :
    (M.pol w l).coeff i = M.ev w (l.getD i M.z) := by
  induction l generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD,M.ez]
  | cons d l ih =>
    cases i with
    | zero => simp [pol_cons]
    | succ i => rw [pol_cons,coeff_add,coeff_X_mul,coeff_C_succ,zero_add,ih,List.getD_cons_succ]

def plus (l k : List D) : List D :=
  (List.range (max l.length k.length)).map fun i => M.add (l.getD i M.z) (k.getD i M.z)

theorem plus_pr : Primrec₂ M.plus := by
  apply Primrec₂.mk
  unfold plus
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.nat_max.comp
    (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
  apply Primrec₂.mk
  exact M.pa.comp ((getD_pr M.z).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    ((getD_pr M.z).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

@[simp] theorem pol_plus (l k : List D) :
    M.pol w (M.plus l k) = M.pol w l + M.pol w k := by
  ext i
  rw [coeff_add,pol_coeff,pol_coeff,pol_coeff]
  by_cases h : i < max l.length k.length
  · unfold plus
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
    exact M.ea _ _ _
  have r : (M.plus l k).length ≤ i := by simp [plus]; omega
  rw [List.getD_eq_default _ _ r,List.getD_eq_default l _ (by omega),
    List.getD_eq_default k _ (by omega),M.ez,zero_add]

def opp (l : List D) : List D := l.map M.neg

theorem opp_pr : Primrec M.opp :=
  Primrec.list_map Primrec.id (Primrec₂.mk (M.pn.comp Primrec.snd))

@[simp] theorem pol_opp (l : List D) : M.pol w (M.opp l) = -M.pol w l := by
  induction l with
  | nil => simp [opp]
  | cons d l ih =>
    change M.pol w (M.neg d :: M.opp l) = _
    rw [pol_cons,pol_cons,M.en,map_neg,ih]
    ring

def scale (d : D) (l : List D) : List D := l.map (M.mul d)

theorem scale_pr : Primrec₂ M.scale := by
  apply Primrec₂.mk
  exact Primrec.list_map Primrec.snd
    (Primrec₂.mk (M.pm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

@[simp] theorem pol_scale (d : D) (l : List D) :
    M.pol w (M.scale d l) = C (M.ev w d) * M.pol w l := by
  induction l with
  | nil => simp [scale]
  | cons x l ih =>
    change M.pol w (M.mul d x :: M.scale d l) = _
    rw [pol_cons,pol_cons,M.em,map_mul,ih]
    ring

def prod (l k : List D) : List D :=
  l.foldr (fun d r => M.plus (M.scale d k) (M.z::r)) []

theorem prod_pr : Primrec₂ M.prod := by
  apply Primrec₂.mk
  have g : Primrec₂ (fun v : List D × List D => fun z : D × List D =>
      M.plus (M.scale z.1 v.2) (M.z::z.2)) :=
    Primrec₂.mk (M.plus_pr.comp
      (M.scale_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.const M.z) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr Primrec.fst (Primrec.const []) g

@[simp] theorem pol_prod (l k : List D) :
    M.pol w (M.prod l k) = M.pol w l * M.pol w k := by
  induction l with
  | nil => simp [prod]
  | cons d l ih =>
    change M.pol w (M.plus (M.scale d k) (M.z::M.prod l k)) = _
    rw [pol_plus,pol_scale,pol_z,ih,pol_cons]
    ring

def shift (l : List D) (n : ℕ) := List.replicate n M.z ++ l

theorem shift_pr : Primrec₂ M.shift := by
  have g : Primrec₂ (fun _ : List D => fun z : ℕ × List D => M.z::z.2) :=
    Primrec₂.mk (Primrec.list_cons.comp (Primrec.const M.z) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.nat_rec Primrec.id g).of_eq
  intro l n
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold shift at *
    rw [List.replicate_succ,List.cons_append,← ih]

@[simp] theorem pol_shift (l : List D) (n : ℕ) :
    M.pol w (M.shift l n) = X^n * M.pol w l := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    unfold shift at *
    rw [List.replicate_succ,List.cons_append,pol_z,ih,pow_succ',mul_assoc]

/-- Simultaneous Horner evaluation of a polynomial and its derivative. -/
def dual (l : List D) : List D × List D :=
  l.foldr (fun d v => (d::v.1,M.plus v.1 (M.z::v.2))) ([],[])

def diff (l : List D) := (M.dual l).2

theorem diff_pr : Primrec M.diff := by
  have p : Primrec M.dual := by
    have g : Primrec₂ (fun _ : List D => fun z : D × List D × List D =>
        (z.1::z.2.1,M.plus z.2.1 (M.z::z.2.2))) := by
      apply Primrec₂.mk
      have w := Primrec.snd (α := List D) (β := D × List D × List D)
      have t := Primrec.snd.comp w
      exact (Primrec.list_cons.comp (Primrec.fst.comp w) (Primrec.fst.comp t)).pair
        (M.plus_pr.comp (Primrec.fst.comp t)
          (Primrec.list_cons.comp (Primrec.const M.z) (Primrec.snd.comp t)))
    exact Primrec.list_foldr Primrec.id (Primrec.const ([],[])) g
  exact Primrec.snd.comp p

@[simp] theorem pol_diff (l : List D) :
    M.pol w (M.diff l) = derivative (M.pol w l) := by
  suffices (M.dual l).1 = l ∧ M.pol w (M.dual l).2 = derivative (M.pol w l) from this.2
  induction l with
  | nil => simp [dual]
  | cons d l ih =>
    change d :: (M.dual l).1 = _ ∧
      M.pol w (M.plus (M.dual l).1 (M.z::(M.dual l).2)) = _
    rw [ih.1,pol_plus,pol_z,ih.2,pol_cons,map_add,derivative_C,derivative_mul,
      derivative_X,one_mul,zero_add]
    exact ⟨rfl,rfl⟩

def up : RingData (List D) (Ω × ℝ) where
  ev u l := (M.pol u.1 l).eval u.2
  z := []
  o := [M.o]
  add := M.plus
  neg := M.opp
  mul := M.prod
  pa := M.plus_pr
  pn := M.opp_pr
  pm := M.prod_pr
  ez := by intro u; simp
  eo := by intro u; simp [M.eo]
  ea := by intros; simp
  en := by intros; simp
  em := by intros; simp

theorem up_ev (x : ℝ) (l : List D) :
    M.up.ev (w,x) l = (M.pol w l).eval x := rfl

#print axioms up
#print axioms pol_diff
end RingData
end RealDec
end
