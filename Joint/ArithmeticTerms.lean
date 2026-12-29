import ExecutableRay

/-! # Arithmetic terms for a parameter and three spatial coordinates

Fractions are compiled with positive denominators. Division by zero
returns zero, including on singular boundaries of a chart.
-/
open RealDec
namespace RealEngine

inductive E where
  | rat (q : ℚ)
  | t | x | y | z
  | plus (a b : E)
  | opp (a : E)
  | times (a b : E)
  | quotient (a b : E)

namespace E

instance : Add E := ⟨plus⟩
instance : Neg E := ⟨opp⟩
instance : Sub E := ⟨fun a b => a + -b⟩
instance : Mul E := ⟨times⟩
instance : Div E := ⟨quotient⟩
instance (n : ℕ) : OfNat E n := ⟨rat n⟩
def nat (n : ℕ) : E := rat n

def M := Ops.ints.up.up.up.up
def lit (a : ℤ) : P4 := [[[[a]]]]
def compile : E → Tree P4 (P4 × P4)
  | .rat q => pure (lit q.num,lit q.den)
  | .t => pure ([[[[0,1]]]],M.o)
  | .x => pure ([[[[],[1]]]],M.o)
  | .y => pure ([[[],[[1]]]],M.o)
  | .z => pure ([[],[[[1]]]],M.o)
  | .plus a b => do
    let p ← compile a
    let q ← compile b
    pure (M.add (M.mul p.1 q.2) (M.mul q.1 p.2),M.mul p.2 q.2)
  | .opp a => do
    let p ← compile a
    pure (M.neg p.1,p.2)
  | .times a b => do
    let p ← compile a
    let q ← compile b
    pure (M.mul p.1 q.1,M.mul p.2 q.2)
  | .quotient a b => do
    let p ← compile a
    let q ← compile b
    let r ← Tree.read q.1
    if r = 0 then pure (M.z,M.o)
    else pure (M.mul (M.mul p.1 q.2) q.1,M.mul (M.mul p.2 q.1) q.1)

noncomputable section
variable (u v w h : ℝ)

def val : E → ℝ
  | .rat q => q
  | .t => u
  | .x => v
  | .y => w
  | .z => h
  | .plus a b => val a + val b
  | .opp a => -val a
  | .times a b => val a * val b
  | .quotient a b => val a / val b

@[simp] theorem val_rat (q : ℚ) : val u v w h (rat q) = q := rfl
@[simp] theorem val_nat (n : ℕ) : val u v w h (nat n) = n := by simp [nat]
@[simp] theorem val_num (n : ℕ) :
    val u v w h (OfNat.ofNat n) = (n:ℝ) := by change ((n:ℚ):ℝ) = _; simp
@[simp] theorem val_t : val u v w h t = u := rfl
@[simp] theorem val_x : val u v w h x = v := rfl
@[simp] theorem val_y : val u v w h y = w := rfl
@[simp] theorem val_z : val u v w h z = h := rfl
@[simp] theorem val_add (a b : E) : val u v w h (a+b) = val u v w h a + val u v w h b := rfl
@[simp] theorem val_neg (a : E) : val u v w h (-a) = -val u v w h a := rfl
@[simp] theorem val_sub (a b : E) : val u v w h (a-b) = val u v w h a - val u v w h b :=
  (sub_eq_add_neg ..).symm
@[simp] theorem val_mul (a b : E) : val u v w h (a*b) = val u v w h a * val u v w h b := rfl
@[simp] theorem val_div (a b : E) : val u v w h (a/b) = val u v w h a / val u v w h b := rfl

abbrev R := RealDec.ground.up.up.up.up
abbrev point := (((((),u),v),w),h)
abbrev ev := R.ev (point u v w h)
abbrev observe := sign R (point u v w h)

theorem literal (a : ℤ) : ev u v w h (lit a) = a := by
  simp only [ev,R,lit,point,RingData.eval_old]
  rfl

theorem compile_ok (a : E) :
    let p := Tree.run (observe u v w h) (compile a)
    0 < ev u v w h p.2 ∧ ev u v w h p.1 = val u v w h a * ev u v w h p.2 := by
  have eo : ev u v w h M.o = 1 := R.eo _
  have ez : ev u v w h M.z = 0 := R.ez _
  have em (a b) : ev u v w h (M.mul a b) = ev u v w h a * ev u v w h b := R.em _ _ _
  have ea (a b) : ev u v w h (M.add a b) = ev u v w h a + ev u v w h b := R.ea _ _ _
  have en (a) : ev u v w h (M.neg a) = - ev u v w h a := R.en _ _
  induction a with
  | rat q =>
    simp only [compile,Tree.run_pure,val,literal,Int.cast_natCast]
    have p : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    exact ⟨p,by rw [Rat.cast_def,div_mul_cancel₀ _ p.ne']⟩
  | t =>
    simp only [compile,Tree.run_pure,val,eo,mul_one,zero_lt_one,true_and]
    exact (show ev u v w h [[[RealDec.ground.variableX]]] = u by
      simp only [ev,point,R,RingData.eval_old,RingData.eval_new])
  | x =>
    simp only [compile,Tree.run_pure,val,eo,mul_one,zero_lt_one,true_and]
    exact (show ev u v w h [[RealDec.ground.up.variableX]] = v by
      simp only [ev,point,R,RingData.eval_old,RingData.eval_new])
  | y =>
    simp only [compile,Tree.run_pure,val,eo,mul_one,zero_lt_one,true_and]
    exact (show ev u v w h [RealDec.ground.up.up.variableX] = w by
      simp only [ev,point,R,RingData.eval_old,RingData.eval_new])
  | z =>
    simp only [compile,Tree.run_pure,val,eo,mul_one,zero_lt_one,true_and]
    exact RealDec.ground.up.up.up.eval_new ((((),u),v),w) h
  | opp a i =>
    simp only [compile,Tree.run_bind,Tree.run_pure,val,en,i.2,neg_mul]
    exact ⟨i.1,trivial⟩
  | plus a b i j =>
    simp only [compile,Tree.run_bind,Tree.run_pure,val,ea,em,i.2,j.2]
    exact ⟨mul_pos i.1 j.1,by ring⟩
  | times a b i j =>
    simp only [compile,Tree.run_bind,Tree.run_pure,val,em,i.2,j.2]
    exact ⟨mul_pos i.1 j.1,by ring⟩
  | quotient a b i j =>
    rw [compile,Tree.run_bind,Tree.run_bind,Tree.run_bind,Tree.run_read,val]
    by_cases k : observe u v w h (Tree.run (observe u v w h) b.compile).1 = 0
    · rw [if_pos k]
      have r := sg_eq_zero.mp k
      change ev u v w h _ = 0 at r
      rw [j.2] at r
      have z0 := (mul_eq_zero.mp r).resolve_right j.1.ne'
      simp only [Tree.run_pure,eo,ez,z0,div_zero,zero_mul,zero_lt_one,and_self]
    rw [if_neg k]
    have r := mt sg_eq_zero.mpr k
    change ev u v w h _ ≠ 0 at r
    rw [j.2] at r
    have nz := left_ne_zero_of_mul r
    simp only [Tree.run_pure,em,i.2,j.2]
    constructor
    · rw [mul_assoc]
      exact mul_pos i.1 (mul_self_pos.mpr r)
    field_simp
end
end E
end RealEngine
#print axioms RealEngine.E.compile_ok
