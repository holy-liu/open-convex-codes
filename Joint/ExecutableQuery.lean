import SignTree
import RealElim

/-! # Executable signed pseudo-remainders and Tarski queries -/
namespace RealEngine
open RealEngine.Tree
variable {D : Type}

def size : List D → Tree D ℕ
  | [] => pure 0
  | a::p => do
      let n ← size p
      if n = 0 then
        let x ← read a
        pure (if x = 0 then 0 else 1)
      else pure (n+1)

abbrev State (D : Type) := List D × List D × ℤ × ℤ

namespace Ops
variable (M : Ops D)

def head (p : List D) (n : ℕ) := p.getD (n-1) M.z

def infinity (p : List D) (positive : Bool) : Tree D ℤ := do
  let n ← size p
  let x ← read (M.head p n)
  pure (if positive then x else x * (-1)^(n-1))

def cut (p q : List D) (u v : ℕ) :=
  let a := M.head p u
  let b := M.head q v
  M.plus (M.scale (M.mul a a) q)
    (M.opp (M.scale (M.mul b a) (M.shift p ((v-1)-(u-1)))))

def reduce (z : State D) : Tree D (State D) := do
  let (p,q,a,b) := z
  let u ← size p
  if u = 0 then pure z else
    let v ← size q
    if u ≤ v then pure (p,M.cut p q u v,a,b) else
      let x ← read (M.head p u)
      let y ← read (M.head q v)
      let diff := x*y - x * (-1)^(u-1) * (y * (-1)^(v-1))
      pure (q,p,a+b*diff,-b)

def iterate : ℕ → State D → Tree D (State D)
  | 0,z => pure z
  | n+1,z => M.reduce z >>= iterate n

def index (p q : List D) : Tree D ℤ :=
  (fun t => t.2.2.1) <$> M.iterate (2*(p.length + q.length)+1) (p,q,0,1)

def query (p q : List D) : Tree D ℤ := M.index p (M.prod (M.diff p) q)

end Ops
end RealEngine

open RealDec Polynomial
noncomputable section
namespace RealEngine
variable {D Ω : Type} [Primcodable D] (M : RingData D Ω) (w : Ω)

def ops : Ops D := ⟨M.z,M.o,M.add,M.neg,M.mul⟩
def sign (p : D) := sg (M.ev w p)
theorem ops_up : ops M.up = (ops M).up := rfl
theorem ops_ground : ops ground = Ops.ints := rfl

@[simp] theorem size_ok (p : List D) :
    Tree.run (sign M w) (size p) = len (M.pol w p) := by
  induction p with
  | nil => exact len_zero.symm
  | cons a p ih =>
    rw [size,Tree.run_bind,ih,RingData.pol_cons,len_step]
    by_cases h : len (M.pol w p) = 0
    · rw [if_pos h,Tree.run_bind,Tree.run_read,Tree.run_pure,h]
      simp [sign]
    rw [if_neg h,Tree.run_pure,if_neg (fun b => h b.2)]

@[simp] theorem head_ok (p : List D) :
    (ops M).head p (len (M.pol w p)) = M.lead p w := by
  rw [Ops.head,len_pred]
  rfl

@[simp] theorem sign_lead (p : List D) : sign M w (M.lead p w) = posEnd (M.pol w p) := by
  rw [sign,RingData.ev_lead]
  rfl

@[simp] theorem infinity_ok (p : List D) (positive : Bool) :
    Tree.run (sign M w) ((ops M).infinity p positive) =
      (if positive then posEnd (M.pol w p) else negEnd (M.pol w p)) := by
  simp only [Ops.infinity,Tree.run_bind,Tree.run_read,Tree.run_pure,size_ok,head_ok,sign_lead,
    len_pred,negEnd]

theorem cut_ok (p q : List D) :
    (ops M).cut p q (len (M.pol w p)) (len (M.pol w q)) = M.remove p q w := by
  simp only [Ops.cut,head_ok,len_pred]
  rfl

@[simp] theorem step_ok (z : State D) :
    Tree.run (sign M w) ((ops M).reduce z) = M.step z w := by
  obtain ⟨p,q,a,b⟩ := z
  simp only [Ops.reduce,Tree.run_bind,size_ok,RingData.step,len_eq]
  split
  · rfl
  rw [Tree.run_bind,size_ok]
  split
  · rw [Tree.run_pure,cut_ok]
  simp only [Tree.run_bind,Tree.run_read,Tree.run_pure,head_ok,sign_lead,len_pred,negEnd]

theorem iteration_ok (n : ℕ) (z : State D) :
    Tree.run (sign M w) ((ops M).iterate n z) = (fun u => M.step u w)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n h => rw [Ops.iterate,Tree.run_bind,step_ok,h,Function.iterate_succ_apply]

theorem index_ok (p q : List D) :
    Tree.run (sign M w) ((ops M).index p q) = RealDec.index (M.pol w p) (M.pol w q) := by
  let n := 2*(p.length+q.length)+1
  have h : cost (M.pol w p) (M.pol w q) ≤ n := by
    have := M.len_bound w p
    have := M.len_bound w q
    unfold cost n
    split <;> omega
  rw [Ops.index,Tree.run_map,iteration_ok]
  change (M.decode w ((fun z => M.step z w)^[n] (p,q,0,1))).2.2.1 = _
  rw [RingData.decode_iter]
  change (update^[n] (M.pol w p,M.pol w q,0,1)).2.2.1 = _
  rw [run_index _ _ _ _ _ h,one_mul,zero_add]

@[simp] theorem query_ok (p q : List D) :
    Tree.run (sign M w) ((ops M).query p q) = RealDec.query (M.pol w p) (M.pol w q) := by
  rw [Ops.query,index_ok]
  change RealDec.index _ (M.pol w (M.prod (M.diff p) q)) = _
  simp [RealDec.query]

end RealEngine
end
#print axioms RealEngine.query_ok
