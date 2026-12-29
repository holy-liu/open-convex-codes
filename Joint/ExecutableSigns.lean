import ExecutableQuery

/-! # Realization of a finite conjunction of prescribed polynomial signs -/
namespace RealEngine

abbrev Tests (D : Type) := List (List D × ℤ)
namespace Ops
variable {D : Type} (M : Ops D)

def factor (z : List D × ℤ) : Tests D :=
  let r := M.prod z.1 z.1
  if z.2 = 0 then [([M.o],2),(r,-2)]
  else if z.2 = 1 ∨ z.2 = -1 then [(r,1),z] else []

def times (v u : Tests D) :=
  v.flatMap fun r => u.map fun t => (M.prod r.1 t.1,r.2*t.2)

def series (l : Tests D) :=
  l.foldr (fun z u => M.times (M.factor z) u) [([M.o],1)]

def count (p : List D) : Tests D → Tree D ℤ
  | [] => pure 0
  | z::zs => do
    let n ← M.query p z.1
    let k ← count p zs
    pure (z.2*n + k)

def roots (p : List D) (l : Tests D) : Tree D Bool :=
  (fun a => decide (0 < a)) <$> M.count p (M.series l)

def product : Tests D → Tree D (List D)
  | [] => pure [M.o]
  | z::zs => do
    let n ← size z.1
    let p ← product zs
    pure (if n = 0 then p else M.prod z.1 p)

def endTest (l : Tests D) (upper : Bool) : Tree D Bool :=
  Tree.all (fun z => (fun x => decide (x = z.2)) <$> M.infinity z.1 upper) l

def feasible (l : Tests D) : Tree D Bool :=
  (M.endTest l true).either fun _ => (M.endTest l false).either fun _ => do
    let p ← M.product l
    (M.roots p l).either fun _ => M.roots (M.diff p) l

end Ops
end RealEngine

open RealDec Polynomial
noncomputable section
namespace RealEngine
variable {D Ω : Type} [Primcodable D] (M : RingData D Ω) (w : Ω)

theorem series_eq (l : Tests D) :
    (ops M).series l = RealDec.expand [M.o] M.prod l := rfl

theorem count_ok (p : List D) (l : Tests D) :
    Tree.run (sign M w) ((ops M).count p l) = score (M.pol w) (M.pol w p) l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [Ops.count,Tree.run_bind,Tree.run_bind,Tree.run_pure,query_ok,ih]
    simp [score]

theorem roots_ok (p : List D) (l : Tests D) :
    Tree.run (sign M w) ((ops M).roots p l) = true ↔ ∃ x ∈ zeros (M.pol w p), meets (M.pol w) l x := by
  rw [Ops.roots,Tree.run_map,count_ok,series_eq,decide_eq_true_iff]
  exact root_test (M.pol w) (one := [M.o]) (by simp [M.eo]) (M.pol_prod w) _ _

theorem product_ok (l : Tests D) :
    Tree.run (sign M w) ((ops M).product l) = M.master l w := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [Ops.product,Tree.run_bind,Tree.run_bind,Tree.run_pure,ih,size_ok]
    change _ = if M.pol w z.1 = 0 then M.master l w else M.prod z.1 (M.master l w)
    by_cases t : M.pol w z.1 = 0
    · rw [if_pos (len_eq.mpr t),if_pos t]
    rw [if_neg (mt len_eq.mp t),if_neg t]
    rfl

theorem feasible_ok (l : Tests D) :
    Tree.run (sign M w) ((ops M).feasible l) = true ↔ ∃ x, meets (M.pol w) l x := by
  rw [Ops.feasible,Tree.run_either,Tree.run_either,Tree.run_bind,
    product_ok,Tree.run_either,sample (M.pol w) (M.master_spec l w).2]
  simp only [Bool.or_eq_true,Ops.endTest,Tree.run_all,Tree.run_map,infinity_ok,if_true,
    Bool.false_eq_true,if_false,decide_eq_true_eq,roots_ok]
  change _ ∨ _ ∨ _ ∨ (∃ x ∈ zeros (M.pol w (M.diff (M.master l w))), meets (M.pol w) l x) ↔ _
  rw [RingData.pol_diff]

end RealEngine
end
#print axioms RealEngine.feasible_ok
