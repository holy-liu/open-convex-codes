import Mathlib.Data.Int.Basic

/-! # A lazy program for arithmetic with sign queries

A node requests the sign of a coefficient. Later queries may depend on
the answer. No list of all possible sign tables is needed at run time.
-/
namespace RealEngine

inductive Tree (D A : Type) where
  | done : A → Tree D A
  | ask : D → (ℤ → Tree D A) → Tree D A

namespace Tree
variable {D A B : Type}

def bind : Tree D A → (A → Tree D B) → Tree D B
  | .done a, k => k a
  | .ask d p, k => .ask d fun x => bind (p x) k

instance : Monad (Tree D) where
  pure := done
  bind := bind

def run (sign : D → ℤ) : Tree D A → A
  | .done a => a
  | .ask d p => run sign (p (sign d))

def read (d : D) : Tree D ℤ := .ask d .done

@[simp] theorem run_done (s : D → ℤ) (a : A) : run s (.done a) = a := rfl
@[simp] theorem run_pure (s : D → ℤ) (a : A) : run s (pure a) = a := rfl
@[simp] theorem run_read (s : D → ℤ) (d : D) : run s (read d) = s d := rfl

@[simp] theorem run_bind (s : D → ℤ) (p : Tree D A) (k : A → Tree D B) :
    run s (p >>= k) = run s (k (run s p)) := by
  change run s (bind p k) = _
  induction p with
  | done => rfl
  | ask d p ih => exact ih (s d)

@[simp] theorem run_map (s : D → ℤ) (f : A → B) (p : Tree D A) :
    run s (f <$> p) = f (run s p) := by
  exact run_bind s p (fun a => pure (f a))

def both (p : Tree D Bool) (q : Unit → Tree D Bool) : Tree D Bool :=
  p >>= fun b => if b then q () else pure false

def either (p : Tree D Bool) (q : Unit → Tree D Bool) : Tree D Bool :=
  p >>= fun b => if b then pure true else q ()

@[simp] theorem run_both (s : D → ℤ) (p : Tree D Bool) (q : Unit → Tree D Bool) :
    run s (both p q) = (run s p && run s (q ())) := by
  unfold both
  rw [run_bind]
  cases run s p <;> rfl

@[simp] theorem run_either (s : D → ℤ) (p : Tree D Bool) (q : Unit → Tree D Bool) :
    run s (either p q) = (run s p || run s (q ())) := by
  unfold either
  rw [run_bind]
  cases run s p <;> rfl

def all (f : A → Tree D Bool) : List A → Tree D Bool
  | [] => pure true
  | x::xs => (f x).both (fun _ => all f xs)

def any (f : A → Tree D Bool) : List A → Tree D Bool
  | [] => pure false
  | x::xs => (f x).either (fun _ => any f xs)

@[simp] theorem run_all (s : D → ℤ) (p : A → Tree D Bool) (l : List A) :
    run s (all p l) ↔ ∀ x ∈ l, run s (p x) = true := by
  induction l <;> simp [all, *]

@[simp] theorem run_any (s : D → ℤ) (p : A → Tree D Bool) (l : List A) :
    run s (any p l) ↔ ∃ x ∈ l, run s (p x) = true := by
  induction l <;> simp [any, *]

end Tree

structure Ops (D : Type) where
  z : D
  o : D
  add : D → D → D
  neg : D → D
  mul : D → D → D

namespace Ops
variable {D : Type} (M : Ops D)

def plus (l k : List D) :=
  (List.range (max l.length k.length)).map fun i => M.add (l.getD i M.z) (k.getD i M.z)

def opp (l : List D) := l.map M.neg
def scale (x : D) (l : List D) := l.map (M.mul x)
def prod (l k : List D) := l.foldr (fun d r => M.plus (M.scale d k) (M.z::r)) []
def shift (l : List D) (n : ℕ) := List.replicate n M.z ++ l
def diff (l : List D) :=
  (l.foldr (fun d v => (d::v.1,M.plus v.1 (M.z::v.2))) (([],[]) : List D × List D)).2

def up : Ops (List D) := ⟨[],[M.o],M.plus,M.opp,M.prod⟩
def ints : Ops ℤ := ⟨0,1,(· + ·),(- ·),(· * ·)⟩

end Ops
end RealEngine
#print axioms RealEngine.Tree.run_bind
