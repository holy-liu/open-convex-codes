import Mathlib.Computability.PartrecCode

/-! # Small constructive certificates for elementary program fragments -/
open Nat.Partrec Encodable
namespace CodeBuilder

structure Builds (f : ℕ → ℕ) where
  prog : Code
  runs : ∀ n, prog.eval n = Part.some (f n)

theorem eval_comp (a b : Code) (n v : ℕ) (h : b.eval n = Part.some v) :
    (a.comp b).eval n = a.eval v := by
  change (b.eval n).bind a.eval = _
  rw [h]
  exact Part.bind_some v a.eval

namespace Builds
variable {f g h : ℕ → ℕ}

def id : Builds (fun n => n) := ⟨Code.id,Code.eval_id⟩
def zero : Builds (fun _ => 0) := ⟨.zero,fun _ => rfl⟩
def succ : Builds Nat.succ := ⟨.succ,fun _ => rfl⟩
def left : Builds (fun n => n.unpair.1) := ⟨.left,fun _ => rfl⟩
def right : Builds (fun n => n.unpair.2) := ⟨.right,fun _ => rfl⟩

def both (u : Builds f) (v : Builds g) : Builds (fun n => Nat.pair (f n) (g n)) where
  prog := .pair u.prog v.prog
  runs n := by simp [Code.eval,u.runs,v.runs,Seq.seq]

def seq (u : Builds f) (v : Builds g) : Builds (fun n => f (g n)) where
  prog := .comp u.prog v.prog
  runs n := by rw [eval_comp _ _ _ _ (v.runs n),u.runs]

def pred : Builds Nat.pred := by
  let c := Code.prec .zero (.comp .left .right)
  have t (n : ℕ) : c.eval (Nat.pair 0 n) = Part.some n.pred := by
    induction n with
    | zero => unfold c; rw [Code.eval_prec_zero]; rfl
    | succ n ih =>
      unfold c at *
      rw [Code.eval_prec_succ,ih]
      simp only [Part.bind_eq_bind,Part.bind_some]
      simpa only [seq,left,right,Nat.unpair_pair,Nat.pred_succ] using
        (left.seq right).runs (Nat.pair 0 (Nat.pair n n.pred))
  exact ⟨.comp c (zero.both id).prog,fun n => by rw [eval_comp _ _ _ _ ((zero.both id).runs n),t]⟩

def fork (c : Builds f) (yes : Builds g) (no : Builds h) :
    Builds (fun n => if f n = 0 then g n else h n) := by
  let s := Code.prec .left (.comp .right .left)
  have run (a b k : ℕ) : s.eval (Nat.pair (Nat.pair a b) k) =
      Part.some (if k = 0 then a else b) := by
    induction k with
    | zero => simp [s,Code.eval]
    | succ k ih =>
      unfold s at *
      rw [Code.eval_prec_succ,ih]
      simp only [Part.bind_eq_bind,Part.bind_some]
      simpa only [seq,left,right,Nat.unpair_pair,Nat.succ_ne_zero,if_false] using
        (right.seq left).runs (Nat.pair (Nat.pair a b) (Nat.pair k (if k = 0 then a else b)))
  let z := (yes.both no).both c
  exact ⟨.comp s z.prog,fun n => by rw [eval_comp _ _ _ _ (z.runs n)]; exact run _ _ _⟩

def iterate (u : Builds f) (init : Builds g) (count : Builds h) :
    Builds (fun n => f^[h n] (g n)) := by
  let step := u.seq (right.seq right)
  let p := Code.prec Code.id step.prog
  have run (a k : ℕ) : p.eval (Nat.pair a k) = Part.some (f^[k] a) := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      unfold p at *
      rw [Code.eval_prec_succ,ih]
      simp [step.runs,Function.iterate_succ_apply']
  let z := init.both count
  exact ⟨.comp p z.prog,fun n => by rw [eval_comp _ _ _ _ (z.runs n)]; exact run _ _⟩

end Builds
end CodeBuilder
#print axioms CodeBuilder.Builds.pred
#print axioms CodeBuilder.Builds.fork
#print axioms CodeBuilder.Builds.iterate

/-! # A partial program that runs its continuation exactly when a test is nonzero -/
open Nat.Partrec Encodable
namespace CodeBuilder

def loop : Code := .rfind' (Code.const 1)

theorem loop_empty (n : ℕ) : loop.eval n = Part.none := by
  apply Part.ext
  intro v
  refine iff_of_false ?_ (Part.notMem_none _)
  intro h
  simp only [loop,Code.eval.eq_8,Nat.unpaired] at h
  obtain ⟨k,t,_⟩ := (Part.mem_map_iff _).mp h
  have a := Nat.rfind_spec t
  simp [Code.eval_const] at a

def guardNZ {f g : ℕ → ℕ} (c : Builds f) (y : Builds g) (b : Code) :=
  b.comp ((Code.prec Code.id loop).comp (y.both
    (c.fork (Builds.succ.seq Builds.zero) Builds.zero)).prog)

theorem eval_guard {f g : ℕ → ℕ} (c : Builds f) (y : Builds g) (b : Code) (n : ℕ) :
    (guardNZ c y b).eval n =
      if f n = 0 then Part.none else b.eval (g n) := by
  let u := y.both (c.fork (Builds.succ.seq Builds.zero) Builds.zero)
  change (((Code.prec Code.id loop).comp u.prog).eval n).bind b.eval = _
  rw [eval_comp _ _ _ _ (u.runs n)]
  split
  · rw [Code.eval_prec_succ,Code.eval_prec_zero,Code.eval_id]
    simp only [Part.bind_eq_bind,Part.bind_some,loop_empty]
    exact Part.bind_none b.eval
  rw [Code.eval_prec_zero,Code.eval_id]
  exact Part.bind_some _ _

end CodeBuilder
#print axioms CodeBuilder.loop_empty
#print axioms CodeBuilder.eval_guard

