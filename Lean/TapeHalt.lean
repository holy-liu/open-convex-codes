import TapePrim
import Mathlib.Computability.Halting

namespace GridCode.Tape
open Filter
open scoped Classical

open Board
open Nat.Partrec

theorem graph_pair {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    Force (fun x => f (x 0) (x 1) = x 2) := by
  have v := Graph.of_prim (Nat.Primrec'.prim_iff₂.mpr h)
    (fun i => i.val) 2
  apply v.of_iff
  intro x
  simp

theorem on_axis {p : ℕ → Prop} (h : REPred p) : Force (fun x => p (x 0)) := by
  obtain ⟨q,hq,g⟩ := Check.approx h
  let f := fun i j => if q i j then 0 else 1
  have v : Primrec₂ f := Primrec.ite hq (Primrec.const 0) (Primrec.const 1)
  have mark := ((graph_pair v).and (Force.zero 2)).proj 2
  apply (mark.proj 1).of_iff
  intro x
  simp [Finsupp.update_apply,f,g]

def halts (e : ℕ) : Prop := ((Denumerable.ofNat Code e).eval 0).Dom

theorem halts_re : REPred halts := by
  have h := ComputablePred.halting_problem_re 0
  unfold REPred at h
  exact h.comp (Primrec.ofNat Code).to_comp

theorem not_re : ¬REPred (fun e => ¬ halts e) := by
  intro h
  unfold REPred at h
  apply ComputablePred.halting_problem_not_re 0
  have a : REPred (fun c : Code => ¬ halts (Encodable.encode c)) :=
    h.comp Primrec.encode.to_comp
  simpa [halts] using a

#print axioms on_axis
#print axioms not_re
end GridCode.Tape
