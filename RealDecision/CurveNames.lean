import VectorNames
import FastField
import SliceField

/-! # Uniform computation of the projected quadratic curves -/
open GridCode GridCode.Board GridCode.Pen EffectiveBoard SliceField
open scoped Classical
noncomputable section
namespace RealDec

theorem index_pr (e l : ℕ) : Primrec (fun j => Kit.index e j l) := by
  have p : Primrec₂ (fun _ : ℕ => fun n : ℕ => Tape.factor 1 * n) :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.const _) Primrec.snd)
  apply ((pr_iter p).comp (Primrec.const (0,Kit.index e 0 l)) Primrec.id).of_eq
  intro j
  change (fun n => Tape.factor 1 * n)^[j] (Kit.index e 0 l) = _
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,Kit.idxJ]

theorem quadratic (e l : ℕ) {x y z : ℝ} (a : x ∈ field) (b : y ∈ field) (c : z ∈ field) :
    Fast (fun j => x + ((Kit.index e j l:ℝ) - 1) * y +
      ((Kit.index e j l:ℝ)^2 - 1) * z) := by
  have v := Fast.nat (index_pr e l).to_comp
  simpa only [sq] using ((from_field a).add ((v.sub Fast.one).mul (from_field b))).add
    (((v.mul v).sub Fast.one).mul (from_field c))

theorem computes : Computes field := by
  intro m e l p hp a ha b hb pos
  have s : Fast (fun j => (curve e l p a b j).2) := quadratic e l hp.2 ha.2 hb.2
  apply vector_names
  intro i
  have t : Fast (fun j => (curve e l p a b j).1 i) :=
    quadratic e l (hp.1 i) (ha.1 i) (hb.1 i)
  exact (s.inv (fun j => (pos j).ne')).mul t

#print axioms computes
end RealDec
end
