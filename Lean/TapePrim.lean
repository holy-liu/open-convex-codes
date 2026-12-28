import TapeGraph
import Mathlib.Computability.Primrec.List

namespace GridCode.Tape
open Filter
open scoped Classical

open List.Vector

namespace Graph
variable {n : ℕ} {f : Vec n → ℕ} {g : Vec (n+2) → ℕ}

theorem prec_core (hf : Graph f) (hg : Graph g) (a : Axes n) (u v : ℕ) :
    Force (fun x => Nat.rec (f (dataAt a x))
      (fun y z => g (y ::ᵥ z ::ᵥ dataAt a x)) (x u) = x v) := by
  let i := Finset.univ.sup a + u + v + 1
  let j := i+1
  let k := i+2
  have lt (t : Fin n) : a t < i := by
    have h := Finset.le_sup (f := a) (Finset.mem_univ t)
    unfold i
    omega
  have ai (t : Fin n) : a t ≠ i := (lt t).ne
  have aj (t : Fin n) : a t ≠ j := by have := lt t; unfold j; omega
  have ak (t : Fin n) : a t ≠ k := by have := lt t; unfold k; omega
  have ji : j ≠ i := by unfold j; omega
  have ki : k ≠ i := by unfold k; omega
  have jk : j ≠ k := by unfold j k; omega
  let V (t : ℕ) (z : Vec n) : ℕ := Nat.rec (f z) (fun y w => g (y ::ᵥ w ::ᵥ z)) t
  let F (x : Point) := V (x i) (dataAt a x)
  let G (x : Point) := g (x i ::ᵥ x k ::ᵥ dataAt a x)
  have hs : Small F := ((Small.coord i).prod (small_data a)).map (fun p => V p.1 p.2)
  have fj (x : Point) (m : ℕ) : F (x.update j m) = F x := by
    simp only [F,data_update a aj,update_at ji.symm]
  have fk (x : Point) (m : ℕ) : F (x.update k m) = F x := by
    simp only [F,data_update a ak,update_at ki.symm]
  have z : Force (fun x => x i = 0 ∧ F x = x j) := by
    apply ((Force.zero i).and (hf a j)).of_iff
    intro x
    refine and_congr_right fun h => ?_
    rw [show F x = f (dataAt a x) by simp [F,h,V]]
  have t : Force (fun x => G x = x j) := by
    apply (hg (extend i (extend k a)) j).of_iff
    intro x
    rw [data_cons,data_cons]
  have rule (x : Point) (eq : F x = x k) : F (bump i x) = G x := by
    have data : dataAt a (bump i x) = dataAt a x := by
      apply List.Vector.ext
      intro l
      rw [data_get,data_get,away (ai l)]
    unfold F G
    rw [data,here,← eq]
  have h := Force.iterate i j k ji ki jk F G hs fj fk z t rule
  have ui : u ≠ i := by unfold i; omega
  have vj : v ≠ j := by unfold j i; omega
  apply ((h.subst ui).subst vj).of_iff
  intro x
  simp only [F,update_at ji,update_at (show u ≠ j by unfold j i; omega),
    data_update a ai,data_update a aj,Finsupp.update_apply]
  simp [V]

theorem prec (hf : Graph f) (hg : Graph g) :
    Graph (fun v : Vec (n+1) =>
      Nat.rec (f v.tail) (fun y z => g (y ::ᵥ z ::ᵥ v.tail)) v.head) := by
  intro a j
  apply (prec_core hf hg (fun t => a t.succ) (a 0) j).of_iff
  intro x
  simp only [data_head,data_tail]

theorem of_prim (h : Nat.Primrec' f) : Graph f := by
  induction h with
  | zero =>
    intro _ j
    exact (Force.zero j).of_iff fun _ => eq_comm
  | succ =>
    intro a j
    apply (Force.succ (a 0) j).of_iff
    intro x
    simp only [data_head]
  | get t =>
    intro a j
    apply (Force.equal (a t) j).of_iff
    intro x
    simp only [data_get]
  | comp h _ _ u v => exact u.comp v
  | prec _ _ u v => exact u.prec v

end Graph

#print axioms Graph.of_prim
end GridCode.Tape
