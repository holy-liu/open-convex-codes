import BoardCheck
import Mathlib.Computability.Halting

namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

variable {B H : Type} [Fintype B] [Fintype H] {A : Template B H} {e : ℕ} {L : Lists}

namespace Check
open Nat.Partrec.Code
open Encodable

variable {D : Type} [Primcodable D]

theorem approx {p : D → Prop} (h : REPred p) :
    ∃ q : D → ℕ → Prop, PrimrecRel q ∧ ∀ x, p x ↔ ∃ n, q x n := by
  unfold REPred Partrec at h
  obtain ⟨c,eq⟩ := exists_code.mp h
  refine ⟨fun x k => (evaln k c (Encodable.encode x)).isSome = true,?_,?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))) (Primrec.const true)
  intro x
  have d : (c.eval (Encodable.encode x)).Dom ↔ p x := by
    rw [eq]
    simp [Part.assert]
  rw [← d,Part.dom_iff_mem]
  simp only [evaln_complete,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

theorem enumerate {q : D → ℕ → Prop} (h : PrimrecRel q) :
    REPred (fun x => ∃ n, q x n) := by
  have r : Computable₂ (fun x n => decide (q x n)) :=
    (PrimrecPred.decide h).to_comp
  have u : Partrec₂ (fun x n => Part.some (decide (q x n))) := r
  apply (Partrec.rfind u).dom_re.of_eq
  intro x
  apply Nat.rfind_dom.trans
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨n,of_decide_eq_true (Part.mem_some_iff.mp h).symm⟩
  · rintro ⟨n,h⟩
    exact ⟨n,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

theorem exists_list {p : D → Lists → Prop} (h : REPred (fun x : D × Lists => p x.1 x.2)) :
    REPred (fun x => ∃ L, p x L) := by
  obtain ⟨q,hq,g⟩ := approx h
  let readL := fun m : ℕ => (Encodable.decode (α := Lists) m).getD []
  have rd : Primrec readL := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  let test := fun (x : D) (n : ℕ) => q (x,readL n.unpair.1) n.unpair.2
  have pt : PrimrecRel test := by
    have u := Primrec.unpair.comp (Primrec.snd (α := D) (β := ℕ))
    exact hq.comp (Primrec.fst.pair (rd.comp (Primrec.fst.comp u))) (Primrec.snd.comp u)
  apply (enumerate pt).of_eq
  intro x
  constructor
  · rintro ⟨n,v⟩
    exact ⟨_,(g (x,_)).mpr ⟨_,v⟩⟩
  · rintro ⟨l,v⟩
    obtain ⟨k,a⟩ := (g (x,l)).mp v
    exact ⟨Nat.pair (Encodable.encode l) k,by simpa [test,readL] using a⟩

theorem accepts (A : Template B H) (h : REPred target) : REPred (compliant A) := by
  obtain ⟨q,hq,g⟩ := approx h
  apply exists_list (p := fun e L => A.Valid e L ∧ target (width B H e,L))
  let p := fun (x : ℕ × Lists) (n : ℕ) =>
    A.Valid x.1 x.2 ∧ q (width B H x.1,x.2) n
  have hp : PrimrecRel p := by
    exact ((valid A).comp Primrec.fst).and
      (hq.comp (((width_pr B H).comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  apply (enumerate hp).of_eq
  intro x
  simp only [p,g,exists_and_left]

end Check

theorem transfer {J T : Type} [Fintype J] [Fintype T]
    {k : J → ℕ} (hk : ∀ j, 1 ≤ k j) (r : Rules J T) (i : J)
    {p : ℕ → Prop} (yes : ∀ e, p e → Good k r i e)
    (no : ∀ e, Weak k r i e → p e) (h : REPred target) : REPred p := by
  obtain ⟨s⟩ := size_exists k hk
  obtain ⟨S,R⟩ := (ready s).exists
  apply (Check.accepts (spec s S r i) h).of_eq
  intro e
  constructor
  · intro c
    obtain ⟨d,⟨u⟩⟩ := c.model
    exact no e (u.weak R)
  · intro a
    obtain ⟨v⟩ := draw (yes e a) s S
    exact v.output

#print axioms transfer
end GridCode.Board
