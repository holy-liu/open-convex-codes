import BoardSerial
import Mathlib.Computability.Primrec.List

/-! # Fixed finite tests are primitive recursive, without a uniform synthesis claim -/
namespace GridCode.Board
open Set
open scoped Classical

namespace Check
variable {D E F : Type} [Primcodable D]

theorem fix (p : Prop) : PrimrecPred (fun _ : D => p) := by
  by_cases h : p
  · exact ⟨fun _ => isTrue h, Primrec.const true⟩
  · exact ⟨fun _ => isFalse h, Primrec.const false⟩

theorem all [Finite E] (P : E → D → Prop) (h : ∀ a, PrimrecPred (P a)) :
    PrimrecPred (fun x => ∀ a, P a x) := by
  let _ := Fintype.ofFinite E
  suffices ∀ s : Finset E, PrimrecPred (fun x => ∀ a ∈ s, P a x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (fix (D := D) True)
  | insert a s _ ih => simpa using (h a).and ih

theorem someOf [Finite E] (P : E → D → Prop) (h : ∀ a, PrimrecPred (P a)) :
    PrimrecPred (fun x => ∃ a, P a x) :=
  (all (fun a x => ¬ P a x) (fun a => (h a).not)).not.of_eq (by simp)

theorem mem {f : D → List ℕ} {g : D → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => g x ∈ f x) :=
  (Primrec.eq.exists_mem_list.comp hf hg).of_eq (by simp)

theorem over [Primcodable E] (P : E → D → Prop) {f : D → List E}
    (hf : Primrec f) (h : PrimrecRel P) :
    PrimrecPred (fun x => ∀ y ∈ f x, P y x) :=
  h.forall_mem_list.comp hf Primrec.id

theorem below (P : ℕ → D → Prop) {f : D → ℕ}
    (hf : Primrec f) (h : PrimrecRel P) :
    PrimrecPred (fun x => ∀ y < f x, P y x) :=
  (over P (Primrec.list_range.comp hf) h).of_eq (by simp)

def Test (f : D → E) : Prop := ∀ y, PrimrecPred (fun x => f x = y)

theorem Test.eval [Finite E] {f : D → E} (h : Test f) (P : E → Prop) :
    PrimrecPred (fun x => P (f x)) :=
  (someOf (fun y x => f x = y ∧ P y) (fun y => (h y).and (fix _))).of_eq (by simp)

theorem Test.prod {f : D → E} {g : D → F} (h : Test f) (v : Test g) :
    Test (fun x => (f x,g x)) := by
  rintro ⟨a,b⟩
  exact ((h a).and (v b)).of_eq (by simp)

theorem word [Finite E] {f : D → E → Prop} (h : ∀ a, PrimrecPred (fun x => f x a)) :
    Test f := by
  intro y
  apply (all (fun a x => f x a ↔ y a) _).of_eq
  · intro x
    exact ⟨fun p => funext fun a => propext (p a),fun q a => by rw [q]⟩
  · intro a
    by_cases p : y a
    · exact (h a).of_eq (by simp [p])
    · exact (h a).not.of_eq (by simp [p])

theorem set [Finite E] {f : D → Set E} (h : ∀ a, PrimrecPred (fun x => a ∈ f x)) :
    Test f := word h

variable (B H : Type) [Fintype B] [Fintype H]

theorem base {f : D → List ℕ} (hf : Primrec f) : Test (fun x => baseList B (f x)) :=
  word fun _ => mem hf (Primrec.const _)

theorem unit {f : D → List ℕ} {g : D → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Test (fun x => unitList B H (g x) (f x)) :=
  word fun _ => mem hf (Primrec.nat_add.comp (Primrec.const _)
    (Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _) hg)))

theorem width_pr : Primrec (width B H) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp Primrec.succ (Primrec.const _))

variable {B H} (A : Template B H)

theorem legal :
    PrimrecPred (fun x : List ℕ × ℕ =>
      A.Legal x.2 (baseList B x.1) (fun j => unitList B H j.val x.1)) := by
  have b := base B (D := List ℕ × ℕ) Primrec.fst
  have i := unit B H (D := List ℕ × ℕ) Primrec.fst (Primrec.const 0)
  have l := unit B H (D := List ℕ × ℕ) Primrec.fst Primrec.snd
  refine PrimrecPred.and ((b.prod i).eval (fun z => A.first z.1 z.2)) (PrimrecPred.and ?_
    ((b.prod l).eval (fun z => A.last z.1 z.2)))
  let P := fun (j : ℕ) (x : List ℕ × ℕ) => A.follows (baseList B x.1)
    (unitList B H j x.1) (unitList B H (j+1) x.1)
  have h : PrimrecRel P := by
    have g := (Primrec.fst (α := List ℕ) (β := ℕ)).comp
      (Primrec.snd (α := ℕ) (β := List ℕ × ℕ))
    exact ((base B g).prod ((unit B H g Primrec.fst).prod
      (unit B H g (Primrec.succ.comp Primrec.fst)))).eval
      (fun z => A.follows z.1 z.2.1 z.2.2)
  apply (below P Primrec.snd h).of_eq
  exact fun _ => ⟨fun t j => t j.val j.isLt,fun t j hj => t ⟨j,hj⟩⟩

omit [Fintype H] in
theorem cover :
    PrimrecPred (fun L : Lists => A.cover {b | ∃ l ∈ L, baseList B l = b}) := by
  apply Test.eval (f := fun L : Lists => {b | ∃ l ∈ L, baseList B l = b}) _ A.cover
  apply set
  intro b
  exact (base B Primrec.id b).exists_mem_list

theorem valid : PrimrecPred (fun x : ℕ × Lists => A.Valid x.1 x.2) := by
  have lc : Primrec (fun x : ℕ × Lists => [] :: x.2) :=
    Primrec.list_cons.comp (Primrec.const []) Primrec.snd
  have h : PrimrecRel (fun (l : List ℕ) (e : ℕ) =>
    A.Legal e (baseList B l) (fun j => unitList B H j.val l)) := legal A
  exact (h.forall_mem_list.comp lc Primrec.fst).and ((cover A).comp lc)

end Check
#print axioms Check.valid
end GridCode.Board
