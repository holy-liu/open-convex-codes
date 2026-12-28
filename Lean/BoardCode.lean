import BoardRead
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The predicate from the Left to Solve question

The proposed decidability statement will be negated.
-/
namespace OMA.S_neural_code_convexity_decidable

def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧ ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

def codeOf (n : ℕ) (L : List (List ℕ)) : Set (Finset (Fin n)) :=
  {σ | σ = ∅ ∨ ∃ l ∈ L, σ = Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ l)}

end OMA.S_neural_code_convexity_decidable

namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

abbrev Lists := List (List ℕ)
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

def target (p : ℕ × Lists) := IsConvexCode (codeOf p.1 p.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {L : Lists}

def decode (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ l)

noncomputable def write (s : Finset (Fin n)) : List ℕ := s.toList.map Fin.val

@[simp] theorem mem_decode {l : List ℕ} {i : Fin n} : i ∈ decode n l ↔ i.val ∈ l := by
  simp [decode]

@[simp] theorem decode_write (s : Finset (Fin n)) : decode n (write s) = s := by
  ext i
  simp [write,Fin.ext_iff.symm]

theorem of_lists (s : Finset (Fin n)) :
    s ∈ codeOf n L ↔ ∃ l ∈ ([] :: L), s = decode n l := by
  have nil : decode n [] = ∅ := by ext; simp
  change (s = ∅ ∨ ∃ l ∈ L, s = decode n l) ↔ _
  simp [nil]

def ListsMatch {E : Type} (f : E → Fin n → Prop) (L : Lists) : Prop :=
  (∀ x, ∃ l ∈ ([] :: L), ∀ j, f x j ↔ j.val ∈ l) ∧
  (∀ l ∈ ([] :: L), ∃ x, ∀ j, f x j ↔ j.val ∈ l)

theorem list_model (f : E → Fin n → Prop) (reg : ∀ t, Region (fun x => f x t))
    (h : ListsMatch f L) : IsConvexCode (codeOf n L) := by
  let d := Module.finrank ℝ E
  let g : Eu d ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let U (i : Fin n) : Set (Eu d) := {x | f (g x) i}
  refine ⟨d,U,⟨fun i => (reg i).1.preimage g.continuous,?_⟩,
    fun i => (reg i).2.linear_preimage g.toLinearEquiv.toLinearMap⟩
  intro σ
  rw [of_lists]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨x,hx⟩ := h.2 l hl
    obtain ⟨p,rfl⟩ := g.surjective x
    exact ⟨p,fun i => (hx i).trans mem_decode.symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨l,hl,a⟩ := h.1 (g x)
    exact ⟨l,hl,Finset.ext fun i => (hx i).symm.trans ((a i).trans mem_decode.symm)⟩

theorem model_list (a : IsConvexCode (codeOf n L)) :
    ∃ (d : ℕ) (f : Eu d → Fin n → Prop), (∀ t, Region (fun x => f x t)) ∧ ListsMatch f L := by
  obtain ⟨d,U,⟨op,eq⟩,cv⟩ := a
  refine ⟨d,fun x i => x ∈ U i,fun i => ⟨op i,cv i⟩,?_,?_⟩
  · intro x
    let σ := Finset.univ.filter (fun i => x ∈ U i)
    have c (i : Fin n) : x ∈ U i ↔ i ∈ σ := by simp [σ]
    obtain ⟨l,h,e⟩ := (of_lists σ).mp ((eq σ).mpr ⟨x,c⟩)
    exact ⟨l,h,fun i => (c i).trans (by rw [e,mem_decode])⟩
  · intro l h
    obtain ⟨x,hx⟩ := (eq (decode n l)).mp ((of_lists _).mpr ⟨l,h,rfl⟩)
    exact ⟨x,fun i => (hx i).trans mem_decode⟩

theorem make_list {D : Type} (f : D → Fin n → Prop) (emp : ∃ x, ∀ i, ¬f x i) :
    ∃ L, ListsMatch f L := by
  let code (x : D) := Finset.univ.filter (fun i => f x i)
  have valid (x : D) (i : Fin n) : f x i ↔ i.val ∈ write (code x) := by
    rw [← mem_decode,decode_write]
    simp [code]
  let C := Finset.univ.filter (fun s : Finset (Fin n) => ∃ x, code x = s)
  refine ⟨C.toList.map write,?_,?_⟩
  · intro x
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨code x,
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩),rfl⟩),valid x⟩
  · intro l h
    rcases List.mem_cons.mp h with rfl|v
    · obtain ⟨x,hx⟩ := emp
      exact ⟨x,fun i => by simp [hx i]⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp v
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2
    exact ⟨x,valid x⟩

#print axioms model_list
#print axioms list_model
end GridCode.Board
