import UniversalInstance
import ThresholdOpen
import CoherentChoice

/-! # A fixed code with the maximal information requirement

All quantifiers are explicit. A separate presentation can be chosen for
each instance and each dimension. The proof does not assert a computable
selector of presentations from codes.
-/
open NeuralCode Threshold QuantCover QuantCover.Lattice RatTest
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {d : ℕ} {p : Instance}

theorem ModelIn.ordinary (h : ModelIn A d p) : Ordinary d p :=
  let ⟨_,r,_⟩ := h
  ⟨_,r⟩

theorem ChoicePower.present (a : ChoicePower A) (u : Ordinary d p) :
    ModelIn A d p := by
  obtain ⟨l,L⟩ := p
  have emp : ∅ ∈ code l L := ⟨[],List.mem_cons_self ..,by ext; simp [word]⟩
  rw [ordinary_eq] at u
  obtain ⟨R,M,K,F,h⟩ := (exact_criterion _ emp).mp ((as_sets d l L).mp u)
  obtain ⟨f,G,t,e,k⟩ := choose_data a h
  exact ⟨_,live_realizes t,read_open t e k⟩

def SufficesForAll (A : ℕ → Prop) :=
  ∀ d p, Ordinary d p → ModelIn A d p

theorem all_iff : SufficesForAll A ↔ ChoicePower A := by
  refine ⟨?_,fun a _ _ => a.present⟩
  obtain ⟨v,g,t⟩ := universal_instance
  exact fun h => t _ 3 (h _ _ ((g.1 3).mpr le_rfl))

/-- The same finite code works for every information set. Its ordinary
minimum dimension is three. -/
theorem universal_model :
    ∃ u : Instance, Geometry u ∧
      ∀ A, (SufficesForAll A ↔ ChoicePower A) ∧
        ∀ d, ModelIn A d u ↔ 3 ≤ d ∧ ChoicePower A := by
  obtain ⟨v,g,t⟩ := universal_instance
  refine ⟨v,g,fun A => ⟨all_iff,fun d => ⟨?_,?_⟩⟩⟩
  · exact fun h => ⟨(g.1 d).mp h.ordinary,t _ _ h⟩
  exact fun ⟨b,a⟩ => a.present ((g.1 d).mpr b)

theorem hardest :
    ∃ u : Instance, Geometry u ∧
      ∀ A, (∃ d, ModelIn A d u) ↔ ∀ d p, Ordinary d p → ModelIn A d p := by
  obtain ⟨u,g,h⟩ := universal_model
  refine ⟨u,g,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨d,v⟩
    exact (h A).1.mpr (((h A).2 d).mp v).2
  exact fun H => ⟨3,H 3 u ((g.1 3).mpr le_rfl)⟩

#print axioms ChoicePower.present
#print axioms universal_model
#print axioms hardest
end PositiveInfo
end
