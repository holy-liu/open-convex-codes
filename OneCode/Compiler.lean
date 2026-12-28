import Stabilization
import Mathlib.Computability.Partrec

/-! # From a nested family of local queries to a single computable output

This interface separates local geometry and the simulation from selection of
one exterior code. All functions used by the encoder must be computable for
each fixed tuple of constants. Realizations and true histories are not inputs.
-/
namespace ExactWindows
open Set Filter
variable {H X W Y I : Type} [Preorder H] [Nonempty H] [Finite W] [Primcodable I]

def exterior (box : ℕ → Set X) (obs : H → ℕ → X → W) (h : H) (n : ℕ) :=
  {w | ∀ᶠ t in atTop, w ∈ obs h t '' (box n)ᶜ}

omit [Preorder H] [Nonempty H] in
theorem eventual_exterior {V : Type} [Finite V] (box : ℕ → Set X)
    (base : H → X → V) (bit : ℕ → Set X) (shrink : Antitone bit)
    (h : H) (n : ℕ) :
    let obs := fun (l : H) (t : ℕ) (x : X) => (base l x,x ∈ bit t)
    ∀ᶠ t in atTop, exterior box obs h n = obs h t '' (box n)ᶜ := by
  intro obs
  obtain ⟨A,ha⟩ := last_bit (base h) (box n)ᶜ bit shrink
  have eq : exterior box obs h n = A := by
    ext w
    constructor
    · intro hw
      obtain ⟨t,he,ht⟩ := (ha.and (show ∀ᶠ t in atTop, w ∈ obs h t '' (box n)ᶜ from hw)).exists
      rw [he]
      exact ht
    · intro hw
      exact ha.mono fun _ he => he ▸ hw
  rw [eq]
  exact ha

/-- For one fixed exterior, join the exact interior word list to its exterior
lift. The output map never receives a successful history or a late threshold.
The hypotheses about realization and soundness are explicit. -/
theorem one_query
    (P : ℕ → Prop) (yes no : I → Prop)
    (box : ℕ → Set X) (inside : Monotone box) (obs : H → ℕ → X → W)
    (eventual : ∀ h n, ∀ᶠ t in atTop, exterior box obs h n = obs h t '' (box n)ᶜ)
    (freeze : ∀ h n, ∃ k, h ≤ k ∧ ∀ l, k ≤ l →
      ∀ᶠ t in atTop, ∀ x ∈ box n, obs l t x = obs h t x)
    (size : H → ℕ → ℕ → ℕ) (big : ∀ p N e, N ≤ size p N e)
    (interiorList : H → ℕ → ℕ → Set Y)
    (tag : H → ℕ → ℕ → W → Y)
    (encode : H → ℕ → ℕ → Set Y → I)
    (effective : ∀ p N (A : Set W), Computable fun e =>
      encode p N e (interiorList p N e ∪ tag p N e '' A))
    (sound : ∀ p N e (A : Set W),
      no (encode p N e (interiorList p N e ∪ tag p N e '' A)) → P e)
    (extend : ∀ p N e, P e → ∃ q, p ≤ q ∧ ∀ h, q ≤ h →
      ∀ᶠ t in atTop, ∃ word : X → Y,
        word '' box (size p N e) = interiorList p N e ∧
        (∀ x ∉ box (size p N e), word x = tag p N e (obs h t x)) ∧
        yes (encode p N e (range word))) :
    ∃ f : ℕ → I, Computable f ∧ ∀ e, (P e → yes (f e)) ∧ (no (f e) → P e) := by
  obtain ⟨p,N,A,pick⟩ := window_selection box inside obs freeze (exterior box obs) eventual
  refine ⟨_,effective p N A,fun e => ⟨?_,sound p N e A⟩⟩
  intro he
  obtain ⟨q,lp,run⟩ := extend p N e he
  obtain ⟨h,lq,good⟩ := pick q lp _ (big p N e)
  obtain ⟨t,agree,word,loc,out,real⟩ := (good.and (run h lq)).exists
  have eq : range word = interiorList p N e ∪ tag p N e '' A := by
    rw [← loc,← agree]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      by_cases hx : x ∈ box (size p N e)
      · exact Or.inl ⟨x,hx,rfl⟩
      exact Or.inr ⟨_,⟨x,hx,rfl⟩,(out x hx).symm⟩
    · rintro (⟨x,_,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
      · exact ⟨x,rfl⟩
      · exact ⟨x,out x hx⟩
  rwa [eq] at real

#print axioms eventual_exterior
#print axioms one_query
end ExactWindows

