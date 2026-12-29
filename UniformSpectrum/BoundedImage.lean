import SingleCell

/-! # A bounded set of cells freezes the full word set

Every point of every realization contributes to the range. Only
the witnesses to inclusion require a bound. Maximality is used for
the other inclusion.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage Set
open scoped Classical
noncomputable section
namespace LocalSamples
variable {J T : Type} {k : J → ℕ} {r : Rules J T}

theorem freeze {A W X L : Type} [Finite W] [Nonempty A] {N : ℕ}
    (out : A → X → W) (data : A → ℕ → L)
    (atPoint : ∀ x, ∃ V : Finset ℕ, V.card ≤ N ∧
      ∀ a b, (∀ i ∈ V, data a i = data b i) → out a x = out b x) :
    ∃ a V, Finset.card V ≤ Nat.card W * N ∧
      ∀ b, (∀ i ∈ V, data a i = data b i) → range (out b) = range (out a) := by
  let H := range (fun a => range (out a))
  obtain ⟨C,⟨a,rfl⟩,m⟩ := Set.Finite.exists_maximalFor id H (Set.toFinite _) (range_nonempty _)
  let U := range (out a)
  let _ := Fintype.ofFinite U
  choose f g using fun w : U => w.property
  choose v size h using fun w => atPoint (f w)
  refine ⟨a,Finset.univ.biUnion v,?_,?_⟩
  · calc
      _ ≤ ∑ w : U, (v w).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : U, N := Finset.sum_le_sum (fun i _ => size i)
      _ = Nat.card U * N := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  intro b eq
  have i : range (out a) ⊆ range (out b) := by
    intro z hz
    let w : U := ⟨z,hz⟩
    refine ⟨f w,?_⟩
    rw [← h w a b (fun j hj => eq _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,hj⟩))]
    exact g w
  exact Set.Subset.antisymm (m ⟨b,rfl⟩ i) i

def cap (J T : Type) (S : TestSet) : ℕ :=
  Nat.card (Joint J T S 0) * Nat.card (B J T S)

theorem frozen [Finite J] [Finite T] {A : Type} [Nonempty A] (s : Size k)
    (S : TestSet) (i : J) (f : Tri → Large) (a : A → Run k r) (N : ℕ) :
    ∃ p V, Finset.card V ≤ cap J T S ∧
      ∀ q, (∀ n ∈ V, (a p).val n = (a q).val n) →
        range (whole s S i f 0 (a q) N) = range (whole s S i f 0 (a p) N) := by
  apply freeze (N := Nat.card (B J T S)) (fun p => whole s S i f 0 (a p) N)
    (fun p => (a p).val)
  intro x
  obtain ⟨v,c,h⟩ := point (r := r) s S N (f x)
  exact ⟨v,c,fun p q d => Prod.ext (h _ _ d) rfl⟩

#print axioms freeze
#print axioms frozen
end LocalSamples
end
