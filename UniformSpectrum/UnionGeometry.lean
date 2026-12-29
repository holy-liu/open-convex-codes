import DisjointUnion
import GeometryTheorems

/-! # The geometric obstruction survives a disjoint union

An exact nonempty pattern on one side cannot be accompanied by a label
on the other side. Its entire point set is therefore unchanged by
restriction of a realization to that side.
-/
open Set SampleAccess
open scoped Classical
noncomputable section
namespace NeuralCode
variable {m n d : ℕ} {p q : Instance}

open CurveSplit

theorem mem_atom_iff {U : Fin n → Set (Point d)} {W : Set (Fin n)} {x : Point d} :
    x ∈ atom U W ↔ seen U x = W :=
  ⟨fun h => Set.ext fun i => (h i).symm,fun e i => (Set.ext_iff.mp e i).symm⟩

theorem intact {T : Fin (m+n) → Set (Point d)} {W : Set (Fin n)}
    (h : separated (T ∘ Fin.castAdd n) (T ∘ Fin.natAdd m)) (w : W.Nonempty) :
    atom T (bothParts ∅ W) = atom (T ∘ Fin.natAdd m) W := by
  ext x
  rw [mem_atom_iff,mem_atom_iff]
  exact ⟨fun e => (congrArg (R m) e).trans (right_parts _ _),fun e =>
    split_eq (((h x).resolve_right (by
      intro f
      exact w.ne_empty (e.symm.trans f))).trans (left_parts ∅ W).symm)
      (e.trans (right_parts _ _).symm)⟩

theorem widened {W Z : Set (Fin n)} (h : ¬W ⊆ Z) :
    ¬bothParts (∅ : Set (Fin m)) W ⊆ bothParts ∅ Z := by
  intro u
  have t := Set.preimage_mono (f := Fin.natAdd m) u
  change R m _ ⊆ R m _ at t
  rw [right_parts,right_parts] at t
  exact h t

theorem preserved {T : Fin (m+n) → Set (Point d)}
    (s : separated (T ∘ Fin.castAdd n) (T ∘ Fin.natAdd m))
    (a : DisconnectedAtoms (T ∘ Fin.natAdd m)) (b : Crossings (T ∘ Fin.natAdd m)) :
    DisconnectedAtoms T ∧ Crossings T := by
  constructor
  · obtain ⟨W,Z,w,z,v,k⟩ := a
    refine ⟨_,_,widened w,widened z,?_⟩
    rw [intact s (not_subset.mp w |>.imp fun _ t => t.1),
      intact s (not_subset.mp z |>.imp fun _ t => t.1)]
    exact ⟨v,k⟩
  obtain ⟨i,j,e,r⟩ := b
  exact ⟨_,_,(Fin.natAdd_injective n m).ne e,r⟩

def Obstruction (p : Instance) : Prop :=
  ∀ d (T : Fin p.1 → Set (Point d)), Realizes p T → DisconnectedAtoms T ∧ Crossings T

theorem join_obstruction (q : Instance) (h : Obstruction q) (p : Instance) :
    Obstruction (joinCodes p q) := by
  intro d T r
  obtain ⟨_,v,s⟩ := project r
  exact preserved s (h _ _ v).1 (h _ _ v).2

#print axioms join_obstruction
end NeuralCode
end
