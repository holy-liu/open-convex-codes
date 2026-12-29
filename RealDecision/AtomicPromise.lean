import AffineSection
import GeometricPromise
import SampleEquiv

/-! # The topological promise in terms of exact incidence patterns -/
open Filter QuantCover.Lattice Set SampleAccess
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n : ℕ} {p : OpenConvexCodes.Input} {U : Fin p.1 → Set (Space d)}

/-- No encoding of the colour board is needed in this statement. -/
def DisconnectedAtoms (U : Fin n → Set (Space d)) : Prop :=
  ∃ W Z : Set (Fin n), (¬ W ⊆ Z) ∧ (¬ Z ⊆ W) ∧
    (∃ P, AffinePlane P ∧ Fragmented (atom U W ∩ P) ∧ Fragmented (atom U Z ∩ P)) ∧
    (d = 3 → Fragmented (atom U W) ∧ Fragmented (atom U Z))

theorem as_lists (r : Family p U) : OrbitRead.family p.2 U := by
  refine ⟨fun i => ⟨r.1 i,r.2.1 i⟩,?_,?_⟩
  · intro x
    obtain ⟨l,m,t⟩ := (r.2.2 {i | x ∈ U i}).mpr ⟨x,fun _ => Iff.rfl⟩
    exact ⟨l,m,fun i => (Set.ext_iff.mp t i).symm⟩
  intro l hl
  obtain ⟨x,h⟩ := (r.2.2 (RatTest.word _ l)).mp ⟨l,hl,rfl⟩
  exact ⟨x,fun i => (h i).symm⟩

theorem ManyPieces.result (h : ManyPieces U) : 3 ≤ d ∧ DisconnectedAtoms U := by
  obtain ⟨F,G,s,hy,W,Z,a,b,_,_,g,l,v⟩ := h
  have u := LinearMap.finrank_le_finrank_of_surjective (onto F)
  simp [H,QuantCover.Lattice.Space,Module.finrank_prod] at u
  exact ⟨by omega,W,Z,a,b,⟨_,plane_affine s hy,g,l⟩,v⟩

theorem Rigid.in_every_dimension (h : Rigid p) (r : Family p U) :
    3 ≤ d ∧ DisconnectedAtoms U ∧ Split U := by
  obtain ⟨m,t⟩ := ManyPieces.result (p := p) (h.2 d U (as_lists r))
  exact ⟨m,t,h.1 d U (as_lists r)⟩

theorem Rigid.lower (h : Rigid p) (v : OpenConvexCodes.realizable d p) : 3 ≤ d := by
  obtain ⟨U,r⟩ := (SampleAccess.family_iff p).mp v
  exact (h.in_every_dimension r).1

theorem Rigid.in_three (h : Rigid p) (U : Fin p.1 → Set (Space 3)) (r : Family p U) :
    ∃ W Z : Set (Fin p.1), W ∈ RatTest.code p.1 p.2 ∧ Z ∈ RatTest.code p.1 p.2 ∧
      (¬ W ⊆ Z) ∧ (¬ Z ⊆ W) ∧ Fragmented (atom U W) ∧ Fragmented (atom U Z) := by
  obtain ⟨W,Z,a,b,_,t⟩ := (h.in_every_dimension r).2.1
  obtain ⟨u,w⟩ := t rfl
  have seen (V : Set (Fin p.1)) (f : Fragmented (atom U V)) : V ∈ RatTest.code p.1 p.2 := by
    obtain ⟨_,x,v,_⟩ := Set.Infinite.nonempty f
    exact (r.2.2 V).mpr ⟨x,v⟩
  exact ⟨W,Z,seen _ u,seen _ w,a,b,u,w⟩

#print axioms Rigid.in_three
#print axioms Rigid.in_every_dimension
end CurveSplit
end
