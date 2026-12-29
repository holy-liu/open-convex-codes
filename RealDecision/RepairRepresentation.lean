import PairGeometry
import PairTransfer
import BoundedImage

/-! # A finite exact code for any system with bounded observation repair -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest OrbitRead RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set
open scoped Classical
noncomputable section
namespace PairBoard
variable {L : Type} {K : Checks L} {A : ℕ → Prop} {u : Device K} {s : Size u.k} {S : TestSet}
  {D : Dirs} {R : ℝ} {e d : ℕ}

/-- Enough freedom to keep any prescribed finite number of samples,
even when changing to a completely different source of information. -/
def Flexible (K : Checks L) :=
  ∀ N : ℕ, ∃ e : ℕ, ∃ V : Set (ℕ → L), V.Nonempty ∧
    (∀ v ∈ V, K.Valid e v) ∧
    ∀ v ∈ V, ∀ T : Finset ℕ, T.card ≤ N → ∀ A, SolvesIn A K →
      ∃ w ∈ V, Palette A w ∧ ∀ i ∈ T, w i = v i

theorem representation [Finite L] (h : Flexible K) :
    ∃ p : Instance, Geometry p ∧ ∀ A d, ModelIn A d p ↔ 3 ≤ d ∧ SolvesIn A K := by
  obtain ⟨u⟩ := device K
  let _ := Fintype.ofFinite u.T
  obtain ⟨s,S,pr⟩ := prepare u.k (fun i => (Tape.prime i.val).one_le)
  obtain ⟨D,R,hd,hr,g⟩ := chart (r := u.law) s S 0 u.bad
  obtain ⟨e,V,ne,l,t⟩ := h (2 * LocalSamples.cap u.J u.T S)
  let _ : Nonempty V := ne.to_subtype
  let a := fun v : V => u.run e (l v.val v.property)
  obtain ⟨v,B,m,w⟩ := LocalSamples.frozen s S 0 (clip D R) a (Device.cutoff e)
  let C := range (wordAt u s S D R (l v.val v.property))
  let p := emit (u.spec s S) 0 C
  obtain ⟨b,z⟩ := draw g (l v.val v.property)
  have y := positive (A := u.spec s S) (C := C) b (by rw [z])
  have real : OpenConvexCodes.realizable 3 p := by
    unfold p emit
    rw [if_pos y.1]
    exact y.2 3 le_rfl
  have geom := geometry_of_rigid real (u.rigid pr C)
  refine ⟨p,geom,fun A d => ⟨fun H => ⟨(geom.1 d).mp H.ordinary,decode pr C H⟩,?_⟩⟩
  rintro ⟨big,ans⟩
  have size := (Device.samples_card B).trans (Nat.mul_le_mul_left 2 m)
  obtain ⟨q,j,r,bits⟩ := t v.val v.property (Device.samples B) size A ans
  have eq : range (wordAt u s S D R (l q j)) = C :=
    w ⟨q,j⟩ (u.at_samples e bits)
  have result := encode pr hd hr g (l q j) r big
  rw [eq] at result
  exact result

#print axioms representation
end PairBoard
end
