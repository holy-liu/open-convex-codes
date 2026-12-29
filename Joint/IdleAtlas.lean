import AtlasCheck

/-! # An exterior from the idle run makes every input locally checkable -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest ExteriorGeometry
open LocalGuard
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Indexed.Family} {q K : ℕ} (u : PairBoard.Device (Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : Bounds (axes u q) K}

variable (p : Pipeline u h b s S D R)


theorem atlas {e : ℕ} (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) :
    Atlas s (mainSlot u) (clip D R) (rules u.indexed) (image u p e) := by
  let N := Indexed.radius e
  let f := clip D R
  let i := mainSlot u
  obtain ⟨V,_,_,m⟩ := p.saturate h pad (RelayBoard.main q (idle u)) (budget N)
  let a := V.run h
  have extn : small s S i f a 0 '' (box f N)ᶜ = external u p e := m
  let c := loose (axes u q) (known u q e)
  let z := loose (axes u q) a.val
  have same (x : Tri) (hx : x ∈ box f N) :
      whole s S i f e c 0 x = finiteWord s S i f e N (known u q e) 0 x :=
    (LastTest.agrees s S _ f e c 0 0 x (by simp)).symm.trans
      (finite_eq s S _ f e N c _ (fun _ _ => rfl) 0 hx)
  have far (x : Tri) (hx : x ∉ box f N) :
      whole s S i f e z 0 x = FullImage.lift S e (small s S i f a 0 x) := by
    have hi : 1 ≤ axes u q i := (Tape.prime 0).one_le
    exact lift_eq s S i f hi (radius_bound u pos) a 0 hx
  unfold image combined
  rw [← extn]
  constructor
  · rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact ⟨c,x,same x hx⟩
    exact ⟨z,x,far x hx⟩
  · intro x
    by_cases hx : x ∈ box f N
    · exact ⟨c,Or.inl ⟨x,hx,(same x hx).symm⟩⟩
    exact ⟨z,Or.inr ⟨_,⟨x,hx,rfl⟩,(far x hx).symm⟩⟩
  rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,_,rfl⟩,rfl⟩)
  · rw [← same x hx]
    exact LocalGuard.interior s S f (legal_known u h pos) hx
  exact LocalGuard.exterior s S i f a x

end RelayReduction
end
#print axioms RelayReduction.atlas
