import ConvexRecognition

/-! # Simultaneous reductions and the common realization semantics -/
open GridCode GridCode.Board EffectiveBoard TransferCE FieldProgram
open scoped Classical
noncomputable section
namespace ConvexRecognition
open OpenConvexCodes (realizable)
abbrev AnyEffective (p : Input) := ∃ d, CEBalls.effective d p

theorem forget {p : Input} {d : ℕ} (h : CEBalls.effective d p) : realizable d p := by
  obtain ⟨l,L⟩ := p
  obtain ⟨c,hc,exactWords⟩ := h
  apply (RatTest.as_sets d l L).mpr
  refine ⟨fun i : Fin l => CEBalls.region c d i.val,fun i => CEBalls.opened _ _ _,hc,?_⟩
  intro W
  apply (exactWords W).trans
  constructor
  · rintro ⟨x,r⟩
    exact ⟨x,Set.ext (fun i => (r i).symm)⟩
  rintro ⟨x,rfl⟩
  exact ⟨x,fun i => Iff.rfl⟩

theorem uniform_ordinary {P : ℕ → Prop} (h : Tape.SigmaTwo P) :
    ∃ F : ℕ → Input, Computable F ∧ ∀ x, (P x ↔ ∃ d, realizable d (F x)) ∧
      ∀ d ≥ 3, P x ↔ realizable d (F x) :=
  FieldProgram.ordinary unbounded_computable h

/-- One computable output map works for all dimensions at once. -/
theorem uniform_effective {P : ℕ → Prop} (h : CEBalls.SigmaThree P) :
    ∃ F : ℕ → Input, Computable F ∧ ∀ x, (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧
      (AnyEffective (F x) → P x) := by
  obtain ⟨u⟩ := kit
  let _ := Fintype.ofFinite u.T
  obtain ⟨s,S,q⟩ := RationalSetup.prepare u.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨D,R,hd,hr,ch⟩ := RationalSetup.chart (r := u.law) s S 0 u.bad
  refine TransferCE.reduce u s S ch (listing u unbounded_computable q hd hr)
    (FieldProgram.enumerate u unbounded_computable q hd hr) ?_ h
  intro d e v cv
  obtain ⟨Q,hQ⟩ := SliceField.recovery u RealDec.computes (RealDec.extract u) s S q d e v cv
  exact DenseOrbit.accessible u v q.ready q.focus hQ

#print axioms forget
#print axioms uniform_effective
end ConvexRecognition
end
