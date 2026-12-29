import RecognitionTypes

/-! # Two unconditional many-one completeness theorems

The source may be any Primcodable type in Type. These statements do not
assume a real decision oracle, a field presentation, a recovery algorithm,
or a geometric calibration hypothesis. -/
open ConvexRecognition
open scoped Classical
noncomputable section
namespace NeuralCode

private theorem lift_source {α : Type} [Primcodable α] {P : α → Prop} {Q : Instance → Prop}
    (h : ∀ r : ℕ → α, Computable r → ManyOneReducible (fun n => P (r n)) Q) :
    ManyOneReducible P Q := by
  rcases isEmpty_or_nonempty α with e|⟨z⟩
  · exact ⟨_,Computable.const (0,[]),fun x => isEmptyElim x⟩
  let _ : Inhabited α := ⟨Classical.choice z⟩
  obtain ⟨f,c,k⟩ := h CEBalls.unpack CEBalls.unpack_pr.to_comp
  refine ⟨_,c.comp Primrec.encode.to_comp,fun x => ?_⟩
  simpa only [CEBalls.full] using k (Encodable.encode x)

theorem classification2 {Q : Instance → Prop} (h : FieldProgram.ManyTwo Q) : Complete2 Q := by
  refine ⟨h.1,?_⟩
  intro α _ P p
  apply lift_source
  exact fun r c => h.2 _ (Two.pre p c)

theorem classification3 {Q : Instance → Prop} (h : TransferCE.Many Q) : Complete3 Q := by
  refine ⟨normal.mpr h.1,?_⟩
  intro α _ P p
  apply lift_source
  exact fun r c => h.2 _ (normal.mp (Three.pre p c))

theorem classificationGap {Q : Instance → Prop} (h : PiThreeComplete Q) : PiComplete3 Q := by
  refine ⟨h.1,?_⟩
  intro α _ P p
  apply lift_source
  exact fun r c => h.2 _ (Three.pre p c)

theorem ordinary : Complete2 (SomeDimension Ordinary) ∧ ∀ d ≥ 3, Complete2 (Ordinary d) := by
  rw [ordinary_eq]
  exact ⟨classification2 ConvexRecognition.ordinary.1,
    fun d hd => classification2 (ConvexRecognition.ordinary.2 d hd)⟩

theorem effective : Complete3 (SomeDimension Effective) ∧ ∀ d ≥ 3, Complete3 (Effective d) := by
  rw [effective_eq]
  exact ⟨classification3 ConvexRecognition.effective.2,
    fun d hd => classification3 (ConvexRecognition.effective.1 d hd)⟩

theorem both :
    (Complete2 (SomeDimension Ordinary) ∧ ∀ d ≥ 3, Complete2 (Ordinary d)) ∧
    (Complete3 (SomeDimension Effective) ∧ ∀ d ≥ 3, Complete3 (Effective d)) :=
  ⟨ordinary,effective⟩

theorem gaps :
    PiComplete3 (fun p => Ordinary 3 p ∧ ¬SomeDimension Effective p) ∧
    PiComplete3 (fun p => SomeDimension Ordinary p ∧ ¬SomeDimension Effective p) ∧
    ∀ d ≥ 3, PiComplete3 (fun p => Ordinary d p ∧ ¬Effective d p) := by
  rw [ordinary_eq,effective_eq]
  exact ⟨classificationGap gap_three,classificationGap gap_unrestricted,
    fun d hd => classificationGap (gap_fixed d hd)⟩

/-- One output works in all dimensions. Ordinary and effective reductions
are not required to use the same function. -/
theorem simultaneous_ordinary {P : ℕ → Prop} (p : Sigma2 P) :
    ∃ f : ℕ → Instance, Computable f ∧ ∀ x,
      (P x ↔ SomeDimension Ordinary (f x)) ∧ ∀ d ≥ 3, P x ↔ Ordinary d (f x) := by
  rw [ordinary_eq]
  exact uniform_ordinary p

theorem simultaneous_effective {P : ℕ → Prop} (p : Sigma3 P) :
    ∃ f : ℕ → Instance, Computable f ∧ ∀ x, Ordinary 3 (f x) ∧
      (P x → ∀ d ≥ 3, Effective d (f x)) ∧ (¬P x → ∀ d, ¬Effective d (f x)) := by
  rw [ordinary_eq,effective_eq]
  exact promised p

#print axioms ordinary
#print axioms effective
#print axioms both
#print axioms gaps
#print axioms simultaneous_ordinary
#print axioms simultaneous_effective
end NeuralCode
end
