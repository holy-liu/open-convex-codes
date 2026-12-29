import PrimitiveWords
import OrdinaryPositive

/-! # The ordinary positive-instance reduction can be taken primitive recursive -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open MultipleRows ExactRequest LocalReadout RationalSetup TransferCE FieldProgram
open Filter Set GridCode.Tape GridCode.Tape.Effective FullImage
open scoped Classical
noncomputable section
namespace BoundedField

theorem job_colors {T : Type} {v : ℕ → ℕ → T}
    (h : BoundedField.Colours v) :
    BoundedField.Colours (fun z : FieldProgram.Job => v z.1) := by
  intro t
  have f := Primrec.fst (α := ℕ) (β := List ℕ)
  exact (h t).comp ((f.comp (Primrec.fst (β := ℕ))).pair Primrec.snd)

theorem ordinaryProgram {P : ℕ → Prop} (u : Plan P) [Fintype u.A]
    {s : Size u.k} {S : TestSet} (q : Prepared s S)
    {D : Dirs} {R : ℝ} (hd : D ∈ pts) (hr : R ∈ pts)
    (p : Hist P) (N : ℕ) (A : Ext u S → Prop) :
    ∃ c : FieldProgram.Job → FieldProgram.Code, Primrec c ∧ ∀ z,
      ExactRequest.parse (FullImage.B (J' u) (T' u) S) Slot (request p z.1) z.2 ∈
        ExactRequest.code u s S D R p N A z.1 ↔ unbounded (c z) := by
  have f := Primrec.fst (α := ℕ) (β := List ℕ)
  have hc := job_colors (v := fun x => (guess u p x).val) (guess_pr u p)
  exact BoundedField.compile (c := fun z : FieldProgram.Job => (guess u p z.1).val) q hd hr ((radius_pr u p N).comp f) hc 0
    ((req_pr p).comp f) Primrec.snd (fun z => guess u p z.1) (fun _ _ _ => rfl) A


theorem predicate {α : Type} [Primcodable α] {P : α → Prop}
    (e : ∃ c : α → FieldProgram.Code, Primrec c ∧ ∀ a, P a ↔ unbounded (c a)) :
    PrimrecPred P := by
  obtain ⟨c,hc,t⟩ := e
  exact (unbounded_primitive.comp hc).of_eq fun a => (t a).symm

theorem ordinary_positive {P : ℕ → Prop} (hp : Tape.SigmaTwo P) :
    ∃ F : ℕ → GridCode.Board.Input, Primrec F ∧ ∀ x,
      (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧ (target (F x) → P x) := by
  obtain ⟨w⟩ := MultipleRows.prepare hp
  let _ := w.fin
  let _ := Fintype.ofFinite w.A
  obtain ⟨s,S,h⟩ := RationalSetup.prepare w.k (fun j => (prime j.val).one_le)
  obtain ⟨D,R,hD,hR,draw⟩ := RationalSetup.chart (r := w.law) s S 0 w.mark
  obtain ⟨p,N,A,yes⟩ := FieldProgram.positiveModels w h hD hR draw
  let C := ExactRequest.code w s S D R p N A
  refine ⟨fun x => ExactRequest.emit (w.fixedSpec s S) (request p x) (C x),
    machine (req_pr p)
      (predicate (ordinaryProgram w h hD hR p N A)), fun x => ⟨?_,?_⟩⟩
  · intro e d dd
    obtain ⟨b,eq,n⟩ := yes x e
    exact TransferCE.encode b eq (n d dd)
  refine (dichotomy (A := w.fixedSpec s S) P (request p) C ?_ ?_ x).1.mpr
  · intro y e
    obtain ⟨b,eq,_⟩ := yes y e
    exact ⟨b,eq⟩
  intro y a
  simpa [request] using (w.models s S h.ready h.anchors (request p y)).2.mpr a


end BoundedField
end
#print axioms BoundedField.ordinaryProgram
#print axioms BoundedField.ordinary_positive

