import CurveSplit
import EffectivityGap
import AtomDrawing

/-! # The simultaneous reduction under the geometric promise

The reduction follows TransferCE.reduce, retaining the proof that
every emitted input has the extra property, even when rejected. -/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead Set
open QuantCover.Lattice ExactRequest FullImage Slice LocalReadout
open scoped Classical
noncomputable section
namespace CurveSplit
def Rigid (p : OpenConvexCodes.Input) : Prop := Forces p ∧ ForcesPieces p
end CurveSplit

namespace TransferCE
variable (u : Kit) [Fintype u.T] (s : Size u.k) (S : TestSet)

theorem geometric (prep : RationalSetup.Prepared s S) {D : Dirs} {R : ℝ} (chart : Chart u.law s S 0 u.bad D R)
    (lists : listable u s S D R) (ce : enumerable u s S D R) (read : calibrated u s S)
    {P : ℕ → Prop} (hp : CEBalls.SigmaThree P) :
    ∃ F, Computable F ∧ ∀ x, CurveSplit.Rigid (F x) ∧ (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧
      ((∃ d, CEBalls.effective d (F x)) → P x) := by
  have sc := fun i : u.J => (Tape.prime i.val).one_le
  obtain ⟨p,N,A,pick⟩ := FullImage.select s S 0 (clip D R) sc
    (Graft.History.a (u := u)) (Graft.lock u)
  obtain ⟨f,hf,e⟩ := BinaryExtension.hard hp
  let j := fun x => Graft.pad p.cut (f x)
  have cj : Computable j := (Graft.pad_pr _).to_comp.comp hf
  have solve (x) : P x ↔ BinaryExtension.solvable (program (j x)) :=
    (e x).trans (Graft.same _ _).symm
  let C := Graft.code u s S D R p N A
  let F := fun x => emit (spec u s S) (j x) (C (j x))
  have cm : Computable (fun z => emit (spec u s S) z (C z)) :=
    machine (j := id) (C := C) Computable.id (lists p N A)
  refine ⟨F,cm.comp cj,fun x => ⟨⟨CurveSplit.emit_forces u prep.ready prep.anchors _,
    CurveSplit.emit_pieces u prep.ready prep.anchors _⟩,?_,?_⟩⟩
  · intro hx d hd
    let n := Graft.sizeAt u N (j x)
    obtain ⟨q,pq,g⟩ := Graft.extend u p (j x) (budget n) (Graft.large _ _) ((solve x).mp hx)
    obtain ⟨v,hv,out⟩ := pick q pq n (Nat.le_add_right _ _)
    obtain ⟨goal,eq⟩ := g v hv
    have bn : CrossReadout.span (u.k 0) (j x) ≤ n := Nat.le_add_left _ _
    have ev := realize s S 0 (clip D R) sc bn eq out
    obtain ⟨M,hM⟩ := eventually_atTop.mp v.calm
    obtain ⟨t,ht,mt⟩ := (ev.and (eventually_ge_atTop M)).exists
    obtain ⟨b,hb,hg⟩ := chart _ v.a t goal (fun m l => hM m (mt.trans l))
    have z : (fun y => (b.b y,b.g y)) = whole s S 0 (clip D R) (j x) v.a t := by
      rw [hb,hg]; rfl
    exact encode b (by rw [z]; exact ht) (by rw [z]; exact ce d hd _ v t)
  rintro ⟨d,h⟩
  exact (solve x).mpr (no u s S read (C (j x)) h)

end TransferCE

namespace CurveSplit
open ConvexRecognition FieldProgram

theorem uniform {P : ℕ → Prop} (h : CEBalls.SigmaThree P) :
    ∃ F : ℕ → OpenConvexCodes.Input, Computable F ∧ ∀ x, Rigid (F x) ∧
      (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧ (AnyEffective (F x) → P x) := by
  obtain ⟨u⟩ := kit
  let _ := Fintype.ofFinite u.T
  obtain ⟨s,S,q⟩ := RationalSetup.prepare u.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨D,R,hd,hr,ch⟩ := RationalSetup.chart (r := u.law) s S 0 u.bad
  refine TransferCE.geometric u s S q ch (listing u unbounded_computable q hd hr)
    (FieldProgram.enumerate u unbounded_computable q hd hr) ?_ h
  intro d e v cv
  obtain ⟨Q,hQ⟩ := SliceField.recovery u RealDec.computes (RealDec.extract u) s S q d e v cv
  exact DenseOrbit.accessible u v q.ready q.focus hQ

theorem promised {P : ℕ → Prop} (p : Three P) :
    ∃ F : ℕ → OpenConvexCodes.Input, Computable F ∧ ∀ x,
      OpenConvexCodes.realizable 3 (F x) ∧ Rigid (F x) ∧
      (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧
      (¬P x → ∀ d, ¬CEBalls.effective d (F x)) := by
  obtain ⟨f,c,h⟩ := uniform universal_three
  have a : Two (OpenConvexCodes.realizable 3) := RatTest.upper_fixed 3
  obtain ⟨i,t⟩ := restrict (a.pre c)
    (fun z e => ConvexRecognition.forget ((h z).2.1 e 3 le_rfl)) p
  refine ⟨_,c.comp (slice_pr i).to_comp,fun x => ?_⟩
  obtain ⟨v,b⟩ := t x
  exact ⟨v,(h _).1,fun e => (h _).2.1 (b.mpr e),fun e d w => e (b.mp ((h _).2.2 ⟨d,w⟩))⟩

#print axioms uniform
#print axioms promised
end CurveSplit
end
