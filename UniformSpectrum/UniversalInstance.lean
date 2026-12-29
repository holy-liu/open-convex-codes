import RelativeOrbit
import GeometryTheorems

/-! # One finite code whose every presentation supplies universal binary choice -/
open GridCode GridCode.Board GridCode.Pen EffectiveBoard TransferCE
open Nat.Partrec ExactRequest OrbitRead NeuralCode
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {m e : ℕ} {u : Kit} {s : Size u.k} {S : TestSet}
  {b : Drawing (TransferCE.spec u s S) e (RSpace m)}

theorem read_events (h : Presented A b)
    (w : World s S u.law b.plain.dev b.plain.pane) (t : ℕ)
    (v : Coordinates A (fun j => Drawing.down (w.a.X (Kit.index e j t))))
    (event : u.T → Prop) : Pos A (fun j => event (u.atCell w.partialRun e j t)) := by
  have reach (j) : Reach u.k (Kit.index e j t) := by
    rw [← u.coordinate]
    exact Tape.addr_reach _ _
  have z (i : u.T) : Pos A (fun j => u.atCell w.partialRun e j t = i) :=
    ((h (some (.inr (color i,.base)))).trace v).congr fun j =>
      (identifies b w _ (reach j) i).symm
  exact (Pos.some (fun i => (z i).and (Pos.const A (event i)))).congr (by intro; simp)

theorem force_choice (pr : RationalSetup.Prepared s S)
    (univ : ∀ (c : Code) j, (program e).eval (Nat.pair (Encodable.encode c) j) = c.eval j)
    (h : Presented A b) : ChoicePower A := by
  obtain ⟨w,center,v⟩ := orbit pr h
  obtain ⟨goal,tail⟩ := extractParts b w center
  obtain ⟨t,ht⟩ := u.startLive w.partialRun goal tail
  refine ⟨_,?_,read_events h w t (v t) u.bit,read_events h w t (v t) (fun i => ¬u.bit i)⟩
  intro c j y hy
  let m := Nat.pair (Encodable.encode c) j
  have r : y ∈ (program e).eval m := by unfold m; rwa [univ]
  obtain ⟨n,hn⟩ := Code.evaln_complete.mp r
  obtain ⟨lane,on,eq⟩ := u.persist w.partialRun (ht m) (le_max_left t n)
  exact eq.trans (u.readBit w.partialRun e m _ y lane on (Code.evaln_mono (le_max_right t n) hn))

theorem universal_instance :
    ∃ p : Instance, Geometry p ∧ ∀ A d, ModelIn A d p → ChoicePower A := by
  obtain ⟨k⟩ := kit
  let _ := Fintype.ofFinite k.T
  obtain ⟨j,t⟩ := reader
  obtain ⟨s,S,pr⟩ := RationalSetup.prepare k.k (fun i => (Tape.prime i.val).one_le)
  obtain ⟨w⟩ := draw_tail (k.ordinary j) s S
  let C := Set.range (fun x => (w.b x,w.g x))
  have h := positive (A := TransferCE.spec k s S) (C := C) w rfl
  let p := emit (TransferCE.spec k s S) j C
  have z : OpenConvexCodes.realizable 3 p := by
    unfold p emit
    rw [if_pos h.1]
    exact h.2 3 le_rfl
  have r : CurveSplit.Rigid p :=
    ⟨CurveSplit.emit_forces k pr.ready pr.anchors _,CurveSplit.emit_pieces k pr.ready pr.anchors _⟩
  refine ⟨p,geometry_of_rigid z r,?_⟩
  unfold p emit
  rw [if_pos h.1]
  rintro A d ⟨U,a,o⟩
  have u := CurveSplit.as_lists (p := (_,serial C)) (U := U) a
  obtain ⟨v,hv⟩ := recoverDrawing h.1 (fun x i => x ∈ U i) u.1 u.2
  apply force_choice (b := v) pr t
  intro l
  have g : {x | v.b x l} = U ((ord (Option (Base k.J k.T S)) Slot j) (.inl l)) := Set.ext fun x => Iff.of_eq (hv x l)
  rw [g]
  exact o _

#print axioms force_choice
#print axioms universal_instance
end PositiveInfo
end
