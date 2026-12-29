import PrescribePrefix
import RelativeSerialize
import UniversalInstance

/-! # Exact realization spectra of partial binary extension problems

There is no uniform algorithm claim for selecting a maximal image.
After selecting one finite code, it works for every dimension and
every source of positive information at the same time.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open FullImage EffectiveBoard TransferCE Nat.Partrec ExactRequest OrbitRead
open PositiveInfo NeuralCode RationalSetup Set
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {e d : ℕ} {u : Kit} {s : Size u.k} {S : TestSet}
  {D : Dirs} {R : ℝ}

theorem read (pr : Prepared s S) {b : Drawing (TransferCE.spec u s S) e (RSpace d)}
    (h : Presented A b) : Extends A (program e) := by
  obtain ⟨w,center,v⟩ := orbit pr h
  obtain ⟨goal,tail⟩ := extractParts b w center
  obtain ⟨t,ht⟩ := u.startLive w.partialRun goal tail
  refine ⟨_,?_,read_events h w t (v t) u.bit,read_events h w t (v t) (fun i => ¬u.bit i)⟩
  intro m y hy
  obtain ⟨n,hn⟩ := Code.evaln_complete.mp hy
  obtain ⟨lane,on,eq⟩ := u.persist w.partialRun (ht m) (le_max_left t n)
  exact eq.trans (u.readBit w.partialRun e m _ y lane on (Code.evaln_mono (le_max_right t n) hn))

theorem draw (g : Chart u.law s S 0 u.bad D R) (b : Paths e) :
    ∃ w : Drawing (TransferCE.spec u s S) e Tri,
      (fun x => (w.b x,w.g x)) = image u s S D R b := by
  have live : ∀ n ≥ 0, ¬u.bad ((board u b).val n) := by
    simp [board, Kit.run,Kit.cells,Kit.bad,Kit.live]
  obtain ⟨w,v,t⟩ := g e (board u b) 0 (u.good e 0 b.property).1 live
  exact ⟨w,by rw [v,t]; rfl⟩

theorem spectrum_at (e : ℕ) :
    ∃ p : Instance, Geometry p ∧ ∀ A d, ModelIn A d p ↔ 3 ≤ d ∧ Extends A (program e) := by
  obtain ⟨k⟩ := kit
  let _ := Fintype.ofFinite k.T
  obtain ⟨s,S,pr⟩ := prepare k.k (fun i => (Tape.prime i.val).one_le)
  obtain ⟨D,R,hd,hr,g⟩ := chart (r := k.law) s S 0 k.bad
  obtain ⟨a,n,fix⟩ := frozen k s S D R e
  let C := range (image k s S D R a)
  obtain ⟨w,hw⟩ := draw g a
  have h := positive (A := TransferCE.spec k s S) (C := C) w (by rw [hw])
  let p := emit (TransferCE.spec k s S) e C
  have z : OpenConvexCodes.realizable 3 p := by
    unfold p emit
    rw [if_pos h.1]
    exact h.2 3 le_rfl
  have r : CurveSplit.Rigid p :=
    ⟨CurveSplit.emit_forces k pr.ready pr.anchors _,CurveSplit.emit_pieces k pr.ready pr.anchors _⟩
  have geom := geometry_of_rigid z r
  refine ⟨p,geom,fun A d => ⟨?_,?_⟩⟩
  · intro m
    refine ⟨(geom.1 d).mp (by obtain ⟨U,a,_⟩ := m; exact ⟨U,a⟩),?_⟩
    unfold p emit at m
    rw [if_pos h.1] at m
    obtain ⟨U,v,o⟩ := m
    have l := CurveSplit.as_lists (p := (_,serial C)) (U := U) v
    obtain ⟨b,hb⟩ := recoverDrawing h.1 (fun x i => x ∈ U i) l.1 l.2
    apply read (b := b) pr
    intro j
    have eq : {x | b.b x j} = U ((ord (Option (Base k.J k.T S)) Slot e) (.inl j)) :=
      Set.ext fun x => Iff.of_eq (hb x j)
    rw [eq]
    exact o _
  rintro ⟨big,sep⟩
  obtain ⟨b,f,u,v⟩ := realize_prefix a n sep
  obtain ⟨y,hy⟩ := draw g b
  apply serialize y (by rw [hy]; exact fix _ f) big
  intro i
  have l := relative_chart pr hd hr (board k b) (palette k e u v) 0 e 0 i
  have t (x) : y.b x = (image k s S D R b x).1 :=
    congrArg Prod.fst (congrFun hy x)
  have q (x) : y.g x = (image k s S D R b x).2 :=
    congrArg Prod.snd (congrFun hy x)
  simp_rw [t,q]
  exact l

theorem spectrum (c : Nat.Partrec.Code) :
    ∃ p : Instance, Geometry p ∧ ∀ A d, ModelIn A d p ↔ 3 ≤ d ∧ Extends A c := by
  simpa [program,CEBalls.unpack] using spectrum_at (Encodable.encode c)

#print axioms read
#print axioms spectrum
end RealizationDegrees
end
