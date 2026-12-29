import MainTheorems

/-! # Ordinary hardness when every positive instance has an effective model

The run that realizes a positive instance uses only a finite history.
The history need not be selected effectively from the instance.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open MultipleRows ExactRequest LocalReadout RationalSetup TransferCE
open Filter Set GridCode.Tape GridCode.Tape.Effective FullImage
open scoped Classical
noncomputable section
namespace FieldProgram
variable {P : ℕ → Prop} (u : Plan P) [Fintype u.A] {s : Size u.k} {S : TestSet}
variable {D : Dirs} {R : ℝ}

omit [Fintype u.A] in
theorem run_computable (L : List ℕ) : EffectiveBoard.Effective (u.runs L).val :=
  fun t => (u.colours (Primrec.const L) Primrec.id t).computablePred

theorem positiveModels (ready : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (draw : TransferCE.Chart u.law s S 0 u.mark D R) :
    ∃ p N A, ∀ x, P x → ∃ b : Drawing (u.fixedSpec s S) (request p x) Slice.Tri,
      range (fun y => (b.b y,b.g y)) = ExactRequest.code u s S D R p N A x ∧
      ∀ d ≥ 3, named d (request p x) (fun y => (b.b y,b.g y)) := by
  let a := fun h : Hist P => u.runs h.rows
  have lock : ∀ h n, ∃ q, h ≤ q ∧ ∀ l, q ≤ l → ∀ m ≤ n, (a l).val m = (a h).val m := by
    intro h n
    let q : Hist P := ⟨max h.cut n,h.rows,h.valid⟩
    exact ⟨q,⟨le_max_left _ _,fun _ _ => Iff.rfl⟩,fun l hl =>
      u.initial (fun z hz => (hl.2 z (hz.trans (le_max_right _ _))).symm)⟩
  have sc := fun j : J' u => (prime j.val).one_le
  let g := clip D R
  obtain ⟨p,N,A,pick⟩ := FullImage.select s S 0 g sc a lock
  refine ⟨p,N,A,fun x hx => ?_⟩
  let j := request p x
  let n := radius u p N x
  obtain ⟨q,pq,big,rows⟩ := MultipleRows.extend p x (max (budget n) j) hx
  have ok (v : Hist P) (hv : q ≤ v) : u.law.goal ((a v).val (u.k 0 ^ j)) ∧
      ∀ m ≤ budget n, (a v).val m = (guess u p x).val m := by
    constructor
    · refine ⟨j,(hv.2 j ((le_max_right _ _).trans big)).mp ?_,0,?_⟩
      · simp [rows,j]
      simp [Row.pos,Plan.k,Tape.scale]
    apply u.initial
    intro z hz
    rw [← hv.2 z ((hz.trans (le_max_left _ _)).trans big),rows]
  have bn : CrossReadout.span (u.k 0) j ≤ n := Nat.le_add_left _ _
  obtain ⟨v,hv,ext⟩ := pick q pq n (Nat.le_add_right _ _)
  obtain ⟨goal,eq⟩ := ok v hv
  obtain ⟨M,last⟩ := eventually_atTop.mp (u.quiet v)
  obtain ⟨t,ht,mt⟩ := ((realize s S 0 g sc bn eq ext).and (eventually_ge_atTop M)).exists
  obtain ⟨b,hb,hg⟩ := draw j (a v) t goal (fun z hz => last z (mt.trans hz))
  have same : (fun y => (b.b y,b.g y)) = whole s S 0 g j (a v) t := by rw [hb,hg]; rfl
  refine ⟨b,by rw [same]; exact ht,fun d dd => ?_⟩
  rw [same]
  exact nameAll unbounded_computable ready hd hr (a v) (run_computable u _) 0 j t d dd


theorem ordinary_positive (hp : Tape.SigmaTwo P) :
    ∃ F : ℕ → Input, Computable F ∧ ∀ x,
      (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧ (target (F x) → P x) := by
  obtain ⟨w⟩ := MultipleRows.prepare hp
  let _ := w.fin
  let _ := Fintype.ofFinite w.A
  obtain ⟨s,S,h⟩ := RationalSetup.prepare w.k (fun j => (prime j.val).one_le)
  obtain ⟨D,R,hD,hR,draw⟩ := RationalSetup.chart (r := w.law) s S 0 w.mark
  obtain ⟨p,N,A,yes⟩ := positiveModels w h hD hR draw
  let C := ExactRequest.code w s S D R p N A
  refine ⟨fun x => emit (w.fixedSpec s S) (request p x) (C x),
    ExactRequest.machine (req_pr p).to_comp
      (pull unbounded_computable (ordinaryProgram w h hD hR p N A)), fun x => ⟨?_,?_⟩⟩
  · intro e d dd
    obtain ⟨b,eq,n⟩ := yes x e
    exact TransferCE.encode b eq (n d dd)
  refine (dichotomy (A := w.fixedSpec s S) P (request p) C ?_ ?_ x).1.mpr
  · intro y e
    obtain ⟨b,eq,_⟩ := yes y e
    exact ⟨b,eq⟩
  intro y a
  simpa [request] using (w.models s S h.ready h.anchors (request p y)).2.mpr a

#print axioms ordinary_positive
end FieldProgram
end
