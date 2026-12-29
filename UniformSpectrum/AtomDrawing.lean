import BoardCopies
import ExactAtoms
import SensorSplit
import TransferCE

/-! # Atomic fragmentation is forced by the emitted word list -/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead
open QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n e : ℕ} {S : TestSet}

theorem many_drawing (b : Kit) {s : Size b.k} (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d))
    (U : Fin n → Set (Space d)) (pick : b.T → Shift → Fin n)
    (read : ∀ x i l, u.plain.b x (.inr (color i,l)) = (x ∈ U (pick i l))) :
    ManyPieces U := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S b.law u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  obtain ⟨goal,tail⟩ := extractParts u w center
  obtain ⟨j,o,sep⟩ := b.split_signal w.partialRun goal tail
  let f := fun t => pick t .base
  let I : Set (Fin n) := f '' {i | o i}
  let J : Set (Fin n) := f '' {i | ¬o i}
  have site (m t : ℕ) : Reach b.k (Kit.rootAt m t) := by
    have h := Tape.addr_reach b.k (Kit.xyz m 0 t)
    rw [b.coordinate] at h
    simpa only [Kit.index,pow_zero,one_mul] using h
  let piece := fun m => Tape.factor 0 ^ m
  let z := fun m t => path w.a.p w.l.frame.vx w.l.frame.vy (piece m) (Tape.factor 2) t
  have iden (m t : ℕ) (i : b.T) : b.atCell w.partialRun m 0 t = i ↔ z m t ∈ U (f i) := by
    rw [Kit.atCell,Kit.index,pow_zero,one_mul]
    exact (identifies u w _ (site m t) i).trans (Iff.of_eq (read _ _ _))
  have pos (m t : ℕ) := (u.plain.present.inside _ _ (w.inside (site m t))).1
  have near (m : ℕ) : Tendsto (Kit.rootAt m) atTop atTop :=
    progression (pow_pos (Tape.prime 0).pos _) (Tape.prime 2).one_lt
  have first : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨on,_⟩,r⟩ := (sep.and ((near j).eventually q)).exists
    apply r
    refine ⟨pos j t,⟨_,⟨_,on,rfl⟩,(iden j t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden j t i).mpr x ▸ on)
  have second : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨_,off⟩,r⟩ := (sep.and ((near e).eventually q)).exists
    apply r
    refine ⟨pos e t,⟨_,⟨_,off,rfl⟩,(iden e t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact off ((iden e t i).mpr x ▸ hi)
  obtain ⟨W,v,⟨_,⟨i,hi,rfl⟩,iw⟩,no⟩ := recurrent_word w.a U I J first
  obtain ⟨Z,t,⟨_,⟨k,hk,rfl⟩,kz⟩,out⟩ := recurrent_word w.a U J I second
  have pair := on_board R u w U pick read
  exact certify w.a center.1 v t (pair i) (pair k) iw
    (out _ ⟨i,hi,rfl⟩) kz (no _ ⟨k,hk,rfl⟩)

def ForcesPieces (p : OpenConvexCodes.Input) :=
  ∀ d (U : Fin p.1 → Set (QuantCover.Lattice.Space d)), family p.2 U → ManyPieces U

theorem emit_pieces (u : Kit) [Fintype u.T] {s : Size u.k} (R : Ready s S)
    (A : Anchors S s.m s.n) (C : Set (FullImage.Joint u.J u.T S e)) :
    ForcesPieces (ExactRequest.emit (TransferCE.spec u s S) e C) := by
  unfold ExactRequest.emit
  split
  · next v =>
    intro d U h
    obtain ⟨b,hb⟩ := recoverDrawing v (fun x i => x ∈ U i) h.1 h.2
    let B := Option (Base u.J u.T S)
    let pick := fun t : u.T => fun l : Shift => ord B Slot e (.inl (some (.inr (color t,l))))
    exact many_drawing u R A b U pick (fun x i l => hb x (some (.inr (color i,l))))
  intro d U h
  exact (ExactRequest.reject.choose_spec ⟨d,same.mpr ⟨U,h⟩⟩).elim

#print axioms many_drawing
#print axioms emit_pieces
end CurveSplit
end
