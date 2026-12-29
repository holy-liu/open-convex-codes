import RawSpectrum

/-! # Two arbitrary geometric progressions suffice for rigidity -/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead
open QuantCover.Lattice Set CurveSplit
open scoped Classical
noncomputable section
open SheetReadout UniformCodes
namespace LocalGuard.Paths
variable {J T : Type} {k : J → ℕ} {law : Rules J T} {slot : J} {d n e : ℕ} {S : TestSet}

def route (u v m t : ℕ) := v ^ t * u ^ m

structure Signs (k : J → ℕ) (law : Rules J T) where
  u : ℕ
  v : ℕ
  un : 0 < u
  vn : 1 < v
  label : T → Prop
  site : ∀ m t, Reach k (route u v m t)
  split : ∀ a : PartialRun k law, ∀ᶠ t in atTop,
    label (a.val (route u v 0 t)) ∧ ¬label (a.val (route u v 1 t))

theorem guarded_obstructions (a0 : Signs k law) {s : Size k} (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (template T s S slot) e (Space d))
    (cons : ∀ x, Guards law (u.b x,u.g x))
    (U : Fin n → Set (Space d)) (pick : T → Shift → Fin n)
    (inj : Function.Injective (fun t => pick t .base))
    (read : ∀ x i l, u.plain.b x (.inr (color i,l)) = (x ∈ U (pick i l))) :
    Split U ∧ ManyPieces U := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S (freeRules J T) u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  have sep := a0.split (readRun cons w)
  let o := a0.label
  let f := fun t => pick t .base
  let I : Set (Fin n) := f '' {i | o i}
  let J : Set (Fin n) := f '' {i | ¬o i}
  have site := a0.site
  let piece := fun m => a0.u ^ m
  let z := fun m t => path w.a.p w.l.frame.vx w.l.frame.vy (piece m) a0.v t
  have iden (m t : ℕ) (i : T) : w.partialRun.val (route a0.u a0.v m t) = i ↔ z m t ∈ U (f i) := by
    exact (identifies u w _ (site m t) i).trans (Iff.of_eq (read _ _ _))
  have pos (m t : ℕ) := (u.plain.present.inside _ _ (w.inside (site m t))).1
  have j : Disjoint I J := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,r,rfl⟩ ⟨k,h,eq⟩
    exact h (inj eq ▸ r)
  constructor
  · refine ⟨w.a.p,w.l.frame.vx,w.l.frame.vy,piece 0,piece 1,a0.v,I,J,
      center.1,pow_pos a0.un _,pow_pos a0.un _,
      a0.vn,j,?_⟩
    filter_upwards [sep] with t h
    refine ⟨⟨pos 0 t,pos 1 t⟩,⟨_,⟨_,h.1,rfl⟩,(iden 0 t _).mp rfl⟩,?_,
      ⟨_,⟨_,h.2,rfl⟩,(iden 1 t _).mp rfl⟩,?_⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,x⟩
      exact h.2 ((iden 1 t i).mpr x ▸ hi)
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden 0 t i).mpr x ▸ h.1)
  have near (m : ℕ) : Tendsto (route a0.u a0.v m) atTop atTop :=
    progression (pow_pos a0.un _) a0.vn
  have first : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨on,_⟩,r⟩ := (sep.and ((near 0).eventually q)).exists
    apply r
    refine ⟨pos 0 t,⟨_,⟨_,on,rfl⟩,(iden 0 t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden 0 t i).mpr x ▸ on)
  have second : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨_,off⟩,r⟩ := (sep.and ((near 1).eventually q)).exists
    apply r
    refine ⟨pos 1 t,⟨_,⟨_,off,rfl⟩,(iden 1 t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact off ((iden 1 t i).mpr x ▸ hi)
  obtain ⟨W,v,⟨_,⟨i,hi,rfl⟩,iw⟩,no⟩ := recurrent_word w.a U I J first
  obtain ⟨Z,t,⟨_,⟨k,hk,rfl⟩,kz⟩,out⟩ := recurrent_word w.a U J I second
  have pair := on_board R u w U pick read
  exact certify w.a center.1 v t (pair i) (pair k) iw
    (out _ ⟨i,hi,rfl⟩) kz (no _ ⟨k,hk,rfl⟩)


theorem rigid (a0 : Signs k law) [Fintype J] [Fintype T] {s : Size k}
    (pr : RationalSetup.Prepared s S) {C : Set (FullImage.Joint J T S e)}
    (v : Checked s slot law C) :
    CurveSplit.Rigid (width (FullImage.B J T S) Slot e, ExactRequest.serial C) := by
  let B := Option (Base J T S)
  have a (d) (U : Fin (width B Slot e) → Set (Space d))
      (h : family (ExactRequest.serial C) U) : Split U ∧ ManyPieces U := by
    obtain ⟨b,t,hb⟩ := track (P := Guards law) v.guard v.legal (fun x i => x ∈ U i) h.1 h.2
    let pick := fun t : T => fun l : Shift => ord B Slot e (.inl (some (.inr (color t,l))))
    apply guarded_obstructions a0 pr.ready pr.anchors b t U pick
    · intro i j eq
      have hi := (ord B Slot e).injective eq
      simpa [B,color] using hi
    exact fun x i l => hb x (some (.inr (color i,l)))
  exact ⟨fun d U h => (a d U h).1,fun d U h => (a d U h).2⟩

end LocalGuard.Paths
end
#print axioms LocalGuard.Paths.rigid
