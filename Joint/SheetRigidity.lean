import IndexedReadout

/-! # Geometric obstructions from a pair of marked orbits

This is the two-curve argument of IndexedReadout with its board
assumptions factored out. The two subsets of labels may be large.
-/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead
open QuantCover.Lattice Set CurveSplit
open scoped Classical
noncomputable section
namespace SheetReadout
variable {J T : Type} {k : J → ℕ} {law : Rules J T} {slot : J} {bad : T → Prop} {d n e : ℕ} {S : TestSet}

structure Marks (k : J → ℕ) (law : Rules J T) where
  label : T → Prop
  site : ∀ m t, Reach k (Kit.rootAt m t)
  split : ∀ v : PartialRun k law, ∀ᶠ t in atTop,
    label (v.val (Kit.rootAt 0 t)) ∧ ¬label (v.val (Kit.rootAt 1 t))

theorem obstructions (a0 : Marks k law) {s : Size k} (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (tailSpec s S law slot bad) e (Space d))
    (U : Fin n → Set (Space d)) (pick : T → Shift → Fin n)
    (inj : Function.Injective (fun t => pick t .base))
    (read : ∀ x i l, u.plain.b x (.inr (color i,l)) = (x ∈ U (pick i l))) :
    Split U ∧ ManyPieces U := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S law u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  have sep := a0.split w.partialRun
  let o := a0.label
  let f := fun t => pick t .base
  let I : Set (Fin n) := f '' {i | o i}
  let J : Set (Fin n) := f '' {i | ¬o i}
  have site := a0.site
  let piece := fun m => Tape.factor 0 ^ m
  let z := fun m t => path w.a.p w.l.frame.vx w.l.frame.vy (piece m) (Tape.factor 2) t
  have iden (m t : ℕ) (i : T) : w.partialRun.val (Kit.rootAt m t) = i ↔ z m t ∈ U (f i) := by
    exact (identifies u w _ (site m t) i).trans (Iff.of_eq (read _ _ _))
  have pos (m t : ℕ) := (u.plain.present.inside _ _ (w.inside (site m t))).1
  have j : Disjoint I J := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,r,rfl⟩ ⟨k,h,eq⟩
    exact h (inj eq ▸ r)
  constructor
  · refine ⟨w.a.p,w.l.frame.vx,w.l.frame.vy,piece 0,piece 1,Tape.factor 2,I,J,
      center.1,pow_pos (Tape.prime 0).pos _,pow_pos (Tape.prime 0).pos _,
      (Tape.prime 2).one_lt,j,?_⟩
    filter_upwards [sep] with t h
    refine ⟨⟨pos 0 t,pos 1 t⟩,⟨_,⟨_,h.1,rfl⟩,(iden 0 t _).mp rfl⟩,?_,
      ⟨_,⟨_,h.2,rfl⟩,(iden 1 t _).mp rfl⟩,?_⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,x⟩
      exact h.2 ((iden 1 t i).mpr x ▸ hi)
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden 0 t i).mpr x ▸ h.1)
  have near (m : ℕ) : Tendsto (Kit.rootAt m) atTop atTop :=
    progression (pow_pos (Tape.prime 0).pos _) (Tape.prime 2).one_lt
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

theorem obstruction (a0 : Marks k law) [Fintype J] [Fintype T] {s : Size k}
    (R : Ready s S) (A : Anchors S s.m s.n) (C : Set (FullImage.Joint J T S e)) :
    let p := ExactRequest.emit (tailSpec s S law slot bad) e C
    ∀ d (U : Fin p.1 → Set (Space d)), family p.2 U → Split U ∧ ManyPieces U := by
  dsimp only
  unfold ExactRequest.emit
  by_cases v : (tailSpec s S law slot bad).Valid e (ExactRequest.serial C)
  · rw [if_pos v]
    intro d U h
    obtain ⟨b,hb⟩ := recoverDrawing v (fun x i => x ∈ U i) h.1 h.2
    let B := Option (Base J T S)
    let pick := fun t : T => fun l : Shift => ord B Slot e (.inl (some (.inr (color t,l))))
    apply obstructions a0 R A b U pick
    · intro i j eq
      have hi := (ord B Slot e).injective eq
      simpa [B,color] using hi
    exact fun x i l => hb x (some (.inr (color i,l)))
  rw [if_neg v]
  intro d U h
  exact (ExactRequest.reject.choose_spec ⟨d,same.mpr ⟨U,h⟩⟩).elim

theorem rigid (a0 : Marks k law) [Fintype J] [Fintype T] {s : Size k}
    (pr : RationalSetup.Prepared s S) (C : Set (FullImage.Joint J T S e)) :
    CurveSplit.Rigid (ExactRequest.emit (tailSpec s S law slot bad) e C) := by
  have a := obstruction (slot := slot) (bad := bad) a0 pr.ready pr.anchors C
  exact ⟨fun d U h => (a d U h).1,fun d U h => (a d U h).2⟩

#print axioms rigid
end SheetReadout
end

