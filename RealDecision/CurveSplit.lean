import SensorSplit
import TransferCE

/-! # A geometric obstruction in every realization of the effective outputs -/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead
open QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n e : ℕ} {S : TestSet}

/-- The two progressions give opposite answers for two disjoint sets of
labels. Both use the same rationally parametrized conic. The parameters
of the conic itself can be arbitrary reals. -/
def Split (U : Fin n → Set (Space d)) : Prop :=
  ∃ (v x y : Space d × ℝ) (a b q : ℕ) (I J : Set (Fin n)),
    0 < y.2 ∧ 0 < a ∧ 0 < b ∧ 1 < q ∧ Disjoint I J ∧
    ∀ᶠ t in atTop, (0 < (curve v x y (q^t*a)).2 ∧ 0 < (curve v x y (q^t*b)).2) ∧
      (∃ i ∈ I, path v x y a q t ∈ U i) ∧ (¬ ∃ i ∈ I, path v x y b q t ∈ U i) ∧
      (∃ i ∈ J, path v x y b q t ∈ U i) ∧ (¬ ∃ i ∈ J, path v x y a q t ∈ U i)

theorem drawing (b : Kit) {s : Size b.k} (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d))
    (U : Fin n → Set (Space d)) (f : b.T → Fin n) (inj : Function.Injective f)
    (read : ∀ x i, u.plain.b x (.inr (color i,.base)) = (x ∈ U (f i))) :
    Split U := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S b.law u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  obtain ⟨goal,tail⟩ := extractParts u w center
  obtain ⟨j,o,sep⟩ := b.split_signal w.partialRun goal tail
  let I := f '' {i | o i}
  let J := f '' {i | ¬o i}
  have dis : Disjoint I J := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,r,rfl⟩ ⟨k,h,eq⟩
    exact h (inj eq ▸ r)
  have site (m t : ℕ) : Reach b.k (Kit.rootAt m t) := by
    have h := Tape.addr_reach b.k (Kit.xyz m 0 t)
    rw [b.coordinate] at h
    simpa only [Kit.index,pow_zero,one_mul] using h
  let piece := fun m => Tape.factor 0 ^ m
  let z := fun m t => path w.a.p w.l.frame.vx w.l.frame.vy (piece m) (Tape.factor 2) t
  have iden (m t : ℕ) (i : b.T) : b.atCell w.partialRun m 0 t = i ↔ z m t ∈ U (f i) := by
    rw [Kit.atCell,Kit.index,pow_zero,one_mul]
    exact (identifies u w _ (site m t) i).trans (Iff.of_eq (read _ _))
  have pos (m t : ℕ) := (u.plain.present.inside _ _ (w.inside (site m t))).1
  refine ⟨w.a.p,w.l.frame.vx,w.l.frame.vy,piece j,piece e,Tape.factor 2,I,J,
    center.1,pow_pos (Tape.prime 0).pos _,pow_pos (Tape.prime 0).pos _,
    (Tape.prime 2).one_lt,dis,?_⟩
  filter_upwards [sep] with t h
  refine ⟨⟨pos j t,pos e t⟩,⟨_,⟨_,h.1,rfl⟩,(iden j t _).mp rfl⟩,?_,
    ⟨_,⟨_,h.2,rfl⟩,(iden e t _).mp rfl⟩,?_⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact h.2 ((iden e t i).mpr x ▸ hi)
  rintro ⟨_,⟨i,hi,rfl⟩,x⟩
  exact hi ((iden j t i).mpr x ▸ h.1)

/-- The entire set of finite-dimensional realizations is constrained. -/
def Forces (p : OpenConvexCodes.Input) :=
  ∀ d (U : Fin p.1 → Set (Space d)), family p.2 U → Split U

theorem emit_forces (u : Kit) [Fintype u.T] {s : Size u.k} (R : Ready s S)
    (A : Anchors S s.m s.n) (C : Set (FullImage.Joint u.J u.T S e)) :
    Forces (ExactRequest.emit (TransferCE.spec u s S) e C) := by
  unfold ExactRequest.emit
  split
  · next v =>
    intro d U h
    obtain ⟨b,hb⟩ := recoverDrawing v (fun x i => x ∈ U i) h.1 h.2
    let B := Option (Base u.J u.T S)
    let pick := fun t : u.T => ord B Slot e (.inl (some (.inr (color t,.base))))
    apply drawing u R A b U pick
    · intro i j eq
      have hi := (ord B Slot e).injective eq
      simpa [B,color] using hi
    exact fun x i => hb x (some (.inr (color i,.base)))
  intro d U h
  exact (ExactRequest.reject.choose_spec ⟨d,same.mpr ⟨U,h⟩⟩).elim

#print axioms drawing
#print axioms emit_forces
end CurveSplit
end
