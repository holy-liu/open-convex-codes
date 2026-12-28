import BoardLogic

namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

structure World (s : Size k) (S : TestSet) (r : Rules J T) (d : Instrument E)
    (U : Panel (Name J T) E) where
  R : Ready s S
  v : Models s S d (mainField s (r := r)) U
  l : Lifts d S s.m s.n
  a : Seed l.frame (U carrier .base)

def Reads (s : Size k) (U : Panel (Name J T) E) (x : E)
    (p : Large) (b : Run k r) : Prop :=
  ∀ t u, x ∈ U t u ↔ shade (mainField s b t) u p.1.1

namespace World
variable [FiniteDimensional ℝ E] (w : World s S r d U)
noncomputable def back (j : J) : Back w.l.frame (U exceptional .base) (k j) where
  mid := U (invMid j) .base
  fx := w.v.pass w.R w.l (b := exceptional) (c := invMid j) (i := .sx) (w.R.dx j)
    (fun _ => across_self Exceptional (k j) (s.pos j)) (fun _ _ _ _ => rfl)
  fw := w.v.pass w.R w.l (b := invMid j) (c := exceptional) (i := .sw) (w.R.dw j)
    (fun _ => drop_step (k j) (s.pos j)) (fun _ _ _ _ => rfl)

include w in
theorem inside {n : ℕ} (h : Reach k n) : w.a.X n ∈ U carrier .base :=
  w.a.walk (M := U plusMid .base)
    (w.v.pass w.R w.l (b := carrier) (c := plusMid) (i := .sy) w.R.p
      (fun _ => plus_step s.d) (fun _ _ _ _ => rfl))
    (w.v.pass w.R w.l (b := plusMid) (c := carrier) (i := .sx) w.R.u
      (fun _ => next_step s.d) (fun _ _ _ _ => rfl)) n (h.pos s)

include w in
theorem side {x : E} (h : x ∈ U exceptional .base) :
    0 < w.l.frame.y x + w.l.frame.w x - 2*w.l.frame.x x := by
  obtain ⟨p,m,b,c⟩ := w.v.matchAt x (w.v.inside _ _ h)
  have u : shade Exceptional .base p.1.1 := (c _ _).mp h
  apply w.R.ex.positive w.v.pr m
  have hw : 0 < W p.1.1 := u.1
  have v : 0 < Y p.1.1/W p.1.1 + 1 - 2*(X p.1.1/W p.1.1) := exclude u.2
  change 0 < Y p.1.1 + W p.1.1 - 2*X p.1.1
  field_simp at v
  linarith

include w in
theorem avoid {n : ℕ} (h : Reach k n) : Avoid w.l.frame (U exceptional .base) n := by
  induction h with
  | start =>
    rw [Nat.cast_one]
    intro _ _ p hp hx hy hw _
    have t := w.side hp
    rw [hy,hw,hx] at t
    linarith
  | step i _ ih =>
    rw [Nat.cast_mul]
    exact Avoid.step (by positivity) (s.lo i) (w.back i) ih

include w in
theorem clean {n : ℕ} (h : Reach k n) {p : Large} {b : Run k r}
    (c : Reads s U (w.a.X n) p b) : Clean s p.1.1 := by
  refine ⟨(c carrier .base).mp (w.inside h),fun t => ?_⟩
  apply w.avoid h 1 one_pos _ ((c exceptional .base).mpr t) <;> simp

include w in
theorem atOne {p : Large} (m : d.Matches S (w.a.X 1) p) : (X-W) p.1.1 = 0 := by
  apply w.R.xw.zero w.v.pr m
  change w.l.frame.x (w.a.X 1) - w.l.frame.w (w.a.X 1) = 0
  rw [w.a.xX,w.a.wX,sub_self]

include w in
theorem pick {n : ℕ} (h : Reach k n) : ∃ t, w.a.X n ∈ U (color t) .base := by
  obtain ⟨p,_,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside h))
  obtain ⟨t,e⟩ := (w.clean h (b := b) (p := p) c).unique b.val
  exact ⟨t,(c _ _).mpr ((e t).mpr rfl)⟩

noncomputable def tile (n : ℕ) : T :=
  if h : Reach k n then (w.pick h).choose else (w.pick .start).choose

theorem carries {n : ℕ} (h : Reach k n) : w.a.X n ∈ U (color (w.tile n)) .base := by
  rw [tile,dif_pos h]
  exact (w.pick h).choose_spec

noncomputable def partialRun : PartialRun k r where
  val := w.tile
  init := by
    obtain ⟨p,m,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside .start))
    have q := (w.clean .start (b := b) (p := p) c).one b.val
      (w.atOne (by simpa only [Nat.cast_one] using m)) (w.tile 1)
    rw [q.mp ((c _ _).mp (w.carries .start))]
    exact b.init
  next := by
    intro j n h
    have g := Reach.step j h
    obtain ⟨p,m,b,c⟩ := w.v.matchAt _ (w.v.inside _ _ (w.inside g))
    apply (w.clean g (b := b) (p := p) c).edge b j _ _ _ ((c _ _).mp (w.carries g))
    apply (c (incoming (w.tile n) j) .base).mp
    have u := w.v.forward w.R w.l (b := color (w.tile n)) (c := colorMid (w.tile n) j)
      (e := incoming (w.tile n) j) j (fun _ => rfl) (fun _ => rfl)
    rw [Nat.cast_mul]
    exact w.a.dilation u.fy u.fx (s.lo j) n (by positivity) (w.carries h)

end World
#print axioms World.partialRun
end GridCode.Board
