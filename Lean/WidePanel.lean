import WideStep
import GridPull
import GridTile

namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

variable {J B A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : Instrument E} {k : J → ℕ} {s : Size k} {S : TestSet}

structure Ready (s : Size k) (S : TestSet) : Prop where
  lifts : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Instrument E), d.Profiles S → Nonempty (Lifts d S s.m s.n)
  z : Cal S Z
  xw : Cal S (X-W)
  yw : Cal S (Y-W)
  w : Cal S W
  ex : Cal S bound
  p : Cal S (Z-plus)
  u : Cal S (Z-W)
  dx : ∀ i, Cal S (Z-moveX (k i))
  dy : ∀ i, Cal S (Z-moveY (k i))
  dw : ∀ i, Cal S (Z-moveW (k i))

theorem ready [Finite J] (s : Size k) : ∀ᶠ S in atTop, Ready s S := by
  have rx : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveX (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactMoveX (k i))
  have ry : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveY (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactTimes exactY (k i))
  have rw : ∀ᶠ S in atTop, ∀ i, Cal S (Z-moveW (k i)) :=
    eventually_all.mpr fun i => exactZ.sub (exactTimes exactW (k i))
  have a := exactZ
  have b := exactX.sub exactW
  have c := exactY.sub exactW
  have e := exactW
  have f := exactBound
  have g := exactZ.sub exactPlus
  have h := exactZ.sub exactW
  unfold Exact at a b c e f g h
  filter_upwards [common s.m s.n,a,b,c,e,f,g,h,rx,ry,rw] with S l a b c e f g h i j r
  exact ⟨l,a,b,c,e,f,g,h,i,j,r⟩

abbrev Panel (B E : Type) := B → Shift → Set E

/-- A single point has a simultaneous source explanation for these labels.
    The choice of source parameters is allowed to change with the point. -/
structure Models (s : Size k) (S : TestSet) (d : Instrument E)
    (Q : A → B → Field) (U : Panel B E) : Prop where
  pr : d.Profiles S
  cone : ∀ b u, OpenCone (U b u)
  inside : ∀ b u, U b u ⊆ d.D
  covers : ∀ a b, Q a b s.m s.n
  matchAt : ∀ x ∈ d.D, ∃ p, d.Matches S x p ∧ ∃ a,
    ∀ b i, x ∈ U b i ↔ shade (Q a b) i p.1.1

namespace Models
variable {Q : A → B → Field} {U : Panel B E}
    (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)

include v in
theorem near (l : Lifts d S s.m s.n) (b : B) (u : Shift) :
    l.site u ∈ closure (U b u) := by
  apply l.near u _ (v.cone b u)
  intro x hx
  obtain ⟨p,m,a,e⟩ := v.matchAt x hx.1
  exact (e b u).mpr (from_beam (v.covers a b) (hx.2 p m))

variable [FiniteDimensional ℝ E]

noncomputable def pass (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)
    {b c : B} {i : Shift} {H : Coord} {g : ℝ → ℝ → ℝ → ℝ}
    (ch : Cal S (Z-H)) (step : ∀ a, Step (Q a b) (Q a c) i H)
    (form : ∀ x y w z, H (x,y,w,z) = g x y w) :
    Pass l.frame (U b .base) (U c .base) (l.site i) g where
  middle := U c i
  src := v.cone _ _
  mid := v.cone _ _
  sourceCenter := v.near l b .base
  targetCenter := v.near l c i
  first := by
    intro x h e
    obtain ⟨p,m,a,t⟩ := v.matchAt x (v.inside _ _ h)
    have z : (Z-H) (project d x) = 0 := by
      rw [LinearMap.sub_apply,sub_eq_zero]
      exact e.trans (form _ _ _ _).symm
    exact (t c i).mpr (step a _ ((t b .base).mp h) (ch.zero v.pr m z))
  second := by
    intro x h e
    obtain ⟨p,m,a,t⟩ := v.matchAt x (v.inside _ _ h)
    exact (t _ _).mpr (base_of_zero ((t _ _).mp h) (r.z.zero v.pr m e))

noncomputable def forward (v : Models s S d Q U) (r : Ready s S) (l : Lifts d S s.m s.n)
    {b c e : B} (i : J) (fr : ∀ a, Q a c = rise (k i) (Q a b))
    (arr : ∀ a, Q a e = arrive (k i) (Q a b)) :
    Forward l.frame (U b .base) (U e .base) (k i) where
  mid := U c .base
  fy := v.pass r l (b := b) (c := c) (i := .sy) (r.dy i) (fun a => by
    rw [fr]; exact rise_step _ _ (s.pos i)) (fun _ _ _ _ => rfl)
  fx := v.pass r l (b := c) (c := e) (i := .sx) (r.dx i) (fun a => by
    rw [fr,arr]; exact across_self _ _ (s.pos i)) (fun _ _ _ _ => rfl)

end Models
#print axioms ready
#print axioms Models.pass
#print axioms Models.forward
end GridCode.Board
