import BoardDecode

namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

open Filter Topology

theorem corners (d : Width) (a b : Bool) :
    ∃ x y, Thin d x y ∧ Sign a (x-1) ∧ Sign b (y-1) := by
  let f (v : Bool) (u : ℝ) := 1 + if v then u else -u
  have cont (v : Bool) : Continuous (f v) := by cases v <;> simp [f] <;> fun_prop
  have h0 : Thin d (f a 0) (f b 0) := by simpa [f] using thin_seed d
  have c := (twoThin d).1.preimage ((cont a).prodMk (cont b))
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), Thin d (f a u) (f b u) :=
    mem_nhdsWithin_of_mem_nhds (c.mem_nhds h0)
  obtain ⟨u,hu,h⟩ := (Eventually.and (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin) ev).exists
  have v (t : Bool) : Sign t (f t u - 1) := by
    have : 0 < u := hu
    cases t <;> simp [Sign,f,this]
  exact ⟨_,_,h,v a,v b⟩

namespace Drawing
variable {i : J} {e : ℕ} (u : Drawing (spec s S r i) e E)

theorem signs (R : Ready s S) : SeedSigns u.dev (u.pane carrier .base) := by
  intro a b c
  obtain ⟨x,y,g,h,l⟩ := corners s.d a b
  let z : ℝ := if c then 1 else -1
  let p : Large := (((x,y,1,z),0),0)
  obtain ⟨v,_,m,q⟩ := u.allPoints p
  refine ⟨v,⟨q.mpr ⟨one_pos,?_⟩,(m _ R.w.1 true).mpr one_pos⟩,
    (m _ R.xw.1 a).mpr h,(m _ R.yw.1 b).mpr l,(m _ R.z.1 c).mpr ?_⟩
  · change Thin s.d (x/1) (y/1)
    rwa [div_one,div_one]
  · change Sign c z
    cases c <;> simp [Sign,z]

variable [FiniteDimensional ℝ E]
theorem world (R : Ready s S) : Nonempty (World s S r u.dev u.pane) := by
  obtain ⟨l⟩ := R.lifts _ u.dev u.profiles
  obtain ⟨a⟩ := Pen.seed u.profiles R.xw R.yw R.z l (u.present.cone carrier .base) (u.signs R)
  exact ⟨⟨R,u.present,l,a⟩⟩

theorem hit (w : World s S r u.dev u.pane) (t : Fin (e+1)) :
    w.a.X (↑(k i ^ t.val : ℕ)) ∈ u.flagPane t none .base := by
  induction t using Fin.induction with
  | zero =>
    rw [Fin.val_zero,pow_zero]
    have hx := u.present.inside _ _ (w.inside .start)
    obtain ⟨p,b,h,g⟩ := (u.legal (down (w.a.X ↑(1:ℕ)))).1
    have m := u.matchWord hx h
    have c := w.clean .start (u.reads hx h)
    apply (u.flags hx g none .base).mpr
    apply (c.one (flag k i 0) (w.atOne (by simpa only [Nat.cast_one] using m)) true).mpr
    simp [flag]
  | succ t ih =>
    have n := Reach.pow (k := k) i t.succ.val
    have hx := u.present.inside _ _ (w.inside n)
    obtain ⟨p,b,j,h,g,g'⟩ := (u.legal (down (w.a.X (↑(k i ^ t.succ.val : ℕ))))).2.1 t
    have c := w.clean n (u.reads hx h)
    apply (u.flags hx g' none .base).mpr
    apply c.succ
    apply (u.flags hx g (some true) .base).mp
    have v := (u.marked t.castSucc).forward w.R w.l (b := none) (c := some false)
      (e := some true) i (fun _ => rfl) (fun _ => rfl)
    rw [Fin.val_succ,pow_succ',Nat.cast_mul]
    exact w.a.dilation v.fy v.fx (s.lo i) _ (by positivity) ih

theorem weak (R : Ready s S) (u : Drawing (spec s S r i) e E) : Weak k r i e := by
  obtain ⟨w⟩ := u.world R
  have n := Reach.pow (k := k) i e
  have hx := u.present.inside _ _ (w.inside n)
  obtain ⟨p,b,j,h,g,g'⟩ := (u.legal (down (w.a.X (↑(k i ^ e : ℕ))))).2.2
  have l := u.reads hx h
  have c := w.clean n l
  exact ⟨w.partialRun,c.last i j b g' (w.tile _)
    ((u.flags hx g none .base).mp (u.hit w (Fin.last e))) ((l _ _).mp (w.carries n))⟩

end Drawing
#print axioms Drawing.weak
end GridCode.Board
