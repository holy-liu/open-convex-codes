import ConcreteStencil

/-! # A cubic-time rational test of three successive pivots

Only residuals with the same first pivot are ever compared. This avoids
materializing a fourth power of the stencil. A zero pivot form is legal.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

abbrev Triple := Six × Six × Six

def residualQ (u h k : Six) : Six := k + (-(dot k u / dot h u)) • h
def goodAt (u h : Six) := decide (dot h u ≠ 0 ∨ h = 0)

def pivots (l : List Six) (d : Triple) :=
  l.all fun h => goodAt d.1 h &&
    l.all fun k =>
      let r := residualQ d.1 h k
      goodAt d.2.1 r && l.all fun m =>
        goodAt d.2.2 (residualQ d.2.1 r (residualQ d.1 h m))

noncomputable section
def dirs (v : Triple) : Dirs := (real v.1,real v.2.1,real v.2.2)
def Permits (u : Large) (h : Dual Large) := h ≠ 0 → h u ≠ 0
def Chain (S : TestSet) (D : Dirs) :=
  ∀ h ∈ S, Permits D.1 h ∧ ∀ k ∈ S, Permits D.2.1 (Slice.residual D.1 h k) ∧
    ∀ l ∈ S, Permits D.2.2 (Slice.residual D.2.1 (Slice.residual D.1 h k) (Slice.residual D.1 h l))

theorem hi_zero (v : Six) : hi v = 0 ↔ v = 0 := by
  refine ⟨fun p => ?_,fun p => by rw [p]; simp [hi,up]⟩
  have f (w) : dot v w = 0 := by
    have t := hi_real v w
    rw [p,LinearMap.zero_apply] at t
    exact_mod_cast t.symm
  obtain ⟨⟨⟨x,y,z,r⟩,s⟩,t⟩ := v
  have x0 := f (lift a)
  have y0 := f (lift b)
  have z0 := f (lift c)
  have r0 := f (lift d)
  have s0 := f (last fifth)
  have t0 := f sixth
  simp [lift,first,last,fifth,sixth,dot,a,b,c,d] at x0 y0 z0 r0 s0 t0
  subst_vars
  rfl

theorem residualQ_ok (u h k : Six) :
    hi (residualQ u h k) = Slice.residual (real u) (hi h) (hi k) := by
  rw [residualQ,hi_add,hi_smul,Slice.residual,hi_real,hi_real,Rat.cast_neg,Rat.cast_div,
    neg_smul ((dot k u:ℝ) / (dot h u:ℝ)) (hi h),sub_eq_add_neg]

theorem goodAt_ok (u h : Six) : goodAt u h = true ↔ Permits (real u) (hi h) := by
  simp only [goodAt,decide_eq_true_eq,Permits,ne_eq,hi_zero,hi_real,Rat.cast_eq_zero]
  tauto

theorem all_tests {l : List Six} {p : Dual Large → Prop} :
    (∀ x ∈ l, p (hi x)) ↔ ∀ h ∈ tests l, p h := by
  refine ⟨?_,fun k x hx => k _ (has_tests l x hx)⟩
  intro t h g
  obtain ⟨x,hx,rfl⟩ := member.mp g
  exact t x hx

theorem pivots_ok (l : List Six) (v : Triple) :
    pivots l v = true ↔ Chain (tests l) (dirs v) := by
  simp only [pivots,List.all_eq_true,Bool.and_eq_true,goodAt_ok,residualQ_ok,
    Chain,dirs,← all_tests]

variable {u : Large} {h k l : Dual Large}
theorem hit (p : Permits u h) (x y : Large) : ∃ t : ℝ, h (y+t • u) = h x := by
  by_cases z : h = 0
  · exact ⟨0,by simp [z]⟩
  exact ⟨(h x - h y) / h u,by simp [div_mul_cancel₀ _ (p z)]⟩

theorem hit_all (p : Permits u h) {x y : Large}
    (a : Slice.residual u h k y = Slice.residual u h k x) (b : Slice.residual u h l y = Slice.residual u h l x) :
    ∃ t : ℝ, h (y+t • u) = h x ∧ k (y+t • u) = k x ∧ l (y+t • u) = l x := by
  by_cases z : h = 0
  · simp only [z,Slice.residual,smul_zero,sub_zero] at a b
    exact ⟨0,by simp [z],by simpa using a,by simpa using b⟩
  obtain ⟨t,e⟩ := hit p x y
  exact ⟨t,e,correct (p z) a e,correct (p z) b e⟩

theorem Chain.rich {S : TestSet} {D : Dirs} (p : Chain S D) : Rich S D := by
  intro h ah k ak l al x
  have g := (p h ah).2 k ak
  obtain ⟨r,m⟩ := hit (g.2 l al) x origin
  obtain ⟨s,a,b,_⟩ := hit_all g.1 m m
  obtain ⟨t,i,j,f⟩ := hit_all (p h ah).1 a b
  exact ⟨(t,s,r),i,j,f⟩

theorem chain_of {S : TestSet} {u v w : Large}
    (p : Pivot S u) (q : Pivot (Slice.next S u) v)
    (r : Pivot (Slice.next (Slice.next S u) v) w) : Chain S (u,v,w) :=
  fun h a => ⟨p h a,fun _ b => ⟨q _ (side a b u),fun _ e => r _ (side (side a b u) (side a e u) v)⟩⟩

end
end Stencil
#print axioms Stencil.pivots_ok
#print axioms Stencil.Chain.rich

/-! # The calibration problem is reduced to three tests on a candidate -/
open Filter Set Topology FullImage LocalReadout MultipleRows MultipleRows.Plan
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

noncomputable section
variable {J T : Type} {k : J → ℕ} {r : Rules J T}
variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ}

theorem rational_chain (S : TestSet) {D : Dirs} {P : Dirs → Prop} (op : ∀ᶠ v in 𝓝 D, P v) :
    ∃ v : Triple, P (dirs v) ∧ Chain S (dirs v) := by
  rcases D with ⟨a,b,c⟩
  rw [Filter.Eventually,nhds_prod_eq] at op
  obtain ⟨A,ha,U,hu,m⟩ := mem_prod_iff.mp op
  rw [nhds_prod_eq] at hu
  obtain ⟨B,hb,C,hc,n⟩ := mem_prod_iff.mp hu
  obtain ⟨u,hu,pu,qu⟩ := pivotQ S isOpen_interior ⟨a,mem_interior_iff_mem_nhds.mpr ha⟩
  obtain ⟨v,hv,pv,qv⟩ := pivotQ (Slice.next S u) isOpen_interior ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  obtain ⟨w,hw,pw,qw⟩ := pivotQ (Slice.next (Slice.next S u) v) isOpen_interior ⟨c,mem_interior_iff_mem_nhds.mpr hc⟩
  obtain ⟨x,rfl⟩ := from_real qu
  obtain ⟨y,rfl⟩ := from_real qv
  obtain ⟨z,rfl⟩ := from_real qw
  exact ⟨(x,y,z),m ⟨interior_subset hu,n ⟨interior_subset hv,interior_subset hw⟩⟩,
    chain_of pu pv pw⟩

def Trace (s : Size k) (S : TestSet) (D : Dirs) :=
  ∀ x : Tri, ∃ y : Tri, ∀ j, Active s S (Slice.plane std x) j → Active s S (Slice.plane D y) j

def Crop (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) :=
  ∀ x : Tri, ∃ y : Tri, y.1 < R ∧ Active s S (Slice.plane D y) = Active s S (Slice.plane D x)

theorem Trace.lift (e : Trace s S D) (v : Space) (hv : 0 < light v) :
    ∃ t, ∀ j, Active s S ((v,0),0) j → Active s S (Slice.plane D t) j := by
  obtain ⟨x,hx⟩ := initial v hv
  obtain ⟨y,m⟩ := e x
  exact ⟨y,fun j h => m j (hx.symm ▸ Slice.scale s S (inv_pos.mpr hv) j h)⟩

theorem near (s : Size k) (S : TestSet) : ∀ᶠ D in 𝓝 std, Trace s S D := by
  have p : ∀ᶠ D in 𝓝 std, ∀ w : Word (Key S), (∃ t, Active s S (Slice.plane std t) = w) →
      ∃ t, ∀ j, w j → Active s S (Slice.plane D t) j := by
    apply eventually_all.mpr
    intro w
    by_cases e : ∃ t, Active s S (Slice.plane std t) = w
    · obtain ⟨t,rfl⟩ := e
      have c : Continuous (fun D => Slice.plane D t) := by unfold Slice.plane; fun_prop
      have f : ∀ᶠ D in 𝓝 std, ∀ j, Active s S (Slice.plane std t) j →
          Active s S (Slice.plane D t) j := by
        apply eventually_all.mpr
        intro j
        by_cases h : Active s S (Slice.plane std t) j
        · exact (c.continuousAt.eventually ((active_open s S j).eventually_mem h)).mono
            fun _ m _ => m
        exact Eventually.of_forall fun _ a => (h a).elim
      exact f.mono fun _ g _ => ⟨t,g⟩
    exact Eventually.of_forall fun _ m => (e m).elim
  exact p.mono fun _ z x => z _ ⟨x,rfl⟩

theorem found (s : Size k) (S : TestSet) :
    ∃ (v : Triple) (n : ℕ), Chain S (dirs v) ∧ Trace s S (dirs v) ∧ Crop s S (dirs v) n := by
  obtain ⟨v,f,c⟩ := rational_chain S (near s S)
  obtain ⟨R,j⟩ := cutoff (fun x => Active s S (Slice.plane (dirs v) x))
  obtain ⟨n,g⟩ := exists_nat_gt R
  refine ⟨v,n,c,f,fun x => ?_⟩
  obtain ⟨y,a,b⟩ := j x
  exact ⟨y,a.trans g,b⟩

theorem accepted [Finite J] (i : J) (bad : T → Prop) (ch : Chain S D) (trace : Trace s S D)
    (j : Crop s S D R) : TransferCE.Chart r s S i bad D R := by
  have rich := ch.rich
  let f := clip D R
  refine fun e a N ok few => ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · rintro (_|⟨h,b⟩|⟨t,u⟩)
    · exact region (region_sign (test (roof N)) true) (by simp [Sign]) D R
    · exact region (region_sign h.val b) (by cases b <;> simp [Sign]) D R
    · exact region ((shade_geom (main_geom s a t) u).pull root)
        (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · rintro l ⟨b,t⟩
    exact region ((shade_geom (slot_geom s i l b) t).pull root)
      (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · refine ⟨(R,0,0),?_,?_⟩
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t
      apply eq_false
      rcases t with _|⟨h,b⟩|⟨l,u⟩
      · simp [raised]
      · cases b <;> simp [raised,mainWord,Sign]
      · exact shade_zero _ _
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t l
      exact eq_false (shade_zero _ _)
  · intro t
    exact ⟨⟨f t,a,N,rfl,rfl,few⟩,fun l => ⟨f t,a,l.val,rfl,rfl,rfl⟩,⟨f t,a,e,rfl,rfl,ok⟩⟩
  · change covers s S (strip '' range (fun t => raised s S a N (f t)))
    rw [← range_comp]
    have cov (x : Tri) : coverPoint s S (range (fun t => mainWord s S a (f t))) (Slice.plane D x) := by
      obtain ⟨y,hy,m⟩ := j x
      refine ⟨mainWord s S a (f y),⟨y,rfl⟩,?_,?_⟩
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact fun h u => Iff.of_eq (congrFun m (some (h,u)))
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact Iff.of_eq (congrFun m none)
    constructor
    · intro h hh k hk l hl v
      obtain ⟨t,b⟩ := rich h hh k hk l hl v
      exact ⟨_,cov t,b⟩
    · intro v hv
      obtain ⟨t,b⟩ := trace.lift v hv
      exact ⟨_,cov t,b⟩

end
end Stencil
#print axioms Stencil.found
#print axioms Stencil.accepted

