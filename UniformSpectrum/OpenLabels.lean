import BallCompiler

/-! # Effective enumeration of the full infinite-run labels -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice GridCode.Model
open LocalReadout LastTest FullImage RationalSetup EffectiveBoard TransferCE
open Filter Set Topology
open scoped Classical
noncomputable section
namespace FieldProgram

variable {D : Dirs} {R : ℝ} {j : Shift}
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet}

abbrev proj (D : Dirs) (R : ℝ) (x : Tri) := (clip D R x).1.1

theorem Patch.simple {U : Tri → Prop} (op : IsOpen {x | U x})
    (h : Test (fun (_ : ℕ) p => U p.2)) : Patch U := by
  refine ⟨fun _ => U,h,fun _ _ => id,fun x hx => ⟨0,?_⟩⟩
  exact (show ∀ᶠ y in 𝓝 x, U y from op.mem_nhds hx).mono fun _ a _ _ => a

theorem openShade {Q : Board.Field} (g : Two Q) :
    IsOpen {x : Tri | shade Q j (proj D R x)} :=
  (Slice.region ((shade_geom g j).pull root)
    (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R).1

theorem belowEventually (x : Tri) (w : 0 < j.ww (proj D R x)) (h : Coord) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, h (proj D R y) < (N:ℝ)*j.ww (proj D R y) := by
  obtain ⟨N,a⟩ := exists_nat_gt (h (proj D R x) / j.ww (proj D R x))
  let z := test ((N:ℝ) • j.ww - h)
  have op := (Slice.region (region_sign z true) (by simp [Sign]) D R).1
  have eq (y : Tri) : Sign true (z (clip D R y)) ↔
      h (proj D R y) < (N:ℝ)*j.ww (proj D R y) := by
    simp [Sign,z,proj,sub_pos]
  refine ⟨N,?_⟩
  have ev : ∀ᶠ y in 𝓝 x, Sign true (z (clip D R y)) :=
    op.mem_nhds ((eq x).mpr ((div_lt_iff₀ w).mp a))
  exact ev.mono fun y v => (eq y).mp v

theorem shadePatch {Q : Board.Field} (g : Two Q)
    (half : ∀ x y, Q x y → 1/2 < x)
    (hd : D ∈ pts) (hr : R ∈ pts)
    {f : ℕ → Tri → Prop} (t : Test (fun n p => f n p.2))
    (eq : ∀ n y, CrossReadout.Box n (proj D R y) →
      (shade Q j (proj D R y) ↔ f n y)) :
    Patch (fun y => shade Q j (proj D R y)) := by
  refine ⟨fun n y => CrossReadout.Box n (proj D R y) ∧ f n y,
    (inside hd hr Computable.id).and t,fun n y v => (eq n y v.1).mpr v.2,?_⟩
  intro x hx
  obtain ⟨m,a⟩ := belowEventually x hx.1 j.xx
  obtain ⟨l,b⟩ := belowEventually x hx.1 j.yy
  have ev : ∀ᶠ y in 𝓝 x, shade Q j (proj D R y) :=
    (openShade g).mem_nhds hx
  refine ⟨max m l,?_⟩
  filter_upwards [a,b,ev] with y ha hb h
  intro n hn
  have w := h.1
  have c := (lt_div_iff₀ w).mp (half _ _ h.2)
  have v : CrossReadout.Box n (proj D R y) := by
    refine ⟨j,w,by linarith,ha.le.trans ?_,hb.le.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left _ _).trans hn) w.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right _ _).trans hn) w.le
  exact ⟨v,(eq n y v).mp h⟩

theorem larger {a x : ℝ} (ha : 1 ≤ a) (h : 1/2 < x/a) : 1/2 < x := by
  linarith [(lt_div_iff₀ (show 0 < a by linarith)).mp h]

theorem patchesSlot (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (i : J) (e : ℕ)
    (l : Slot) : Patch (fun y => slotWord s i e (clip D R y) l) := by
  have a : ∀ x y, slotField s i e l.1 x y → 1/2 < x := by
    intro x y
    rcases l with ⟨_|(_|_),j⟩
    · exact fun h => h.1.1
    · exact fun h => h.1.1
    exact fun h => larger (s.lo i) h.1.1
  exact shadePatch (j := l.2) (slot_geom s i e l.1) a hd hr
    (f := fun n y => shade (flagCheck s i n e l.1) l.2 (proj D R y))
    (slotLabel q hd hr Computable.id i (Computable.const e) l)
    (fun _ _ h => check_slot s i h l.2 e l.1)

theorem patchesMain (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (a : Run k r) (ce : Effective a.val) (l : Name J T) (j : Shift) :
    Patch (fun y => shade (mainField s a l) j (proj D R y)) := by
  have hc : Colours (fun _ : ℕ => a.val) := fun t => cpPre (ce t) Computable.snd
  obtain ⟨x,y,w⟩ := axes (α := ℕ) hd hr j
  have v (b : Name J T) : Test (fun n p =>
      shade (baseCheck s n a.val b) j (proj D R p.2)) :=
    (Term.zero.lt w).and (base (x.div w) (y.div w) Computable.id q.width hc b)
  have reg (b : Name J T) (h : ∀ x y, mainField s a b x y → 1/2 < x) :
      Patch (fun y => shade (mainField s a b) j (proj D R y)) :=
    shadePatch (main_geom s a b) h hd hr
      (f := fun n y => shade (baseCheck s n a.val b) j (proj D R y))
      (v b) (fun _ _ g => check_main s g j a b)
  rcases l with (((_|_) | (_|i)) | ⟨t,_ | ⟨i,(_|_)⟩⟩)
  · exact reg _ (fun _ _ h => h.1)
  · exact reg _ (fun _ _ h => h.1)
  · exact Patch.simple (openShade (main_geom s a _)) (v (.inl (.inr none)))
  · exact Patch.simple (openShade (main_geom s a _)) (v (.inl (.inr (some i))))
  · exact reg _ (fun _ _ h => h.1.1)
  · exact reg _ (fun _ _ h => h.1.1)
  exact reg _ (fun _ _ h => larger (s.lo i) h.1.1)

theorem patchesBase (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (a : Run k r) (ce : Effective a.val) (N : ℕ) (l : B J T S) :
    Patch (fun y => raised s S a N (clip D R y) l) := by
  rcases l with _|⟨h,b⟩|⟨t,j⟩
  · have u := Term.two.mul (reading (α := ℕ) hd hr pinY.testQ)
    have v := reading (α := ℕ) hd hr pinZ.testQ
    have w := reading (α := ℕ) hd hr pinW.testQ
    have z := (Term.nat (α := ℕ) (Computable.const N)).add Term.one
    exact Patch.simple (Slice.region (region_sign (test (roof N)) true)
      (by simp [Sign]) D R).1 (Term.zero.lt ((u.add v).sub ((Term.two.mul z.sq).mul w)))
  · exact Patch.simple (Slice.region (region_sign h.val b)
      (by cases b <;> simp [Sign]) D R).1 (sign hd hr (q.tests _ h.property) b)
  exact patchesMain q hd hr a ce t j

theorem nameAll [Fintype J] [Fintype T] (oracle : ComputablePred unbounded)
    (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (a : Run k r) (ce : Effective a.val) (i : J) (e N d : ℕ) (h : 3 ≤ d) :
    named d e (whole s S i (clip D R) e a N) := by
  let g := whole s S i (clip D R) e a N
  let U := fun l y => unpack e (g y).1 (g y).2 l
  have patch (l) : Patch (U l) := by
    unfold U unpack
    rcases (ord (B J T S) Slot e).symm l with b|⟨m,t⟩
    · exact patchesBase q hd hr a ce N b
    exact patchesSlot q hd hr i m.val t
  obtain ⟨c,v⟩ := certify oracle U patch h
  exact ⟨project3 h,onto h,c,v⟩

theorem enumerate (u : Kit) [Fintype u.T] (oracle : ComputablePred unbounded)
    {s : Size u.k} (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) :
    enumerable u s S D R :=
  fun d h e v t => nameAll oracle q hd hr v.a v.ce 0 e t d h

def Recovery (u : Kit) := ∀ (s : Size u.k) (S : TestSet), Prepared s S →
    ∀ d e, ∀ v : Drawing (TransferCE.spec u s S) e (RSpace d),
      baseCE v → ∃ Q, DenseOrbit.Atlas u v Q

theorem effectiveWithRecovery (u : Kit) [Fintype u.T]
    (oracle : ComputablePred unbounded) (points : Recovery u) :
    (∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z) :=
  effectiveClassification u oracle (fun _ _ _ _ q => enumerate u oracle q) points

#print axioms nameAll
#print axioms enumerate
#print axioms effectiveWithRecovery
end FieldProgram
end

