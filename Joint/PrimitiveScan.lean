import BoundedField
import PrimitiveRows
import ComputableCompiler

/-! # Primitive recursiveness of pruned sign scans

The continuation is indexed by a fixed complete Boolean answer. The
test at each node is compiled semantically to the field decision
procedure, with the auxiliary real coordinate left unconstrained.
-/
open RealEngine
namespace TracePR
variable {A B X : Type} [Primcodable X] [Primcodable B]
variable {p h : X → RealEngine.Program}

def Checked (p : X → RealEngine.Program) : Prop :=
  BoundedField.Test (fun x y => atP 0 y.2 (p x))

theorem Checked.both (a : Checked p) (b : Checked h) :
    Checked (fun x => conj (p x) (h x)) :=
  (BoundedField.Test.and a b).congr (fun _ _ => (at_conj ..).symm)

theorem Checked.neg (a : Checked p) :
    Checked (fun x => inv (p x)) :=
  (BoundedField.Test.not a).congr (fun _ _ => (at_inv ..).symm)

theorem Checked.decided (a : Checked p) :
    Primrec (fun x => quick (p x) 0) := by
  have h : PrimrecPred (fun x => quick (p x) 0 = true) := by
    apply (BoundedField.Test.decide_closed a).of_eq
    intro x
    rw [quick_eq,test_ok,Nat.cast_zero]
    symm
    constructor
    · rintro ⟨u,b⟩ M
      exact ⟨(M,u),le_rfl,b⟩
    intro f
    obtain ⟨y,_,b⟩ := f 0
    exact ⟨y.2,b⟩
  exact h.decide.of_eq fun x => by simp

theorem walk [DecidableEq A] (l : List A) {f : X → A → RealEngine.Program}
    {g : X → (A → Bool) → List B} (a : Checked p) (u : ∀ i, Checked (fun x => f x i))
    (v : ∀ r, Primrec (fun x => g x r)) :
    Primrec (fun x => (scan (fun h => quick h 0) (f x) l (p x)).collect (g x)) := by
  induction l generalizing p g with
  | nil =>
    simp only [scan,Sweep.collect_guard,Sweep.collect_give]
    exact iteB a.decided (v _) (.const _)
  | cons i l ih =>
    simp only [scan,Sweep.collect_guard,Sweep.collect_split,Sweep.collect_map]
    exact iteB a.decided (Primrec.list_append.comp
      (ih (a.both (u i)) (fun _ => v _))
      (ih (a.both (u i).neg) (fun _ => v _))) (.const _)

end TracePR
#print axioms TracePR.Checked.decided
#print axioms TracePR.walk

/-! # The finite geometric observations admit uniform field tests -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open Stencil FaceProgram FieldProgram RealEngine ExteriorGeometry FullImage
namespace TracePR
variable {J X : Type} [Primcodable X] {k : J → ℕ} {s : Size k} {w : ℚ}

theorem radius_in_field (v : Candidate) : (v.2:ℝ) ∈ RationalSetup.pts :=
  ⟨(v.2:ℚ),Rat.cast_natCast _⟩

theorem in_box (v : Candidate) {n : X → ℕ} (hn : Primrec n) :
    Checked (fun x => inBox v (n x)) :=
  (BoundedField.inside (dirs_rat v.1) (radius_in_field v) hn).congr
    fun _ _ => (inBox_ok ..).symm

theorem signals (a : (w:ℝ) = s.d.e) (v : Candidate) {m : X → Probe J → E}
    (hm : ∀ j, BoundedField.Term (fun x p => atE 0 p.2 (m x j))) (i : Signal J) :
    Checked (fun x => ask k w v (m x) i) := by
  have hd := dirs_rat v.1
  have hr := radius_in_field v
  have he : s.d.e ∈ RationalSetup.pts := ⟨w,a⟩
  let vals (x : X) (p : FieldProgram.Point) := fun j => atE 0 p.2 (m x j)
  suffices t : BoundedField.Test (fun x p => reading s (sectionAt v p.2) (vals x p) i) from
    t.congr fun _ _ => (ask_ok _ _ a ..).symm
  cases i with
  | ceiling =>
    refine BoundedField.Test.fixed (f := fun p => 0 < roof 0 (sectionAt v p.2).1.1) ?_
    simpa only [FaceProgram.reading,sectionAt,roof,LastTest.cut,FieldProgram.loc,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Nat.cast_zero] using
      (UniformCodes.fixed_roof (α := Unit) hd hr)
  | sign f b => exact BoundedField.Test.fixed (FieldProgram.sign hd hr (rational_hi f) b)
  | exc j u =>
    apply BoundedField.Test.fixed
    obtain ⟨x,y,t⟩ := FieldProgram.axes (α := Unit) hd hr u
    cases j with
    | none => exact (FieldProgram.Term.zero.lt t).and (FieldProgram.exception (x.div t) (y.div t))
    | some j => exact (FieldProgram.Term.zero.lt t).and (FieldProgram.exception
        ((x.div t).div (FieldProgram.Term.nat (Computable.const (k j)))) (y.div t))
  | live j => exact BoundedField.Test.fixed (active_test hd hr k j)
  | centered j =>
    exact (BoundedField.Test.fixed (active_test hd hr k j)).and
      (BoundedField.center_test (BoundedField.coords hd hr k j).1 (hm j))
  | panel j b r => exact BoundedField.probe_test (M := vals) hd hr he hm j b (r = true)

theorem constant_signals (a : (w:ℝ) = s.d.e) (v : Candidate) {m : X → Probe J → ℕ}
    (hm : ∀ j, Primrec (fun x => m x j)) (i : Signal J) :
    Checked (fun x => ask k w v (FaceProgram.constant (m x)) i) := by
  apply signals a v
  intro j
  have h (x : X) (p : FieldProgram.Point) :
      atE 0 p.2 (FaceProgram.constant (m x) j) = (m x j : ℝ) := by
    simpa only [values,Nat.cast_zero] using (value_constant (m := m x) (t := 0) p.2 j)
  simp only [h]
  exact BoundedField.Term.nat (hm j)

theorem zero_signals (a : (w:ℝ) = s.d.e) (v : Candidate) (i : Signal J) :
    Checked (fun _ : X => ask k w v (fun _ => 0) i) := by
  apply signals a v
  intro j
  have h (p : FieldProgram.Point) : atE 0 p.2 0 = 0 := by simp
  simp only [h]
  exact BoundedField.Term.zero

end TracePR
#print axioms TracePR.in_box
#print axioms TracePR.signals

/-! # A single snapshot with input-dependent addresses and colors -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open Stencil FaceProgram FieldProgram RealEngine ExteriorGeometry FullImage
namespace TracePR
variable {J V X : Type} [Primcodable X] {k : J → ℕ} {w : ℚ}

theorem snapshot_rows [DecidableEq J] (l : List Six) (js : List J)
    (v : Candidate) (i : J) (axes : Catalogue J) (ink : Catalogue V)
    (ok : Answer J → Bool)
    {m : X → Probe J → E} {p : X → RealEngine.Program} {e : X → ℕ}
    {c : X → Probe J → V → Bool} {f : X → ℕ → Probe J → Bool}
    (hu : ∀ j, Checked (fun x => ask k w v (m x) j)) (hp : Checked p)
    (he : Primrec e) (hc : ∀ j z, Primrec (fun x => c x j z))
    (hf : ∀ j, Primrec₂ (fun x n => f x n j)) :
    Primrec (fun x =>
      (((snapshot l js k w v (m x) 0 (p x)).keep ok).map
        (fun ans => emit (e := e x) ans i (c x) (f x))).collect
          (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [Sweep.collect_map,Sweep.collect_keep,snapshot]
  apply walk _ hp hu
  intro ans
  exact iteB (.const (ok ans)) (one (encode l axes ink ans i he hc hf)) (.const _)

theorem mark (k : J → ℕ) (i : J) {m : X → ℕ} (hm : Primrec m) :
    Primrec₂ (fun x n => flag k i n (m x)) := by
  have a : Primrec (fun z : X × ℕ => m z.1 == k i ^ z.2) :=
    Primrec.beq.comp (hm.comp .fst)
      (Tape.Effective.power.comp (.const _) .snd)
  exact a.of_eq fun z => by apply Bool.eq_iff_iff.mpr; simp [flag]

theorem limit {n : X → ℕ} (hn : Primrec n) :
    Primrec (fun x => ExteriorGeometry.lim (n x)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.succ.comp hn)) (.const 2)

end TracePR
#print axioms TracePR.snapshot_rows
#print axioms TracePR.mark

/-! # Traces for the interior and both parts of the exterior -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open Stencil FaceProgram FieldProgram RealEngine ExteriorGeometry FullImage
namespace TracePR
variable {J V X : Type} [DecidableEq J] [Primcodable X] {k : J → ℕ} {s : Size k} {w : ℚ}
variable (l : List Six) (js : List J) (v : Candidate) (i : J)
  (axes : Catalogue J) (ink : Catalogue V) {e n : X → ℕ}

theorem inner (a : (w:ℝ) = s.d.e) {c : X → ℕ → V → Bool}
    (he : Primrec e) (hn : Primrec n)
    (hc : ∀ u, Primrec₂ (fun x t => c x t u)) :
    Primrec (fun x => (interior l js k w v i (e x) (n x) (c x)).collect
      (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [FaceProgram.interior,Sweep.collect_bind,FaceProgram.arrays]
  apply tables _ _ (limit hn)
  intro Y inst z m hz hm
  exact snapshot_rows l js v i axes ink (localOK js)
    (m := fun y => FaceProgram.constant (m y))
    (c := fun y j => c (z y) (m y j)) (f := fun y t j => flag k i t (m y j))
    (constant_signals a v hm) (in_box v (hn.comp hz)) (he.comp hz)
    (fun j u => (hc u).comp hz (hm j)) (fun j => mark k i (hm j))

theorem inactive (a : (w:ℝ) = s.d.e) (he : Primrec e) (hn : Primrec n) :
    Primrec (fun x => (cold l js k w v i (e x) (n x)).collect
      (fun r => [(labels l (e x) axes ink).row r])) :=
  snapshot_rows l js v i axes ink (selects js (fun _ => false))
    (m := fun _ _ => 0) (c := fun _ _ _ => false) (f := fun _ _ _ => false)
    (zero_signals a v) (in_box v hn).neg he (fun _ _ => .const _) (fun _ => Primrec.const _)

theorem active_rows (k : J → ℕ) (w : ℚ) (C : ℕ) (u : Probe J → Bool)
    (m d : Probe J → ℕ) (c : Probe J → V → Bool) (he : Primrec e) :
    Primrec (fun x => (hot l js k w v i (e x) C u m d c).collect
      (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [FaceProgram.hot,FaceProgram.exterior,Sweep.collect_map]
  apply fixed
  intro ans
  exact one (encode l axes ink ans i (c := fun _ => maskB u c)
    (f := fun _ _ _ => false) he (fun _ _ => .const _) (fun _ => Primrec.const _))

end TracePR
#print axioms TracePR.inner
#print axioms TracePR.inactive
#print axioms TracePR.active_rows

/-! # Unquotiented ordered output for an arbitrary fixed board -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice FullImage
open scoped Classical
open Stencil FieldProgram ExteriorGeometry FaceProgram FiniteBoard RelayBoard
namespace TracePR
variable {J T X : Type} [DecidableEq J] [DecidableEq T] [Primcodable X]
variable {k : J → ℕ} {q : ℕ} {s : Size (axis q k)} {w : ℚ}

theorem printed (l : List Six) (js : List J) (v : Candidate) (i : Option J)
    (edge : J → T → T → Bool) (axes : Catalogue J) (c : Catalogue T)
    (C K : ℕ) (a : (w:ℝ) = s.d.e) {e n : X → ℕ} {z : X → ℕ → Shade T}
    (he : Primrec e) (hn : Primrec n) (hz : ∀ u, PrimrecPred (fun a : X × ℕ => z a.1 a.2 = u)) :
    Primrec (fun x => (numbering l (e x) axes c).pack
      (blend l js q k w v i (e x) C (n x) K edge c (z x))) := by
  unfold Catalogue.pack
  refine Primrec.pair (label_count l axes.option (alphabet c) he) ?_
  simp only [Sweep.list_collect,Sweep.collect_map,blend,FiniteBoard.outside,Sweep.collect_union,
    Sweep.collect_bind]
  refine Primrec.list_append.comp
    (inner l (options js) v i axes.option (alphabet c) a
      (c := fun x n u => decide (z x n = u)) he hn (fun u => (hz u).decide)) ?_
  refine Primrec.list_append.comp (inactive l (options js) v i axes.option
    (alphabet c) a he hn) ?_
  apply fixed
  intro seed
  exact active_rows l (options js) v i axes.option (alphabet c) (axis q k) w C
    seed.use seed.initial seed.step (palette seed) he

end TracePR
#print axioms TracePR.printed

