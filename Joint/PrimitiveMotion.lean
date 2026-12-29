import MovingImage
import PrimitiveScan

/-! # A primitive recursive Boolean test for eventual height -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open Filter Stencil FaceProgram RealEngine ExteriorGeometry RoofObservation
namespace TracePR
variable {J V X : Type} [Primcodable X] {k : J → ℕ} {w : ℚ}

noncomputable section

def cues (v : Candidate) (u : Bool × Bool) (p : FieldProgram.Point) :=
  let a := (sectionAt v p.2).1.1
  (0 ≤ W a ↔ u.1 = true) ∧ ((0 ≤ W a ↔ LastTest.cut a p.1) ↔ u.2 = true)

theorem geometric (v : Candidate) (u : Bool × Bool) :
    BoundedField.Test (fun _ : X => cues v u) := by
  apply BoundedField.Test.fixed
  have hd := dirs_rat v.1
  have hr := radius_in_field v
  have t := (FieldProgram.axes (α := Unit) hd hr .base).2.2
  have h := FieldProgram.Term.zero.le t
  exact (h.iff (FieldProgram.Test.const _)).and
    ((h.iff (FieldProgram.roofTest hd hr)).iff (FieldProgram.Test.const _))

theorem at_height (v : Candidate) (u : Bool × Bool) (n : ℕ) (z : XYZ) :
    cues v u (n,z) ↔ cue (sectionAt v) n z = flags u := by
  simp only [cue,flags,Prod.mk.injEq,MultipleRows.Plan.threshold,Set.mem_ofPred_eq,eq_iff_iff]
  rfl

theorem unbounded_iff (P : RealEngine.Program) (v : Candidate) (u : Bool × Bool) :
    (∀ M : ℝ, ∃ p : FieldProgram.Point, M ≤ p.1 ∧ atP 0 p.2 P ∧ cues v u p) ↔
      atNat (DoubleLimit.tailRay P (gate v u)) 0 = true := by
  rw [← DoubleLimit.inner_iff]
  have merge (n : ℕ) : DoubleLimit.run P (gate v u) 0 n ↔
      ∃ z, atP 0 z P ∧ cues v u (n,z) := by
    have h := gate_run P v (flags u) 0 n
    rw [flag_inverse,Nat.cast_zero] at h
    exact h.trans (exists_congr fun z => and_congr_right fun _ => (at_height v u n z).symm)
  constructor
  · intro h
    obtain ⟨N,b⟩ := eventually_atTop.mp (DoubleLimit.inner P (gate v u) 0)
    obtain ⟨⟨t,z⟩,ht,y,a⟩ := h N
    change (N:ℝ) ≤ t at ht
    obtain ⟨m,hm⟩ := exists_nat_gt t
    have transfer (i : ℕ) (l : N ≤ i)
        (e : LastTest.cut (sectionAt v z).1.1 t = LastTest.cut (sectionAt v z).1.1 i) :
        atNat (DoubleLimit.tailRay P (gate v u)) 0 = true := by
      apply (b i l).mp
      apply (merge i).mpr
      refine ⟨z,y,?_⟩
      simpa only [cues,e] using a
    apply (DoubleLimit.inner_iff ..).mpr
    rcases LastTest.between (v := (sectionAt v z).1.1) (Nat.cast_nonneg N) ht hm.le with e|e
    · exact transfer N le_rfl e
    exact transfer m (by exact_mod_cast ht.trans hm.le) e
  intro h M
  obtain ⟨N,b⟩ := exists_nat_gt M
  obtain ⟨m,bm,y⟩ := ((eventually_ge_atTop N).and h).exists
  obtain ⟨z,q,t⟩ := (merge _).mp y
  exact ⟨(m,z),b.le.trans (by change (N:ℝ) ≤ m; exact_mod_cast bm),q,t⟩

theorem ray_pr {p : X → RealEngine.Program} (h : Checked p) (v : Candidate) (u : Bool × Bool) :
    Primrec (fun x => atNat (DoubleLimit.tailRay (p x) (gate v u)) 0) := by
  have z := (BoundedField.Test.and h (geometric v u)).decide_closed
  exact (z.of_eq fun _ => unbounded_iff _ _ _).decide.of_eq fun _ => by simp

end
end TracePR
#print axioms TracePR.unbounded_iff
#print axioms TracePR.ray_pr

/-! # Eventually accepted scans at input-dependent interior addresses -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open Filter Stencil FaceProgram RealEngine ExteriorGeometry RoofObservation
namespace TracePR
variable {J V X : Type} [Primcodable X] {k : J → ℕ} {w : ℚ}

theorem controls {A : Type} (l : List A) {f : X → A → RealEngine.Program}
    (h : ∀ i, Checked (fun x => f x i)) (a : A → Bool) :
    Checked (fun x => Tree.all (fun i => isB (f x i) (a i)) l) := by
  suffices z : BoundedField.Test (fun x p =>
      ∀ i ∈ l, atP 0 p.2 (f x i) ↔ a i = true) by
    exact z.congr fun _ _ => by simp only [at_all,at_is]
  induction l with
  | nil => simpa using (BoundedField.Test.const (α := X) True)
  | cons i l ih =>
    have s : BoundedField.Test (fun x p => atP 0 p.2 (f x i) ↔ a i = true) := by
      cases w : a i with
      | true => simpa using (show BoundedField.Test _ from h i)
      | false => simpa using (show BoundedField.Test _ from (h i).neg)
    simpa using s.and ih

open TraceComp (mainCatalogue slotCatalogue)

theorem changed (l : List Six) (axes : Catalogue J) (ink : Catalogue V)
    (a : Answer J) (i : J) (u : Bool × Bool) {e : X → ℕ} {c : X → Probe J → V → Bool}
    {f : X → ℕ → Probe J → Bool} (he : Primrec e)
    (hc : ∀ j z, Primrec (fun x => c x j z))
    (hf : ∀ j, Primrec₂ (fun x n => f x n j)) :
    Primrec (fun x => (labels l (e x) axes ink).row (replace u (emit a i (c x) (f x)))) := by
  let g (x : X) : MainKey J V l → Bool
    | Option.none => u.1 == u.2
    | Option.some y => mainBit (l := l) a (c x) (some y)
  let r (x : X) (n : ℕ) := slotBit a i (f x n)
  have t (j) : Primrec (fun x => g x j) := by
    cases j with
    | none => exact Primrec.const _
    | some y => exact main a hc (l := l) (some y)
  refine (layout_row (mainCatalogue l axes ink) slotCatalogue (f := g) (g := r)
    (Primrec.succ.comp he) t (slot a i hf)).of_eq ?_
  intro x
  change (labels l (e x) axes ink).row _ = _
  congr 1
  funext m
  rcases m with (_|m) | ⟨n,m⟩ <;> rfl

theorem motion [DecidableEq J] (l : List Six) (js : List J)
    (v : Candidate) (i : J) (axes : Catalogue J) (ink : Catalogue V)
    (ok : Answer J → Bool)
    {m : X → Probe J → E} {p : X → RealEngine.Program} {e : X → ℕ}
    {c : X → Probe J → V → Bool} {f : X → ℕ → Probe J → Bool}
    (hu : ∀ j, Checked (fun x => ask k w v (m x) j)) (hp : Checked p)
    (he : Primrec e) (hc : ∀ j z, Primrec (fun x => c x j z))
    (hf : ∀ j, Primrec₂ (fun x n => f x n j)) :
    Primrec (fun x =>
      (((fixedRows l js k w v (m x) (p x)).keep (fun y => ok y.1)).map
        (fun y => replace y.2 (emit (e := e x) y.1 i (c x) (f x)))).collect
          (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [fixedRows,Sweep.collect_map,Sweep.collect_keep]
  apply fixed
  rintro ⟨a,u⟩
  have t : Checked (fun x => pack l js k w v (m x) a) := controls (meter l js) hu a
  exact iteB (ray_pr (hp.both t) v u)
    (iteB (.const (ok a)) (one (changed l axes ink a i u he hc hf)) (.const _)) (.const _)

end TracePR
#print axioms TracePR.controls
#print axioms TracePR.changed
#print axioms TracePR.motion

