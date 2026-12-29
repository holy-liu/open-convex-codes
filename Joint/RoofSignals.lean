import MovingRoof
import FaceTransport

/-! # Deciding the two roof readings on the concrete clipped chart -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

def openChart (v : Candidate) := RealEngine.lt E.x (E.nat v.2)

def positiveWeight (v : Candidate) :=
  disj (inv (openChart v)) (RealEngine.le 0 (pw v.1))

def roofTest (v : Candidate) :=
  conj (openChart v) (RealEngine.lt 0
    (2*py v.1+pz v.1-2*((E.t+1)*(E.t+1))*pw v.1))

def gate (v : Candidate) (u : Bool × Bool) :=
  conj (isB (positiveWeight v) u.1)
    (isB (iffB (positiveWeight v) (roofTest v)) u.2)

def flags (u : Bool × Bool) : Cue := (u.1 = true,u.2 = true)
noncomputable def flagCode (u : Cue) : Bool × Bool := by
  classical
  exact (decide u.1,decide u.2)

noncomputable section
variable (t : ℕ) (x : XYZ) (v : Candidate)

theorem flags_full (u : Cue) : flags (flagCode u) = u := by
  simp only [flagCode,flags,decide_eq_true_eq]

theorem positive_ok :
    atP t x (positiveWeight v) ↔ 0 ≤ W (sectionAt v x).1.1 := by
  simp only [positiveWeight,openChart,at_disj,at_inv,at_lt,at_x,at_nat,at_le,at_zero,pw_ok]
  by_cases a : x.1 < (v.2:ℝ)
  · simp [a,sectionAt,clip,pt]
  simp [a,sectionAt,clip]

theorem roof_ok :
    atP t x (roofTest v) ↔ 0 < roof t (sectionAt v x).1.1 := by
  simp only [roofTest,openChart,at_conj,at_lt,at_x,at_nat,at_zero,at_sub,at_add,
    at_mul,at_t,at_one,at_two,py_ok,pz_ok,pw_ok]
  by_cases a : x.1 < (v.2:ℝ)
  · simp [a,sectionAt,clip,pt,roof,sq]
  simp [a,sectionAt,clip]

theorem gate_ok (u : Bool × Bool) : atP t x (gate v u) ↔ cue (sectionAt v) t x = flags u := by
  rw [gate,at_conj,at_is,at_is,at_iff,positive_ok,roof_ok]
  simp only [cue,flags,Prod.mk.injEq,MultipleRows.Plan.threshold,Set.mem_ofPred_eq,eq_iff_iff]

end
end RoofObservation
#print axioms RoofObservation.gate_ok

/-! # Complete finite signal records along a prescribed motion -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

def pack (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (r : Probe J → E) (a : Answer J) :=
  Tree.all (fun i => isB (ask k q v r i) (a i)) (meter l js)

def answers [DecidableEq J] (l : List Six) (js : List J) := Sweep.subsets (meter l js)

noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ} {j : ℕ} {z : XYZ} {a : Answer J}

theorem pack_ok (c : Listed js) (h : (q:ℝ) = s.d.e) (r : Probe J → E) :
    atP j z (pack l js k q v r a) ↔ Accurate l s (sectionAt v z) (values j r z) a := by
  rw [← records_ok c h,pack,at_all]
  exact forall_congr' fun i => forall_congr' fun _ => (at_is ..).trans iff_comm

theorem complete [DecidableEq J] (c : Listed js) (l : List Six) (s : Size k)
    (z : Large) (r : Probe J → ℝ) : ∃ a ∈ answers l js, Accurate l s z r a := by
  classical
  obtain ⟨a,b,e⟩ := Sweep.subsets_full (meter l js) (fun i => decide (reading s z r i))
  refine ⟨a,b,fun i v => ?_⟩
  rw [e _ ((meter_ok c i).mpr v),decide_eq_true_eq]

theorem along_ok (c : Listed js) (h : (q:ℝ) = s.d.e) :
    atP j z (pack l js k q v (affine (pad U m) (pad U d)) a) ↔
      Accurate l s (sectionAt v z) (extendNum U (FaceProgram.move m d j)) a := by
  rw [pack_ok c h,value_pad]

def HasWord (l : List Six) (s : Size k) (i : J) (U : Set (Probe J))
    (x : U → T) (w : Outer J T (tests l)) (a : Answer J) :=
  Mask U a ∧ ∃ y b, Accurate l s y b a ∧ viewed s (tests l) i b (extendCell U x) y = w

theorem hasWord_ok (i : J) (x : U → T) (w : Outer J T (tests l)) {n : U → ℝ} {y : Large}
    (b : Accurate l s y (extendNum U n) a) :
    HasWord l s i U x w a ↔ witness s (tests l) i U n x w y := by
  constructor
  · rintro ⟨d,y',b',u,e⟩
    have t := b.request.mp d
    exact ⟨t.1,t.2,(b.same u i _).trans e⟩
  rintro ⟨d,c,e⟩
  exact ⟨b.request.mpr ⟨d,c⟩,y,_,b,e⟩

end
end RoofObservation
#print axioms RoofObservation.along_ok
#print axioms RoofObservation.hasWord_ok

/-! # Each decorated observation is a pair of real programs -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

open Filter Set
open scoped Classical
noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ} {j t : ℕ} {z : XYZ} {a : Answer J}

theorem gate_run (P : Program) (v : Candidate) (u : Cue) (j t : ℕ) :
    DoubleLimit.run P (gate v (flagCode u)) j t ↔
      Trial (sectionAt v) u (fun z => atP j z P) t := by
  constructor
  · rintro ⟨x,y,z,b,d⟩
    refine ⟨(x,y,z),b,?_⟩
    exact ((gate_ok t (x,y,z) v (flagCode u)).mp d).trans (flags_full u)
  rintro ⟨⟨x,y,z⟩,a,e⟩
  exact ⟨x,y,z,a,(gate_ok t (x,y,z) v (flagCode u)).mpr (e.trans (flags_full u).symm)⟩

def groupTest [DecidableEq J] (l : List Six) (js : List J) (s : Size k) (q : ℚ) (v : Candidate)
    (i : J) (U : Set (Probe J)) (m d : U → ℕ) (x : U → T) (w : Outer J T (tests l)) :=
  Tree.any (pack l js k q v (affine (pad U m) (pad U d)))
    ((answers l js).list.filter fun a => decide (HasWord l s i U x w a))

theorem group_ok [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (i : J) (x : U → T) (w : Outer J T (tests l)) :
    atP j z (groupTest l js s q v i U m d x w) ↔
      witness s (tests l) i U (FaceProgram.move m d j) x w (sectionAt v z) := by
  rw [groupTest,at_any]
  constructor
  · rintro ⟨a,g,b⟩
    exact (hasWord_ok i x w ((along_ok c h).mp b)).mp
      (of_decide_eq_true (List.mem_filter.mp g).2)
  intro b
  obtain ⟨a,g,e⟩ := complete c l s (sectionAt v z) (extendNum U (FaceProgram.move m d j))
  exact ⟨a,List.mem_filter.mpr ⟨Sweep.mem_list.mpr g,
    decide_eq_true ((hasWord_ok i x w e).mpr b)⟩,(along_ok c h).mpr e⟩

theorem compiled {I : Type} {k₀ : I → ℕ} {r : Rules I T} {c K : ℕ}
    [DecidableEq I] {axes : List (Option I)}
    (h : RelayBoard.Separate c k₀) (b : Bounds (RelayBoard.axis c k₀) K)
    {s : Size (RelayBoard.axis c k₀)} (d : Listed axes) (e : (q:ℝ) = s.d.e)
    (l : List Six) (v : Candidate) (i : Option I) :
    Compiled h b s (tests l) i (sectionAt v) r := by
  intro U m n x w
  refine ⟨groupTest l axes s q v i U m n x w.1,gate v (flagCode w.2),?_⟩
  intro j t
  rw [gate_run]
  exact exists_congr fun z => and_congr (group_ok d e i x w.1) Iff.rfl

end
end RoofObservation
#print axioms RoofObservation.gate_run
#print axioms RoofObservation.group_ok
#print axioms RoofObservation.compiled

