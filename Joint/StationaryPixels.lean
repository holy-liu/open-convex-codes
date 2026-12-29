import LimitPixels

/-! # A stationary address pattern at a moving threshold -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}
variable {l : List Six} {V : Type} {e : ℕ} {f : V → T}

def fixedRows [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (m : Probe J → E) (p : Program) :=
  (pairs l js).keep fun y =>
    atNat (DoubleLimit.tailRay (conj p (pack l js k q v m y.1)) (gate v y.2)) 0

open Filter Set
noncomputable section
variable {js : List J} {s : Size k} {q : ℚ} {v : Candidate}

theorem uniform_sweep {A : Type} (r : _root_.Sweep A) {P : ℕ → A → Prop}
    (h : ∀ a ∈ r, ∀ᶠ t in atTop, P t a) :
    ∀ᶠ t in atTop, ∀ a ∈ r, P t a := by
  have y := r.list.finite_toSet
  have t := (eventually_all_finite y).mpr (fun a g => h a (Sweep.mem_list.mp g))
  exact t.mono fun _ u a b => u a (Sweep.mem_list.mpr b)

theorem flag_run (p : Program) (v : Candidate) (u : Bool × Bool) (j t : ℕ) :
    DoubleLimit.run p (gate v u) j t ↔
      Trial (sectionAt v) (flags u) (fun z => atP j z p) t := by
  have z := gate_run p v (flags u) j t
  rw [flag_inverse] at z
  exact z

attribute [local irreducible] pack gate answers

theorem fixed_ok [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (l : List Six) (v : Candidate) (m : Probe J → E) (p : Program) :
    ∀ᶠ t in atTop, ∀ a u, (a,u) ∈ fixedRows l js k q v m p ↔
      a ∈ answers l js ∧ ∃ z, atP 0 z p ∧
        Accurate l s (sectionAt v z) (values 0 m z) a ∧ cue (sectionAt v) t z = flags u := by
  let g (y : Answer J × Bool × Bool) := conj p (pack l js k q v m y.1)
  have z : ∀ᶠ t in atTop, ∀ y ∈ pairs l js, DoubleLimit.run (g y) (gate v y.2) 0 t ↔
      atNat (DoubleLimit.tailRay (g y) (gate v y.2)) 0 = true :=
    uniform_sweep _ (fun _ _ => DoubleLimit.inner ..)
  filter_upwards [z] with t b
  intro a u
  rw [fixedRows,Sweep.mem_keep]
  simp only [pairs,Sweep.mem_cross,four,and_true]
  apply and_congr_right
  intro y
  have w := b (a,u) (Sweep.mem_cross.mpr ⟨y,four u⟩)
  rw [← w,flag_run,Trial]
  apply exists_congr
  intro x
  dsimp only [g]
  rw [at_conj,pack_ok c h,and_assoc,Nat.cast_zero]

end
end RoofObservation
#print axioms RoofObservation.fixed_ok

/-! # Interior words including every slot, with no numerical roof supplied -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}
variable {l : List Six} {V : Type} {e : ℕ} {f : V → T}

def middle [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e N : ℕ) (color : ℕ → V → Bool) : Sweep (Pixel J V l e) :=
  (arrays js (ExteriorGeometry.lim N)).bind fun m =>
    ((fixedRows l js k q v (constant m) (inBox v N)).keep
      (fun y => localOK js y.1)).map fun y =>
        replace y.2 (emit y.1 i (fun j => color (m j)) (fun n j => flag k i n (m j)))

open Filter Set
noncomputable section
variable {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {r : Rules J T} {i : J} {N K : ℕ}

attribute [local irreducible] arrays fixedRows

theorem middle_ok [DecidableEq J] (c : Listed js) (b : Bounds k K) (h : (q:ℝ) = s.d.e)
    (u : Run k r) {color : ℕ → V → Bool}
    (d : ∀ n z, color n z = true ↔ u.val n = f z) :
    ∀ᶠ t in atTop, Renders f (middle l js k q v i e N color)
      (whole s (tests l) i (sectionAt v) e u t '' box (sectionAt v) N) := by
  have event := uniform_sweep (arrays js (ExteriorGeometry.lim N))
    (fun m _ => fixed_ok c h l v (constant m) (inBox v N))
  filter_upwards [event] with t w
  constructor
  · intro z a
    obtain ⟨m,g,p⟩ := Sweep.mem_bind.mp a
    obtain ⟨⟨y,x⟩,p0,rfl⟩ := Sweep.mem_map.mp p
    obtain ⟨p1,p2⟩ := Sweep.mem_keep.mp p0
    obtain ⟨_,z,hz,r0,e0⟩ := (w m g y x).mp p1
    rw [show values 0 (constant m) z = fun j => (m j:ℝ) from funext (value_constant z)] at r0
    exact ⟨_,⟨z,(inBox_ok ..).mp hz,rfl⟩,inner_change (r0.inside ((r0.indexed c).mp p2) u d) e0⟩
  rintro _ ⟨z,hz,rfl⟩
  classical
  let p := sectionAt v z
  let m (j : Probe J) := if active k p.1.1 j then addr k p.1.1 j else 0
  have e0 : Indexed k p m := fun j jh => if_pos jh
  have g : m ∈ arrays js (ExteriorGeometry.lim N) := by
    apply (arrays_ok c).mpr
    intro j
    unfold m
    split
    next y => exact y.limit b hz
    exact Nat.zero_le _
  obtain ⟨a,y,p0⟩ := complete c l s p (fun j => (m j:ℝ))
  let z0 := flagCode (cue (sectionAt v) t z)
  have e1 : cue (sectionAt v) t z = flags z0 := (flags_full _).symm
  have z1 : (a,z0) ∈ fixedRows l js k q v (constant m) (inBox v N) := by
    refine (w m g a z0).mpr ⟨y,z,(inBox_ok ..).mpr hz,?_,e1⟩
    rw [show values 0 (constant m) z = fun j => (m j:ℝ) from funext (value_constant z)]
    exact p0
  refine ⟨_,?_,inner_change (p0.inside e0 u d) e1⟩
  exact Sweep.mem_bind.mpr ⟨m,g,Sweep.mem_map.mpr
    ⟨(a,z0),Sweep.mem_keep.mpr ⟨z1,(p0.indexed c).mpr e0⟩,rfl⟩⟩

end
end RoofObservation
#print axioms RoofObservation.middle_ok

/-! # Words outside the box with no active probes -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}
variable {l : List Six} {V : Type} {e : ℕ} {f : V → T}

def inactive [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e N : ℕ) : Sweep (Pixel J V l e) :=
  ((fixedRows l js k q v (fun _ => 0) (inv (inBox v N))).keep
    (fun y => selects js (fun _ => false) y.1)).map fun y =>
      replace y.2 (emit y.1 i (fun _ _ => false) (fun _ _ => false))

open Filter Set
noncomputable section
variable {js : List J} {s : Size k} {q : ℚ} {v : Candidate} {i : J} {N : ℕ}

def finalIce (s : Size k) (l : List Six) (v : Candidate) (i : J) (e N : ℕ) :
    Set (Joint J T (tests l) e) :=
  (FullImage.lift (tests l) e ∘ decode) '' {w | ∀ᶠ t in atTop,
    w ∈ cold s (tests l) i (sectionAt v) N t}

attribute [local irreducible] fixedRows

theorem inactive_ok [Finite J] [Finite T] [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e) :
    Renders f (inactive l js k q v i e N) (finalIce s l v i e N) := by
  have last : ∀ᶠ t in atTop, ∀ w : Decorated J T (tests l),
      (∀ᶠ u in atTop, w ∈ cold s (tests l) i (sectionAt v) N u) ↔
        w ∈ cold s (tests l) i (sectionAt v) N t := by
    apply eventually_all.mpr
    intro w
    let P := fun t => w ∈ cold s (tests l) i (sectionAt v) N t
    have st : TailLimits.Settles P := trial_steady _ _ _
    by_cases b : ∀ᶠ t in atTop, P t
    · exact b.mono fun _ k => iff_of_true b k
    exact st.gives.mono fun _ k => iff_of_false b (mt k b)
  obtain ⟨t,w,y⟩ := (last.and (fixed_ok c h l v (fun _ => 0) (inv (inBox v N)))).exists
  have z0 (x : XYZ) : values 0 (fun _ : Probe J => 0) x =
      extendNum ∅ (fun _ => 0) := by funext j; simp [values,extendNum]
  have none (j : Probe J) : false = true ↔ j ∈ (∅ : Set (Probe J)) := by simp
  have paint (j : Probe J) (u : V) : false = true ↔ extendCell ∅ (emptyCells J T) j (f u) :=
    by simp [extendCell]
  constructor
  · intro z b
    obtain ⟨⟨a,p⟩,g,rfl⟩ := Sweep.mem_map.mp b
    obtain ⟨o,d⟩ := Sweep.mem_keep.mp g
    obtain ⟨_,u,u0,acc,m⟩ := (y a p).mp o
    rw [at_inv,inBox_ok] at u0
    rw [z0] at acc
    have r0 := acc.request.mp ((selects_ok c none).mp d)
    let z := viewed s (tests l) i (extendNum ∅ (fun _ => 0))
      (extendCell ∅ (emptyCells J T)) (sectionAt v u)
    refine ⟨_,⟨(z,flags p),(w _).mpr ?_,rfl⟩,outer_change (acc.lift i f _ _ paint)⟩
    exact ⟨u,⟨u0,r0.1,r0.2,rfl⟩,m⟩
  rintro _ ⟨z,g,rfl⟩
  obtain ⟨u,⟨u0,p⟩,d⟩ := (w z).mp g
  obtain ⟨a,b,acc⟩ := complete c l s (sectionAt v u) (values 0 (fun _ => 0) u)
  have m := (y a (flagCode z.2)).mpr ⟨b,u,(at_inv ..).mpr (mt (inBox_ok ..).mp u0),acc,
    d.trans (flags_full _).symm⟩
  rw [z0] at acc
  have mw := (hasWord_ok i (emptyCells J T) z.1 acc).mpr p
  refine ⟨_,Sweep.mem_map.mpr ⟨(a,flagCode z.2),Sweep.mem_keep.mpr
    ⟨m,(selects_ok c none).mpr mw.1⟩,rfl⟩,?_⟩
  have e1 := painted (e := e) (u := flagCode z.2) (color := fun _ _ => false) mw paint
  rw [flags_full] at e1
  exact e1

end
end RoofObservation
#print axioms RoofObservation.inactive_ok

