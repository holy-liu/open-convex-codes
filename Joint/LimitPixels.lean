import RoofCutoff
import FaceRenderer

/-! # Reading either iterated limit directly on complete patterns -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

def chooseOrder (late : Bool) (p q : Program) :=
  if late then (DoubleLimit.report q p).2 else (DoubleLimit.report p q).2

open Filter Set TailLimits
noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ}

def limitAt (late : Bool) (P : ℕ → ℕ → Prop) :=
  if late then Last P else First P

theorem choose_ok (late : Bool) (p q : Program) :
    chooseOrder late p q = true ↔ limitAt late (DoubleLimit.run p q) := by
  cases late
  · exact DoubleLimit.report_ok ..
  exact DoubleLimit.reverse_ok ..

theorem choose_witness {late : Bool} {p q : Program} (g : chooseOrder late p q = true) :
    ∃ j t, DoubleLimit.run p q j t := by
  have v := (choose_ok ..).mp g
  cases late with
  | false =>
    obtain ⟨i,k⟩ := (show First _ from v).exists
    exact ⟨i,k.exists⟩
  | true =>
    obtain ⟨t,k⟩ := (show Last _ from v).exists
    obtain ⟨j,h⟩ := k.exists
    exact ⟨j,t,h⟩

theorem limit_record [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (late : Bool) (i : J) (x : U → T) (w : Decorated J T (tests l)) :
    limitAt late (target l s v i U m d x w) ↔
      ∃ a ∈ possible l js s i U x w.1,
        chooseOrder late (pack l js k q v (affine (pad U m) (pad U d)) a)
          (gate v (flagCode w.2)) = true := by
  simp only [choose_ok]
  have y := by_record (v := v) (m := m) (d := d) c h i x w
  have z := possible_finite l js s i U x w.1
  cases late
  · exact first_choice z (fun _ _ _ => Iff.rfl) y
  exact last_choice z (fun _ _ _ => Iff.rfl) y

end
end RoofObservation
#print axioms RoofObservation.limit_record

/-! # Changing only the roof bit in a printed row -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}
variable {l : List Six} {V : Type} {e : ℕ} {f : V → T}

def replace (u : Bool × Bool) (p : Pixel J V l e) : Pixel J V l e
  | .inl none => u.1 == u.2
  | x => p x

noncomputable section

theorem flag_inverse (u : Bool × Bool) : flagCode (flags u) = u := by
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> simp [flagCode,flags]

theorem replace_ok (u : Bool × Bool) : (u.1 == u.2) = true ↔ highBit (flags u) := by
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> simp [highBit,flags]

theorem outer_change {w : Outer J T (tests l)} {z : Pixel J V l e} {u : Bool × Bool}
    (h : Matches f z (FullImage.lift (tests l) e w)) :
    Matches f (replace u z) (FullImage.lift (tests l) e (decode (w,flags u))) := by
  rintro (b|b)
  · cases b with
    | none => exact replace_ok u
    | some o =>
      cases o with
      | inl p => exact h (.inl (some (.inl p)))
      | inr p => exact h (.inl (some (.inr p)))
  exact h (.inr b)

theorem inner_change {r : Rules J T} {s : Size k} {v : Candidate} {x : XYZ}
    {a : Run k r} {i : J} {t : ℕ} {z : Pixel J V l e} {u : Bool × Bool}
    (h : Matches f z (whole s (tests l) i (sectionAt v) e a 0 x))
    (g : cue (sectionAt v) t x = flags u) :
    Matches f (replace u z) (whole s (tests l) i (sectionAt v) e a t x) := by
  rintro (b|b)
  · cases b with
    | none =>
      apply (replace_ok u).trans
      rw [← g]
      exact bit_ok ..
    | some o =>
      cases o with
      | inl p => exact h (.inl (some (.inl p)))
      | inr p => exact h (.inl (some (.inr p)))
  exact h (.inr b)

end
end RoofObservation
#print axioms RoofObservation.outer_change
#print axioms RoofObservation.inner_change

/-! # Rendering one moving family of active probes -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}
variable {l : List Six} {V : Type} {e : ℕ} {f : V → T}

def activeRows [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e : ℕ) (late : Bool) (use : Probe J → Bool)
    (m d : Probe J → ℕ) (color : Probe J → V → Bool) :=
  ((pairs l js).keep fun y => selects js use y.1 &&
    chooseOrder late (pack l js k q v (affine m d) y.1) (gate v y.2)).map
      fun y => replace y.2 (emit (e := e) (l := l) y.1 i color (fun _ _ => false))

noncomputable section
variable {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ} {i : J} {x : U → T}
    {use : Probe J → Bool} {color : Probe J → V → Bool}

def exteriorAt (s : Size k) (l : List Six) (v : Candidate) (i : J) (e : ℕ)
    (late : Bool) (U : Set (Probe J)) (m d : U → ℕ) (x : U → T) :=
  (FullImage.lift (tests l) e ∘ decode) ''
    {w | limitAt late (target l s v i U m d x w)}

theorem painted {a : Answer J} {w : Outer J T (tests l)} {u : Bool × Bool}
    (g : HasWord l s i U x w a)
    (p : ∀ j z, color j z = true ↔ extendCell U x j (f z)) :
    Matches f (replace u (emit a i color (fun _ _ => false)))
      (FullImage.lift (tests l) e (decode (w,flags u))) := by
  obtain ⟨_,y,b,t,rfl⟩ := g
  exact outer_change (t.lift i f color _ p)

attribute [local irreducible] pack gate answers chooseOrder

theorem render_active [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (late : Bool) (o : ∀ j, use j = true ↔ j ∈ U)
    (p : ∀ j z, color j z = true ↔ extendCell U x j (f z)) :
    Renders f (activeRows l js k q v i e late use (pad U m) (pad U d) color)
      (exteriorAt s l v i e late U m d x) := by
  constructor
  · intro z y
    obtain ⟨⟨a,u⟩,g,rfl⟩ := Sweep.mem_map.mp y
    obtain ⟨b,t⟩ := Sweep.mem_keep.mp g
    obtain ⟨sel,ok⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨j,n,r⟩ := choose_witness ok
    have rr := (flag_inverse u).symm
    change DoubleLimit.run (pack l js k q v (affine (pad U m) (pad U d)) a) (gate v u) j n at r
    rw [rr] at r
    obtain ⟨y,acc,_⟩ := (gate_run ..).mp r
    have ar := (along_ok c h).mp acc
    let w := viewed s (tests l) i (extendNum U (FaceProgram.move m d j)) (extendCell U x) (sectionAt v y)
    have t0 : HasWord l s i U x w a := ⟨(selects_ok c o).mp sel,_,_,ar,rfl⟩
    refine ⟨_,⟨(w,flags u),?_,rfl⟩,painted t0 p⟩
    apply (limit_record c h late i x (w,flags u)).mpr
    refine ⟨a,⟨(Sweep.mem_cross.mp b).1,t0⟩,?_⟩
    rw [show (w,flags u).2 = flags u from rfl,flag_inverse]
    exact ok
  rintro _ ⟨w,g,rfl⟩
  obtain ⟨a,⟨b,t⟩,ok⟩ := (limit_record c h late i x w).mp g
  refine ⟨_,Sweep.mem_map.mpr ⟨(a,flagCode w.2),Sweep.mem_keep.mpr
    ⟨Sweep.mem_cross.mpr ⟨b,four _⟩,Bool.and_eq_true_iff.mpr ⟨(selects_ok c o).mpr t.1,ok⟩⟩,
      rfl⟩,?_⟩
  have c0 := painted (e := e) (u := flagCode w.2) t p
  rw [flags_full] at c0
  exact c0

end
end RoofObservation
#print axioms RoofObservation.render_active

