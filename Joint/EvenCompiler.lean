import ExactGeneration
import RoofReadout
import FiniteCopies

/-! # A finite executable table with an eventual constraint on the even bits -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open Stencil PrefixMachine PrefixMachine.EvenTail FiniteBoard FaceProgram RoofObservation
namespace EvenCompiler

def bound (l : List Six) (v : Candidate) :=
  RoofObservation.margin l axes q scale width v (q^2)

def output (l : List Six) (v : Candidate) (e : ℕ) :=
  emitCode l axes q scale width v (some row) e (radius e) (q^2)
    Tile.neighbor tiles flag (ink e) all_axes

@[noinline] def assemble (l : List Six) (j : ℕ) :=
  let v := ExactCompiler.calibrated l
  output l v (ExactCompiler.rowAt (bound l v) j)

def generate (j : ℕ) := assemble vectors j

attribute [local irreducible] ExactCompiler.calibrated Stencil.vectors

theorem bounded (j : ℕ) {L : List ℕ} (h : L ∈ (generate j).2) :
    ∀ n ∈ L, n < (generate j).1 := by
  let v := ExactCompiler.calibrated vectors
  let e := ExactCompiler.rowAt (bound vectors v) j
  exact RoofObservation.bounded (l := vectors) (v := v) (e := e) (i := some row)
    (k := scale) (q := q) (w := width) (N := radius e) (K := q^2)
    (edge := Tile.neighbor) (c := tiles) (mark := flag) (ink e) all_axes h

noncomputable section

def picture (l : List Six) (v : Candidate) (e : ℕ) :=
  blueprint size l v (some row) e (radius e) (q^2) law Flag (ink e)

variable {l : List Six} {v : Candidate} {e : ℕ}

theorem segment (p : 4 ≤ e) :
    Segment ExactBoard.k ExactBoard.r ExactBoard.i e (budget (radius e))
      (fun n => (ink e n).read) := by
  simp only [ink_ok]
  exact ExactBoard.segment p

theorem certificate (p : 4 ≤ e) (b : bound l v ≤ radius e) :
    ∃ t, AtHeight size ExactBoard.i (sectionAt v) ExactBoard.r (marked Flag)
      (picture l v e) t :=
  (patches (i := some row) (e := e) (s := size) (w := width) (v := v) ExactBoard.sep ExactBoard.limits all_axes rfl l b
    (span_le e) (RelayBoard.main q rest) rest_safe (ink e) (segment p)).exists

def faithful {t : ℕ} (a : AtHeight size ExactBoard.i (sectionAt v) ExactBoard.r
    (marked Flag) (picture l v e) t) :
    ExactBoard.Print (picture l v e) (output l v e) :=
  ExactBoard.fromLiteral (printed (s := size) (w := width) (c := tiles)
    (v := v) (l := l) (N := radius e) (e := e) (i := some row) board_law
    ExactBoard.limits rfl flag_ok (ink e) a)

end
end EvenCompiler
#print axioms EvenCompiler.generate
#print axioms EvenCompiler.bounded
#print axioms EvenCompiler.certificate
#print axioms EvenCompiler.faithful

/-! # A single realization built from a quiet branch -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open Stencil PrefixMachine PrefixMachine.EvenTail FiniteBoard FaceProgram RoofObservation
namespace EvenCompiler

open scoped Classical
noncomputable section
variable {l : List Six} {v : Candidate} {e : ℕ} {A : ℕ → Prop} {g : ℕ → Bool}

theorem agree (p : 4 ≤ e) (a : Branch (allowedAt e.unpair.1) g) :
    ∀ n ≤ budget (radius e),
      ((RelayBoard.main q (restrictTo (limit e) (solved (e := e) a))).run ExactBoard.sep).val n =
        (ink e n).read := by
  intro n b
  have h := unchanged a p (n := n) b
  simp only [Layout.run,RelayBoard.main,Sheet.draw,Sheet.signal,live,h,ink_ok,
    RelayReduction.wrap,true_or,and_true]

theorem realize (p : 4 ≤ e) (b : bound l v ≤ radius e)
    (a : Branch (allowedAt e.unpair.1) g) (h : EvenTail.Quiet g) (o : Palette A g) :
    ∃ (u : Run ExactBoard.k (UniformCodes.freeRules ExactBoard.Axes ExactBoard.Ink)) (t : ℕ),
      Palette A u.val ∧ range (whole size (tests l) ExactBoard.i (sectionAt v) e u t) =
        picture l v e := by
  let L := RelayBoard.main q (restrictTo (limit e) (solved (e := e) a))
  obtain ⟨M,cl⟩ := clean (e := e) a h
  obtain ⟨t,V,y,_,_,eq⟩ := (all_words (s := size) (w := width) (v := v) (i := some row)
    ExactBoard.sep ExactBoard.limits all_axes rfl l b (span_le e) L cl (ink e) (agree p a)).exists
  exact ⟨loose ExactBoard.k (V.run ExactBoard.sep).val,t,
    y.visible (main_visible ExactBoard.sep (visible (e := e) o (limit e) a)),eq⟩

end
end EvenCompiler
#print axioms EvenCompiler.agree
#print axioms EvenCompiler.realize

/-! # Equivalence for every oracle, with no promise on the input -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open Stencil PrefixMachine PrefixMachine.EvenTail FiniteBoard FaceProgram RoofObservation
namespace EvenCompiler

open FieldProgram OracleLevel
noncomputable section

def Member (j : ℕ) (f : ℕ → Bool) := Branch (allowedAt j) f ∧ EvenTail.Quiet f
def Computes (Y : ℕ → ℕ) (j : ℕ) :=
  ∃ f, Member j f ∧ TuringReducible (fun n => (f n).toNat) Y

def Correct (j : ℕ) (p : Instance) : Prop :=
  ((∃ f, Member j f) → Geometry p) ∧
  (∀ d, Ordinary d p ↔ 3 ≤ d ∧ ∃ f, Member j f) ∧
  (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ Computes (fun _ => 0) j) ∧
  ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ Computes Y j

variable {l : List Six} {v : Candidate} {e j : ℕ}

theorem models (g : ExactBoard.Calibrated size (tests l) (dirs v.1) v.2)
    (p : 4 ≤ e) (b : bound l v ≤ radius e) (eq : e.unpair.1 = j) :
    CurveSplit.Rigid (output l v e) ∧
    ∀ A d, ModelIn A d (output l v e) ↔ 3 ≤ d ∧ ∃ f, Member j f ∧ Palette A f := by
  obtain ⟨t,w⟩ := certificate p b
  let z := faithful w
  have r := z.rigid_at w g
  refine ⟨r,fun A d => ?_⟩
  constructor
  · intro y
    obtain ⟨a,h,c,q⟩ := z.necessary_at w g y
    have u := necessary a h
    rw [eq] at u
    exact ⟨r.lower (by rw [← ordinary_eq]; exact y.ordinary),
      _,⟨u,follows a h q⟩,c⟩
  rintro ⟨big,f,⟨h,c⟩,o⟩
  rw [← eq] at h
  obtain ⟨u,N,y,m⟩ := realize p b h c o
  exact z.present_at N g big u y m

theorem at_chart (g : ExactBoard.Calibrated size (tests l) (dirs v.1) v.2)
    (p : 4 ≤ e) (b : bound l v ≤ radius e) (eq : e.unpair.1 = j) :
    Correct j (output l v e) := by
  obtain ⟨r,w⟩ := models g p b eq
  let P := output l v e
  have y (Y : ℕ → ℕ) (d) : WithOracle Y d P ↔ 3 ≤ d ∧ Computes Y j := by
    rw [oracle_iff,w]
    exact and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => bool_palette Y f
  have h (d) : Ordinary d P ↔ 3 ≤ d ∧ ∃ f, Member j f := by
    constructor
    · intro a
      obtain ⟨Y,u⟩ := some_oracle
      obtain ⟨m,f,t,_⟩ := (y Y d).mp (oracle_threshold.mpr u d _ a)
      exact ⟨m,f,t⟩
    rintro ⟨m,f,t⟩
    let Y := fun n => (f n).toNat
    exact (oracle_iff.mp ((y Y d).mpr ⟨m,f,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun a => geometry_of_rigid ?_ r,h,fun d => zero_oracle.symm.trans (y _ d),y⟩
  rw [← ordinary_eq]
  exact (h 3).mpr ⟨le_rfl,a⟩

end
end EvenCompiler
#print axioms EvenCompiler.models
#print axioms EvenCompiler.at_chart

/-! # The spectrum of the generated code -/
open NeuralCode PositiveInfo Stencil
namespace EvenCompiler

attribute [local irreducible] bound ExactCompiler.calibrated Stencil.vectors

theorem assemble_ok (l : List Six) (h : RationalSetup.Prepared size (tests l))
    (j : ℕ) : Correct j (assemble l j) := by
  let v := ExactCompiler.calibrated l
  obtain ⟨p,b,t⟩ := ExactCompiler.row_ok (bound l v) j
  exact at_chart (v := v) (ExactCompiler.chart l h) p b t

theorem correct (j : ℕ) : Correct j (generate j) :=
  assemble_ok vectors Stencil.ready j

theorem realization_spectrum (j : ℕ) :
    (∀ d, Ordinary d (generate j) ↔ 3 ≤ d ∧ ∃ f, Member j f) ∧
    (∀ d, NeuralCode.Effective d (generate j) ↔ 3 ≤ d ∧ Computes (fun _ => 0) j) ∧
    ∀ Y d, WithOracle Y d (generate j) ↔ 3 ≤ d ∧ Computes Y j :=
  (correct j).2

theorem ordinary (j d : ℕ) :
    Ordinary d (generate j) ↔ 3 ≤ d ∧ ∃ f : ℕ → Bool,
      (∀ n : ℕ, ¬ ((Nat.Partrec.Code.ofNatCode j).eval
        (Encodable.encode (List.ofFn (fun i : Fin n => f i.val)))).Dom) ∧
      ∃ N, ∀ n ≥ N, f (n+n) = false := by
  rw [(realization_spectrum j).1]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    Filter.eventually_atTop

theorem forced_geometry (j : ℕ) (a : ∃ f, Member j f) : Geometry (generate j) :=
  (correct j).1 a

end EvenCompiler
#print axioms EvenCompiler.correct
#print axioms EvenCompiler.realization_spectrum
#print axioms EvenCompiler.ordinary
#print axioms EvenCompiler.forced_geometry

