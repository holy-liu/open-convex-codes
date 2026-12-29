import ExecutableBoard
import VariablePadding

/-! # Identifying the rendered exterior with the simultaneous word table -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open FullImage LocalGuard ExteriorGeometry PrefixMachine
open FiniteBoard FaceProgram Stencil

namespace ExactCompiler
noncomputable section
variable {l : List Six} {v : Candidate} {C e : ℕ}

theorem compatible (l : List Six) (v : Candidate) :
    (ExactBoard.shape size (tests l) (dirs v.1) v.2).Stable (certificate l v) := by
  intro U m d x y p t ht
  exact steady (l := l) (i := some row) (s := size) (w := width) (v := v) (K := q^2)
    all_axes rfl U m d x y p ht (le_refl _)

theorem equal_exterior (l : List Six) (v : Candidate) (C e : ℕ) :
    outerWords size l v (some row) e C (radius e) (q^2) law =
      FullImage.lift (tests l) e '' ExactBoard.out size (tests l) (dirs v.1) v.2 C e := by
  ext y
  constructor
  · rintro (⟨b,g,rfl⟩ | ⟨U,f,m,d,x,r,h,b,⟨z,_,w⟩,rfl⟩)
    · exact ⟨b,Or.inl g,rfl⟩
    exact ⟨b,Or.inr ⟨U,f,m,d,x,r,h,z,w⟩,rfl⟩
  rintro ⟨b,g,rfl⟩
  rcases g with g|⟨U,f,m,d,x,r,h,z,w⟩
  · exact Or.inl ⟨b,g,rfl⟩
  exact Or.inr ⟨U,f,m,d,x,r,h,b,⟨z,trivial,w⟩,rfl⟩

theorem rendered (l : List Six) (v : Candidate) (C e : ℕ) :
    Renders Shade.read (raster l v C e)
      (ExactBoard.words size (tests l) (dirs v.1) v.2 C e) := by
  rw [ExactBoard.words,← equal_exterior]
  exact blend_ok (s := size) (w := width) board_law ExactBoard.limits rfl
    (loose ExactBoard.k (ExactBoard.known e)) (ink_ok e)

end
end ExactCompiler
#print axioms ExactCompiler.compatible
#print axioms ExactCompiler.rendered

/-! # Exact interpretation of the emitted incidence list -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open FullImage LocalGuard ExteriorGeometry PrefixMachine ExactRequest
open FiniteBoard FaceProgram Stencil

namespace ExactCompiler
noncomputable section

variable {l : List Six} {v : Candidate} {C e : ℕ}

theorem empty_word (h : (ExactBoard.shape size (tests l) (dirs v.1) v.2).Stable C)
    (p : 4 ≤ e) (b : ExactBoard.padding C ≤ radius e) :
    ∃ w ∈ ExactBoard.words size (tests l) (dirs v.1) v.2 C e, ∀ a, ¬lit w a := by
  classical
  let _ := Fintype.ofFinite ExactBoard.Ink
  have g := ExactBoard.atlas h p b
  refine ⟨_,g.blank,?_⟩
  rintro (a|⟨n,a⟩) <;> simp [lit,parse,baseList,unitList]

theorem reads_label (w : ExactBoard.Pattern (tests l) e)
    (u : ExactBoard.Label (tests l) e) : lit w u ↔ ExactBoard.has w u := by
  rcases u with u|⟨n,u⟩ <;> rfl

def faithful (h : (ExactBoard.shape size (tests l) (dirs v.1) v.2).Stable C)
    (p : 4 ≤ e) (b : ExactBoard.padding C ≤ radius e) :
    ExactBoard.Print (ExactBoard.words size (tests l) (dirs v.1) v.2 C e) (output l v C e) where
  label i := FaceProgram.decode Shade.read ((keys l e).read i)
  onto := (FaceProgram.onto Shade.onto).comp (keys l e).onto
  sound := by
    intro L k
    obtain ⟨w,t,f⟩ := (rendered l v C e).rows (keys l e) (empty_word h p b) L k
    exact ⟨w,t,fun i => (f i).trans (reads_label w _)⟩
  full := by
    intro w t
    obtain ⟨L,k,f⟩ := (rendered l v C e).covers (keys l e) w t
    exact ⟨L,k,fun i => (f i).trans (reads_label w _)⟩

end
end ExactCompiler
#print axioms ExactCompiler.faithful

/-! # Unconditional correctness for every program index -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open FullImage LocalGuard ExteriorGeometry PrefixMachine ExactRequest
open FiniteBoard FaceProgram Stencil
open NeuralCode RealizationDegrees

namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem chart (l : List Six) (h : RationalSetup.Prepared size (tests l)) :
    ExactBoard.Calibrated size (tests l) (dirs (calibrated l).1) (calibrated l).2 := by
  let v := calibrated l
  have a : accept l width v.1 v.2 = true :=
    Stencil.built (s := size) (Stencil.termination (s := size) l rfl) rfl
  exact ⟨h,dirs_rat _,⟨(v.2:ℚ),Rat.cast_natCast _⟩,
    Stencil.chart_ok (v := v) (s := size) (q := width) ExactBoard.i (fun _ => False) rfl a⟩

theorem margin_eq (q K C : ℕ) :
    margin q K C = ExteriorGeometry.cap K (RelayBoard.farBound q (20*K) C) := rfl

theorem box_eq (C : ℕ) : boxSize C = ExactBoard.padding C := margin_eq q (q^2) C

theorem at_chart {l : List Six} {v : Candidate}
    (g : ExactBoard.Calibrated size (tests l) (dirs v.1) v.2) (j : ℕ) :
    let C := certificate l v
    ExactBoard.Correct j (output l v C (rowAt (boxSize C) j)) := by
  let C := certificate l v
  have s := compatible l v
  obtain ⟨p,b,t⟩ := row_ok (boxSize C) j
  have b0 : ExactBoard.padding C ≤ radius (rowAt (boxSize C) j) := le_trans (box_eq C).symm.le b
  exact ExactBoard.correct_at g s j p b0 t (faithful s p b0)

theorem assemble_ok (l : List Six) (h : RationalSetup.Prepared size (tests l)) (j : ℕ) :
    ExactBoard.Correct j (assemble l j) :=
  at_chart (v := calibrated l) (chart l h) j

theorem correct (j : ℕ) : ExactBoard.Correct j (generate j) :=
  assemble_ok vectors Stencil.ready j

end ExactCompiler
#print axioms ExactCompiler.chart
#print axioms ExactCompiler.at_chart
#print axioms ExactCompiler.correct

/-! # The public statement, with the input predicate expanded -/
open NeuralCode PositiveInfo
namespace ExactCompiler

theorem realization_spectrum (j : ℕ) :
    (∀ d, Ordinary d (generate j) ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f) ∧
    (∀ d, NeuralCode.Effective d (generate j) ↔
      3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt j)) ∧
    ∀ Y d, WithOracle Y d (generate j) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt j) :=
  (correct j).2

theorem forced_geometry (j : ℕ) (u : ∃ f, Branch (allowedAt j) f) :
    Geometry (generate j) := (correct j).1 u

theorem forbidden_prefixes (j d : ℕ) :
    Ordinary d (generate j) ↔
      3 ≤ d ∧ ∃ g : ℕ → Bool, ∀ n : ℕ,
        ¬ ((Nat.Partrec.Code.ofNatCode j).eval
          (Encodable.encode (List.ofFn (fun i : Fin n => g i.val)))).Dom :=
  (realization_spectrum j).1 d

theorem impossible {j : ℕ} (h : ¬ ∃ f, Branch (allowedAt j) f) (d : ℕ) :
    ¬ Ordinary d (generate j) := fun g => h (((realization_spectrum j).1 d).mp g).2

end ExactCompiler
#print axioms ExactCompiler.realization_spectrum
#print axioms ExactCompiler.forbidden_prefixes
#print axioms ExactCompiler.forced_geometry
#print axioms ExactCompiler.impossible

