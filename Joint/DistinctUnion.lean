import PrimitiveUnion
import PairClassification
import RecoverableCompiler

/-! # Counting columns with a moving half-space

The extra height coordinate can change the main observation. The slot
coordinates are independent of it, including on a negative instance.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open ExteriorGeometry FullImage Stencil RationalSetup RoofObservation
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e t : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}
  {Q : Set (ExactBoard.Pattern S e)} {b : ExactBoard.Ink → Prop}
variable {p : Instance}

theorem height_eq (w : ExactBoard.Print Q p)
    (a : AtHeight s ExactBoard.i (clip D R) ExactBoard.r b Q t) (i j : Fin (e+1) × Slot) :
    act w (.inr i) = act w (.inr j) ↔
      obs s D R i.1.val i.2 = obs s D R j.1.val j.2 := by
  rw [act_eq]
  constructor
  · intro t
    funext x
    obtain ⟨_,g⟩ := a.cover x
    exact propext (t _ g)
  intro t u g
  obtain ⟨_,x,rfl,_⟩ := a.localWord _ g
  exact Iff.of_eq (congrFun t x)

theorem height_bounds (w : ExactBoard.Print Q p)
    (a : AtHeight s ExactBoard.i (clip D R) ExactBoard.r b Q t) :
    (history s D R e).ncard ≤ columns p ∧
      columns p ≤ (history s D R e).ncard + Nat.card (ExactBoard.Main S) := by
  let f := fun i => act w (.inr i)
  let g := fun i => act w (.inl i)
  have h : (Set.range f).ncard = (history s D R e).ncard := same_card (height_eq w a)
  rw [← h,columns,total w]
  constructor
  · exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun i => ⟨_,show act w (.inr i) = f i from rfl⟩)
  have u : Set.range (act w) ⊆ Set.range f ∪ Set.range g := by
    rintro _ ⟨i|i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    exact Or.inl ⟨i,rfl⟩
  exact (Set.ncard_le_ncard u).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add le_rfl (cap_range g)))
end SlotCount
end
#print axioms SlotCount.height_bounds

open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
namespace EvenCompiler
open ExactCompiler (calibrated ramp ramp_ok ramp_pr ramp_jump main_cap chart keys)

attribute [local irreducible] Stencil.make Stencil.vectors bound ExactCompiler.keys

def spaced (l : List Six) (j : ℕ) :=
  let v := calibrated l
  output l v (ramp (bound l v) (keys l 0).count j)

def distinct (j : ℕ) := Incidence.reduce (spaced vectors j)

theorem spaced_ok (l : List Six) (h : RationalSetup.Prepared size (tests l)) (j : ℕ) :
    Correct j (spaced l j) := by
  let v := calibrated l
  obtain ⟨p,b,a⟩ := ramp_ok (bound l v) (keys l 0).count j
  exact at_chart (v := v) (ExactCompiler.chart l h) p b a

theorem spaced_columns (l : List Six) (h : RationalSetup.Prepared size (tests l)) :
    StrictMono (fun j => columns (spaced l j)) := by
  let v := calibrated l
  let K := (keys l 0).count
  let E := ramp (bound l v) K
  let H := SlotCount.history size (dirs v.1) (v.2 : ℝ)
  have a : accept l width v.1 v.2 = true :=
    Stencil.built (s := size) (Stencil.termination (s := size) l rfl) rfl
  obtain ⟨d,_,u⟩ := (accept_ok (s := size) (q := width) rfl).mp a
  have cnt (j : ℕ) : (H (E j)).ncard ≤ columns (spaced l j) ∧
      columns (spaced l j) ≤ (H (E j)).ncard + K := by
    obtain ⟨b,p,_⟩ := ramp_ok (bound l v) K j
    obtain ⟨t,y⟩ := certificate b p
    have z := SlotCount.height_bounds (faithful y) y
    exact ⟨z.1,z.2.trans (Nat.add_le_add le_rfl (main_cap l))⟩
  intro i j lt
  have gap : E i + K + 18 < E j := ramp_jump _ _ lt
  have t : (H (E i)).ncard + E j ≤ (H (E j)).ncard + E i + 18 :=
    SlotCount.more h.ready d.rich u (by omega)
  exact ((cnt i).2.trans_lt (show (H (E i)).ncard + K < (H (E j)).ncard by omega)).trans_le
    (cnt j).1

theorem distinct_width : StrictMono (fun j => (distinct j).1) := by
  intro i j h
  change (Incidence.reduce (spaced vectors i)).1 < (Incidence.reduce (spaced vectors j)).1
  rw [minimal,minimal]
  exact spaced_columns _ Stencil.ready h

theorem distinct_columns (j : ℕ) : columns (distinct j) = (distinct j).1 := by
  rw [distinct,columns,Set.ncard_range_of_injective (unique_columns _),Nat.card_fin]

theorem distinct_growth : StrictMono (fun j => columns (distinct j)) := by
  simp_rw [distinct_columns]
  exact distinct_width

theorem spaced_pr (l : List Six) : Primrec (spaced l) :=
  (output_pr l (calibrated l)).comp (ramp_pr _ _)

theorem distinct_pr : Primrec distinct := Incidence.reduce_pr.comp (spaced_pr vectors)

end EvenCompiler
#print axioms EvenCompiler.spaced_ok
#print axioms EvenCompiler.distinct_growth
#print axioms EvenCompiler.distinct_pr

open NeuralCode PositiveInfo Incidence
namespace EvenCompiler

theorem normalize {j : ℕ} {p : Instance} (h : Correct j p) :
    Correct j (Incidence.reduce p) :=
  let q := Incidence.quotient p
  ⟨fun a => q.geometry (h.1 a),fun d => (q.ordinary d).symm.trans (h.2.1 d),
    fun d => (q.effective d).symm.trans (h.2.2.1 d),
    fun Y d => (q.oracle Y d).symm.trans (h.2.2.2 Y d)⟩

theorem distinct_ok (j : ℕ) :
    ExactCompiler.Normal (distinct j) ∧ Correct j (distinct j) :=
  ⟨ExactCompiler.normalized _,normalize (spaced_ok _ Stencil.ready j)⟩

end EvenCompiler

namespace UnionCompiler

def distinct (j : ℕ) := EvenCompiler.distinct (ColumnPath.program j)

def Correct (j : ℕ) (p : Instance) : Prop :=
  ((∃ g, Member j g) → Geometry p) ∧
  (∀ d, Ordinary d p ↔ 3 ≤ d ∧ ∃ g, Member j g) ∧
  (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ Computes (fun _ => 0) j) ∧
  ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ Computes Y j

theorem distinct_ok (j : ℕ) :
    ExactCompiler.Normal (distinct j) ∧ Correct j (distinct j) := by
  obtain ⟨a,b,u,v,w⟩ := EvenCompiler.distinct_ok (ColumnPath.program j)
  exact ⟨a,fun h => b ((ordinary_iff j).mpr h),
    fun d => (u d).trans (and_congr_right fun _ => ordinary_iff j),
    fun d => (v d).trans (and_congr_right fun _ => relative_iff _ j),
    fun Y d => (w Y d).trans (and_congr_right fun _ => relative_iff Y j)⟩

theorem distinct_pr : Primrec distinct := EvenCompiler.distinct_pr.comp ColumnPath.program_pr

theorem distinct_growth : StrictMono (fun j => columns (distinct j)) :=
  EvenCompiler.distinct_growth.comp ColumnPath.program_mono

theorem decode {j p} (h : Similar p (distinct j)) : InputFamily.readAt distinct p = j :=
  InputFamily.readAt_valid distinct_growth h

theorem inverse : Function.LeftInverse (InputFamily.readAt distinct) distinct :=
  fun j => decode (identical (distinct j))

theorem recognized :
    Primrec (InputFamily.readAt distinct) ∧ PrimrecPred (InputFamily.family distinct) :=
  ⟨InputFamily.readAt_pr distinct_pr,InputFamily.family_pr distinct_pr distinct_growth⟩

end UnionCompiler
#print axioms EvenCompiler.distinct_ok
#print axioms UnionCompiler.distinct_ok
#print axioms UnionCompiler.distinct_growth
#print axioms UnionCompiler.inverse
#print axioms UnionCompiler.recognized

