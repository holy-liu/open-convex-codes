import SlotGrowth
import PrescribedGrowth

/-! # Separating consecutive indices by a fixed minimum row gap -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

def stride (B K : ℕ) := extra B + K + 19

def ramp (B K j : ℕ) := Nat.pair j (stride B K + j)

theorem ramp_formula (B K j : ℕ) :
    ramp B K j = (stride B K + j)^2 + j := by
  have t : j < stride B K + j := by unfold stride; omega
  simp only [ramp,Nat.pair,if_pos t,pow_two]

theorem ramp_jump (B K : ℕ) {i j : ℕ} (h : i < j) :
    ramp B K i + K + 18 < ramp B K j := by
  rw [ramp_formula,ramp_formula]
  have t := Nat.pow_le_pow_left (Nat.add_le_add_left (show i + 1 ≤ j from h) (stride B K)) 2
  have k : K ≤ stride B K := by unfold stride; omega
  nlinarith only [t,k,h,Nat.zero_le (stride B K),Nat.zero_le i,
    show 19 ≤ stride B K from by unfold stride; omega]

theorem ramp_ok (B K j : ℕ) :
    4 ≤ ramp B K j ∧ B ≤ PrefixMachine.radius (ramp B K j) ∧
      (ramp B K j).unpair.1 = j := by
  have l : 2 ≤ extra B := le_max_left ..
  have v : B.log2/2 < extra B * extra B :=
    Nat.sqrt_lt.mp (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))
  have g : extra B ≤ stride B K + j := by unfold stride; omega
  have p : extra B * extra B ≤ ramp B K j := (Nat.mul_le_mul g g).trans (paired _ _)
  refine ⟨(Nat.mul_le_mul l l).trans p,?_,by simp [ramp]⟩
  have z : B.log2+1 ≤ 2 * ramp B K j := by omega
  have t := (Nat.lt_log2_self (n := B)).le.trans (Nat.pow_le_pow_right (by decide) z)
  rw [pow_mul] at t
  exact t.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))

theorem main_cap (l : List Six) :
    Nat.card (ExactBoard.Main (tests l)) ≤ (keys l 0).count := by
  have onto : Function.Surjective (fun i =>
      FaceProgram.decode FiniteBoard.Shade.read ((keys l 0).read i)) :=
    (FaceProgram.onto FiniteBoard.Shade.onto).comp (keys l 0).onto
  have h := Nat.card_le_card_of_surjective _ onto
  rw [Nat.card_fin] at h
  have v : Function.Injective (Sum.inl : ExactBoard.Main (tests l) → ExactBoard.Label (tests l) 0) :=
    Sum.inl_injective
  exact (Nat.card_le_card_of_injective _ v).trans h

end ExactCompiler
#print axioms ExactCompiler.ramp_jump
#print axioms ExactCompiler.main_cap

/-! # An executable normalized family with a strictly increasing column count -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

def spread (l : List Six) (j : ℕ) :=
  let v := calibrated l
  let C := certificate l v
  output l v C (ramp (boxSize C) (keys l 0).count j)

def distinct (j : ℕ) := Incidence.reduce (spread vectors j)

theorem spread_ok (l : List Six) (h : RationalSetup.Prepared size (tests l)) (j : ℕ) :
    ExactBoard.Correct j (spread l j) := by
  let v := calibrated l
  let C := certificate l v
  let e := ramp (boxSize C) (keys l 0).count j
  obtain ⟨b,p,q⟩ := ramp_ok (boxSize C) (keys l 0).count j
  have pad : ExactBoard.padding C ≤ PrefixMachine.radius e := le_trans (box_eq C).symm.le p
  have z := compatible l v
  exact ExactBoard.correct_at (chart l h) z j b pad q (faithful z b pad)

theorem spread_columns (l : List Six) (h : RationalSetup.Prepared size (tests l)) :
    StrictMono (fun j => columns (spread l j)) := by
  let v := calibrated l
  let C := certificate l v
  let K := (keys l 0).count
  let E := ramp (boxSize C) K
  let H := SlotCount.history size (dirs v.1) (v.2 : ℝ)
  have a : accept l width v.1 v.2 = true :=
    Stencil.built (s := size) (Stencil.termination (s := size) l rfl) rfl
  obtain ⟨d,_,u⟩ := (accept_ok (s := size) (q := width) rfl).mp a
  have z := compatible l v
  have cnt (j : ℕ) : (H (E j)).ncard ≤ columns (spread l j) ∧
      columns (spread l j) ≤ (H (E j)).ncard + K := by
    obtain ⟨b,p,_⟩ := ramp_ok (boxSize C) K j
    have pad : ExactBoard.padding C ≤ PrefixMachine.radius (E j) := le_trans (box_eq C).symm.le p
    have t := SlotCount.range_bounds (faithful z b pad) (ExactBoard.atlas z b pad)
    exact ⟨t.1,t.2.trans (Nat.add_le_add le_rfl (main_cap l))⟩
  intro i j lt
  have gap : E i + K + 18 < E j := ramp_jump _ _ lt
  have t : (H (E i)).ncard + E j ≤ (H (E j)).ncard + E i + 18 :=
    SlotCount.more h.ready d.rich u (by omega)
  exact ((cnt i).2.trans_lt (show (H (E i)).ncard + K < (H (E j)).ncard by omega)).trans_le
    (cnt j).1

theorem distinct_width : StrictMono (fun j => (distinct j).1) := by
  intro i j h
  change (Incidence.reduce (spread vectors i)).1 < (Incidence.reduce (spread vectors j)).1
  rw [minimal,minimal]
  exact spread_columns _ Stencil.ready h

theorem distinct_columns (j : ℕ) : columns (distinct j) = (distinct j).1 := by
  rw [distinct,columns,Set.ncard_range_of_injective (unique_columns _),Nat.card_fin]

theorem distinct_growth : StrictMono (fun j => columns (distinct j)) := by
  simp_rw [distinct_columns]
  exact distinct_width

end ExactCompiler
#print axioms ExactCompiler.spread_ok
#print axioms ExactCompiler.spread_columns
#print axioms ExactCompiler.distinct_growth

/-! # A primitive recursive inverse using only the reduced width -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem ramp_pr (B K : ℕ) : Primrec (ramp B K) :=
  Primrec₂.natPair.comp .id (Primrec.nat_add.comp (.const _) .id)

theorem spread_pr (l : List Six) : Primrec (spread l) :=
  let v := calibrated l
  let C := certificate l v
  (output_pr l v C).comp (ramp_pr (boxSize C) (keys l 0).count)

theorem distinct_pr : Primrec distinct := Incidence.reduce_pr.comp (spread_pr vectors)

def readWidth (m : ℕ) :=
  Nat.findGreatest (fun j => (distinct j).1 = m) m

def recover (p : Instance) := readWidth (Incidence.reduce p).1

theorem readWidth_pr : Primrec readWidth :=
  Primrec.nat_findGreatest .id (Primrec.eq.comp
    (Primrec.fst.comp (distinct_pr.comp .snd)) .fst)

theorem recover_pr : Primrec recover :=
  readWidth_pr.comp (Primrec.fst.comp Incidence.reduce_pr)

theorem readWidth_ok (j : ℕ) : readWidth (distinct j).1 = j := by
  exact distinct_width.injective (Nat.findGreatest_spec
    (P := fun n => (distinct n).1 = (distinct j).1)
    (show j ≤ (distinct j).1 from distinct_width.le_apply) rfl)

theorem recover_ok {p : Instance} {j : ℕ} (h : columns p = columns (distinct j)) :
    recover p = j := by
  rw [recover,minimal,h,distinct_columns,readWidth_ok]

theorem listed (p : Instance) : p ∈ Set.range distinct ↔ distinct (recover p) = p := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [recover_ok (j := j) rfl]
  exact fun h => ⟨_,h⟩

theorem listed_pr : PrimrecPred (fun p => p ∈ Set.range distinct) :=
  (Primrec.eq.comp (distinct_pr.comp recover_pr) Primrec.id).of_eq (fun p => (listed p).symm)

theorem retrievable :
    Primrec distinct ∧ Primrec recover ∧ Function.LeftInverse recover distinct ∧
      StrictMono (fun j => columns (distinct j)) ∧
      ∀ j, Normal (distinct j) ∧ ExactBoard.Correct j (distinct j) :=
  ⟨distinct_pr,recover_pr,fun j => recover_ok (j := j) rfl,distinct_growth,
   fun j => ⟨normalized _,normalize_correct (spread_ok _ Stencil.ready j)⟩⟩

end ExactCompiler
#print axioms ExactCompiler.readWidth_ok
#print axioms ExactCompiler.recover_ok
#print axioms ExactCompiler.listed_pr
#print axioms ExactCompiler.retrievable

