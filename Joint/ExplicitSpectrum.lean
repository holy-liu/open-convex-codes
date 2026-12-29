import PhysicalLabels

/-! # The spectrum theorem for any conforming concrete output -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}

open FieldProgram OracleLevel
variable {p : Instance} {A : ℕ → Prop}

namespace Print
variable {W : Set (Pattern S e)} (z : Print W p)

include z in
theorem present (g : Calibrated s S D R) (big : 3 ≤ d)
    (u : Run k (UniformCodes.freeRules Axes Ink)) (v : Palette A u.val)
    (m : range (whole s S i (clip D R) e u 0) = W) : ModelIn A d p := by
  obtain ⟨Y,bx,gx⟩ := g.chart_ok e u 0 trivial (fun _ _ h => h)
  let f := whole s S i (clip D R) e u 0
  let π := project3 big
  let V := fun j => {x | has (f (π x)) (z.label j)}
  have loc (j : Label S e) : LocalBalls A (fun y => has (f y) j) := by
    rcases j with l|⟨n,l⟩
    · exact all_base g.prepared g.rational g.bound u v 0 l
    exact of_patch (patchesSlot g.prepared g.rational g.bound i n.val l)
  have reg (j : Label S e) : Region (fun y => has (f y) j) := by
    rcases j with l|⟨n,l⟩
    · have q := Y.reg l
      rw [bx] at q
      exact q
    have q := Y.reg' n l
    rw [gx] at q
    exact q
  refine ⟨V,⟨fun j => (reg (z.label j)).1.preimage π.continuous_of_finiteDimensional,
    fun j => (reg (z.label j)).2.linear_preimage π,?_⟩,fun j => open_in (loc (z.label j)) big⟩
  intro w
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨c,v,t⟩ := z.sound l h
    obtain ⟨x,rfl⟩ := (Set.ext_iff.mp m c).mpr v
    obtain ⟨y,rfl⟩ := FieldProgram.onto big x
    exact ⟨y,t⟩
  rintro ⟨x,hx⟩
  obtain ⟨l,hl,t⟩ := z.full (f (π x)) ((Set.ext_iff.mp m _).mp ⟨_,rfl⟩)
  exact ⟨l,hl,Set.ext fun j => (t j).trans (hx j).symm⟩

end Print

variable (g : Calibrated s S D R) (st : (shape s S D R).Stable C)

include g st in
theorem models (j : ℕ) (z : Print (words s S D R C (request C j)) p) :
    CurveSplit.Rigid p ∧
    ∀ A d, ModelIn A d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f ∧ Palette A f := by
  obtain ⟨pos,pad⟩ := request_ok C j
  have a := atlas st pos pad
  have l := z.rigid a g
  have eq : (request C j).unpair.1 = j := by simp [request]
  refine ⟨l,fun A d => ?_⟩
  constructor
  · intro v
    have b := z.necessary a g v
    rw [eq] at b
    exact ⟨l.lower (by rw [← ordinary_eq]; exact v.ordinary),b⟩
  rintro ⟨big,f,h,v⟩
  rw [← eq] at h
  obtain ⟨u,k,t⟩ := realize st pos pad h v
  exact z.present g big u k t

def Correct (j : ℕ) (p : Instance) : Prop :=
  ((∃ f, Branch (allowedAt j) f) → Geometry p) ∧
  (∀ d, Ordinary d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f) ∧
  (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt j)) ∧
  ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt j)

include g st in
theorem correct (j : ℕ) (z : Print (words s S D R C (request C j)) p) : Correct j p := by
  obtain ⟨l,w⟩ := models g st j z
  have v (Y : ℕ → ℕ) (d) : WithOracle Y d p ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt j) := by
    rw [oracle_iff,w]
    exact and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => bool_palette Y f
  have h (d) : Ordinary d p ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt j) f := by
    constructor
    · intro a
      obtain ⟨Y,u⟩ := some_oracle
      obtain ⟨m,f,t,_⟩ := (v Y d).mp (oracle_threshold.mpr u d _ a)
      exact ⟨m,f,t⟩
    rintro ⟨m,f,t⟩
    let Y := fun n => (f n).toNat
    exact (oracle_iff.mp ((v Y d).mpr ⟨m,f,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun b => geometry_of_rigid ?_ l,h,fun d => zero_oracle.symm.trans (v _ d),v⟩
  rw [← ordinary_eq]
  exact (h 3).mpr ⟨le_rfl,b⟩

end ExactBoard
end
#print axioms ExactBoard.models
#print axioms ExactBoard.correct
