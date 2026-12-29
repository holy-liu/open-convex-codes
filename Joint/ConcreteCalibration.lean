import ExplicitSpectrum
import PerturbedChart

/-! # One concrete board size for all program indices -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

def width : ℚ := 1/10000
def m0 : ℕ := 64
def n0 : ℕ := 33554432

open ExactBoard

def multipliers : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def raw := stencil m0 n0 multipliers
def vectors := unique raw

noncomputable section
def size : Size ExactBoard.k := by
  have kl (j : Axes) : (1:ℝ) ≤ ExactBoard.k j := by exact_mod_cast sep.all j
  have kh (j : Axes) : (ExactBoard.k j:ℝ) ≤ 73 := by
    have t : ExactBoard.k j ≤ 73 := by
      cases j with
      | none => exact le_rfl
      | some i => exact (PrefixMachine.small i).le
    exact_mod_cast t
  refine ⟨⟨width,by norm_num [width],by norm_num [width]⟩,m0,n0,?_,?_,?_,?_,?_,kl⟩
  · norm_num [m0]
  · norm_num [m0,n0]
  · intro j
    change (1 + (ExactBoard.k j:ℝ)) * (2 * (width:ℝ)) < 1
    norm_num [width]
    linarith [kh j]
  · intro j
    rw [lt_div_iff₀ (by linarith [kl j])]
    norm_num [m0]
    linarith [kh j]
  intro j
  rw [lt_div_iff₀ (sq_pos_of_pos (by linarith [kl j]))]
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) (kh j) 2
  norm_num [m0,n0]
  linarith

def S := tests vectors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem covered : ∀ j, ExactBoard.k j ∈ multipliers := by decide

theorem ready : Prepared size S := by
  apply prepared size ⟨width,rfl⟩ covered
  intro v h
  exact has_tests vectors v (mem_unique.mpr h)

end
end Stencil
#print axioms Stencil.ready

