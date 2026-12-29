import NumericalTiles
import ConcreteCalibration

/-! # Small padding for the paired program index

Only the radius has to cover the required address threshold. Pairing
with the threshold itself is unnecessary. A square root of half its
binary length suffices for the second coordinate.
-/
namespace ExactCompiler

def extra (B : ℕ) := max 2 (Nat.sqrt (B.log2/2) + 1)
def rowAt (B j : ℕ) := Nat.pair j (extra B)

theorem paired (j b : ℕ) : b*b ≤ Nat.pair j b := by
  rw [Nat.pair]
  split
  · exact Nat.le_add_right ..
  next h =>
    have a := Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h)
    omega

theorem row_ok (B j : ℕ) :
    4 ≤ rowAt B j ∧ B ≤ PrefixMachine.radius (rowAt B j) ∧ (rowAt B j).unpair.1 = j := by
  have l : 2 ≤ extra B := le_max_left ..
  have v : B.log2/2 < extra B * extra B :=
    Nat.sqrt_lt.mp (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))
  have p : extra B * extra B ≤ rowAt B j := paired _ _
  refine ⟨(Nat.mul_le_mul l l).trans p,?_,by simp [rowAt]⟩
  have g : B.log2+1 ≤ 2 * rowAt B j := by omega
  have t := (Nat.lt_log2_self (n := B)).le.trans (Nat.pow_le_pow_right (by decide) g)
  rw [pow_mul] at t
  exact t.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))

end ExactCompiler
#print axioms ExactCompiler.row_ok

/-! # A complete numerical pipeline

The input is the code number of a partial recursive program testing
finite prefixes. No predicate on this number is evaluated by the emitter.
The chart and common horizon are determined by the finite stencil.
-/
open Stencil PrefixMachine FiniteBoard

namespace ExactCompiler

abbrev Instance := ℕ × List (List ℕ)

def margin (q K C : ℕ) :=
  let n := RelayBoard.threshold q (20*K) + RelayBoard.startBound q (20*K) +
    C * RelayBoard.strideBound q (20*K)
  K * ((n+1)^2 + 2*(n+1) + 2)

def boxSize (C : ℕ) := margin q (q^2) C

def certificate (l : List Six) (v : Candidate) :=
  thresholdFor l axes q scale width v (q^2)

def raster (l : List Six) (v : Candidate) (C e : ℕ) :=
  blend l axes q scale width v (some row) e C (radius e) (q^2) Tile.neighbor tiles (ink e)

def keys (l : List Six) (e : ℕ) :=
  numbering l e (Catalogue.fromList axes all_axes) tiles

def output (l : List Six) (v : Candidate) (C e : ℕ) : Instance :=
  (keys l e).pack (raster l v C e)

def calibrated (l : List Six) : Candidate :=
  Stencil.make l width (Stencil.termination (s := size) l rfl)

@[noinline] def assemble (l : List Six) (j : ℕ) : Instance :=
  let v := calibrated l
  let C := certificate l v
  output l v C (rowAt (boxSize C) j)

def generate (j : ℕ) : Instance := assemble vectors j

theorem bounded (j : ℕ) {L : List ℕ} (h : L ∈ (generate j).2) :
    ∀ n ∈ L, n < (generate j).1 := by
  let v := calibrated vectors
  let C := certificate vectors v
  let e := rowAt (boxSize C) j
  exact (keys vectors e).bounded (raster vectors v C e) h

end ExactCompiler
#print axioms ExactCompiler.generate
#print axioms ExactCompiler.bounded

