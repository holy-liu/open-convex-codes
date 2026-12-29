import VisibleEvaluation
import OrbitSequence
import GeometricRoutes

/-! # Recovering a path from explicit multiplicative tiles -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine

abbrev Axes := Option Ax
abbrev Ink := Cell Tile
def k : Axes → ℕ := RelayBoard.axis q scale
def i : Axes := some row
def r := rules law
def K := q^2

theorem sep : Separate q scale :=
  ⟨by decide,fun a => (prime a).pos,
    fun a => (Nat.coprime_primes (by decide : Nat.Prime q) (prime a)).mpr (small a).ne'⟩

theorem limits : Bounds k K := by
  refine ⟨by decide,sep.all,?_⟩
  rintro (_|a)
  · exact le_rfl
  exact Nat.pow_le_pow_left (small a).le 2

def known (e m : ℕ) : Ink := RelayReduction.wrap q m (mock e m)

theorem segment {e : ℕ} (g : 4 ≤ e) :
    Segment k r i e (budget (radius e)) (known e) :=
  RelayReduction.lift_segment sep (mock_segment e g)

theorem reach (e j t : ℕ) : Reach k (PrefixMachine.track e j t) := by
  rw [← track_address]
  exact RelayBoard.reach (reaches _)

def read (v : PartialRun k r) := RelayBoard.project v (idle 0)

def signs : LocalGuard.Paths.Signs k r where
  u := 2
  v := 17
  un := by decide
  vn := by decide
  label c := (RelayBoard.decode (idle 0) c).v.low row = 0
  site m t := by
    simpa only [PrefixMachine.track,LocalGuard.Paths.route,pow_zero,one_mul] using reach m 0 t
  split a := Filter.Eventually.of_forall fun t => by
    simpa only [read,RelayBoard.project,PrefixMachine.track,LocalGuard.Paths.route,pow_zero,one_mul] using
      marks (read a) t

theorem track_fast (e l : ℕ) : Primrec (fun j => PrefixMachine.track e j l) :=
  Primrec.nat_mul.comp (GridCode.Tape.Effective.power.comp (Primrec.const 3) Primrec.id)
    (Primrec.const _)

variable {s : Size k} {S : TestSet} {A : ℕ → Prop} {d e : ℕ}

theorem required {b : Drawing (template Ink s S i) e (QuantCover.Lattice.Space d)}
    (pr : Prepared s S) (t : ∀ x, Guards r (b.b x,b.g x)) (o : SheetReadout.Presented A b) :
    ∃ g, Branch (allowedAt e.unpair.1) g ∧ Palette A g := by
  obtain ⟨w,_,v⟩ := OrbitSequence.orbit pr o
  let a := readRun t w
  have goal : law.goal ((read a).val (scale row ^ e)) :=
    project_goal a (idle 0) (LocalGuard.output t w)
  have z : Palette A (fun j => a.val (PrefixMachine.track e j e)) := by
    intro c
    apply ((o (some (.inr (color c,.base)))).trace (v _ (track_fast e e)
      (fun j => reach e j e))).congr
    intro j
    exact (OrbitRead.identifies b w _ (reach e j e) c).symm
  exact ⟨_,necessary (read a) goal,z.map fun t => (RelayBoard.decode (idle 0) t).localBits bitPort⟩

end ExactBoard
end
#print axioms ExactBoard.required
