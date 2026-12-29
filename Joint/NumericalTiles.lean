import NumericalBoard
import ExplicitSpectrum

/-! # Decidable equality and random access for the actual finite tile alphabet -/
open GridCode.Board
namespace PrefixMachine

deriving instance DecidableEq for Gauge
deriving instance DecidableEq for Tile

def axes : List Ax := [row,lock] ++ (List.finRange 14).map work ++ (List.finRange 4).map aux
def tags : List Tag := [.add,.mul,.pair,.both,.compose,.recurse,.search,.step,.bit,.segment]

theorem all_axes (i : Ax) : i ∈ axes := by
  rcases i with (_|_)|i|j
  · simp [axes,row]
  · simp [axes,lock]
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))))
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))

theorem all_tags (i : Tag) : i ∈ tags := by cases i <;> simp [tags]

open Catalogue in
def gauges : Catalogue Gauge :=
  let lo := table axes all_axes (finite 9)
  let pair := table axes all_axes (table axes all_axes bool)
  (lo.times (pair.times pair)).image (fun ⟨x,y,z⟩ => ⟨x,y,z⟩)
    (fun ⟨x,y,z⟩ => ⟨⟨x,y,z⟩,rfl⟩)

open Catalogue in
def tiles : Catalogue Tile :=
  let localData := table (List.finRange pins.length) List.mem_finRange bool
  let ref := table tags all_tags bool
  (gauges.times (bool.times (localData.times ref))).image (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)
    (fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c,d⟩,rfl⟩)

theorem board_law : FiniteBoard.Law axes Tile.neighbor law :=
  ⟨all_axes,fun _ _ _ => decide_eq_true_iff⟩

end PrefixMachine
#print axioms PrefixMachine.tiles
#print axioms PrefixMachine.board_law

/-! # Runtime access to the interior without trial factorization -/
open GridCode.Board RelayBoard FiniteBoard
namespace PrefixMachine

def count (p : ℕ) (hp : 1 < p) (m : ℕ) : ℕ :=
  if h : 0 < m ∧ p ∣ m then count p hp (m/p) + 1 else 0
termination_by m
decreasing_by exact Nat.div_lt_self h.1 hp

theorem count_ok {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    count p hp.one_lt m = m.factorization p := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [count]
    split
    next h =>
      have q := Nat.div_pos (Nat.le_of_dvd h.1 h.2) hp.pos
      have b := congrArg (fun x => Nat.factorization x p) (Nat.mul_div_cancel' h.2)
      rw [Nat.factorization_mul hp.ne_zero q.ne',Finsupp.add_apply,hp.factorization_self] at b
      rw [ih _ (Nat.div_lt_self h.1 hp.one_lt),add_comm]
      exact b
    next h =>
      by_cases e : m = 0
      · simp [e]
      exact (Nat.factorization_eq_zero_of_not_dvd (fun d => h ⟨Nat.pos_of_ne_zero e,d⟩)).symm

def fastLoc (n : ℕ) (i : Ax) := count (scale i) (prime i).one_lt n
def ink (e n : ℕ) : Shade Tile :=
  tint q n true true true true (some (blank e (fastLoc n)))

theorem fastLoc_ok (n : ℕ) : fastLoc n = locate n := funext fun i => count_ok (prime i) n

theorem ink_ok (e n : ℕ) :
    (ink e n).read = RelayReduction.wrap q n (mock e n) := by
  classical
  simp only [ink,fastLoc_ok,tint,Shade.read,RelayReduction.wrap,decide_eq_true_eq,
    Bool.and_true,bandB_ok,mock]

end PrefixMachine
#print axioms PrefixMachine.count_ok
#print axioms PrefixMachine.ink_ok

