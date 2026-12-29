import IncreasingTables
import RowBarrier

/-! # A fixed finite refinement of the universal board

The extra observation is a bounded simulation of the input program on
one fixed prefix. It never changes a conflict or a valid line.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace

def test (i t : ℕ) := Code.evaln t (parseN i) (packN [true,true]) ≠ Option.none

theorem test_pr : PrimrecPred (fun z : ℕ × ℕ => test z.1 z.2) := by
  have c := Code.primrec_evaln.comp
    ((Primrec.snd.pair (parseN_pr.comp Primrec.fst)).pair (Primrec.const (packN [true,true])))
  exact (Primrec.eq.comp c (Primrec.const none)).not

theorem persist {i t r} (v : test i t) (le : t ≤ r) : test i r := by
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp v
  exact Option.ne_none_iff_exists'.mpr ⟨x,Code.evaln_mono (x := x) le h⟩

theorem forbidden (i) : (∃ t, test i t) ↔ ¬allowedAt i [true,true] := by
  unfold allowedAt
  rw [not_not,Part.dom_iff_mem]
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp v
    exact ⟨x,Code.evaln_sound h⟩
  rintro ⟨x,h⟩
  obtain ⟨t,a⟩ := Code.evaln_complete.mp h
  exact ⟨t,Option.ne_none_iff_exists'.mpr ⟨x,a⟩⟩

def bitAt (x : Tape.Point) := x 1 = 0 ∧ test (x 0).unpair.1 (x 2)

theorem finite_axes : Tape.Small bitAt := by
  filter_upwards [eventually_ge_atTop 3] with i h
  intro x
  simp only [bitAt,away (show 0 ≠ i by omega),away (show 1 ≠ i by omega),
    away (show 2 ≠ i by omega)]

theorem bit_fast : Effective.Fast bitAt :=
  fastProp fun _ h => (Primrec.eq.comp (h 1) (Primrec.const 0)).and
    (test_pr.comp ((Primrec.fst.comp (Primrec.unpair.comp (h 0))).pair (h 2)))

variable (u : Device (Indexed.tests U))

def refineProbe (v : Letter × Letter) : Probe (Indexed.tests U) v where
  A := (u.p v).A × Prop
  fin := inferInstance
  scan x := ((u.p v).scan x,bitAt x)
  on z := (u.p v).on z.1
  small := (u.p v).small.prod finite_axes
  fast := (u.p v).fast.prod bit_fast
  exactBit := (u.p v).exactBit
  force _ h := (u.p v).force _ (h.map Prod.fst)

def watch : Device (Indexed.tests U) where
  p := refineProbe u
  d := max u.d 3
  sm i hi v x := by
    apply Prod.ext
    · exact u.sm i (by omega) v x
    change bitAt (bump i x) = bitAt x
    simp only [bitAt,away (show 0 ≠ i by omega),away (show 1 ≠ i by omega),
      away (show 2 ≠ i by omega)]

def alarm (z : (watch u).T) :=
  ((watch u).left z).2.1 ∧ (z.1 ((False,False,blankR),(False,False,blankR))).2

theorem reads_alarm (p : 0 < e) (C : LitRow U e) (m : ℕ) :
    alarm u ((zeroRun (watch u) p C).val m) ↔
      point m 0 = e ∧ point m 1 = 0 ∧ test e.unpair.1 (point m 2) := by
  change (rows (patch (rest U).val e C.val) (point m 0) (point m 1)).2.1 ∧ bitAt (point m) ↔ _
  by_cases a : point m 1 = 0
  · by_cases b : point m 0 = e
    · simp only [bitAt,a,b,row_on C 0 (Nat.zero_le _),true_and]
    · simp [bitAt,a,b,rows,patch,rest,line,want,blankR]
  simp [bitAt,a]

theorem root_coordinates (e t : ℕ) :
    point (Kit.rootAt e t) 0 = e ∧ point (Kit.rootAt e t) 1 = 0 ∧ point (Kit.rootAt e t) 2 = t := by
  induction t with
  | zero => simp [Kit.rootAt,point_pow]
  | succ t ih =>
    have p : 0 < Kit.rootAt e t := Nat.mul_pos (pow_pos (prime 2).pos _) (pow_pos (prime 0).pos _)
    rw [Kit.root_step,point_mul _ _ p,away (by decide : (0:ℕ) ≠ 2),away (by decide : (1:ℕ) ≠ 2),here]
    simp [ih]

theorem frequent (p : 0 < e) (C : LitRow U e)
    (h : ¬allowedAt e.unpair.1 [true,true]) (n : ℕ) :
    ∃ m > n, alarm u ((zeroRun (watch u) p C).val m) := by
  obtain ⟨t,r⟩ := (forbidden _).mpr h
  let b := max t (n+1)
  obtain ⟨i,j,k⟩ := root_coordinates e b
  refine ⟨Kit.rootAt e b,?_,(reads_alarm u p C _).mpr ⟨i,j,k.symm ▸ persist r (le_max_left _ (n+1))⟩⟩
  exact (show n < b from Nat.lt_of_succ_le (le_max_right _ _)).trans_le
    (k.ge.trans (low_val (Kit.rootAt e b) 2))

#print axioms frequent
end Trace
end UniformCodes
end
