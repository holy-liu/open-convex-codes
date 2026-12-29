import SheetOrbit
import SheetRigidity
import EffectiveExterior
import RelayPalette
import ZeroMenu

/-! # Reading the input and recovering all geometric obstructions -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest OrbitRead RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set
open RelayBoard PathCodes UniformCodes
open scoped Classical
noncomputable section
namespace RelayReduction

def fresh {J : Type} [Fintype J] (k : J → ℕ) := 1 + ∏ j, k j

theorem separate {J : Type} [Fintype J] {k : J → ℕ} (g : ∀ j, 0 < k j) :
    Separate (fresh k) k := by
  have p : 0 < ∏ j, k j := Finset.prod_pos (fun j _ => g j)
  refine ⟨by unfold fresh; omega,g,?_⟩
  intro j
  apply Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem k (Finset.mem_univ j))
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)

theorem bounds {J : Type} [Fintype J] {k : J → ℕ} (g : ∀ j, 0 < k j) :
    ExteriorGeometry.Bounds (RelayBoard.axis (fresh k) k) ((fresh k)^2) := by
  have h := separate g
  refine ⟨Nat.one_le_pow _ _ (Nat.zero_lt_of_lt h.large),h.all,?_⟩
  rintro (_|i)
  · exact le_rfl
  have p : 0 < ∏ j, k j := Finset.prod_pos (fun j _ => g j)
  have v := Nat.le_of_dvd p (Finset.dvd_prod_of_mem k (Finset.mem_univ i))
  exact Nat.pow_le_pow_left (v.trans (Nat.le_add_left ..)) 2

variable {U : Indexed.Family} {q : ℕ} (u : PairBoard.Device (Indexed.tests U))

abbrev axes (u : PairBoard.Device (Indexed.tests U)) (q : ℕ) := RelayBoard.axis q u.k
abbrev paint (u : PairBoard.Device (Indexed.tests U)) := Cell u.T
abbrev mainSlot (u : PairBoard.Device (Indexed.tests U)) : Option u.J := some 0

def spec (s : Size (axes u q)) (S : TestSet) :=
  tailSpec s S (rules u.indexed) (mainSlot u) (fun _ => False)

theorem kit (row j t : ℕ) : Reach (axes u q) (Kit.index row j t) := by
  apply RelayBoard.reach
  rw [← u.coordinate]
  exact Tape.addr_reach _ _

def glyph := mock u (rest U) 0 0

def marks (q : ℕ) : SheetReadout.Marks (axes u q) (rules u.indexed) where
  label c := u.mark (RelayBoard.decode (glyph u) c)
  site m t := by
    simpa only [Kit.index,pow_zero,one_mul] using kit (q := q) u m 0 t
  split v := by
    have f := u.markers (u.forget (RelayBoard.project v (glyph u)))
    simpa only [PairBoard.Device.atCell,PairBoard.Device.forget,RelayBoard.project,
      Kit.index,pow_zero,one_mul] using f

variable {A : ℕ → Prop} {e d : ℕ} {S : TestSet} {s : Size (axes u q)}

theorem necessary {b : Drawing (spec u s S) e (RSpace d)}
    (pr : Prepared s S) (h : SheetReadout.Presented A b) : Solved U e A := by
  obtain ⟨w,center,v⟩ := SheetReadout.orbit (kit u) pr h
  obtain ⟨a,_⟩ := extractParts b w center
  let run := RelayBoard.project w.partialRun (glyph u)
  have g : u.indexed.goal (run.val (u.k 0 ^ e)) :=
    project_goal w.partialRun (glyph u) a
  have z : Palette A (fun j => w.partialRun.val (Kit.index e j 0)) := by
    intro t
    apply ((h (some (.inr (color t,.base)))).trace (v e 0)).congr
    intro j
    exact (identifies b w _ (kit u e j 0) t).symm
  have b0 : Palette A (u.readRow (u.forget run) e) :=
    z.map (fun t => u.left (RelayBoard.decode (glyph u) t))
  exact Indexed.read_line (u.extract _ g.1) (u.selected run g) b0

variable [Fintype (paint u)]

theorem rigid (pr : Prepared s S)
    (C : Set (Joint (Option u.J) (paint u) S e)) :
    CurveSplit.Rigid (emit (spec u s S) e C) :=
  SheetReadout.rigid (slot := mainSlot u) (bad := fun _ => False) (marks u q) pr C

theorem read_model (pr : Prepared s S) (C : Set (Joint (Option u.J) (paint u) S e))
    (h : ModelIn A d (emit (spec u s S) e C)) : Solved U e A := by
  unfold emit at h
  split at h
  · next ok =>
    obtain ⟨V,v,o⟩ := h
    have l := CurveSplit.as_lists (p := (_,serial C)) (U := V) v
    obtain ⟨b,hb⟩ := recoverDrawing ok (fun x i => x ∈ V i) l.1 l.2
    apply necessary u (b := b) pr
    intro j
    have eq : {x | b.b x j} = V ((ord (B (Option u.J) (paint u) S) Slot e) (.inl j)) :=
      Set.ext fun x => Iff.of_eq (hb x j)
    rw [eq]
    exact o _
  exact (ExactRequest.reject.choose_spec ⟨d,by
    have a := h.ordinary
    rwa [ordinary_eq] at a⟩).elim

end RelayReduction
end

#print axioms RelayReduction.rigid
#print axioms RelayReduction.read_model

