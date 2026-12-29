import JointGenerator
import UniformSpectrum

/-! # Index-to-code reduction with a checkable uniform exterior cutoff

The data fixed before any input are a presentation of the path
equations, a finite device, a prepared chart, an ordering of the
alphabet and compiled real programs. No background table, model of
an infinite board, branch or oracle occurs among the input data.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open PositiveInfo NeuralCode RealizationDegrees RationalSetup ExactRequest
open PathCodes PathCodes.Indexed PairBoard TransferCE UniformCodes RelayBoard
open RealDec OracleLevel
open scoped Classical
noncomputable section
namespace RelayReduction

theorem radius_large (e : ℕ) (h : 0 < e) : e ≤ Indexed.radius e := by
  have l : e ≤ Indexed.size e := Nat.le_add_right ..
  have p := h.trans_le l
  unfold Indexed.radius CrossReadout.span
  exact (l.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

section
variable {U : Family} {q K : ℕ} (u : PairBoard.Device (PathCodes.Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : ExteriorGeometry.Bounds (axes u q) K}
  (p : Pipeline u h b s S D R) [Fintype (paint u)]
  (F : ∀ (e : ℕ) (x : PathCodes.Vector), x (PathCodes.idOf []) = 1 →
    ((U.Q e).Solves x ↔ PathCodes.chain (allowedAt e.unpair.1) x))
  (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
  (geom : Chart (rules u.indexed) s S (mainSlot u) (fun _ => False) D R)

def row (i : ℕ) := Nat.pair i (floorSize u p + 1)

def code (i : ℕ) : NeuralCode.Instance :=
  generate u p (row u p i)

omit [Fintype (paint u)] in
theorem row_prim : Primrec (row u p) :=
  Primrec₂.natPair.comp Primrec.id (Primrec.const _)

omit [Fintype (paint u)] in
theorem row_size (i : ℕ) : 0 < row u p i ∧
    floorSize u p ≤ Indexed.radius (row u p i) := by
  have b : floorSize u p + 1 ≤ row u p i := Nat.right_le_pair _ _
  have g : 0 < row u p i := by omega
  exact ⟨g,(Nat.le_of_succ_le b).trans (radius_large _ g)⟩

include pr hd hr in
theorem computable : Computable (code u p) := by
  exact (generate_comp u p pr hd hr).comp (row_prim u p).to_comp

include F pr hd hr geom in
theorem read (i : ℕ) : CurveSplit.Rigid (code u p i) ∧
    ∀ A d, ModelIn A d (code u p i) ↔ 3 ≤ d ∧ PathCodes.HasPath A (allowedAt i) := by
  obtain ⟨o,l⟩ := row_size u p i
  obtain ⟨r,b⟩ := spectrum u p pr hd hr geom o l
  refine ⟨r,fun A d => (b A d).trans (and_congr_right fun _ => ?_)⟩
  have h := F (row u p i)
  rw [show (row u p i).unpair.1 = i by simp [row]] at h
  constructor
  · rintro ⟨v,k,y,z⟩
    exact ⟨_,PathCodes.decode_path ((h v k).mp y),PathCodes.decode_palette z⟩
  rintro ⟨f,g,k⟩
  have t := PathCodes.mark_valid g
  exact ⟨_,t.2.1,(h _ t.2.1).mpr t,PathCodes.mark_palette k⟩

include F pr hd hr geom in
/-- Every design, with its own explicitly specified code, works for
every program index, dimension and oracle, including empty classes. -/
theorem correct (i : ℕ) :
    ((∃ g, Branch (allowedAt i) g) → Geometry (code u p i)) ∧
    (∀ d, Ordinary d (code u p i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
    (∀ d, NeuralCode.Effective d (code u p i) ↔
      3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt i)) ∧
    ∀ Y d, WithOracle Y d (code u p i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  have v (Y : ℕ → ℕ) (d) :
      WithOracle Y d (code u p i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) :=
    oracle_iff.trans (((read u p F pr hd hr geom i).2 (supply Y) d).trans (and_congr_right fun _ => branch_oracle))
  have r (d) : Ordinary d (code u p i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g := by
    constructor
    · intro j
      obtain ⟨Y,w⟩ := some_oracle
      obtain ⟨m,g,t,_⟩ := (v Y d).mp (oracle_threshold.mpr w d _ j)
      exact ⟨m,g,t⟩
    rintro ⟨m,g,t⟩
    let Y := fun n => (g n).toNat
    exact (oracle_iff.mp ((v Y d).mpr ⟨m,g,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun e => geometry_of_rigid ?_ (read u p F pr hd hr geom i).1,r,
    fun d => zero_oracle.symm.trans (v _ d),v⟩
  rw [← ordinary_eq]
  exact (r 3).mpr ⟨le_rfl,e⟩

end

theorem uniform :
    ∃ H : ℕ → NeuralCode.Instance, Computable H ∧ ∀ i,
      ((∃ g, Branch (allowedAt i) g) → Geometry (H i)) ∧
      (∀ d, Ordinary d (H i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
      (∀ d, NeuralCode.Effective d (H i) ↔
        3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt i)) ∧
      ∀ Y d, WithOracle Y d (H i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  obtain ⟨U,v⟩ := PathCodes.Indexed.family forbidden_re
  obtain ⟨u⟩ := device (PathCodes.Indexed.tests U)
  have h : ∀ j, 0 < u.k j := fun j => (Tape.prime j.val).pos
  obtain ⟨s,S,pr⟩ := prepare (axes u (fresh u.k)) (separate h).all
  obtain ⟨D,R,hd,hr,g⟩ := RationalSetup.chart (r := rules u.indexed)
    s S (mainSlot u) (fun _ => False)
  obtain ⟨p⟩ := ExteriorGeometry.compile_exterior (separate h) (bounds h) pr hd hr
    (mainSlot u) u.indexed
  let _ := Fintype.ofFinite (paint u)
  exact ⟨code u p,computable u p pr hd hr,correct u p v pr hd hr g⟩

end RelayReduction
end

#print axioms RelayReduction.computable
#print axioms RelayReduction.correct
#print axioms RelayReduction.uniform

