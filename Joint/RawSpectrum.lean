import RawReadout

/-! # End-to-end reduction to a list defined solely by finite incidence

The list definition has no test for the existence of infinite runs,
no validity gate and no fallback code. Only the proof of correctness
uses infinite boards.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open PositiveInfo NeuralCode RealizationDegrees RationalSetup ExactRequest
open PathCodes PathCodes.Indexed PairBoard TransferCE UniformCodes RelayBoard
open RealDec OracleLevel
open scoped Classical
noncomputable section
namespace RelayReduction

section
variable {U : Family} {q K : ℕ} (u : PairBoard.Device (PathCodes.Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : ExteriorGeometry.Bounds (axes u q) K}
  (p : Pipeline u h b s S D R) [Fintype (paint u)]
  (F : ∀ (e : ℕ) (x : PathCodes.Vector), x (PathCodes.idOf []) = 1 →
    ((U.Q e).Solves x ↔ PathCodes.chain (allowedAt e.unpair.1) x))
  (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
  (geom : freeChart u s S D R)

def rawCode (i : ℕ) : NeuralCode.Instance :=
  raw u p (row u p i)

include pr hd hr in
theorem raw_computable : Computable (rawCode u p) := by
  exact (raw_comp u p pr hd hr).comp (row_prim u p).to_comp

include F pr hd hr geom in
theorem raw_read (i : ℕ) : CurveSplit.Rigid (rawCode u p i) ∧
    ∀ A d, ModelIn A d (rawCode u p i) ↔ 3 ≤ d ∧ PathCodes.HasPath A (allowedAt i) := by
  obtain ⟨o,l⟩ := row_size u p i
  obtain ⟨r,b⟩ := raw_spectrum u p pr hd hr geom o l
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
theorem raw_correct (i : ℕ) :
    ((∃ g, Branch (allowedAt i) g) → Geometry (rawCode u p i)) ∧
    (∀ d, Ordinary d (rawCode u p i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
    (∀ d, NeuralCode.Effective d (rawCode u p i) ↔
      3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt i)) ∧
    ∀ Y d, WithOracle Y d (rawCode u p i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  have v (Y : ℕ → ℕ) (d) :
      WithOracle Y d (rawCode u p i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) :=
    oracle_iff.trans (((raw_read u p F pr hd hr geom i).2 (supply Y) d).trans (and_congr_right fun _ => branch_oracle))
  have r (d) : Ordinary d (rawCode u p i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g := by
    constructor
    · intro j
      obtain ⟨Y,w⟩ := some_oracle
      obtain ⟨m,g,t,_⟩ := (v Y d).mp (oracle_threshold.mpr w d _ j)
      exact ⟨m,g,t⟩
    rintro ⟨m,g,t⟩
    let Y := fun n => (g n).toNat
    exact (oracle_iff.mp ((v Y d).mpr ⟨m,g,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun e => geometry_of_rigid ?_ (raw_read u p F pr hd hr geom i).1,r,
    fun d => zero_oracle.symm.trans (v _ d),v⟩
  rw [← ordinary_eq]
  exact (r 3).mpr ⟨le_rfl,e⟩

end

theorem raw_uniform :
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
  obtain ⟨D,R,hd,hr,g⟩ := RationalSetup.chart (r := freeRules (Option u.J) (paint u))
    s S (mainSlot u) (fun _ => False)
  obtain ⟨p⟩ := ExteriorGeometry.compile_exterior (separate h) (bounds h) pr hd hr
    (mainSlot u) u.indexed
  let _ := Fintype.ofFinite (paint u)
  exact ⟨rawCode u p,raw_computable u p pr hd hr,raw_correct u p v pr hd hr g⟩

end RelayReduction
end

#print axioms RelayReduction.raw_computable
#print axioms RelayReduction.raw_correct
#print axioms RelayReduction.raw_uniform

