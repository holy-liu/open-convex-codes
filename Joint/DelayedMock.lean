import WordGuards

/-! # Total idle runs and the soundness of the delayed mock prefix -/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open UniformCodes LocalReadout LocalGuard
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Family} (u : Device (tests U)) {e : ℕ}

def grid (e : ℕ) (L : ℕ → ℕ → Letter) (m : ℕ) : u.T :=
  let x := point m
  (fun z => (u.p z).scan x,m = 1 ∨ lit e m,True,x 0 = 0,
    L (x 0) (x 1),L (x 0) (x 2))

theorem grid_step (e : ℕ) (L : ℕ → ℕ → Letter) (i : u.J) (m : ℕ) (hm : 1 ≤ m)
    (v : (tests U).ok (point m 0) (point m 1) (point m 2)
      (L (point m 0) (point m 1)) (L (point m 0) (point m 2)))
    (a : u.signal (grid u e L m) →
      (u.left (grid u e L m)).2.1 ∧ (i = u.col → (u.left (grid u e L m)).1 →
        u.signal (grid u e L (u.k i*m)))) :
    u.indexed.edge i (grid u e L m) (grid u e L (u.k i*m)) := by
  have s : point (u.k i * m) = bump i.val (point m) := point_mul _ _ hm
  refine ⟨⟨fun z => ⟨_,rfl,congrArg (u.p z).scan s⟩,?_,?_,?_,?_,?_,?_⟩,a⟩
  · exact fun _ b => (b.2 trivial).elim
  · rintro rfl
    simp [Device.mark,grid,s]
  · rintro rfl
    unfold tick at s
    simp [Device.mark,grid,s,tick,away (by decide : (0:ℕ) ≠ 2)]
  · rintro rfl
    unfold col at s
    simp only [live,right,grid,s,col,away (by decide : (0:ℕ) ≠ 1),away (by decide : (2:ℕ) ≠ 1)]
    exact fun _ => ⟨trivial,trivial⟩
  · rintro rfl
    unfold tick at s
    simp [live,left,grid,s,tick,away (by decide : (0:ℕ) ≠ 2),away (by decide : (1:ℕ) ≠ 2)]
  · intro _
    simp only [left,right,grid,Probe.exactBit,conflict,not_not]
    exact v

def idle : Run u.k u.indexed where
  val := UniformCodes.cells u 0 (rest U).val
  init := by simp [Device.indexed,Device.law,UniformCodes.cells,Device.seed,Device.mark]
  next i m hm := by
    apply grid_step u 0 (rows (rest U).val) i m hm (valid_line ((rest U).property.1 _) _ _)
    change ((m = 1 ∨ lit 0 m) ∧ point m 0 ≠ 0) → _
    rintro ⟨rfl|b,v⟩
    · simp at v
    exact (v b.1).elim

theorem dummy_safe {m : ℕ} (b : m ≤ budget (Indexed.radius e)) :
    (tests U).ok (point m 0) (point m 1) (point m 2)
      (dummy (rest U) e (point m 0) (point m 1)) (dummy (rest U) e (point m 0) (point m 2)) := by
  unfold dummy
  by_cases l : point m 0 = e
  · rw [l,if_pos rfl,if_pos rfl]
    have s := (low_val m 1).trans b
    have t := (low_val m 2).trans b
    refine ⟨fun h => by rw [h],Iff.rfl,?_,?_⟩
    · intro _ h
      unfold delay at h
      omega
    intro p
    unfold delay at p
    omega
  rw [if_neg l,if_neg l]
  exact valid_line ((rest U).property.1 _) _ _

theorem mock_lit (p : 0 < e) (m : ℕ) : u.signal (mock u (rest U) e m) ↔ lit e m :=
  seed_eq u (Z := (rest U).val) p

theorem mock_segment (p : 0 < e) :
    Segment u.k u.indexed 0 e (budget (Indexed.radius e)) (mock u (rest U) e) := by
  refine ⟨by simp [Device.indexed,Device.law,mock,Device.seed,Device.mark],?_,?_⟩
  · refine ⟨trivial,(mock_lit u p _).mpr ?_⟩
    change lit e (factor 0 ^ e)
    simp [lit,point_pow,Kit.index,Kit.rootAt]
  intro i m hm bound
  have b := (Nat.le_mul_of_pos_left m (prime i.val).pos).trans bound
  apply grid_step u e (dummy (rest U) e) i m hm (dummy_safe (U := U) b)
  have s : point (u.k i * m) = bump i.val (point m) := point_mul _ _ hm
  change u.signal (mock u (rest U) e m) → _ ∧ (i = u.col → _ →
    u.signal (mock u (rest U) e (u.k i*m)))
  rw [mock_lit u p]
  rintro ⟨g,t,h⟩
  have w : u.left (grid u e (dummy (rest U) e) m) =
      (point m 1 < e,point m 1 ≤ e,blankR) := by simp [left,grid,dummy,g]
  rw [w]
  refine ⟨t,?_⟩
  rintro rfl l
  rw [mock_lit u p,lit,s]
  simp only [col,here,away (by decide : (0:ℕ) ≠ 1)]
  exact ⟨g,l,by rw [Kit.idxJ,← h]; rfl⟩

end RelayReduction
end
#print axioms RelayReduction.idle
#print axioms RelayReduction.mock_segment
