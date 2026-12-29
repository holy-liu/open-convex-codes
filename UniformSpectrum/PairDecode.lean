import PairBoard

/-! # The two directions at a live grid layer agree on every record -/
open GridCode GridCode.Board GridCode.Tape GridCode.Tape.Effective
open Filter EffectiveBoard.Kit
open scoped Classical
noncomputable section
namespace PairBoard.Device
variable {L : Type} {C : Checks L} (u : Device C)

theorem coordinate (e j t : ℕ) : addr u.k (xyz e j t) = index e j t := by
  induction t with
  | zero =>
    induction j with
    | zero =>
      simp only [xyz,Finsupp.single_zero,add_zero,index,rootAt,pow_zero,one_mul]
      exact addr_pow u.k 0 e
    | succ j ih =>
      rw [show xyz e (j+1) 0 = bump u.col.val (xyz e j 0) by
        simp [xyz,bump,col,Finsupp.single_add,add_assoc],addr_step,ih,idxJ]
      rfl
  | succ t ih =>
    rw [show xyz e j (t+1) = bump u.tick.val (xyz e j t) by
      simp [xyz,bump,tick,Finsupp.single_add,add_assoc],addr_step,ih,idxT]
    rfl

variable (a : PartialRun u.k u.law)

theorem copied {A : Type} (r : Point → A) (p : u.T → A)
    (init : p (a.val 1) = r 0)
    (edge : ∀ i t z, u.law.edge i t z →
      ∃ x, p t = r x ∧ p z = r (bump i.val x))
    (sm : ∀ i ≥ u.d, ∀ x, r (bump i x) = r x) :
    Copy r (fun x => p (a.val (addr u.k x))) := by
  constructor
  · rw [addr_zero]; exact init
  intro i x
  by_cases h : i < u.d+3
  · let l : u.J := ⟨i,h⟩
    rw [addr_step u.k x l]
    exact edge l _ _ (a.next l _ (addr_reach _ _))
  obtain ⟨y,t,_⟩ := edge 0 _ _ (a.next 0 _ (addr_reach u.k x))
  exact ⟨y,t,by rw [addr_skip u.k x (by omega : u.d+3 ≤ i),sm i (by omega)]; exact t⟩

def atCell (e j t : ℕ) := a.val (index e j t)

theorem up (e j t : ℕ) :
    u.law.edge u.tick (u.atCell a e j t) (u.atCell a e j (t+1)) := by
  unfold atCell
  rw [idxT]
  exact a.next u.tick _ (by rw [← u.coordinate]; exact addr_reach _ _)

theorem across (e j t : ℕ) :
    u.law.edge u.col (u.atCell a e j t) (u.atCell a e (j+1) t) := by
  unfold atCell
  rw [idxJ]
  exact a.next u.col _ (by rw [← u.coordinate]; exact addr_reach _ _)

theorem track (w : L × L) :
    Copy (u.p w).scan (fun x => (a.val (addr u.k x)).1 w) :=
  u.copied a _ (fun t => t.1 w) (a.init.1 w) (fun _ _ _ h => h.1 w)
    (fun i d => u.sm i d w)

theorem permitted {e j t : ℕ} (h : u.live (u.atCell a e j t)) :
    C.ok e j t (u.left (u.atCell a e j t)) (u.right (u.atCell a e j t)) := by
  by_contra off
  let w := (u.left (u.atCell a e j t),u.right (u.atCell a e j t))
  have p := (u.p w).force _ (u.track a w) (xyz e j t)
  rw [u.coordinate] at p
  have bad : conflict C w.1 w.2 (xyz e j t) := by
    simpa [conflict,xyz,w] using off
  exact (u.up a e j t).2.2.2.2.2.2 h (p bad)

theorem activated (ev : ∀ᶠ m in atTop, Reach u.k m → ¬u.bad (a.val m)) :
    ∃ e, u.live (a.val (u.k 0 ^ e)) := by
  by_contra! fail
  have b (e) : u.bad (a.val (u.k 0 ^ e)) := by
    induction e with
    | zero => exact ⟨by rw [pow_zero]; exact a.init.2.1,fail _⟩
    | succ e ih =>
      refine ⟨?_,fail _⟩
      rw [pow_succ']
      exact (a.next 0 _ (by rw [← addr_pow]; exact addr_reach _ _)).2.1 rfl ih
  obtain ⟨N,v⟩ := eventually_atTop.mp ev
  have p : N ≤ u.k 0 ^ N := (Nat.lt_pow_self (prime 0).one_lt).le
  exact v _ p (by rw [← addr_pow]; exact addr_reach _ _) (b _)

theorem live_grid {e : ℕ} (s : u.live (a.val (u.k 0 ^ e))) :
    ∀ j t, u.live (u.atCell a e j t) := by
  intro j t
  induction t with
  | zero =>
    induction j with
    | zero =>
      rw [atCell,index,rootAt,pow_zero,pow_zero,one_mul,one_mul]
      exact s
    | succ j ih => exact ((u.across a e j 0).2.2.2.2.1 rfl ih).1
  | succ t ih => exact ((u.up a e j t).2.2.2.2.2.1 rfl ih).1

def readRow (e : ℕ) := fun j => u.left (u.atCell a e j 0)

theorem extract {e : ℕ} (s : u.live (a.val (u.k 0 ^ e))) :
    C.Valid e (u.readRow a e) := by
  have g := u.live_grid a s
  have left (j t) : u.left (u.atCell a e j t) = u.readRow a e j := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (((u.up a e j t).2.2.2.2.2.1 rfl (g _ _)).2).symm.trans ih
  have right (j t) : u.right (u.atCell a e j t) = u.right (u.atCell a e 0 t) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (((u.across a e j t).2.2.2.2.1 rfl (g _ _)).2).symm.trans ih
  intro j t
  have v := u.permitted a (g j t)
  have w := C.eq e t _ _ (u.permitted a (g t t))
  rwa [left,(right j t).trans (right t t).symm,← w,left] at v

#print axioms activated
#print axioms extract
end PairBoard.Device
end
