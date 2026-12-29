import LockedTiling
import Mathlib.Data.Nat.Factorization.Basic

/-! # Twenty specified prime axes and a separate multiplier -/
namespace PrefixMachine

def scale : Ax → ℕ
  | .inl false => 2
  | .inl true => 17
  | .inr (.inl i) => ![3,5,7,11,13,19,23,29,31,37,41,43,47,53] i
  | .inr (.inr j) => ![59,61,67,71] j

def q : ℕ := 73

theorem row_scale : scale row = 2 := rfl
theorem lock_scale : scale lock = 17 := rfl
theorem work_scale : scale (work 0) = 3 := rfl

set_option maxRecDepth 4096 in
theorem prime : ∀ i, Nat.Prime (scale i) := by decide

set_option maxRecDepth 4096 in
theorem unique : Function.Injective scale := by
  have h : ∀ i j, scale i = scale j → i = j := by decide
  exact fun {i j} => h i j

theorem small : ∀ i, scale i < q := by decide

def locate (m : ℕ) (i : Ax) := m.factorization (scale i)

theorem start_loc : locate 1 = 0 := by funext j; simp [locate]

theorem bump_loc (i : Ax) (m : ℕ) (g : 0 < m) :
    locate (scale i*m) = bump i (locate m) := by
  funext j
  simp only [locate,bump,Nat.factorization_mul (prime i).ne_zero g.ne',
    (prime i).factorization,Finsupp.add_apply,Finsupp.single_apply,unique.eq_iff]
  by_cases w : i = j
  · simp [w,add_comm]
  simp [w,Ne.symm w]

def address (x : Pos) := ∏ i, scale i ^ x i

theorem addr_zero : address 0 = 1 := by simp [address]

theorem addr_succ (i : Ax) (x : Pos) :
    address (bump i x) = scale i * address x := by
  have t (j : Ax) : scale j ^ bump i x j =
      (if i = j then scale i else 1) * scale j ^ x j := by
    by_cases h : i = j
    · subst j
      simp [pow_succ']
    simp [other_axis _ (Ne.symm h),h]
  simp only [address,t,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true]

theorem addr_pos (x : Pos) : 0 < address x := by
  refine coords (fun t => 0 < address t) (by rw [addr_zero]; decide) ?_ x
  intro i y h
  rw [addr_succ]
  exact Nat.mul_pos (prime i).pos h

theorem located (x : Pos) : locate (address x) = x := by
  apply coords (fun t => locate (address t) = t) _ _ x
  · rw [addr_zero,start_loc]
  intro i t a
  rw [addr_succ,bump_loc _ _ (addr_pos _),a]

theorem root_address (e : ℕ) : address (root e) = 2 ^ e := by
  induction e with
  | zero => exact addr_zero
  | succ e ih =>
    have s : root (e+1) = bump row (root e) := by
      funext j
      rcases j with (_|_)|a|a <;> rfl
    rw [s,addr_succ,row_scale,ih,pow_succ']

def anchor (e j l : ℕ) :=
  vector e l (fun i => if i = 0 then j else 0) 0

def track (e j l : ℕ) := 3^j * (17^l * 2^e)

theorem track_address (e j l : ℕ) : address (anchor e j l) = track e j l := by
  induction j with
  | zero =>
    rw [track,pow_zero,one_mul]
    induction l with
    | zero =>
      have f : anchor e 0 0 = root e := by
        funext i
        rcases i with (_|_)|k|k <;> simp [anchor,root,vector]
      rw [f,root_address,pow_zero,one_mul]
    | succ l ih =>
      have s : anchor e 0 (l+1) = bump lock (anchor e 0 l) := by
        funext i
        rcases i with (_|_)|k|k <;> rfl
      rw [s,addr_succ,lock_scale,ih,pow_succ',mul_assoc]
  | succ j ih =>
    have s : anchor e (j+1) l = bump (work 0) (anchor e j l) := by
      funext i
      rcases i with (_|_)|k|k
      · rfl
      · rfl
      · by_cases h : k = 0 <;> simp [anchor,vector,work,bump,h]
      · rfl
    rw [s,addr_succ,work_scale,ih,track,track,pow_succ',mul_assoc]

end PrefixMachine
#print axioms PrefixMachine.unique
#print axioms PrefixMachine.located
#print axioms PrefixMachine.track_address
