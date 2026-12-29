import PrefixLanguage

/-! # Arithmetic forced by the finite tests -/
namespace PrefixMachine

abbrev Table := Tag → ℕ → ℕ → ℕ → ℕ → Bool

def book (e : ℕ) (T : Table) : View ℕ where
  tiny a b := decide (a = b ∧ b < 8)
  lt a b := decide (a < b)
  succ a b := decide (a+1 = b)
  row a := decide (a = e)
  rel := T

def binary (r f g : ℕ) := 4 * Nat.pair f g + r

namespace Forced
variable {e : ℕ} {T : Table} (h : (book e T).Sound)

include h
theorem sums (a b c d f : ℕ) : (book e T).sums a b c d f :=
  (h a b c d f 0 0 0 0 0 0 0 0 0).1

theorem add (a b : ℕ) : (book e T).A a b (a+b) := by
  induction b with
  | zero => exact (sums h a 0 0 0 0).1 (by simp [book])
  | succ b ih =>
    exact (sums h a b (a+b) (b+1) (a+b+1)).2.1 ih (by simp [book]) (by simp [book])

theorem mul (a b : ℕ) : (book e T).M a b (a*b) := by
  induction b with
  | zero =>
    rw [Nat.mul_zero]
    exact (sums h a 0 0 0 0).2.2.1 (by simp [book])
  | succ b ih =>
    rw [Nat.mul_succ]
    exact (sums h a b (a*b) (b+1) _).2.2.2.1 ih (by simp [book]) (add h _ _)

theorem pair (a b : ℕ) : (book e T).P a b (Nat.pair a b) := by
  rw [Nat.pair]
  split
  · next t =>
    exact (sums h a b (b*b) _ 0).2.2.2.2.1 (by simpa [book] using t)
      (mul h _ _) (add h _ _)
  next t =>
    exact (sums h a b (a*a) (a*a+a) _).2.2.2.2.2 (by simpa [book] using t)
      (mul h _ _) (add h _ _) (add h _ _)

theorem nodes (f g p q r a c : ℕ) : (book e T).nodes f g p q r a c :=
  (h f g p q r a c 0 0 0 0 0 0 0).2.1

theorem branches (f g a : ℕ) :
    ((book e T).tiny a 4 → (book e T).tri .both f g (binary a f g)) ∧
    ((book e T).tiny a 6 → (book e T).tri .compose f g (binary a f g)) ∧
    ((book e T).tiny a 5 → (book e T).tri .recurse f g (binary a f g)) := by
  let p := Nat.pair f g
  have z : binary a f g = (p+p)+(p+p)+a := by unfold binary p; omega
  rw [z]
  exact (nodes h f g p (p+p) _ a _).1 (pair h _ _) (add h _ _) (add h _ _) (add h _ _)

theorem both (f g : ℕ) : (book e T).tri .both f g (binary 4 f g) :=
  (branches h f g 4).1 (by simp [book])
theorem compose (f g : ℕ) : (book e T).tri .compose f g (binary 6 f g) :=
  (branches h f g 6).2.1 (by simp [book])
theorem recurse (f g : ℕ) : (book e T).tri .recurse f g (binary 5 f g) :=
  (branches h f g 5).2.2 (by simp [book])
theorem search (f : ℕ) : (book e T).tri .search f f (4*f+7) := by
  rw [show 4*f+7 = (f+f)+(f+f)+7 by omega]
  exact (nodes h f 0 0 (f+f) _ 7 _).2 (add h _ _) (add h _ _) (add h _ _) (by simp [book])

end Forced
end PrefixMachine
#print axioms PrefixMachine.Forced.pair
#print axioms PrefixMachine.Forced.branches
