import SquareRecords

/-! # Recovering a solution from arbitrary valid records -/
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace System
variable (Q : System) {m : ℕ}

def readX (C : ℕ → Record) : Shares := fun e i => (C (addr e i 0)).raw
def readH (C : ℕ → Record) : Edges := fun e t l => (C (addr e t l)).forward

variable {Q} {C : ℕ → Record}
theorem Valid.row (h : Q.Valid m C) (e t l n : ℕ) :
    Q.link m e t l n (C (addr e t l)) (C n) := by
  simpa only [index_addr] using (h (addr e t l) n).2

theorem Valid.cumulative (h : Q.Valid m C) (e t : ℕ) (ht : t < m*m) :
    ∀ l ≤ m*m, (C (addr e t l)).curr = accum (readH C) e t l := by
  intro l
  induction l with
  | zero =>
    intro hl
    simpa [accum] using (h.row e t 0 0 ht hl).1 rfl
  | succ l ih =>
    intro hl
    have lo : l < m*m := hl
    have a n := h.row e t l n ht lo.le
    have r := (a (addr e l t)).2.2.1 lo rfl
    have v := (a (addr e t (l+1))).2.2.2.1 lo rfl
    rw [← v,(a 0).2.1 lo,r,ih lo.le]
    exact (sum_range_succ _ _).symm

theorem Valid.balanced (h : Q.Valid m C) : Q.Balanced m (readX C) (readH C) := by
  intro e t ht
  rw [← h.cumulative e t ht _ le_rfl]
  have a n := (h.row e t (m*m) n ht le_rfl).2.2.2.2
  rw [(a 0).1 rfl,(a _).2.1 rfl,(a _).2.2.1 rfl,(a _).2.2.2.1 rfl,(a _).2.2.2.2 rfl]
  rfl

theorem Valid.solves (h : Q.Valid m C) (p : 0 < m) : Q.Solves (total m (readX C)) :=
  Q.solved p _ _ h.balanced

#print axioms Valid.solves
end System
end PathCodes
end
