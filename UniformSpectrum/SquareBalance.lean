import Mathlib

/-! # Encoding countable Boolean constraints by sums on a square grid

Only the size of the square changes. The number of values inspected in
one local test stays fixed. A distinguished coordinate can be used to
repair any finite collection of observations.
-/
open scoped Classical
noncomputable section
namespace PathCodes
open Finset

abbrev F := ZMod 2
abbrev Vector := ℕ → F
abbrev Shares := ℕ → ℕ → F
abbrev Edges := ℕ → ℕ → ℕ → F

structure System where
  a : ℕ → ℕ
  b : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  c : ℕ → ℕ
  pa : Primrec a
  pb : Primrec b
  pu : Primrec u
  pv : Primrec v
  pc : Primrec c

namespace System
variable (Q : System)

def bit (e : ℕ) : F := if Q.c e = 0 then 0 else 1

def Solves (x : Vector) :=
  ∀ e, x (Q.a e)*x (Q.b e) + (x (Q.u e)+x (Q.v e)+Q.bit e) = 0

def total (m : ℕ) (X : Shares) : Vector := fun n => ∑ i ∈ range m, X n i

def piece (i j : ℕ) (a b u v c : F) : F :=
  a*b + if j = 0 then u+v+(if i = 0 then c else 0) else 0

def weight (m : ℕ) (X : Shares) (e t : ℕ) : F :=
  let i := t%m
  let j := t/m
  piece i j (X (Q.a e) i) (X (Q.b e) j) (X (Q.u e) i) (X (Q.v e) i) (Q.bit e)

theorem square_sum {m : ℕ} (p : 0 < m) (f : ℕ → ℕ → F) :
    (∑ t ∈ range (m*m), f (t%m) (t/m)) = ∑ i ∈ range m, ∑ j ∈ range m, f i j := by
  rw [← sum_product (f := fun z : ℕ × ℕ => f z.1 z.2)]
  apply sum_bij' (fun t _ => (t%m,t/m)) (fun z _ => z.1 + m*z.2)
  · intro t h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (mem_range.mp h))⟩
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mp (by
      simp [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt h.1,h.2]))
  · exact fun t _ => Nat.mod_add_div _ _
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    simp [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt h.1,Nat.mod_eq_of_lt h.1]
  exact fun _ _ => rfl

theorem weight_sum {m : ℕ} (p : 0 < m) (X : Shares) (e : ℕ) :
    (∑ t ∈ range (m*m), Q.weight m X e t) =
      total m X (Q.a e)*total m X (Q.b e) +
        (total m X (Q.u e)+total m X (Q.v e)+Q.bit e) := by
  have h := square_sum p (fun i j =>
    piece i j (X (Q.a e) i) (X (Q.b e) j) (X (Q.u e) i) (X (Q.v e) i) (Q.bit e))
  rw [show (∑ t ∈ range (m*m), Q.weight m X e t) = _ from h]
  simp only [piece, sum_add_distrib, sum_ite_eq', mem_range,p,if_true,← mul_sum,← sum_mul,total]

variable {m : ℕ}

def flow (H : Edges) (e t z : ℕ) := H e t z - H e z t

def accum (H : Edges) (e t l : ℕ) : F := ∑ z ∈ range l, flow H e t z

def Balanced (m : ℕ) (X : Shares) (H : Edges) :=
  ∀ e t, t < m*m → accum H e t (m*m) = Q.weight m X e t

theorem conservative (H : Edges) (e B : ℕ) : ∑ t ∈ range B, accum H e t B = 0 := by
  simp only [accum,flow,sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_comm)

theorem solved (p : 0 < m) (X : Shares) (H : Edges) (h : Q.Balanced m X H) :
    Q.Solves (total m X) := by
  intro e
  rw [← Q.weight_sum p, ← conservative H e (m*m)]
  exact sum_congr rfl fun t b => (h e t (mem_range.mp b)).symm

/-- Send the discrepancy of each vertex to one designated vertex. -/
def correct (m r : ℕ) (X : Shares) (H : Edges) : Edges :=
  fun e t z => H e t z + if z = r then Q.weight m X e t - accum H e t (m*m) else 0

theorem corrected (p : 0 < m) {r : ℕ} (hr : r < m*m)
    {X : Shares} (H : Edges) (h : Q.Solves (total m X)) :
    Q.Balanced m X (Q.correct m r X H) := by
  intro e t _
  have u : ∑ z ∈ range (m*m), (Q.weight m X e z - accum H e z (m*m)) = 0 := by
    rw [sum_sub_distrib,conservative,Q.weight_sum p,h e,sub_zero]
  unfold accum flow correct
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hr)]
  have v : ∑ z ∈ range (m*m), (if t = r then Q.weight m X e z - accum H e z (m*m) else 0) = 0 := by
    by_cases b : t = r
    · simp only [b,if_true]; exact u
    simp [b]
  rw [v,accum]
  simp only [flow,sum_sub_distrib]
  abel

def carriers (m r : ℕ) (x : Vector) (X : Shares) : Shares :=
  fun n i => X n i + if i = r then x n - total m X n else 0

theorem carriers_total {r : ℕ} (hr : r < m) (x : Vector) (X : Shares) :
    total m (carriers m r x X) = x := by
  funext n
  simp only [total,carriers,sum_add_distrib,sum_ite_eq',mem_range,hr,if_true]
  abel

#print axioms solved
#print axioms corrected
#print axioms carriers_total
end System
end PathCodes
end
