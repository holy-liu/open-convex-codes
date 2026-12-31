import ColumnBudget

/-! # Column bounds and base two with sublinear overhead -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
namespace Columns

variable {n m j d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}

theorem empty_size (cap : width d (Occurs p)) : size d 0 ∅ (Occurs p) := by
  intro M w
  exact ⟨cap M w,by simp⟩

theorem full_size (cap : width d (Occurs p)) :
    size d d Finset.univ (Occurs p) := by
  intro M w
  refine ⟨cap M w,?_⟩
  simpa using cap M w

theorem rough {o : 1 ≤ n} (u : m ≤ 39*n^3*2^d) :
    total n m (3^d*2) ≤ 836*n^4*3^d := by
  have l : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
  have f : 1 ≤ n^3 := Nat.one_le_pow _ _ o
  have g : guardCost n ≤ 5*n^2 := by unfold guardCost; nlinarith only [o]
  have a := u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) d))
  have y : 1+3^d*2 ≤ 3*3^d := by omega
  have k : charge n (guardCost n) (3^d*2) ≤ 15*n^3*3^d :=
    (Nat.mul_le_mul_left n (Nat.mul_le_mul g y)).trans (by exact le_of_eq (by ring))
  have r : 1 ≤ n^3*3^d := one_le_mul_of_one_le_of_one_le f l
  unfold total storage
  rw [show 836*n^4*3^d = n*(836*n^3*3^d) from by ring]
  apply Nat.mul_le_mul_left
  linarith only [r,a,k]

theorem free (cap : width d (Occurs p)) : both p (836*p.1^4*3^d) := by
  by_cases v : p.1 = 0
  · apply (Restore.universal p).mono
    simp [v]
  have o := Nat.one_le_iff_ne_zero.mpr v
  apply (Columns.result (full_size cap) (TraceCut.all_labels _)
    (m := need p.1 d) (.inr le_rfl) (j := 3^d*2) (.inl le_rfl)).mono
  exact rough (o := o) (max_marks o)

theorem free_base {r : ℕ} (cap : width d (Occurs p)) (k : 3^d ≤ 2^(p.1+r)) :
    both p (2^(p.1+(r+margin p.1))) := by
  apply (free cap).mono
  rw [←Nat.add_assoc,add_comm _ (margin _),pow_add]
  apply Nat.mul_le_mul _ k
  apply le_trans _ (Reach.charge p.1)
  by_cases h : p.1 = 0
  · simp [h]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr h) (by decide))

theorem free_limit {r : ℕ → ℕ} (v : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d : ℕ), width d (Occurs p) →
      3^d ≤ 2^(p.1+r p.1) → both p (2^(p.1+b p.1)) :=
  ⟨fun n => r n + margin n,v.add margin_small,fun _ _ a b => free_base a b⟩

variable {t : ℕ}

theorem trade {a : ℕ} (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (h : d ≤ a+t)
    (c : 3^d ≤ 3^t*2^a) (names : words p ≤ 2^a ∨ d = a) :
    both p (123000*p.1^10*2^(a+t+z)) := by
  let r := 39*p.1^3*2^a
  by_cases u : p.1 = 0
  · apply (Restore.universal p).mono
    simp [u]
  have o := Nat.one_le_iff_ne_zero.mpr u
  have e : 2^a ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have b : marks p ≤ r ∨ need p.1 d ≤ r := by
    rcases names with v|v
    · have f := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) p.1).trans
        (Nat.le_mul_of_pos_right (p.1^3) (by positivity : 0 < 2^a))
      left
      have k : 2^a ≤ p.1^3*2^a := Nat.le_mul_of_pos_left _ (by positivity)
      unfold marks r
      linarith only [v,f,k]
    exact .inr (v.symm ▸ max_marks (a := a) o)
  apply (Columns.result cap me b (j := each d z r t) (.inr ⟨t,c.trans (Nat.mul_le_mul_left _ e),le_rfl⟩)).mono
  exact Reach.simplify (m := r) (z := z) (t := t) (a := a) l h le_rfl

theorem discount (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (k : ℕ) (b : 3^k ≤ 2^d) :
    both p (123000*p.1^10*2^(d+(d-k)+z)) := by
  apply Columns.trade cap me l (Nat.le_add_right _ _) _ (.inr rfl)
  apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show d ≤ d-k+k by omega)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ b

theorem rate (cap : size d z E (Occurs p)) (me : meets E (Occurs p)) (l : d ≤ p.1) :
    both p (123000*p.1^10*2^(d+(d-Nat.log 3 (2^d))+z)) :=
  Columns.discount cap me l _ (Nat.pow_log_le_self 3 (by positivity))

theorem local_rate (cap : width d (Occurs p)) (me : localMeet (Occurs p)) (l : d ≤ p.1) :
    both p (123000*p.1^10*2^(d+(d-Nat.log 3 (2^d)))) := by
  have t : size d 0 ∅ (Occurs p) :=
    empty_size cap
  exact rate t (from_local me _) l


theorem ratio {r : ℕ} (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (g : 204*d+149*z ≤ 149*(p.1+r)) :
    both p (2^(p.1+(r+margin p.1))) := by
  have e : ((3:ℕ)^(94*d/149))^149 ≤ ((2:ℕ)^d)^149 := by
    rw [←pow_mul,←pow_mul,mul_comm d]
    apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show 94*d/149*149 ≤ 94*d by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : 3^(94*d/149) ≤ 2^d := by
    by_contra! t
    exact (Nat.pow_lt_pow_left t (by decide : (149:ℕ) ≠ 0)).not_ge e
  apply (Columns.discount cap me l _ b).mono
  apply (Nat.mul_le_mul_right _ (Reach.charge p.1)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ratio_73 (cap : width d (Occurs p)) (me : localMeet (Occurs p))
    (l : 100*d ≤ 73*p.1) : both p (2^(p.1+margin p.1)) := by
  have t : size d 0 ∅ (Occurs p) :=
    empty_size cap
  simpa only [zero_add] using Columns.ratio (r := 0) t (from_local me _) (by omega) (by omega)

theorem limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d z : ℕ) (E : Finset (Fin p.1)),
      size d z E (Occurs p) → meets E (Occurs p) → d ≤ p.1 →
      204*d + 149*z ≤ 149*(p.1+r p.1) → both p (2^(p.1+b p.1)) :=
  ⟨fun n => r n+margin n, w.add margin_small,fun _ _ _ _ a b c d => Columns.ratio a b c d⟩

theorem local_limit {r : ℕ → ℕ} (w : sublinear r) :
    ∃ b : ℕ → ℕ, sublinear b ∧ ∀ (p : Instance) (d : ℕ),
      width d (Occurs p) → localMeet (Occurs p) → d ≤ p.1 →
      204*d ≤ 149*(p.1+r p.1) → both p (2^(p.1+b p.1)) := by
  obtain ⟨b,l,k⟩ := Columns.limit w
  refine ⟨b,l,?_⟩
  intro p d cap me c g
  exact k p d 0 ∅ (empty_size cap)
    (from_local me _) c (by simpa using g)
end Columns
end

#print axioms Columns.empty_size
#print axioms Columns.full_size
#print axioms Columns.rough
#print axioms Columns.free
#print axioms Columns.free_base
#print axioms Columns.free_limit
#print axioms Columns.trade
#print axioms Columns.discount
#print axioms Columns.rate
#print axioms Columns.local_rate
#print axioms Columns.ratio
#print axioms Columns.ratio_73
#print axioms Columns.limit
#print axioms Columns.local_limit
