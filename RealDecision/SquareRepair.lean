import SquareRecords

/-! # Modifying a solution while preserving a bounded number of records

Only three coordinate indices per observed record are protected.
A single unused index suffices for all variables and all equations.
-/
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace System
variable (Q : System) {m : ℕ}

def hub (m r : ℕ) := r + m*r

theorem hub_mod {r : ℕ} (h : r < m) : hub m r % m = r := by
  simp [hub,Nat.mod_eq_of_lt h]

theorem hub_lt {r : ℕ} (h : r < m) : hub m r < m*m := by
  have p := Nat.zero_lt_of_lt h
  rw [← Nat.div_lt_iff_lt_mul p]
  simp [hub,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt h,h]

def avoid (m : ℕ) (S : Finset ℕ) :=
  let T := S.image (fun n => (index n).2.1)
  T ∪ T.image (· % m) ∪ T.image (· / m)

theorem spare (S : Finset ℕ) (h : 3*S.card < m) :
    ∃ r < m, ∀ n ∈ S,
      let t := (index n).2.1
      t ≠ r ∧ t%m ≠ r ∧ t/m ≠ r := by
  let T := S.image (fun n => (index n).2.1)
  have c : (avoid m S).card ≤ 3*S.card := by
    have a : T.card ≤ S.card := card_image_le
    have b : (T.image (· % m)).card ≤ T.card := card_image_le
    have d : (T.image (· / m)).card ≤ T.card := card_image_le
    change (T ∪ T.image (· % m) ∪ T.image (· / m)).card ≤ _
    exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans
      (by omega))
  obtain ⟨r,g,k⟩ := exists_mem_notMem_of_card_lt_card
    (show (avoid m S).card < (range m).card by simpa using c.trans_lt h)
  refine ⟨r,mem_range.mp g,fun n hn => ?_⟩
  have t : (index n).2.1 ∈ T := mem_image_of_mem _ hn
  exact ⟨fun e => k (mem_union_left _ (mem_union_left _ (e ▸ t))),
    fun e => k (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,t,e⟩))),
    fun e => k (mem_union_right _ (mem_image.mpr ⟨_,t,e⟩))⟩

def trim {α : Type} [Zero α] (s : Finset ℕ) (X : ℕ → α) :=
  fun e => if e ∈ s then X e else 0

def retained (E : Finset ℕ) :=
  E ∪ E.image Q.a ∪ E.image Q.b ∪ E.image Q.u ∪ E.image Q.v

def adjusted (m r : ℕ) (E : Finset ℕ) (x : Vector) (X : Shares) :=
  carriers m r x (trim (Q.retained E) X)

def repaired (m r : ℕ) (E : Finset ℕ) (x : Vector) (X : Shares) (H : Edges) :=
  Q.correct m (hub m r) (Q.adjusted m r E x X) (trim E H)

variable {E : Finset ℕ} {x : Vector} {X : Shares} {H : Edges} {r e t : ℕ}

theorem adjust_eq (a : e ∈ Q.retained E) (b : t ≠ r) :
    Q.adjusted m r E x X e t = X e t := by
  simp [adjusted,carriers,trim,a,b]

theorem weight_eq (a : e ∈ E) (b : t%m ≠ r) (c : t/m ≠ r) :
    Q.weight m (Q.adjusted m r E x X) e t = Q.weight m X e t := by
  have i : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t%m) = X n (t%m) :=
    fun n h => Q.adjust_eq h b
  have j : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t/m) = X n (t/m) :=
    fun n h => Q.adjust_eq h c
  unfold weight
  dsimp only
  rw [i _ (by simp [retained,mem_image_of_mem Q.a a]),j _ (by simp [retained,mem_image_of_mem Q.b a]),
    i _ (by simp [retained,mem_image_of_mem Q.u a]),i _ (by simp [retained,mem_image_of_mem Q.v a])]

theorem repair_eq (p : r < m) (h : Q.Balanced m X H) (a : e ∈ E) (ht : t < m*m)
    (b : t%m ≠ r) (c : t/m ≠ r) (l : ℕ) :
    Q.repaired m r E x X H e t l = H e t l ∧ Q.repaired m r E x X H e l t = H e l t := by
  have z : t ≠ hub m r := fun g => b (by rw [g,hub_mod p])
  have f : trim E H e = H e := if_pos a
  have u : accum (trim E H) e t (m*m) = accum H e t (m*m) := by
    simp only [accum,flow,f]
  simp only [repaired,correct,Q.weight_eq a b c,f,u,h e t ht,sub_self,ite_self,z,if_false,add_zero]
  trivial

theorem record_eq (p : r < m) (h : Q.Balanced m X H) (a : e ∈ E)
    (b : t%m ≠ r) (c : t/m ≠ r) (g : t ≠ r) (l : ℕ) :
    Q.record m (Q.adjusted m r E x X) (Q.repaired m r E x X H) e t l =
      Q.record m X H e t l := by
  by_cases ht : t < m*m
  · have u := Q.repair_eq (x := x) p h a ht b c
    have v (n : ℕ) : accum (Q.repaired m r E x X H) e t n = accum H e t n := by
      apply sum_congr rfl
      intro j _
      rw [flow,(u j).1,(u j).2]
      rfl
    have i : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t%m) = X n (t%m) :=
      fun n h => Q.adjust_eq h b
    have j : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t/m) = X n (t/m) :=
      fun n h => Q.adjust_eq h c
    unfold record
    rw [i _ (by simp [retained,mem_image_of_mem Q.a a]),
      j _ (by simp [retained,mem_image_of_mem Q.b a]),
      i _ (by simp [retained,mem_image_of_mem Q.u a]),
      i _ (by simp [retained,mem_image_of_mem Q.v a]),Q.adjust_eq (by simp [retained,a]) g,
      (u l).1,(u l).2,v,v]
  simp only [record,ht,false_and,if_false]

theorem repair (p : r < m) (E : Finset ℕ) (X : Shares) (H : Edges) (hx : Q.Solves x) :
    Q.Balanced m (Q.adjusted m r E x X) (Q.repaired m r E x X H) := by
  apply Q.corrected (Nat.zero_lt_of_lt p) (hub_lt p)
  simpa only [adjusted,carriers_total p] using hx

#print axioms spare
#print axioms record_eq
#print axioms repair
end System
end PathCodes
end
