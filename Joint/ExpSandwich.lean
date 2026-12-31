import ExpFinal
import ExpLower

/-! # An exponential obstruction for the open problem and a two-sided estimate -/
open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

def full (n : ℕ) : Instance := (n,(Finset.univ : Finset (Set (Fin n))).toList.map
  (fun A => ((Finset.univ.filter fun i : Fin n => i ∈ A).toList.map Fin.val)))

theorem all_words (n : ℕ) (A : Set (Fin n)) : Occurs (full n) A := by
  let f := fun (B : Set (Fin n)) => ((Finset.univ.filter fun i : Fin n => i ∈ B).toList.map Fin.val)
  refine ⟨f A,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A,by simp,rfl⟩),?_⟩
  ext i
  simp [f]
  exact ⟨fun ⟨a,b,c⟩ => (show a = i from Fin.ext c) ▸ b,fun h => ⟨i,h,rfl⟩⟩

def tag (A : Set (Fin n)) : ℝ := ((Fintype.equivFin _ A).val : ℝ)

theorem tag_inj : Function.Injective (@tag n) := by
  intro A B h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))

def fan (i : Fin n) (B : Set (Fin n)) : Wall :=
  if i ∈ B then blank else ⟨2*tag B,-1,(tag B)^2⟩

theorem witness (i : Fin n) (A : Set (Fin n)) :
    i ∈ A ↔ ∀ B, (fan i B).ok (tag A) ((tag A)^2) := by
  constructor
  · intro a B
    by_cases b : i ∈ B
    · rw [fan,if_pos b]
      exact blank_ok _ _
    have d : tag A ≠ tag B := fun t => b (tag_inj t ▸ a)
    rw [fan,if_neg b]
    change 2 * tag B * tag A + -1 * tag A ^ 2 < tag B ^ 2
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr d)]
  intro h
  by_contra a
  specialize h A
  rw [fan,if_neg a] at h
  change 2 * tag A * tag A + -1 * tag A ^ 2 < tag A ^ 2 at h
  linarith

theorem exists_full (n : ℕ) : Ordinary 2 (full n) := by
  let N := Fintype.card (Set (Fin n))
  let e : Set (Fin n) ≃ Fin N := Fintype.equivFin _
  let W : Walls n N := fun i j => fan i (e.symm j)
  have h : TableModel N (full n) := by
    refine ⟨params n N W,fun i => (geometry _ _ _).1,fun i => (geometry _ _ _).2,?_⟩
    intro A
    refine ⟨fun _ => ⟨pt (tag A) (tag A ^ 2),fun i => ?_⟩,fun _ => all_words n A⟩
    refine Iff.trans ?_ (decode_wall W i _).symm
    refine (witness i A).trans ⟨fun t j => t (e.symm j),?_⟩
    intro t B
    obtain ⟨j,rfl⟩ := e.symm.surjective B
    exact t j
  exact ordinary ⟨N,h⟩

theorem full_cost (h : TableModel k (full n)) :
    2^n ≤ (2*n*k+1)*(2*n+1) := by
  have r := cap h
  have a : ∀ i, Occurs (full n) i := all_words n
  simp only [a,Finset.filter_true,Finset.card_univ,Fintype.card_set,Fintype.card_fin] at r
  exact r
end ExpLower
end


open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

theorem poly_small (n : ℕ) (a : 32 ≤ n) : 9*n^2 ≤ 2^(n/2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m h _ =>
    rw [show (32+(m+2))/2 = (32+m)/2+1 by omega,pow_succ 2 ((32+m)/2)]
    apply le_trans _ (Nat.mul_le_mul_right 2 h)
    rw [show 9*(32+m)^2*2 = 9*(32+(m+2))^2 + (9*m^2 + 540*m + 8028) by ring]
    exact Nat.le_add_right _ _

theorem estimate (a : 32 ≤ n) (h : TableModel k (full n)) :
    2^n ≤ 9*n^2*k ∧ 2^(n/2) ≤ k := by
  have e := full_cost h
  have p := poly_small n a
  have z : 9*n^2 ≤ 2^n := p.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have t : 0 < k := by
    by_contra! l
    rw [show k = 0 by omega] at e
    nlinarith
  have b : 2^n ≤ 9*n^2*k := by
    calc
      _ ≤ (2*n*k+1)*(2*n+1) := e
      _ ≤ (3*n*k)*(3*n) := Nat.mul_le_mul (by nlinarith) (by omega)
      _ = _ := by ring
  refine ⟨b,Nat.le_of_mul_le_mul_left (c := 2^(n/2)) ?_ (by positivity)⟩
  calc
    _ = 2^(n/2+n/2) := (pow_add _ _ _).symm
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := b.trans (Nat.mul_le_mul_right k p)

def universal (n k : ℕ) : Prop :=
  ∀ p : Instance, p.1 = n → Ordinary 2 p → TableModel k p

theorem uniform (n : ℕ) : universal n (44*6^n) :=
  fun p a h => by subst n; exact (ExpSweep.single_exponential p).mp h

def optimum (n : ℕ) : ℕ := Nat.find (show ∃ k, universal n k from ⟨_,uniform n⟩)

theorem exponential_sandwich (n : ℕ) (a : 32 ≤ n) :
    2^n ≤ 9*n^2*optimum n ∧ 2^(n/2) ≤ optimum n ∧ optimum n ≤ 44*6^n := by
  have ex : ∃ k, universal n k := ⟨_,uniform n⟩
  have u : universal n (optimum n) := Nat.find_spec ex
  have g := estimate a (u (full n) rfl (exists_full n))
  exact ⟨g.1,g.2,Nat.find_min' ex (uniform n)⟩
end ExpLower
end
#print axioms ExpLower.exists_full
#print axioms ExpLower.full_cost
#print axioms ExpLower.exponential_sandwich
