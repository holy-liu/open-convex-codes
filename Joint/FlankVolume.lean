import FlankRoutes

/-! # Pricing support families over the exceptional sites -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}
variable {t' b K m M L u : ℕ} {δ : ℝ}

omit [Fintype I] in
/-- A selected label contributes 3 to the generating function.
An unselected one contributes 1 + α. -/
theorem all_subsets (g : Price E α β w) (d : 1 ≤ δ)
    (v : 3 ≤ (1 + α) * δ) (A : Finset I) :
    ∑ B ∈ A.powerset, mass w B ≤ (1+α)^A.card * δ^E.card := by
  have p := g.pos
  unfold mass
  rw [←Finset.prod_one_add]
  calc
    _ ≤ ∏ i ∈ A, ((1+α)*(if i ∈ E then δ else 1)) := by
      apply Finset.prod_le_prod
      · exact fun i _ => add_nonneg zero_le_one (p.le.trans (g.low i))
      intro i _
      by_cases h : i ∈ E
      · rw [g.paid _ h,if_pos h]
        linarith only [v]
      rw [g.free _ h,if_neg h,mul_one]
    _ = (1+α)^A.card * δ^(A ∩ E).card := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_ite_mem A E (fun _ => δ),
        Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d
      (Finset.card_le_card Finset.inter_subset_right)) (by positivity)

theorem cover (g : Price E α β w) (h : (bunch F s x i b).Nonempty) :
    ∃ A ∈ bunch F s x i b,
      ∑ B ∈ bunch F s x i b, mass w B ≤ ∑ B ∈ A.powerset, mass w B := by
  obtain ⟨A,k,v⟩ := Finset.exists_max_image _ Finset.card h
  refine ⟨A,k,Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => g.nn _)⟩
  intro B hb
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := A) (s₂ := B))
    (v _ (unions k hb))
  exact Finset.mem_powerset.mpr (eq.symm ▸ Finset.subset_union_right)

theorem scale {c a q : ℝ} (l : 1 ≤ c) (h : c ≤ 3) (v : 0 ≤ q)
    (f : a ≤ c^b * q) (r : c^t' * q ≤ M) (e : 3^b ≤ K) :
    (3:ℝ)^t' * a ≤ ↑(3^t' * M + M*K) := by
  have g : (0:ℝ) ≤ c := zero_le_one.trans l
  have p : (3:ℝ)^b ≤ K := by exact_mod_cast e
  push_cast
  apply (mul_le_mul_of_nonneg_left f (by positivity : (0:ℝ) ≤ 3^t')).trans
  rcases le_total b t' with j|j
  · have z := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l j) v).trans r
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 3^t')).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le j
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  calc
    _ = (c^t' * q) * (3^t' * c^n) := by rw [pow_add]; ring
    _ ≤ (M:ℝ) * (3:ℝ)^(t'+n) := by rw [pow_add]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)

theorem group_sum (g : Price E α β w) (d : 1 ≤ δ) (v : 3 ≤ (1 + α) * δ)
    (r : (1+α)^t' * δ^E.card ≤ M) (F : Family I) (s : Finset ℝ) (x : ℝ) (i : I) (b : ℕ) :
    (3:ℝ)^t' * ∑ B ∈ bunch F s x i b, mass w B ≤
      ↑(3^t' * M + M*(3*(coloredAt F s x).card)) := by
  rcases (bunch F s x i b).eq_empty_or_nonempty with h|h
  · simp [h]
    positivity
  obtain ⟨A,a,b⟩ := cover g h
  obtain ⟨_,p,u,w,_⟩ := Finset.mem_filter.mp a
  have z : 0 ≤ δ := zero_le_one.trans d
  exact Flank.scale (by linarith only [g.pos] : 1 ≤ 1 + α) (by linarith only [g.small])
    (pow_nonneg z _) (b.trans (all_subsets g d v A)) r (coats u w)
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}
variable {t' b K m M L u : ℕ} {δ : ℝ}

omit [Fintype I] in
theorem together {X : Type} (T : Finset X) (Z : X → Finset (Finset I))
    (g : Price E α β w) :
    ∑ a ∈ T.biUnion Z, mass w a ≤ ∑ j ∈ T, ∑ a ∈ Z j, mass w a := by
  let P := T.sigma (α := fun _ => Finset I) Z
  let f := fun a : (j : X) × (fun _ => Finset I) j => a.2
  have b : T.biUnion Z ⊆ P.image f := by
    intro a v
    obtain ⟨j,m,u⟩ := Finset.mem_biUnion.mp v
    exact Finset.mem_image.mpr ⟨⟨j,a⟩,Finset.mem_sigma.mpr ⟨m,u⟩,rfl⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg b (fun a _ _ => g.nn _)).trans
  rw [Finset.sum_sigma' (σ := fun _ => Finset I) T Z (fun _ => mass w)]
  exact Finset.sum_image_le_of_nonneg (fun _ _ => g.nn _)

theorem at_one (g : Price E α β w) (d : 1 ≤ δ) (v : 3 ≤ (1 + α) * δ)
    (r : (1+α)^t' * δ^E.card ≤ M) (F : Family I) (s : Finset ℝ) (x : ℝ) :
    (3:ℝ)^t' * ∑ a ∈ here F s x, amount w a ≤
      ↑(Fintype.card I * (Fintype.card I + 1) *
      (3^t' * M + M * (3 * (coloredAt F s x).card))) := by
  let K := (Finset.univ : Finset I) ×ˢ Finset.range (Fintype.card I + 1)
  let B := fun k : I × ℕ => bunch F s x k.1 k.2
  have b : (here F s x).image Prod.fst ⊆ K.biUnion B := by
    intro V h
    obtain ⟨⟨A,y⟩,q,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,e⟩ := Finset.mem_filter.mp q
    change y = x at e
    subst y
    obtain ⟨p,i,u,h⟩ := bare_iff.mp r
    exact Finset.mem_biUnion.mpr ⟨(i,(leftOK F s x p i).card),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_univ _))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,u,h,rfl⟩⟩
  have le : ∑ a ∈ here F s x, amount w a ≤ ∑ j ∈ K, ∑ a ∈ B j, mass w a := by
    apply le_trans _ (together K B g)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => g.nn _))
    rw [Finset.sum_image]
    · exact le_rfl
    intro a p b q eq
    exact Prod.ext eq ((Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm)
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 3^t')).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun j (_ : j ∈ K) => group_sum g d v r F s x j.1 j.2).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,
    show K.card = Fintype.card I * (Fintype.card I + 1) by simp [K]]
  exact le_rfl

theorem markers (h : Pinned F s D) (T : Finset ℝ)
    (g : Price E α β w) (d : 1 ≤ δ) (v : 3 ≤ (1 + α) * δ)
    (r : (1+α)^t' * δ^E.card ≤ M) :
    (3:ℝ)^t' * ∑ a ∈ special F s T, amount w a ≤
      ↑(Fintype.card I * (Fintype.card I + 1) *
        (T.card * (3^t' * M) + M * (3 * ((Fintype.card I+1) *
        (3^Fintype.card I * D.card))))) := by
  have eq : (∑ a ∈ special F s T, amount w a) = ∑ x ∈ T, ∑ a ∈ here F s x, amount w a :=
    (Finset.sum_fiberwise_eq_sum_filter (bare F s) T Prod.snd (amount w)).symm
  have z : (∑ x ∈ T, (coloredAt F s x).card) ≤ (Fintype.card I+1) *
        (3^Fintype.card I * D.card) := by
    unfold coloredAt
    rw [Finset.sum_card_fiberwise_eq_card_filter (nodes F s) T Prod.snd]
    exact (Finset.card_filter_le _ _).trans (volume h)
  rw [eq,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun x (_ : x ∈ T) => at_one g d v r F s x)
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum]
  gcongr
end Flank
end

#print axioms Flank.all_subsets
#print axioms Flank.cover
#print axioms Flank.scale
#print axioms Flank.group_sum
#print axioms Flank.together
#print axioms Flank.at_one
#print axioms Flank.markers
