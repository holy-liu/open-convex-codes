import TraceSend

/-! # Counting partial colorings over special positions -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {A B : Finset I}

theorem same_mass (h : alternatives F s D T E) :
    ((marked F s E).filter one).card ≤ ((marked F s E).filter (stopAt D T)).card := by
  let M := marked F s E
  by_cases empty : IsEmpty I
  · have z : M.filter one = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v e
      obtain ⟨k,_⟩ := (Finset.mem_filter.mp e).2
      exact empty.false k
    exact (Finset.card_eq_zero.mpr z).le.trans (Nat.zero_le _)
  have : Nonempty I := not_isEmpty_iff.mp empty
  have ex (v : Site I) : ∃ f : Bool → I, v ∈ M → ¬stopAt D T v →
      (∀ b c, f b = f c → f b ∉ E → b = c) ∧
        ∀ b, ∃ q : Message I, q.1 ∈ M ∧ ¬ one q.1 ∧ send F s E v (f b) b q := by
    by_cases r : v ∈ M ∧ ¬stopAt D T v
    · obtain ⟨f,i,k⟩ := offer h r.1 r.2
      exact ⟨f,fun _ _ => ⟨i,k⟩⟩
    exact ⟨fun _ => Classical.arbitrary I,fun k l => (r ⟨k,l⟩).elim⟩
  choose f hf using ex
  have chooseQ (v : Message I) : ∃ q : Message I, v.1 ∈ M → ¬stopAt D T v.1 →
      q.1 ∈ M ∧ ¬one q.1 ∧ send F s E v.1 (f v.1 v.2) v.2 q := by
    by_cases r : v.1 ∈ M ∧ ¬stopAt D T v.1
    · obtain ⟨q,j⟩ := (hf _ r.1 r.2).2 v.2
      exact ⟨q,fun _ _ => j⟩
    exact ⟨v,fun k l => (r ⟨k,l⟩).elim⟩
  choose g hg using chooseQ
  have le : ((M.filter (fun v => ¬stopAt D T v)) ×ˢ (Finset.univ : Finset Bool)).card ≤
      ((M.filter (fun v => ¬one v)) ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro v k
      obtain ⟨m,n⟩ := Finset.mem_filter.mp (Finset.mem_product.mp k).1
      obtain ⟨a,b,_⟩ := hg v m n
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a,b⟩,Finset.mem_univ _⟩
    intro v a w b eq
    obtain ⟨m,n⟩ := Finset.mem_filter.mp (Finset.mem_product.mp a).1
    obtain ⟨r,t⟩ := Finset.mem_filter.mp (Finset.mem_product.mp b).1
    have c := hg v m n
    rw [eq] at c
    have d := hg w r t
    obtain ⟨e,k,l⟩ := recover m r c.2.2 d.2.2
    by_cases z : f v.1 v.2 ∈ E
    · exact Prod.ext e (l z)
    rw [←e] at k
    exact Prod.ext e ((hf _ m n).1 _ _ k z)
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool] at le
  have a := Finset.card_filter_add_card_filter_not (s := M) (stopAt D T)
  have b := Finset.card_filter_add_card_filter_not (s := M) one
  change (M.filter one).card ≤ (M.filter (stopAt D T)).card
  apply Nat.le_of_add_le_add_right (b := ((M.filter (fun v => ¬ one v)).card))
  apply b.le.trans
  exact a.ge.trans (Nat.add_le_add_left (Nat.le_of_mul_le_mul_right le (by decide)) _)

theorem trace_count (h : alternatives F s D T E) :
    (corners F s).card ≤ ((special F s T).card + 2 ^ Fintype.card I * D.card) * 2^E.card := by
  have p : (corners F s).card ≤ ((marked F s E).filter one).card := by
    apply le_trans _ (Finset.card_image_le (s := (marked F s E).filter one)
      (f := fun q => q.1.2))
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_image.mpr ⟨(({i},x),∅),Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bare_iff.mpr (by simpa using t),
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,Finset.empty_subset _⟩,i,rfl⟩,rfl⟩
  apply p.trans
  apply (same_mass h).trans
  let A := (Finset.univ : Finset (Finset I)) ×ˢ D
  have z : (marked F s E).filter (stopAt D T) ⊆ (special F s T ∪ A) ×ˢ E.powerset := by
    intro v hv
    obtain ⟨q,t⟩ := Finset.mem_filter.mp hv
    obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp q).1
    refine Finset.mem_product.mpr ⟨?_,b⟩
    rcases t with t|t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,t⟩)
    exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,t⟩)
  apply (Finset.card_le_card z).trans
  rw [Finset.card_product,Finset.card_powerset]
  apply Nat.mul_le_mul_right
  apply (Finset.card_union_le ..).trans
  simp [A]

theorem priced (h : alternatives F s D T E) {k t m : ℕ} (r : T.card ≤ m)
    (d : D.card ≤ k) (c : 3 ^ Fintype.card I ≤ 3^t * m) :
    (corners F s).card ≤ Outlet.unitCost (Fintype.card I) k m t * 2^E.card := by
  apply (trace_count h).trans
  apply Nat.mul_le_mul_right
  unfold Outlet.unitCost
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ d)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^t)
  apply (markers h.1 T t).trans
  calc
    _ ≤ Fintype.card I * (Fintype.card I+1) *
        (m * (3^t * 2^t) + 2^t * (3 * ((Fintype.card I+1) *
          (3^t * m * k)))) := by gcongr
    _ = _ := by ring
end TraceCut
end

#print axioms TraceCut.same_mass
#print axioms TraceCut.trace_count
#print axioms TraceCut.priced
