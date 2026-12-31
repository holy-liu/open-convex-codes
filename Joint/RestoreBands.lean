import RestoreLines

/-! # Counting before restoring witnesses and recovering all cuts afterward -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def bands (q : Bool) (F G : Family I) (d : ℕ) :=
  ∀ x, (∀ i, x ∈ F.dom i → F.l i < x ∧ x < F.r i) →
    ∀ i, x ∈ F.dom i → Fintype.card (band q F G x i) ≤ d

theorem bands_from_depth {G : Family I} {q : Bool} {d : ℕ}
    (c : controlled q F G d) : bands q F G d := by
  intro x act i _
  have pc : Fintype.card (pool q F G x i) ≤ d :=
    c.bound x _ (fun j h => act j h.1.1) (pool_cut q F G x i)
  have sub : band q F G x i ⊆ pool q F G x i := by
    rintro j ⟨m,t⟩
    obtain ⟨l,r⟩ := act j m
    exact ⟨t.symm.subset ⟨m,c.hasSlices _ _ l r⟩,t.subset⟩
  exact (Fintype.card_le_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)).trans pc

theorem free_slab {A : Set I} {B : Four.Book I} (H : Group F s a b A) (h : Step F s D B) (i : I)
    (ia : i ∈ A) (gap : Gap D a b)
    (empty : ∀ W, ¬B.ok W) {d : ℕ} (card : Fintype.card A ≤ d) :
    (piece F s i a b).card ≤ 3^d := by
  let M := member F s A a b
  let protectedAt := fun p : Paint I × ℝ => haltAt F s D B p.1 p.2
  let solo := fun p : Paint I × ℝ => ∃ i, used p.1 = {i}
  have ex (p : Paint I × ℝ) : ∃ q : Paint I × ℝ,
      p ∈ M → ¬protectedAt p → q ∈ Ends F s A a b ∧ Link F s p.1 p.2 q.1 q.2 := by
    by_cases t : p ∈ M ∧ ¬protectedAt p
    · obtain ⟨q,e,l⟩ := descend H h t.2 t.1
      exact ⟨q,fun _ _ => ⟨e,l⟩⟩
    exact ⟨p,fun j k => (t ⟨j,k⟩).elim⟩
  choose f hf using ex
  have e : (M.filter (fun p => ¬protectedAt p)).card ≤
      ((M.filter (fun p => ¬solo p)) ∪ rim A a b).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p t
      obtain ⟨q,u⟩ := Finset.mem_filter.mp t
      obtain ⟨v,l⟩ := hf p q u
      rcases v with z|⟨w,n⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨z,fun ⟨i,v⟩ => link_multiple l i v⟩)
      exact Finset.mem_union_right _ (pack_rim n w)
    intro p b q c v
    obtain ⟨t,u⟩ := Finset.mem_filter.mp b
    obtain ⟨w,z⟩ := Finset.mem_filter.mp c
    have l := (hf p t u).2
    rw [v] at l
    exact Prod.ext (link_unique l (hf q w z).2).1 (link_unique l (hf q w z).2).2
  have sum1 := Finset.card_filter_add_card_filter_not (s := M) protectedAt
  have sum2 := Finset.card_filter_add_card_filter_not (s := M) solo
  have cost : (M.filter protectedAt).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨c,x⟩ p
    obtain ⟨q,k⟩ := Finset.mem_filter.mp p
    obtain ⟨_,(l : x ∈ Ioo a b),_⟩ := Finset.mem_filter.mp q
    rcases k with z|⟨W,w,_⟩
    · exact l.2.not_ge (gap.2.2.2 _ z l.1)
    exact empty W w
  have ends : (rim A a b).card ≤ 3^d*2 := by
    rw [rim,Finset.card_product]
    apply Nat.mul_le_mul
    · apply le_trans Finset.card_image_le
      simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) card
    exact (Finset.card_insert_le _ _).trans (by simp)
  have soloBound : (M.filter solo).card ≤ 3^d*2 := by
    have top := e.trans (Finset.card_union_le _ _)
    omega
  have double : (piece F s i a b).card * 2 ≤ (M.filter solo).card := by
    let K := piece F s i a b ×ˢ (Finset.univ : Finset Bool)
    have eq : K.card = (piece F s i a b).card * 2 := by simp [K]
    rw [←eq]
    apply Finset.card_le_card_of_injOn (fun p : ℝ × Bool => (mark i p.2,p.1))
    · rintro ⟨x,v⟩ t
      obtain ⟨o,l⟩ := Finset.mem_filter.mp (Finset.mem_product.mp t).1
      have O : Origin F s (mark i v) x i := by
        obtain ⟨_,j,_,r,z,_⟩ := lift_slope o
        have eq : j = i := r
        subst j
        unfold Origin
        rw [mark_used]
        exact ⟨rfl,z,fun _ k n => (n k).elim⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_nodes.mpr (by rw [mark_used]; exact lift_slope o),i,O⟩,l,
        by rw [mark_used]; exact singleton_subset_iff.mpr ia⟩,i,mark_used i v⟩
    rintro ⟨x,v⟩ _ ⟨y,w⟩ _ e
    exact Prod.ext (Prod.mk.inj e).2 (mark_inj (Prod.mk.inj e).1).2
  omega
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

variable {G : Family I} {q : Bool} {d : ℕ}

theorem primitive_piece (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s)
    (size : bands q F G d)
    (f : Allowed F s D u) (g : Allowed G s D v)
    (pin0 : Pinned (change f) s D)
    (gap : Gap D a b) (i : I) :
    (piece (change f) s i a b).card ≤ 3^d := by
  rcases (piece (change f) s i a b).eq_empty_or_nonempty with h|⟨x,w⟩
  · simp [h]
  obtain ⟨m,hx⟩ := Finset.mem_filter.mp w
  have k : F.atK s i x := own_at (F := change f) m
  have p : preserve q F G s u v := invariant same tr f g
  have act (j) (m : x ∈ F.dom j) : F.l j < x ∧ x < F.r j := by
    obtain ⟨l,r⟩ := spans ed gap hx m
    exact ⟨l.trans_lt hx.1,hx.2.trans_le r⟩
  let B : Four.Book I := ⟨fun _ => False,fun _ => 0,fun _ => 0⟩
  have step : Step (change f) s D B := by
    intro c x p j t _ u r
    exact pin0 (used c) x p j (fun m => t (.inl m)) u r
  exact free_slab (band_group same tr ed ds gap hx k.1 i f p) step i ⟨k.2,rfl⟩
    gap (fun _ t => t) (size x act i k.2)

theorem primitive_count (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s)
    (size : bands q F G d)
    (f : Allowed F s D u) (g : Allowed G s D v)
    (pin0 : Pinned (change f) s D) (i : I) :
    (own (change f) s i).card ≤ D.card * (1 + 3^d) := by
  refine (Finset.card_le_card (cover_knots (F := change f) (D := D) ed i)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply le_trans Finset.card_biUnion_le
  have cost (p : ℝ × ℝ) (k : p ∈ gaps D) :
      (piece (change f) s i p.1 p.2).card ≤ 3^d :=
    primitive_piece same tr ed ds size f g pin0 (Finset.mem_filter.mp k).2 i
  apply le_trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (gap_count D)
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def strictAt (F : Family I) (s T : Finset ℝ) (v : I → ℝ → ℝ) :=
  ∀ i j x, F.atK s i x → F.atK s j x → x ∈ T → F.f i x < F.f j x → v i x < v j x

theorem refine_one (ds : D ⊆ s) (ed : endsIn F D) (ts : T ⊆ s)
    (h : Allowed F s D u) :
    ∃ v, ∃ g : Allowed F s D v, strictAt F s T v ∧ ∀ i,
      (own (change g) s i).card ≤ 3 * (D.card + T.card + (own (change h) s i).card) := by
  obtain ⟨w,t⟩ := samples h T
  obtain ⟨v,g,k⟩ := extend_samples ds ed h t
  refine ⟨v,g,?_,?_⟩
  · intro i j x a b m d
    rw [k i x a,k j x b]
    exact t.strict _ _ _ a b m d
  intro i
  refine (Finset.card_le_card (corner_cover ds ed ts h t g k i)).trans
    ((enlarge_size _ _).trans (Nat.mul_le_mul_left _ ?_))
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)

omit [Fintype I] in
theorem strict_iff (h : Allowed F s D u) (t : strictAt F s T u)
    {i j : I} (hi : F.atK s i x) (hj : F.atK s j x) (k : x ∈ T) :
    F.f i x < F.f j x ↔ u i x < u j x :=
  ⟨t _ _ _ hi hj k,fun l => lt_of_not_ge fun v => l.not_ge (h.ord _ _ _ hj hi v)⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem tip_order (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (a : strictAt (botF P) s T u) (b : strictAt (topF P) s T v)
    (tr : encloses (botF P) (topF P) s D) (xt : x ∈ T) (xs : x ∈ s)
    (i : Tip n) (hi : x ∈ (botF P).dom i.1) (j : Tip n) (hj : x ∈ (botF P).dom j.1) :
    height P x i < height P x j ↔ height (revise f g) x i < height (revise f g) x j := by
  have si : (botF P).atK s i.1 x := ⟨xs,hi⟩
  have sj : (botF P).atK s j.1 x := ⟨xs,hj⟩
  have ti : (topF P).atK s i.1 x := ⟨xs,hi⟩
  have tj : (topF P).atK s j.1 x := ⟨xs,hj⟩
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  cases i' <;> cases j'
  · exact strict_iff f a si sj xt
  · have eq := invariant (q := true) (F := botF P) (G := topF P) (fun _ => rfl) tr f g i j x si sj
    change (P i).f x + (P j).g x < 0 ↔ u i x + v j x < 0 at eq
    change (P i).f x < -(P j).g x ↔ u i x < -v j x
    exact (show (P i).f x < -(P j).g x ↔ (P i).f x + (P j).g x < 0 by
      constructor <;> intro h <;> linarith only [h]).trans (eq.trans (by
        constructor <;> intro h <;> linarith only [h]))
  · have eq := invariant (q := false) (F := botF P) (G := topF P) (fun _ => rfl) tr f g j i x sj si
    change (P j).f x + (P i).g x ≤ 0 ↔ u j x + v i x ≤ 0 at eq
    change -(P i).g x < (P j).f x ↔ -v i x < u j x
    rw [←not_le,←not_le (a := u j x)]
    apply not_congr
    exact (show (P j).f x ≤ -(P i).g x ↔ (P j).f x + (P i).g x ≤ 0 by
      constructor <;> intro h <;> linarith only [h]).trans (eq.trans (by
        constructor <;> intro h <;> linarith only [h]))
  change -(P i).g x < -(P j).g x ↔ -v i x < -v j x
  rw [neg_lt_neg_iff,neg_lt_neg_iff]
  exact strict_iff g b tj ti xt
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

def keepsCuts (P Q : Fin n → Strip) (T : Finset ℝ) :=
  ∀ x ∈ T, ∀ y, ∃ z, ∀ i, ((P i).inside x y ↔ (Q i).inside x z) ∧
    (CompactSweep.inside (P i) x y ↔ CompactSweep.inside (Q i) x z)

theorem transfer (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (a : strictAt (botF P) s T u) (b : strictAt (topF P) s T v)
    (tr : encloses (botF P) (topF P) s D) (ts : T ⊆ s) :
    keepsCuts P (revise f g) T := by
  intro x k y
  let A := {i : Tip n | x ∈ (botF P).dom i.1}
  obtain ⟨z,w⟩ := transport A (height P x) (height (revise f g) x)
    (tip_order f g a b tr k (ts k)) y
  refine ⟨z,?_⟩
  intro i
  have cut (h : x ∈ (botF P).dom i) :
      ((P i).f x < y ↔ u i x < z) ∧ (y < -(P i).g x ↔ z < -v i x) ∧
      ((P i).f x ≤ y ↔ u i x ≤ z) ∧ ((P i).g x ≤ -y ↔ v i x ≤ -z) := by
    have lo := w (i,false) h
    have hi := w (i,true) h
    refine ⟨lo.1,hi.2,not_lt.symm.trans ((not_congr lo.2).trans not_lt),?_⟩
    have e : -(P i).g x < y ↔ -v i x < z := hi.1
    have eq : y ≤ -(P i).g x ↔ z ≤ -v i x :=
      not_lt.symm.trans ((not_congr e).trans not_lt)
    exact le_neg.trans (eq.trans le_neg.symm)
  constructor
  · apply and_congr_right
    intro o
    obtain ⟨lo,hi,_⟩ := cut ⟨o.1.le,o.2.le⟩
    exact and_congr lo hi
  apply and_congr_right
  intro o
  exact and_congr (cut o).2.2.1 (cut o).2.2.2
end Restore
end

#print axioms Restore.bands_from_depth
#print axioms Restore.free_slab
#print axioms Restore.primitive_count
#print axioms Restore.refine_one
#print axioms Restore.tip_order
#print axioms Restore.transfer
