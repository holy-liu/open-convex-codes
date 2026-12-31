import OutletRoute

/-! # A bound on all the uncolored supports at the marked abscissas -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {x y p t : ℝ} {i j : I} {A : Finset I}

def weight (a : Paint I × ℝ) := (used a.1).toFinset.card

theorem rise {c e : Paint I} (l : Link F s c x e y) :
    weight (e,y) = weight (c,x) + 1 := by
  obtain ⟨j,p,o,n,r,_⟩ := l
  have z : used e = insert j (used c) := by
    ext k
    rw [r]
    by_cases a : k = j
    · simp [a,used]
    simp [a,used]
  change (used e).toFinset.card = (used c).toFinset.card + 1
  have h : (used e).toFinset = insert j (used c).toFinset := by
    ext k
    simp [z]
  rw [h,Finset.card_insert_of_notMem]
  exact fun q => (Set.mem_toFinset.mp q) n

/-- The colored-node estimate applies to all support sizes at once. -/
theorem volume (h : Pinned F s D) :
    (nodes F s).card ≤ (Fintype.card I + 1) * (3 ^ Fintype.card I * D.card) := by
  let M := nodes F s
  let P := fun a : Paint I × ℝ => a.2 ∈ D
  let U := M.filter fun a => ¬P a
  let R := M.filter P
  have e (a : Paint I × ℝ) : ∃ b : Paint I × ℝ, a ∈ U →
      b ∈ M ∧ Link F s a.1 a.2 b.1 b.2 := by
    by_cases k : a ∈ U
    · obtain ⟨m,n⟩ := Finset.mem_filter.mp k
      obtain ⟨c,y,q,l⟩ := link_exists h n (mem_nodes.mp m)
      exact ⟨(c,y),fun _ => ⟨mem_nodes.mpr q,l⟩⟩
    exact ⟨a,fun b => (k b).elim⟩
  choose f hf using e
  have inj : InjOn f ↑U := by
    intro a ha b hb eq
    have z := (hf a ha).2
    rw [eq] at z
    exact Prod.ext (link_unique z (hf _ hb).2).1 (link_unique z (hf _ hb).2).2
  have le : (∑ a ∈ U, weight a) + U.card ≤ ∑ a ∈ M, weight a := by
    calc
      _ = ∑ a ∈ U, (weight a + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ a ∈ U.image f, weight a := by
        rw [Finset.sum_image inj]
        exact Finset.sum_congr rfl fun a ha => (rise (hf _ ha).2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun a ha => (hf _ ha).1) (fun _ _ _ => Nat.zero_le _)
  have p : (∑ a ∈ R, weight a) + (∑ a ∈ U, weight a) = ∑ a ∈ M, weight a :=
    Finset.sum_filter_add_sum_filter_not M P weight
  have c : R.card + U.card = M.card := Finset.card_filter_add_card_filter_not P
  have w : (∑ a ∈ R, weight a) ≤ Fintype.card I * R.card :=
    (Finset.sum_le_sum fun a (_ : a ∈ R) => Finset.card_le_univ (used a.1).toFinset).trans
      (by simp [mul_comm])
  have z : R.card ≤ 3 ^ Fintype.card I * D.card := by
    have sub : R ⊆ (Finset.univ : Finset (Paint I)) ×ˢ D :=
      fun a k => Finset.mem_product.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp k).2⟩
    simpa [Paint,Fintype.card_fun,Fintype.card_option] using Finset.card_le_card sub
  apply le_trans _ (Nat.mul_le_mul_left (Fintype.card I+1) z)
  rw [Nat.add_mul,one_mul]
  change M.card ≤ _
  omega


def leftOK (F : Family I) (s : Finset ℝ) (x p : ℝ) (i : I) :=
  Finset.univ.filter fun j => ∀ y, F.atK s j y → y ≤ x →
    value F p i x ≤ value F p j y

def bunch (F : Family I) (s : Finset ℝ) (x : ℝ) (i : I) (b : ℕ) :=
  Finset.univ.filter fun A : Finset I => ∃ p, regular F s p ∧ Wins F s A x p i ∧
    (leftOK F s x p i).card = b

omit [Fintype I] in
theorem transport {q : ℝ} (h : value F p i x ≤ value F p j y)
    (t : 0 ≤ (q-p)*(x-y)) : value F q i x ≤ value F q j y := by
  unfold value at *
  linarith only [h,t]

theorem left_mono {q : ℝ} (h : p ≤ q) :
    leftOK F s x p i ⊆ leftOK F s x q i := by
  intro j k
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y u v => ?_⟩
  exact transport ((Finset.mem_filter.mp k).2 _ u v)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr v))

theorem mixed {B : Finset I} {q : ℝ} (w : Wins F s A x p i)
    (z : Wins F s B x q i) (h : p ≤ q)
    (e : (leftOK F s x p i).card = (leftOK F s x q i).card) :
    Wins F s (↑(A ∪ B) : Set I) x p i := by
  have eq := Finset.eq_of_subset_of_card_le (left_mono h) e.ge
  refine ⟨Finset.mem_union_left _ w.1,w.2.1,?_⟩
  intro j a y m
  rcases Finset.mem_union.mp a with l|r
  · exact w.2.2 _ l _ m
  rcases le_total y x with v|v
  · have t : j ∈ leftOK F s x q i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y n _ => z.2.2 _ r _ n⟩
    rw [←eq] at t
    exact (Finset.mem_filter.mp t).2 _ m v
  exact transport (z.2.2 _ r _ m) (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr h) (sub_nonpos.mpr v))

theorem unions {B : Finset I} {b : ℕ}
    (t : A ∈ bunch F s x i b) (r : B ∈ bunch F s x i b) :
    A ∪ B ∈ bunch F s x i b := by
  obtain ⟨_,p,j,w,u⟩ := Finset.mem_filter.mp t
  obtain ⟨_,q,k,z,v⟩ := Finset.mem_filter.mp r
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases le_total p q with e|e
  · exact ⟨p,j,mixed w z e (u.trans v.symm),u⟩
  rw [Finset.union_comm]
  exact ⟨q,k,mixed z w e (v.trans u.symm),v⟩

theorem biggest {b : ℕ} (h : (bunch F s x i b).Nonempty) :
    ∃ A ∈ bunch F s x i b, (bunch F s x i b).card ≤ 2^A.card := by
  obtain ⟨A,k,v⟩ := Finset.exists_max_image _ Finset.card h
  refine ⟨A,k,(Finset.card_le_card (t := A.powerset) ?_).trans (Finset.card_powerset _).le⟩
  intro B hb
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := A) (s₂ := B))
    (v _ (unions k hb))
  exact Finset.mem_powerset.mpr (eq.symm ▸ Finset.subset_union_right)



def coloredAt (F : Family I) (s : Finset ℝ) (x : ℝ) :=
  (nodes F s).filter (fun a => a.2 = x)

def coat (A : Finset I) (i : I) (c : A → Option Bool) : Paint I :=
  fun j => if j = i then some false else if h : j ∈ A then c ⟨j,h⟩ else none

theorem coats (u : regular F s p) (w : Wins F s A x p i) :
    3^A.card ≤ 3 * (coloredAt F s x).card := by
  let f := fun c : A → Option Bool => (c ⟨i,w.1⟩,coat A i c,x)
  have le : (Finset.univ : Finset (A → Option Bool)).card ≤
      ((Finset.univ : Finset (Option Bool)) ×ˢ coloredAt F s x).card := by
    apply Finset.card_le_card_of_injOn f
    · intro c _
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨mem_nodes.mpr ⟨p,i,u,?_,w.2.1,?_⟩,rfl⟩⟩
      · simp [used,coat]
      intro j h y hy
      apply w.2.2 j _ _ hy
      by_contra n
      have v : j ≠ i := fun g => n (g.symm ▸ w.1)
      change j ∉ A at n
      exact h (by simp [coat,v,n])
    intro a _ b _ eq
    obtain ⟨e,z⟩ := Prod.mk.inj eq
    funext ⟨j,h⟩
    by_cases n : j = i
    · subst j
      exact e
    have t : coat A i a j = coat A i b j := congrFun (Prod.mk.inj z).1 j
    simpa [coat,n,h] using t
  simpa [Fintype.card_fun,Fintype.card_option] using le

theorem scale (t a b v : ℕ) (u : a ≤ 2^b) (h : 3^b ≤ v) :
    3^t * a ≤ 3^t * 2^t + 2^t * v := by
  apply (Nat.mul_le_mul_left _ u).trans
  rcases le_total b t with e|e
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)).trans
      (Nat.le_add_right _ _)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  rw [pow_add,pow_add]
  calc
    _ ≤ 3^t * (2^t * 3^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))
    _ = _ := by ring

def here (F : Family I) (s : Finset ℝ) (x : ℝ) :=
  (bare F s).filter fun a => a.2 = x

theorem one_fiber (F : Family I) (s : Finset ℝ) (x : ℝ) (t : ℕ) :
    3^t * (here F s x).card ≤ Fintype.card I * (Fintype.card I + 1) *
      (3^t * 2^t + 2^t * (3 * (coloredAt F s x).card)) := by
  let K := (Finset.univ : Finset I) ×ˢ Finset.range (Fintype.card I + 1)
  let B := fun k : I × ℕ => bunch F s x k.1 k.2
  have le : (here F s x).card ≤ (K.biUnion B).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro ⟨V,y⟩ h
      obtain ⟨r,e⟩ := Finset.mem_filter.mp h
      change y = x at e
      subst y
      obtain ⟨p,i,u,w⟩ := bare_iff.mp r
      exact Finset.mem_biUnion.mpr ⟨(i,(leftOK F s x p i).card),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_univ _))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,u,w,rfl⟩⟩
    intro a p b q eq
    exact Prod.ext eq ((Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm)
  apply le_trans (Nat.mul_le_mul_left _ (le.trans Finset.card_biUnion_le))
  rw [Finset.mul_sum]
  have eq : Fintype.card I * (Fintype.card I + 1) = K.card := by simp [K]
  have sc (w : ℕ) : K.card * w = ∑ _ ∈ K, w := by simp
  rw [eq,sc]
  apply Finset.sum_le_sum
  intro k _
  rcases (B k).eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨A,a,b⟩ := biggest u
  obtain ⟨_,p,r,w,_⟩ := Finset.mem_filter.mp a
  exact scale t _ _ _ b (coats r w)


theorem markers (h : Pinned F s D) (T : Finset ℝ) (t : ℕ) :
    3^t * (special F s T).card ≤ Fintype.card I * (Fintype.card I + 1) *
      (T.card * (3^t * 2^t) + 2^t * (3 * ((Fintype.card I+1) *
        (3^Fintype.card I * D.card)))) := by
  have eq : (special F s T).card = ∑ x ∈ T, (here F s x).card :=
    (Finset.sum_card_fiberwise_eq_card_filter (bare F s) T Prod.snd).symm
  have z : (∑ x ∈ T, (coloredAt F s x).card) ≤ (Fintype.card I+1) *
        (3^Fintype.card I * D.card) := by
    unfold coloredAt
    rw [Finset.sum_card_fiberwise_eq_card_filter (nodes F s) T Prod.snd]
    exact (Finset.card_filter_le _ _).trans (volume h)
  rw [eq,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun x (_ : x ∈ T) => one_fiber F s x t)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum]
  gcongr

def poly (n k : ℕ) := n*(n+1)*(1+3*((n+1)*k))+k

theorem both_counts (h : branching F s D T) {k t m : ℕ} (r : T.card ≤ m)
    (d : D.card ≤ k) (c : 3 ^ Fintype.card I ≤ 3^t * m) :
    (corners F s).card ≤ Fintype.card I * (Fintype.card I + 1) *
      (1+3*((Fintype.card I+1)*k)) * (2^t * m) + 2 ^ Fintype.card I * k := by
  apply (cancel h).trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ d)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^t)
  apply (markers h.1 T t).trans
  calc
    _ ≤ Fintype.card I * (Fintype.card I+1) *
        (m * (3^t * 2^t) + 2^t * (3 * ((Fintype.card I+1) *
          (3^t * m * k)))) := by gcongr
    _ = _ := by ring

theorem main_count (h : branching F s D T) {k t : ℕ} (r : T.card ≤ 2 ^ Fintype.card I)
    (d : D.card ≤ k) (c : 3 ^ Fintype.card I ≤ 3^t * 2^Fintype.card I) :
    (corners F s).card ≤ poly (Fintype.card I) k * 2 ^ (Fintype.card I + t) := by
  apply (both_counts h r d c).trans
  unfold poly
  rw [add_mul _ k,pow_add, mul_comm (2 ^ t),mul_comm (2 ^ Fintype.card I) k]
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^t)))

end Outlet
end

#print axioms Outlet.volume
#print axioms Outlet.unions
#print axioms Outlet.biggest
#print axioms Outlet.coats
#print axioms Outlet.one_fiber
#print axioms Outlet.markers
#print axioms Outlet.both_counts
#print axioms Outlet.main_count
