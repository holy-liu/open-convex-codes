import ExpFinal
import SweepSlices

/-! # A single exponential bound for the sum of all label budgets -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis
variable {I : Type} [Fintype I]

def alone (F : Family I) (i : I) : Family Unit :=
  ⟨fun _ => F.l i,fun _ => F.r i,fun _ => F.f i,fun _ => F.cv i,fun _ => F.ct i⟩

def own (F : Family I) (s : Finset ℝ) (i : I) := corners (alone F i) s

theorem lift_slope {F : Family I} {s : Finset ℝ} {i : I} {x : ℝ} (m : x ∈ own F s i) :
    exposed F s {i} x := by
  obtain ⟨_,_,p,_,reg,_,hx,h⟩ := Finset.mem_filter.mp m
  obtain ⟨q,r,g⟩ := perturb F s p
  refine ⟨q,i,r,rfl,hx,?_⟩
  intro j hj y hy
  have ji : j = i := hj
  subst j
  by_cases a : x = y
  · rw [a]
  exact (g i x i y hx.1 hy.1 ((h () rfl y hy).lt_of_ne (reg () x () y hx hy a))).le

def mark (i : I) (b : Bool) : Paint I := fun j => if j = i then some b else none

omit [Fintype I] in
theorem mark_used (i : I) (b : Bool) : used (mark i b) = {i} := by
  ext j
  simp [used,mark]

omit [Fintype I] in
theorem mark_inj {i j : I} {b c : Bool} (h : mark i b = mark j c) : i = j ∧ b = c := by
  have e := congrArg used h
  rw [mark_used,mark_used,singleton_eq_singleton_iff] at e
  subst j
  exact ⟨rfl,by simpa [mark] using congrFun h i⟩
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type} [Fintype I]

theorem count_sum {F : Family I} {s D : Finset ℝ} (h : Pinned F s D) :
    2 * (∑ i, (own F s i).card) ≤ 3 ^ Fintype.card I * D.card := by
  let M := nodes F s
  let protectedAt := fun p : Paint I × ℝ => p.2 ∈ D
  let solo := fun p : Paint I × ℝ => ∃ i, used p.1 = {i}
  have ex (p : Paint I × ℝ) : ∃ q : Paint I × ℝ,
      p ∈ M → ¬protectedAt p → q ∈ M ∧ Link F s p.1 p.2 q.1 q.2 := by
    by_cases b : p ∈ M ∧ ¬protectedAt p
    · obtain ⟨a,x,e,l⟩ := link_exists h b.2 (mem_nodes.mp b.1)
      exact ⟨(a,x),fun _ _ => ⟨mem_nodes.mpr e,l⟩⟩
    exact ⟨p,fun j k => (b ⟨j,k⟩).elim⟩
  choose f hf using ex
  have e : (M.filter (fun p => ¬protectedAt p)).card ≤
      (M.filter (fun p => ¬solo p)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p b
      obtain ⟨t,u⟩ := Finset.mem_filter.mp b
      obtain ⟨a,l⟩ := hf p t u
      exact Finset.mem_filter.mpr ⟨a,fun ⟨i,v⟩ => link_multiple l i v⟩
    intro p b q c v
    obtain ⟨t,u⟩ := Finset.mem_filter.mp b
    obtain ⟨w,z⟩ := Finset.mem_filter.mp c
    have l := (hf p t u).2
    rw [v] at l
    exact Prod.ext (link_unique l (hf q w z).2).1 (link_unique l (hf q w z).2).2
  have a := Finset.card_filter_add_card_filter_not (s := M) protectedAt
  have b := Finset.card_filter_add_card_filter_not (s := M) solo
  let U := (Finset.univ : Finset I).sigma (fun i => own F s i)
  let K := U ×ˢ (Finset.univ : Finset Bool)
  have z : K.card = 2 * (∑ i, (own F s i).card) := by
    simp [K,U,Finset.card_sigma,mul_comm]
  rw [←z]
  calc
    _ ≤ (M.filter solo).card := by
      apply Finset.card_le_card_of_injOn (fun p => (mark p.1.1 p.2,p.1.2))
      · rintro ⟨⟨i,x⟩,v⟩ t
        have o : x ∈ own F s i := (Finset.mem_sigma.mp (Finset.mem_product.mp t).1).2
        exact Finset.mem_filter.mpr
          ⟨mem_nodes.mpr (by rw [mark_used]; exact lift_slope o),i,mark_used i v⟩
      rintro ⟨⟨i,x⟩,v⟩ _ ⟨⟨j,y⟩,w⟩ _ e'
      obtain ⟨d,rfl⟩ := Prod.mk.inj e'
      obtain ⟨rfl,rfl⟩ := mark_inj d
      rfl
    _ ≤ (M.filter protectedAt).card := by omega
    _ ≤ ((Finset.univ : Finset (Paint I)) ×ˢ D).card := by
      apply Finset.card_le_card
      exact fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    _ = _ := by simp [Paint]
end ExpSweep
end
#print axioms ExpSweep.count_sum

open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

def mesh (F G : Family (Fin n)) (s : Finset ℝ) (i : Fin n) :=
  ({F.l i,F.r i} : Finset ℝ) ∪ own F s i ∪ own G s i

theorem mesh_cost {F G : Family (Fin n)} (f : Pinned F s D) (g : Pinned G s D) :
    (∑ i, (2 + 2 * (mesh F G s i).card)) ≤ 6*n + 2*3^n*D.card := by
  have a := count_sum f
  have b := count_sum g
  rw [Fintype.card_fin] at a b
  have k (i : Fin n) : 2 + 2 * (mesh F G s i).card ≤
      6 + 2 * (own F s i).card + 2 * (own G s i).card := by
    have p : ({F.l i,F.r i} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have m : (mesh F G s i).card ≤ 2 + (own F s i).card + (own G s i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right p _)) _)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => k i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  linarith only [a,b]

theorem per_label (P : Fin n → Strip) (T : Finset ℝ) (L : ∀ i, (P i).l ∈ T)
    (R : ∀ i, (P i).r ∈ T) (ts : T ⊆ s) (e : ∀ a b, Gap s a b → edge P T a b) :
    ∃ (Q : Fin n → Strip) (r : Fin n → Finset ℝ),
      (∑ i, (2 + 2 * (r i).card)) ≤ 6*n+2*3^n*(T.card+4*n^2) ∧
      (∀ x y i, polygon (r i) (Q i) x y → (P i).inside x y) ∧
      (∀ x ∈ T, ∀ y i, polygon (r i) (Q i) x y ↔ (P i).inside x y) ∧
      ∀ x y, ∃ z w, ∀ i, polygon (r i) (Q i) x y ↔ (P i).inside z w := by
  obtain ⟨d,ds,dc,a⟩ := protect P s
  let D := T ∪ d
  have td : T ⊆ D := Finset.subset_union_left
  have sub : D ⊆ s := Finset.union_subset ts ds
  have ed (i) : (P i).l ∈ D ∧ (P i).r ∈ D := ⟨td (L i),td (R i)⟩
  obtain ⟨u,f,m⟩ := greatest (F := botF P) ed s
  obtain ⟨v,g,k⟩ := greatest (F := topF P) ed s
  let Q := revise f g
  let r := mesh (change f) (change g) s
  have bound : (∑ i, (2 + 2 * (r i).card)) ≤ 6*n+2*3^n*(T.card+4*n^2) :=
    (mesh_cost (pin sub f m) (pin sub g k)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left dc _))) _)
  have compact (x y : ℝ) (i) : polygon (r i) (Q i) x y ↔ polygon s (Q i) x y := by
    have endpoints : ({(P i).l,(P i).r} : Finset ℝ) ⊆ s := by
      simp [Finset.insert_subset_iff,ts (L i),ts (R i)]
    have rs : r i ⊆ s := Finset.union_subset (Finset.union_subset endpoints
      (corners_sub _ _)) (corners_sub _ _)
    have l : (Q i).l ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have z : (Q i).r ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have b : corners (alone (change f) i) s ⊆ r i :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have c : corners (alone (change g) i) s ⊆ r i := Finset.subset_union_right
    exact and_congr_right fun t => and_congr
      (compress b rs () (Q i) rfl rfl l z t) (compress c rs () (Q i) rfl rfl l z t)
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  refine ⟨Q,r,bound,?_,?_,?_⟩
  · intro x y i h
    obtain ⟨w,l,j⟩ := inner Q ls us x y i ((compact x y i).mp h)
    have t : x ∈ Icc (P i).l (P i).r := ⟨w.1.le,w.2.le⟩
    exact ⟨w,(f.ge i x t).trans_lt l,j.trans_le (neg_le_neg (g.ge i x t))⟩
  · intro x h y i
    rw [compact,knot (s := Q i) (us i) (ts h)]
    apply and_congr_right
    intro z
    have t : x ∈ Icc (P i).l (P i).r := ⟨z.1.le,z.2.le⟩
    change u i x < y ∧ y < -v i x ↔ _
    rw [f.fix i x (td h) t,g.fix i x (td h) t]
    rfl
  intro x y
  obtain ⟨z,w,o⟩ := sound f g (a Finset.subset_union_right f g) (fun i => ts (L i))
    (fun i => ts (R i)) e x y
  exact ⟨z,w,fun i => (compact x y i).trans (o i)⟩
end ExpSweep
end


open RealDec PlaneField NeuralCode
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open PlaneCode SweepAxis

variable {p : Instance}

def words (p : Instance) := (Finset.univ.filter (Occurs p)).card

def sumBound (n m : ℕ) := 6*n+2*3^n*(m+n+n+4*n^2)

def facets (H : Finset Wall) : Set Pt :=
  {z | ∀ a ∈ H, a.ok (X z) (Y z)}

theorem encode (Q : Fin p.1 → Strip) (r : Fin p.1 → Finset ℝ) :
    ∃ H : Fin p.1 → Finset Wall, ∀ i,
      (H i).card ≤ 2 + 2 * (r i).card ∧ IsOpen (facets (H i)) ∧ Convex ℝ (facets (H i)) ∧
      ∀ z : Pt, z ∈ facets (H i) ↔ polygon (r i) (Q i) (X z) (Y z) := by
  let H := fun i => Finset.univ.image (wall (r i) (Q i))
  refine ⟨H,fun i => ?_⟩
  have a (z : Pt) : z ∈ facets (H i) ↔ polygon (r i) (Q i) (X z) (Y z) := by
    rw [←walls]
    exact ⟨fun h j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),by
      rintro h u hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact h j⟩
  obtain ⟨w,t⟩ := pack_walls Q (r i) le_rfl
  have eq : facets (H i) = patch (2+2*(r i).card) w i.val :=
    Set.ext fun z => (a z).trans (t i z).symm
  exact ⟨Finset.card_image_le.trans (by simp [Index]),eq.symm ▸ (geometry _ _ _).1,
    eq.symm ▸ (geometry _ _ _).2,a⟩

theorem contained {U : Fin p.1 → Set Pt} (h : Realizes p U)
    (c : ∀ i, IsCompact (closure (U i))) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, facets (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ sumBound p.1 (words p) := by
  choose P inside using fun i => describe (h.1 i) (c i) (h.2.1 i)
  obtain ⟨f,t⟩ := PlaneCode.representatives h
  let F := (Finset.univ.filter (Occurs p)).image (fun A => X (f A))
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let T := F ∪ L ∪ R
  have l (m) : (P m).l ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have g (m) : (P m).r ∈ T := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have card : T.card ≤ words p + p.1 + p.1 := by
    have m : F.card ≤ words p := Finset.card_image_le
    have n : L.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    have o : R.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add m n)) o)
  have witness (A) (o : Occurs p A) : X (f A) ∈ T := Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,o⟩)))
  obtain ⟨u,a⟩ := T.finite_toSet.bddBelow
  obtain ⟨v,b⟩ := T.finite_toSet.bddAbove
  have ne := witness ∅ ⟨[],by simp,by ext; simp⟩
  obtain ⟨s,q,_,e⟩ := subdivision P T u v ((a ne).trans (b ne))
    (fun _ z => ⟨a z,b z⟩)
  obtain ⟨Q,r,k,j,m,d⟩ := per_label P T l g q e
  obtain ⟨H,B⟩ := encode (p := p) Q r
  refine ⟨H,⟨fun i => (B i).2.1,fun i => (B i).2.2.1,?_⟩,?_,?_⟩
  · intro A
    constructor
    · intro o
      exact ⟨f A,fun i => (t A o i).trans ((inside i (f A)).trans
        (((B i).2.2.2 (f A)).trans (m _ (witness A o) _ i)).symm)⟩
    rintro ⟨z,hz⟩
    obtain ⟨x,y,O⟩ := d (X z) (Y z)
    exact (h.2.2 A).mpr ⟨pt x y,fun i => (hz i).trans (((B i).2.2.2 z).trans
      ((O i).trans (inside i (pt x y)).symm))⟩
  · exact fun i z hz => (inside i z).mpr (j _ _ i (((B i).2.2.2 z).mp hz))
  exact (Finset.sum_le_sum fun i _ => (B i).1).trans (k.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right card _)) _))
end ExpSweep
end


open RealDec PlaneField NeuralCode
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open PlaneCode SweepAxis

theorem total_cost (p : Instance) : sumBound p.1 (words p) ≤ 20*6^p.1 := by
  have a : words p ≤ 2^p.1 := (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_univ,Fintype.card_set,Fintype.card_fin])
  have b := polynomial_cost p.1
  have c : p.1 ≤ 6^p.1 := by
    have d (n : ℕ) : n ≤ 6^n := by
      induction n with
      | zero => decide
      | succ n h =>
        have o : 1 ≤ 6^n := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]
        omega
    exact d _
  unfold sumBound
  calc
    _ ≤ 6*6^p.1 + 2*3^p.1*(7*2^p.1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [show (6 : ℕ) = 3*2 from rfl,mul_pow]; ring

theorem total (p : Instance) (h : Ordinary 2 p) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ sumBound p.1 (words p) ∧
      (∑ i, (H i).card) ≤ 20*6^p.1 := by
  obtain ⟨U,g,c⟩ := clip h
  obtain ⟨H,w,t,b⟩ := contained g c
  exact ⟨H,w,fun i => (c i).of_isClosed_subset isClosed_closure (closure_mono (t i)),
    b,b.trans (total_cost p)⟩
end ExpSweep
end
#print axioms ExpSweep.per_label
#print axioms ExpSweep.contained
#print axioms ExpSweep.total_cost
#print axioms ExpSweep.total
