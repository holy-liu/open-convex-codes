import Mathlib

/-! # Counting exposed knots simultaneously over all label subsets

At a nonprotected exposed point add a tied label whose graph goes lower
in the exposing direction. The added label is recoverable at the new
point. A single bit remembers the side from which we arrived.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type}

structure Family (I : Type) where
  l : I → ℝ
  r : I → ℝ
  f : I → ℝ → ℝ
  cv : ∀ i, ConvexOn ℝ (Icc (l i) (r i)) (f i)
  ct : ∀ i, ContinuousOn (f i) (Icc (l i) (r i))

def Family.dom (F : Family I) (i : I) := Icc (F.l i) (F.r i)
def Family.atK (F : Family I) (s : Finset ℝ) (i : I) (x : ℝ) :=
  x ∈ s ∧ x ∈ F.dom i

variable (F : Family I) (s : Finset ℝ)

def value (p : ℝ) (i : I) (x : ℝ) := F.f i x - p*x

def regular (p : ℝ) := ∀ i x j y, F.atK s i x → F.atK s j y → x ≠ y →
  value F p i x ≠ value F p j y

def Wins (A : Set I) (x p : ℝ) (i : I) :=
  i ∈ A ∧ F.atK s i x ∧ ∀ j ∈ A, ∀ y, F.atK s j y →
    value F p i x ≤ value F p j y

def exposed (A : Set I) (x : ℝ) :=
  ∃ p i, regular F s p ∧ Wins F s A x p i

def Pinned (D : Finset ℝ) :=
  ∀ (A : Set I) (x p : ℝ) (i : I), x ∉ D → regular F s p → Wins F s A x p i →
    ∃ j y, F.atK s j x ∧ F.f j x = F.f i x ∧ F.atK s j y ∧
      value F p j y < value F p j x

abbrev Paint (I : Type) := I → Option Bool
def used (b : Paint I) := {i | b i ≠ none}

def Origin (b : Paint I) (y : ℝ) (j : I) :=
  j ∈ used b ∧ F.atK s j y ∧ ∀ i ∈ used b, i ≠ j → F.atK s i y →
    F.f j y < F.f i y

def Link (a : Paint I) (x : ℝ) (b : Paint I) (y : ℝ) :=
  ∃ j p, Origin F s b y j ∧ a j = none ∧ b = Function.update a j (some (decide (x < y))) ∧
    (∃ i ∈ used a, F.atK s i x ∧ F.f i x = F.f j x) ∧
    F.atK s j x ∧ value F p j y < value F p j x ∧
    ∀ i ∈ used a, ∀ z, F.atK s i z → value F p j x ≤ value F p i z

end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type}

variable {F : Family I} {s : Finset ℝ} {x y z : ℝ} {a b c : Paint I}

theorem unique_origin {i j : I} (h : Origin F s b y i) (k : Origin F s b y j) : i = j := by
  by_contra! n
  exact (h.2.2 j k.1 n.symm k.2.1).not_gt (k.2.2 i h.1 n h.2.1)

theorem no_between {j : I} {p : ℝ} (hx : x ∈ F.dom j) (hy : y ∈ F.dom j)
    (e : value F p j y < value F p j x) (v : value F p j x ≤ value F p j z)
    (t : (x < z ∧ z < y) ∨ (y < z ∧ z < x)) : False := by
  have u := e.trans_le v
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · have g := (F.cv j).secant_mono_aux1 hx hy l r
    have m := mul_lt_mul_of_pos_left u (sub_pos.mpr l)
    have n := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr r.le)
    unfold value at m n
    linarith only [g,m,n]
  have g := (F.cv j).secant_mono_aux1 hy hx l r
  have m := mul_lt_mul_of_pos_left u (sub_pos.mpr r)
  have n := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr l.le)
  unfold value at m n
  linarith only [g,m,n]

theorem link_unique (h : Link F s a x b y) (k : Link F s c z b y) :
    a = c ∧ x = z := by
  obtain ⟨i,p,e,n,u,o,t,v,w⟩ := h
  obtain ⟨j,q,f,m,r,d,l,g,b'⟩ := k
  obtain rfl := unique_origin e f
  have A : a = c := by
    funext j
    by_cases hj : j = i
    · rw [hj,n,m]
    have a' := congrFun (u.symm.trans r) j
    simpa only [Function.update_of_ne hj] using a'
  subst c
  have B := congrFun (u.symm.trans r) i
  simp only [Function.update_self,Option.some.injEq,decide_eq_decide] at B
  refine ⟨rfl,?_⟩
  obtain ⟨i',e',t',v'⟩ := o
  obtain ⟨j',f',l',g'⟩ := d
  have E := w j' f' z l'
  have H := b' i' e' x t'
  have xy : x ≠ y := by rintro rfl; exact (lt_irrefl _ v)
  have zy : z ≠ y := by rintro rfl; exact (lt_irrefl _ g)
  have p' : value F p i x ≤ value F p i z := by simpa only [value,g'] using E
  have q' : value F q i z ≤ value F q i x := by simpa only [value,v'] using H
  by_contra neq
  rcases lt_or_gt_of_ne neq with a'|a'
  · by_cases j : z < y
    · exact no_between t.2 e.2.1.2 v p' (.inl ⟨a',j⟩)
    exact no_between l.2 e.2.1.2 g q' (.inr ⟨lt_of_le_of_ne
      (le_of_not_gt (mt B.mp j)) xy.symm,a'⟩)
  by_cases j : x < y
  · exact no_between l.2 e.2.1.2 g q' (.inl ⟨a',j⟩)
  exact no_between t.2 e.2.1.2 v p' (.inr ⟨lt_of_le_of_ne
    (le_of_not_gt (mt B.mpr j)) zy.symm,a'⟩)

end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type} [Fintype I]

variable {F : Family I} {s D : Finset ℝ}

omit [Fintype I] in
theorem link_exists (h : Pinned F s D) {a : Paint I} {x : ℝ} (k : x ∉ D)
    (t : exposed F s (used a) x) :
    ∃ b y, exposed F s (used b) y ∧ Link F s a x b y := by
  obtain ⟨p,i,u,r,w,m⟩ := t
  obtain ⟨j,z,e,d,g,o⟩ := h _ _ _ _ k u ⟨r,w,m⟩
  have v : value F p j x = value F p i x := by simp [value,d]
  have non : a j = none := by
    by_contra l
    exact o.not_ge (v.trans_le (m j l z g))
  obtain ⟨y,t,b⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (b z (Finset.mem_filter.mpr g)).trans_lt o
  let c := Function.update a j (some (decide (x < y)))
  have jc : j ∈ used c := by simp [used,c]
  have old {i' : I} (i'c : i' ∈ used c) (n : i' ≠ j) : i' ∈ used a := by
    simpa only [used,mem_ofPred,c,Function.update_of_ne n] using i'c
  have q : ∀ j' ∈ used a, ∀ z', F.atK s j' z' → value F p j x ≤ value F p j' z' :=
    fun i' a' y' g' => v.trans_le (m i' a' y' g')
  refine ⟨c,y,⟨p,j,u,jc,yt,?_⟩,j,p,⟨jc,yt,?_⟩,non,rfl,⟨i,r,w,d.symm⟩,e,l,q⟩
  · intro i' hi z' hz
    by_cases n : i' = j
    · subst i'
      exact b _ (Finset.mem_filter.mpr hz)
    exact l.le.trans (q _ (old hi n) _ hz)
  intro i' hi n hz
  exact (sub_lt_sub_iff_right _).mp (l.trans_le (q _ (old hi n) _ hz))

omit [Fintype I] in
theorem link_multiple {a b : Paint I} {x y : ℝ} (k : Link F s a x b y) :
    ∀ i, used b ≠ {i} := by
  obtain ⟨j,_,e,d,r,⟨u,v,_⟩,_⟩ := k
  have ne : u ≠ j := fun h => v (h.symm ▸ d)
  have m : u ∈ used b := by rw [r]; simpa [used,ne] using v
  intro i h
  have t := e.1
  rw [h] at t m
  exact ne ((mem_singleton_iff.mp m).trans (mem_singleton_iff.mp t).symm)

def nodes (F : Family I) (s : Finset ℝ) :=
  (Finset.univ ×ˢ s).filter fun a : Paint I × ℝ => exposed F s (used a.1) a.2

theorem mem_nodes {b : Paint I} {x : ℝ} : (b,x) ∈ nodes F s ↔ exposed F s (used b) x := by
  rw [nodes,Finset.mem_filter]
  exact ⟨And.right,fun k => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,by
    obtain ⟨_,_,_,_,u,_⟩ := k
    exact u.1⟩,k⟩⟩

end ExpSweep
end
#print axioms ExpSweep.link_unique
#print axioms ExpSweep.link_exists

open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
variable {I : Type} [Fintype I]

def corners (F : Family I) (s : Finset ℝ) := s.filter fun x => ∃ i, exposed F s {i} x

theorem count {F : Family I} {s D : Finset ℝ} (h : Pinned F s D) :
    (corners F s).card ≤ 3 ^ Fintype.card I * D.card := by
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
  calc
    _ ≤ ((M.filter solo).image Prod.snd).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp hx
      let c := fun j => if j = i then some false else none
      have v : used c = {i} := by ext j; simp [used,c]
      exact Finset.mem_image.mpr ⟨(c,x),Finset.mem_filter.mpr
        ⟨mem_nodes.mpr (by rw [v]; exact hi),i,v⟩,rfl⟩
    _ ≤ (M.filter solo).card := Finset.card_image_le
    _ ≤ (M.filter protectedAt).card := by omega
    _ ≤ ((Finset.univ : Finset (Paint I)) ×ˢ D).card := by
      apply Finset.card_le_card
      exact fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    _ = _ := by simp [Paint]
end ExpSweep
end
#print axioms ExpSweep.count
