import FlankPrice

/-! # Four messages and weighted cancellation -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}

def enough (F : Family I) (s : Finset ℝ) (E : Finset I) (w : I → ℝ) (a : Point I) :=
  ∃ M : Finset (Box I), (∀ b ∈ M, mails F s E a b) ∧ 2 * amount w a ≤ ∑ b ∈ M, fee w b

theorem Source.four (a : Source F s A x p i) (e : calm F s E x p i)
    (g : Price E α β w) (m : Landing F s x p i j y r)
    (b : Landing F s x p i k z (!r))
    (f : ¬eligible F s E x (F.f i x) j) (h : ¬eligible F s E x (F.f i x) k)
    (d : value F p j y < value F p k z) : enough F s E w (A,x) := by
  have nj := omitted a.win m.falls.to_escape
  have nk := omitted a.win b.falls.to_escape
  have v := (m.distinct b).1
  let u : Box I := ((insert j A,y),r)
  let t : Box I := ((insert k A,z),!r)
  let c : Box I := ((insert j (insert k A),y),r)
  have p₁ : mails F s E (A,x) u := a.send (.inl e) m
  have p₂ : mails F s E (A,x) t := a.send (.inl e) b
  have p₃ : mails F s E (A,x) c :=
    a.carry e m ⟨b.falls.1,b.falls.2.1⟩ (m.opposite b d) (fun w => (h w).elim)
  obtain ⟨l,p₄,l₄,s₁,s₂,s₃⟩ := a.fourth e g m b f h d
  have du : u ≠ t := by
    intro q
    have eq := Finset.ext_iff.mp (congrArg (fun a : Box I => a.1.1) q) j
    simp [u,t,v,nj] at eq
  have dc : u ≠ c := by
    intro q
    have eq := Finset.ext_iff.mp (congrArg (fun a : Box I => a.1.1) q) k
    simp [u,c,v.symm,nk] at eq
  have dt : t ≠ c := by
    intro q
    have eq := Finset.ext_iff.mp (congrArg (fun a : Box I => a.1.1) q) j
    simp [t,c,v,nj] at eq
  have lu : l ≠ u := fun q => s₁ (congrArg (fun a : Box I => a.1.1) q)
  have lt : l ≠ t := fun q => s₂ (congrArg (fun a : Box I => a.1.1) q)
  have lc : l ≠ c := fun q => s₃ (congrArg (fun a : Box I => a.1.1) q)
  refine ⟨{u,t,c,l},?_,?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  rw [Finset.sum_insert (by simp [du,dc,lu.symm]),Finset.sum_insert (by simp [dt,lt.symm]),
    Finset.sum_insert (by simp [lc.symm]),Finset.sum_singleton]
  have l₁ : α * mass w A ≤ fee w u := g.add nj
  have l₂ : α * mass w A ≤ fee w t := g.add nk
  have l₃ : α^2 * mass w A ≤ fee w c := g.two_add nj nk v
  change 2 * mass w A ≤ _
  linarith only [l₁,l₂,l₃,l₄,mul_le_mul_of_nonneg_right g.total (g.nn A)]

theorem routes (paths : two F s D R E) (g : Price E α β w)
    (a : valid F s A x) (d : x ∉ D) (u : x ∉ R) : enough F s E w (A,x) := by
  obtain ⟨p,i,o,t,q⟩ := a
  have src : Source F s A x p i := ⟨o,t,q⟩
  by_cases e : ∃ j ∈ E, escape F s x p i j
  · obtain ⟨j,m,h⟩ := e
    obtain ⟨r,z⟩ : ∃ r, dip F s x p i j r := by
      rcases Flank.split h with z|z
      · exact ⟨false,z⟩
      exact ⟨true,z⟩
    obtain ⟨y,b⟩ := z.land
    refine ⟨{((insert j A,y),r)},?_,?_⟩
    · intro z v
      rw [Finset.mem_singleton.mp v]
      exact src.send (.inr m) b
    rw [Finset.sum_singleton]
    exact (g.selected (omitted t h) m).ge
  obtain ⟨j,a,f⟩ := extremes paths d u o t e false
  obtain ⟨k,b,h⟩ := extremes paths d u o t e true
  obtain ⟨y,v⟩ := a.land
  obtain ⟨z,l⟩ := b.land
  rcases v.either l o with r|r
  · exact src.four e g v l f h r
  exact src.four e g l v h f r
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}

/-- The sum of the weights of the ordinary sources is at most the sum of
the weights of all nonsingletons. Incoming messages have a side bit. -/
theorem compare (paths : two F s D R E) (g : Price E α β w) :
    ∑ a ∈ (graph F s).filter (fun a => a.2 ∉ D ∪ R), amount w a ≤
      ∑ a ∈ (graph F s).filter (fun a => ¬single a), amount w a := by
  let U := (graph F s).filter (fun a => a.2 ∉ D ∪ R)
  let V := (graph F s).filter (fun a => ¬single a)
  let W := V ×ˢ (Finset.univ : Finset Bool)
  have b (a : Point I) : ∃ M : Finset (Box I), a ∈ U →
      (∀ b ∈ M, mails F s E a b) ∧ 2 * amount w a ≤ ∑ b ∈ M, fee w b := by
    by_cases q : a ∈ U
    · obtain ⟨v,h⟩ := Finset.mem_filter.mp q
      obtain ⟨M,m⟩ := routes paths g (graph_iff.mp v)
        (fun n => h (Finset.mem_union_left _ n)) (fun n => h (Finset.mem_union_right _ n))
      exact ⟨M, fun _ => m⟩
    exact ⟨∅,fun n => (q n).elim⟩
  choose f hf using b
  have sub : U.biUnion f ⊆ W := by
    intro z n
    obtain ⟨a,m,o⟩ := Finset.mem_biUnion.mp n
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ((hf _ m).1 _ o).large,Finset.mem_univ _⟩
  have dj : (↑U : Set (Point I)).PairwiseDisjoint f := by
    intro a ha b hb n
    exact Finset.disjoint_left.mpr fun z x y =>
      n (((hf a ha).1 _ x).unique ((hf b hb).1 _ y))
  have l : 2 * ∑ a ∈ U, amount w a ≤ 2 * ∑ a ∈ V, amount w a := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (fun a m => (hf a m).2)).trans
    rw [←Finset.sum_biUnion dj]
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => g.nn _)).trans
    rw [Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    simp [amount,two_mul]
  exact le_of_mul_le_mul_left l (by norm_num)

theorem singletons (g : Price E α β w) (F : Family I) (s : Finset ℝ) :
    ((corners F s).card : ℝ) ≤
      2 * ∑ a ∈ (graph F s).filter single, amount w a := by
  let V := (graph F s).filter single
  have v : corners F s ⊆ V.image Prod.snd := by
    intro x m
    obtain ⟨_,i,p,j,o,e,l,b⟩ := Finset.mem_filter.mp m
    have eq : j = i := e
    subst j
    have src : valid F s {i} x := by
      refine ⟨p,i,o,by simpa [Wins] using
        (show Wins F s {i} x p i from ⟨rfl,l,b⟩),?_⟩
      rw [Origin,flat_used]
      exact ⟨Finset.mem_singleton_self _,l,
        fun _ k n => (n (Finset.mem_singleton.mp k)).elim⟩
    exact Finset.mem_image.mpr
      ⟨({i},x),Finset.mem_filter.mpr ⟨graph_iff.mpr src,i,rfl⟩,rfl⟩
  apply le_trans (b := (V.card : ℝ))
  · exact_mod_cast (Finset.card_le_card v).trans Finset.card_image_le
  rw [Finset.mul_sum]
  have z : ∀ a ∈ V, (1:ℝ) ≤ 2 * amount w a := by
    intro a b
    obtain ⟨i,h⟩ := (Finset.mem_filter.mp b).2
    rw [amount,h,mass,Finset.prod_singleton]
    exact g.half.trans (mul_le_mul_of_nonneg_left (g.low _) (by norm_num))
  simpa using Finset.sum_le_sum z

theorem cancel (paths : two F s D R E) (g : Price E α β w) :
    ((corners F s).card : ℝ) ≤ 2 * ∑ a ∈ special F s (D ∪ R), amount w a := by
  let U := graph F s
  let P := fun a : Point I => a.2 ∈ D ∪ R
  have a := Finset.sum_filter_add_sum_filter_not U P (amount w)
  have b := Finset.sum_filter_add_sum_filter_not U single (amount w)
  have c := Flank.compare paths g
  have v : ∑ z ∈ U.filter single, amount w z ≤ ∑ z ∈ U.filter P, amount w z := by
    unfold U P at *
    linarith only [a,b,c]
  apply (singletons g F s).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply v.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ w => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp w).1).1,(Finset.mem_filter.mp w).2⟩)
    (fun _ _ _ => g.nn _)
end Flank
end

#print axioms Flank.Source.four
#print axioms Flank.routes
#print axioms Flank.compare
#print axioms Flank.singletons
#print axioms Flank.cancel
