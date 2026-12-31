import TraceMass

/-! # Conditional intersection closure on comparable traces -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {u v w : I → ℝ → ℝ} {Q : ℝ → Set I → Prop} {A B : Set I}
variable {C : Set I → Prop} {q : Bool}

/-- Only comparable traces inside the same word need a meet. -/
def comparable (E : Finset I) (A B : Set I) :=
  A ∩ ↑E ⊆ B ∨ B ∩ ↑E ⊆ A

def meets (E : Finset I) (C : Set I → Prop) :=
  ∀ A B R, C A → C B → C R → A ⊆ R → B ⊆ R → comparable E A B → C (A ∩ B)

omit [Fintype I] in
theorem from_local (m : localMeet C) (E : Finset I) : meets E C :=
  fun A B R a b r e f _ => m A B R a b r e f

theorem all_labels (C : Set I → Prop) : meets Finset.univ C := by
  intro A B R a b _ _ _ h
  rcases h with h|h
  · exact (inter_eq_left.mpr (show A ⊆ B from fun i m => h ⟨m,Finset.mem_univ _⟩)).symm ▸ a
  exact (inter_eq_right.mpr (show B ⊆ A from fun i m => h ⟨m,Finset.mem_univ _⟩)).symm ▸ b

def tests (F : Family I) (E : Finset I) (x : ℝ) (A : Set I) :=
  ∀ i ∈ E, ∀ j ∈ E, i ∈ A → j ∉ A → x ∈ F.dom i → x ∈ F.dom j → F.f i x < F.f j x

def policy (E : Finset I) (F : Family I) (Q : ℝ → Set I → Prop) (x : ℝ) (A : Set I) :=
  Q x A ∧ tests F E x A

omit [Fintype I] in
theorem plain (h : cut F F.f x A) : tests F E x A :=
  fun _ _ _ _ a b => h _ a _ b

omit [Fintype I] in
theorem ordinary (h : Good F T D (policy E F Q) u) : Good F T D Q u :=
  ⟨h.ok,fun x A k => (h.cuts x A k).1⟩

omit [Fintype I] in
theorem tests.compare (a : tests F E x A) (b : tests F E x B) (q : Bool)
    (G : Family I) (i : I) : comparable E (A ∩ row q F G x i) (B ∩ row q F G x i) := by
  by_cases z : ∃ k ∈ E, k ∈ A ∧ k ∉ B ∧ x ∈ F.dom k
  · obtain ⟨k,h,p,m,c⟩ := z
    right
    rintro l ⟨⟨w,r⟩,e⟩
    refine ⟨?_,r⟩
    by_contra n
    exact (a k h l e p n c r.1).not_ge (b l e k h w m r.1 c).le
  left
  rintro l ⟨⟨w,r⟩,e⟩
  exact ⟨of_not_not fun n => z ⟨l,e,w,n,r.1⟩,r⟩


theorem pick (same : Same F G) (h : reads q F G C x) (me : meets E C)
    (at₁ : tests F E x A) (at₂ : tests F E x B)
    (a : separated q F G x A) (b : separated q F G x B)
    (l : licensed q F G C x A) (m : licensed q F G C x B)
    (ix : x ∈ F.dom i) (jx : x ∈ F.dom j)
    (ia : i ∈ A) (ib : i ∈ B) (ja : j ∉ A)
    (u : row q F G x i = row q F G x j) :
    C ((A ∩ B) ∩ row q F G x i) := by
  by_contra bad
  obtain ⟨k,r,n,e⟩ := one_sided a b l ix jx ia ib ja u bad
  obtain ⟨z,p⟩ := pool_cut q F G x i
  have c : pool q F G x i ⊆ passes q F F.f x z ∩ passes q G G.f x (-z) := by
    intro v g
    have t := (p v g).2
    rw [←sub_neg_eq_add] at t
    exact ⟨⟨g.1.1,(p v g).1⟩,⟨by rw [←same]; exact g.1.1,t⟩⟩
  apply bad
  have good := me _ _ _ (l i j ix jx ia ja u) (m i k ix r.1 ib n e)
    (h z) ((covered a jx ja u).trans c) ((covered b r.1 n e).trans c) (at₁.compare at₂ q G i)
  convert good using 1
  ext v
  simp only [mem_inter_iff]
  tauto

theorem combine_cuts (same : Same F G) (h : reads q F G C x) (me : meets E C)
    (at₁ : tests F E x A) (at₂ : tests F E x B)
    (a : separated q F G x A) (b : separated q F G x B)
    (l : licensed q F G C x A) (m : licensed q F G C x B) :
    licensed q F G C x (A ∩ B) := by
  intro i j ix jx t n e
  by_cases eq : j ∈ A
  · rw [inter_comm A B]
    exact pick same h me at₂ at₁ b a m l ix jx t.2 t.1 (fun k => n ⟨eq,k⟩) e
  exact pick same h me at₁ at₂ a b l m ix jx t.1 t.2 eq e

end TraceCut
end

#print axioms TraceCut.all_labels
#print axioms TraceCut.tests.compare
#print axioms TraceCut.combine_cuts
