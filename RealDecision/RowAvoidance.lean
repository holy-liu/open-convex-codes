import Mathlib

/-! # Avoiding a fresh row in a finite set of observations

On a cone of extensions, the set of rows forced in every witness to a word
can only grow. Its size is bounded by the size of one witness. We can
therefore stabilize both the reachable alphabet and its forced rows.
-/
open Set
open scoped Classical
noncomputable section
namespace RowAvoidance
variable {H W : Type} [Preorder H] [Nonempty H] [Finite W] {b : ℕ}

def supports (b : ℕ) := {s : Finset ℕ // s.card ≤ b}

variable (R : H → W → supports b → Prop)

def reachable (p : H) := {w | ∃ q, p ≤ q ∧ ∃ s, R q w s}

def core (p : H) (w : W) : Set ℕ :=
  {i | ∀ q, p ≤ q → ∀ s, R q w s → i ∈ s.val}

omit [Nonempty H] [Finite W] in
theorem core_le (p : H) {w : W} (h : w ∈ reachable R p) :
    (core R p w).Finite ∧ (core R p w).ncard ≤ b := by
  obtain ⟨q,a,s,t⟩ := h
  have l : core R p w ⊆ (↑s.val : Set ℕ) := fun _ v => v q a s t
  exact ⟨s.val.finite_toSet.subset l,(Set.ncard_le_ncard l s.val.finite_toSet).trans
    (by simpa using s.property)⟩

theorem fixed_alphabet :
    ∃ p : H, ∀ q, p ≤ q → reachable R q = reachable R p := by
  obtain ⟨p⟩ := ‹Nonempty H›
  have ex : ∃ n : ℕ, ∃ q, (reachable R q).ncard = n := ⟨_,p,rfl⟩
  obtain ⟨q,e⟩ := Nat.find_spec ex
  refine ⟨q,fun z a => Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro w ⟨u,t,h⟩
    exact ⟨u,a.trans t,h⟩
  rw [e]
  exact Nat.find_min' ex ⟨z,rfl⟩

theorem stabilize :
    ∃ p : H, ∃ n : ℕ, ∀ q, p ≤ q → reachable R q = reachable R p ∧
      ∀ e > n, ∀ w ∈ reachable R p, ∃ u, q ≤ u ∧ ∃ s, R u w s ∧ e ∉ s.val := by
  obtain ⟨p,g⟩ := fixed_alphabet R
  let A := reachable R p
  let U (q : H) : Set ℕ := ⋃ w ∈ A, core R q w
  have free (q) (h : p ≤ q) (w) (v : w ∈ A) := core_le R q (w := w) (by rw [g q h]; exact v)
  have fin (q) (h : p ≤ q) : (U q).Finite :=
    (Set.toFinite A).biUnion (fun w v => (free q h w v).1)
  have lim (q) (h : p ≤ q) : (U q).ncard ≤ A.ncard * b := by
    suffices ∀ V : Set W, V ⊆ A →
        (⋃ w ∈ V, core R q w).ncard ≤ V.ncard*b from this A Subset.rfl
    intro V
    induction V, Set.toFinite V using Set.Finite.induction_on with
    | empty => simp
    | @insert w V m _ ih =>
      intro k
      rw [biUnion_insert,ncard_insert_of_notMem m,add_mul,one_mul,add_comm]
      exact (ncard_union_le _ _).trans (Nat.add_le_add (free q h w (k (mem_insert _ _))).2
        (ih ((subset_insert _ _).trans k)))
  let B := {n : ℕ | ∃ q, p ≤ q ∧ (U q).ncard = n}
  have ne : B.Nonempty := ⟨_,p,le_rfl,rfl⟩
  have f : B.Finite := (finite_Iic (A.ncard*b)).subset (by
    rintro _ ⟨q,h,rfl⟩
    exact lim q h)
  obtain ⟨k,⟨q,a,rfl⟩,z⟩ := f.exists_maximalFor id B ne
  obtain ⟨n,hn⟩ := (fin q a).bddAbove
  refine ⟨q,n,fun u h => ⟨by rw [g u (a.trans h),g q a],?_⟩⟩
  intro e t w m
  rw [g q a] at m
  have i : U q ⊆ U u := by
    intro j b
    obtain ⟨v,r,y⟩ := mem_iUnion₂.mp b
    exact mem_iUnion₂.mpr ⟨v,r,fun l d => y l (h.trans d)⟩
  have le := Set.ncard_le_ncard i (fin u (a.trans h))
  have same := Set.eq_of_subset_of_ncard_le i (z ⟨u,a.trans h,rfl⟩ le) (fin u (a.trans h))
  by_contra! r
  have c : e ∈ core R u w := fun y d s v => r y d s v
  have b : e ∈ U u := mem_iUnion₂.mpr ⟨w,m,c⟩
  exact t.not_ge (hn (same.symm ▸ b))

/-- A single extension suffices for all the surviving words. The small
support of each witness must continue to work in later extensions. -/
theorem simultaneous
    (lock : ∀ q w s, R q w s → ∃ u, q ≤ u ∧ ∀ v, u ≤ v → R v w s) :
    ∃ p : H, ∃ n : ℕ, ∀ q, p ≤ q → ∀ e > n,
      ∃ u, q ≤ u ∧ reachable R u = reachable R p ∧
        ∀ w ∈ reachable R p, ∃ s, R u w s ∧ e ∉ s.val := by
  obtain ⟨p,n,h⟩ := stabilize R
  refine ⟨p,n,fun q z e k => ?_⟩
  have go (A : Set W) (b : A ⊆ reachable R p) :
      ∃ u, q ≤ u ∧ ∀ v, u ≤ v → ∀ w ∈ A, ∃ s, R v w s ∧ e ∉ s.val := by
    induction A, Set.toFinite A using Set.Finite.induction_on with
    | empty => exact ⟨q,le_rfl,by simp⟩
    | @insert w S _ _ ih =>
      obtain ⟨l,g,t⟩ := ih ((subset_insert _ _).trans b)
      obtain ⟨r,a,s,j,x⟩ := (h l (z.trans g)).2 e k w (b (mem_insert _ _))
      obtain ⟨u,y,c⟩ := lock r w s j
      refine ⟨u,g.trans (a.trans y),fun v d i m => ?_⟩
      rcases m with rfl|m
      · exact ⟨s,c v d,x⟩
      exact t v (a.trans (y.trans d)) i m
  obtain ⟨u,d,v⟩ := go _ Set.Subset.rfl
  exact ⟨u,d,(h u (z.trans d)).1,v u le_rfl⟩

#print axioms stabilize
#print axioms simultaneous
end RowAvoidance
end
