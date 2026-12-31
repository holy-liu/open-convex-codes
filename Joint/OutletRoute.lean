import RestoreBound

/-! # Charging two distinct obstructions without painting the full support -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {x y p t : ℝ} {i j : I} {A : Finset I}

def escape (F : Family I) (s : Finset ℝ) (x p : ℝ) (i j : I) :=
  F.atK s j x ∧ F.f j x = F.f i x ∧
  ∃ z, F.atK s j z ∧ value F p j z < value F p j x

/-- Away from the protected set, at least one obstruction at a marked
site, and two distinct obstructions at every other exposed site. -/
def branching (F : Family I) (s D T : Finset ℝ) :=
  Pinned F s D ∧ ∀ (A : Set I) x p i, x ∉ D → x ∉ T → regular F s p →
    Wins F s A x p i → ∃ j k, j ≠ k ∧ escape F s x p i j ∧ escape F s x p i k

def flat (A : Finset I) : Paint I := fun i => if i ∈ A then some false else none

omit [Fintype I] in
@[simp] theorem flat_used (A : Finset I) : used (flat A) = (A : Set I) := by
  ext j
  simp [used,flat]

def bare (F : Family I) (s : Finset ℝ) :=
  (Finset.univ ×ˢ s).filter fun a : Finset I × ℝ => exposed F s a.1 a.2

theorem bare_iff : (A,x) ∈ bare F s ↔ exposed F s A x := by
  rw [bare,Finset.mem_filter]
  refine ⟨And.right,fun k => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩,k⟩⟩
  obtain ⟨_,_,_,_,u,_⟩ := k
  exact u.1

def tag (A : Finset I) (j : I) (b : Bool) : Paint I :=
  Function.update (flat A) j (some b)

omit [Fintype I] in
theorem tag_used (b : Bool) : used (tag A j b) = ↑(insert j A) := by
  ext k
  by_cases e : k = j
  · simp [e,tag,used]
  simp [used,tag,flat,e]

omit [Fintype I] in
theorem tag_self (b : Bool) :
    tag (insert j A) j b = tag A j b := by
  funext k
  by_cases e : k = j
  · simp [tag,e]
  simp [tag,flat,e]



def edge (F : Family I) (s : Finset ℝ) (A : Finset I) (x : ℝ)
    (j : I) (q : (Finset I × ℝ) × Bool) :=
  Origin F s (tag q.1.1 j q.2) q.1.2 j ∧
  Link F s (flat A) x (tag q.1.1 j q.2) q.1.2

omit [Fintype I] in
theorem edge_unique {B : Finset I} {q : (Finset I × ℝ) × Bool} (hj : j ∈ q.1.1)
    (hi : i ∈ q.1.1) (a : edge F s A x j q) (b : edge F s B y i q) :
    (A,x) = (B,y) ∧ j = i := by
  have ej : Origin F s (flat q.1.1) q.1.2 j := by
    have r := a.1
    simp only [Origin,tag_used,Finset.insert_eq_of_mem hj] at r
    simpa only [Origin,flat_used] using r
  have ei : Origin F s (flat q.1.1) q.1.2 i := by
    have r := b.1
    simp only [Origin,tag_used,Finset.insert_eq_of_mem hi] at r
    simpa only [Origin,flat_used] using r
  have eq := unique_origin ej ei
  subst i
  obtain ⟨s₁,s₂⟩ := link_unique a.2 b.2
  have e : A = B := Finset.coe_injective (by simpa using congrArg used s₁)
  exact ⟨Prod.ext e s₂,rfl⟩

theorem emit (u : regular F s p) (w : Wins F s A x p i) (e : escape F s x p i j) :
    ∃ q : (Finset I × ℝ) × Bool, q.1 ∈ bare F s ∧
      (¬∃ k, q.1.1 = {k}) ∧ j ∈ q.1.1 ∧ edge F s A x j q := by
  obtain ⟨e,d,z,g,o⟩ := e
  have v : value F p j x = value F p i x := by simp [value,d]
  have non : j ∉ A := fun l => o.not_ge (v.trans_le (w.2.2 j l z g))
  obtain ⟨y,t,b⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (b z (Finset.mem_filter.mpr g)).trans_lt o
  let c := tag (insert j A) j (decide (x < y))
  have eq : used c = ↑(insert j A) := by unfold c; rw [tag_self, tag_used]
  have r : ∀ k ∈ A, ∀ z, F.atK s k z → value F p j x ≤ value F p k z :=
    fun k a y g => v.trans_le (w.2.2 k a y g)
  have h : Origin F s c y j := by
    rw [Origin,eq]
    refine ⟨Finset.mem_insert_self _ _,yt,fun k hk n ky => ?_⟩
    exact (sub_lt_sub_iff_right _).mp (l.trans_le
      (r _ ((Finset.mem_insert.mp hk).resolve_left n) _ ky))
  have m : Link F s (flat A) x c y := by
    refine ⟨j,p,h,by simp [flat,non],tag_self _,?_,e,l,?_⟩
    · rw [flat_used]
      exact ⟨i,w.1,w.2.1,d.symm⟩
    rw [flat_used]
    exact r
  refine ⟨((insert j A,y),decide (x < y)),bare_iff.mpr ⟨p,j,u,
    Finset.mem_insert_self _ _,yt,?_⟩,?_,Finset.mem_insert_self _ _,h,m⟩
  · intro k hk t ht
    rcases Finset.mem_insert.mp hk with rr|rr
    · subst k
      exact b _ (Finset.mem_filter.mpr ht)
    exact l.le.trans (r _ rr _ ht)
  rintro ⟨k,hk⟩
  exact link_multiple m k (by rw [eq]; simpa using congrArg (fun A : Finset I => (A : Set I)) hk)


theorem route (h : branching F s D T) (w : (A,x) ∈ bare F s) (d : x ∉ D) :
    ∃ f : Bool → I, (x ∉ T → Function.Injective f) ∧ ∀ b,
      ∃ q : (Finset I × ℝ) × Bool, q.1 ∈ bare F s ∧ (¬∃ k, q.1.1 = {k}) ∧
        f b ∈ q.1.1 ∧ edge F s A x (f b) q := by
  obtain ⟨p,i,u,m⟩ := bare_iff.mp w
  by_cases t : x ∈ T
  · obtain ⟨j,z,e,v,g,o⟩ := h.1 _ _ _ _ d u m
    exact ⟨fun _ => j,fun r => (r t).elim,fun _ => emit u m ⟨e,v,z,g,o⟩⟩
  obtain ⟨j,k,n,a,b⟩ := h.2 _ _ _ _ d t u m
  refine ⟨fun z => if z then j else k,fun _ => ?_,?_⟩
  · intro c e r
    cases c <;> cases e <;> simp_all only [Bool.false_eq_true,↓reduceIte,Ne.symm n]
  rintro (_|_)
  · exact emit u m b
  exact emit u m a

def special (F : Family I) (s T : Finset ℝ) :=
  (bare F s).filter (fun v => v.2 ∈ T)

theorem cancel (h : branching F s D T) :
    (corners F s).card ≤ (special F s T).card + 2 ^ Fintype.card I * D.card := by
  let M := bare F s
  let small := fun v : Finset I × ℝ => ∃ k, v.1 = {k}
  let E := fun v : Finset I × ℝ => v.2 ∈ T ∨ v.2 ∈ D
  by_cases empty : IsEmpty I
  · have n : corners F s = ∅ := Finset.eq_empty_of_forall_notMem fun x t =>
      (Finset.mem_filter.mp t).2.elim fun i _ => empty.false i
    simp [n]
  have : Nonempty I := not_isEmpty_iff.mp empty
  have ex (v : Finset I × ℝ) : ∃ f : Bool → I, v ∈ M → ¬E v →
      Function.Injective f ∧ ∀ b, ∃ q : (Finset I × ℝ) × Bool,
      q.1 ∈ M ∧ ¬small q.1 ∧ f b ∈ q.1.1 ∧ edge F s v.1 v.2 (f b) q := by
    by_cases r : v ∈ M ∧ ¬E v
    · obtain ⟨f,i,k⟩ := route h r.1 (fun m => r.2 (.inr m))
      exact ⟨f,fun _ _ => ⟨i (fun m => r.2 (.inl m)),k⟩⟩
    exact ⟨fun _ => Classical.arbitrary I,fun k l => (r ⟨k,l⟩).elim⟩
  choose f hf using ex
  have chooseQ (v : (Finset I × ℝ) × Bool) : ∃ q : (Finset I × ℝ) × Bool,
      v.1 ∈ M → ¬E v.1 → q.1 ∈ M ∧ ¬small q.1 ∧ f v.1 v.2 ∈ q.1.1 ∧
        edge F s v.1.1 v.1.2 (f v.1 v.2) q := by
    by_cases r : v.1 ∈ M ∧ ¬E v.1
    · obtain ⟨q,j⟩ := (hf _ r.1 r.2).2 v.2
      exact ⟨q,fun _ _ => j⟩
    exact ⟨v,fun k l => (r ⟨k,l⟩).elim⟩
  choose g hg using chooseQ
  have le : ((M.filter (fun v => ¬E v)) ×ˢ (Finset.univ : Finset Bool)).card ≤
      ((M.filter (fun v => ¬small v)) ×ˢ (Finset.univ : Finset Bool)).card := by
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
    obtain ⟨e,k⟩ := edge_unique c.2.2.1 d.2.2.1 c.2.2.2 d.2.2.2
    change v.1 = w.1 at e
    rw [←e] at k
    exact Prod.ext e ((hf _ m n).1 k)
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool] at le
  have a := Finset.card_filter_add_card_filter_not (s := M) E
  have b := Finset.card_filter_add_card_filter_not (s := M) small
  have p : (corners F s).card ≤ (M.filter small).card := by
    apply le_trans _ (Finset.card_image_le (s := M.filter small) (f := Prod.snd))
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,i,t⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨({i},x),Finset.mem_filter.mpr
      ⟨bare_iff.mpr (by simpa using t),i,rfl⟩,rfl⟩
  have z : M.filter E ⊆ special F s T ∪ ((Finset.univ : Finset (Finset I)) ×ˢ D) := by
    intro v hv
    obtain ⟨q,t|t⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨q,t⟩)
    exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,t⟩)
  have cost := (Finset.card_le_card z).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_finset] at cost
  omega

end Outlet
end

#print axioms Outlet.emit
#print axioms Outlet.route
#print axioms Outlet.cancel
