import OutletShift

/-! # Intersections of cuts that split the same row -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}

/-- Intersection closure is needed here only for words in a common word. -/
def localMeet (C : Set I → Prop) :=
  ∀ A B R, C A → C B → C R → A ⊆ R → B ⊆ R → C (A ∩ B)

def closedMeet (C : Set I → Prop) :=
  ∀ A B, C A → C B → C (A ∩ B)

def passes (q : Bool) (F : Family I) (u : I → ℝ → ℝ) (x y : ℝ) :=
  {i | x ∈ F.dom i ∧ signTest q (u i x - y)}

def clean (F : Family I) (x : ℝ) :=
  ∀ i, x ∈ F.dom i → F.l i < x ∧ x < F.r i

def reads (q : Bool) (F G : Family I) (C : Set I → Prop) (x : ℝ) :=
  ∀ y, C (passes q F F.f x y ∩ passes q G G.f x (-y))

def licensed (q : Bool) (F G : Family I) (C : Set I → Prop) (x : ℝ) (A : Set I) :=
  ∀ i j, x ∈ F.dom i → x ∈ F.dom j → i ∈ A → j ∉ A →
    row q F G x i = row q F G x j → C (A ∩ row q F G x i)

def crossing (F G : Family I) (u v : I → ℝ → ℝ) (x : ℝ) :=
  ∀ i j, x ∈ F.dom i → x ∈ F.dom j → ∀ b,
    signTest b (F.f i x + G.f j x) ↔ signTest b (u i x + v j x)

def separated (q : Bool) (F G : Family I) (x : ℝ) (A : Set I) :=
  ∀ i j, x ∈ F.dom i → x ∈ F.dom j → i ∈ A → j ∉ A →
    row q F G x j ⊆ row q F G x i

omit [Fintype I] in
theorem passes_cut (q : Bool) (F : Family I) (u : I → ℝ → ℝ) (x y : ℝ) :
    cut F u x (passes q F u x y) := by
  intro i hi j hj _ k
  by_contra! m
  exact hj ⟨k,Width.monotone (sub_le_sub m (le_refl _)) hi.2⟩

omit [Fintype I] in
theorem reverse_cross (same : Same F G) (c : crossing F G u v x) :
    crossing G F v u x := by
  intro i j k l b
  rw [add_comm,add_comm (v i x)]
  exact c j i ((same _).symm ▸ l) ((same _).symm ▸ k) b

omit [Fintype I] in
theorem splits_row (e : crossing F G u v x) (a : cut F u x A) :
    separated q F G x A := by
  intro i j m k p z t h
  refine ⟨h.1,(e i t m h.1 q).mpr ?_⟩
  exact Width.monotone (add_le_add (a i p j z m k).le (le_refl _)) ((e j t k h.1 q).mp h.2)

omit [Fintype I] in
theorem same_sign (h : signTest q (x-y)) (k : signTest q (t- -y)) :
    signTest q (x+t) := by
  cases q <;> simp only [signTest,Bool.false_eq_true,↓reduceIte] at * <;> linarith

omit [Fintype I] in
theorem misses (h : ¬signTest q (x-y)) (k : signTest q (x+t)) :
    signTest q (t- -y) := by
  cases q <;> simp [signTest] at * <;> linarith

omit [Fintype I] in
theorem read_row (same : Same F G) (c : crossing F G u v x)
    (v₀ : x ∈ F.dom j) (ai : i ∈ passes q F u x y) (aj : j ∉ passes q F u x y)
    (e : row q F G x i = row q F G x j) :
    passes q G v x (-y) = row q F G x i := by
  ext l
  have eq : x ∈ G.dom l ↔ x ∈ F.dom l := by rw [same]
  constructor
  · rintro ⟨k,p⟩
    exact ⟨eq.mp k,(c i l ai.1 (eq.mp k) q).mpr (same_sign ai.2 p)⟩
  rw [e]
  rintro ⟨k,m⟩
  exact ⟨eq.mpr k,misses (fun f => aj ⟨v₀,f⟩) ((c j l v₀ k q).mp m)⟩


theorem cut_level (ix : x ∈ F.dom i) (hi : i ∈ A) (e : cut F u x A) :
    ∃ y, ∀ j, x ∈ F.dom j → (j ∈ passes q F u x y ↔ j ∈ A) := by
  obtain ⟨k,r,m⟩ := Finset.exists_max_image (Finset.univ.filter fun j =>
    x ∈ F.dom j ∧ j ∈ A) (fun j => u j x)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ix,hi⟩⟩
  obtain ⟨_,kx,ka⟩ := Finset.mem_filter.mp r
  have cond (j) (d : x ∈ F.dom j) (t : j ∈ A) : u j x ≤ u k x :=
    m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,t⟩)
  cases q
  · refine ⟨u k x,fun j d => ⟨fun v => of_not_not ?_,fun t => ⟨d,sub_nonpos.mpr (cond j d t)⟩⟩⟩
    exact fun t => (e k ka j t kx d).not_ge (sub_nonpos.mp v.2)
  have keep : ∀ᶠ y in 𝓝[>] u k x, ∀ j, x ∈ F.dom j → j ∉ A → y < u j x := by
    apply eventually_all.mpr
    intro j
    by_cases b : x ∈ F.dom j ∧ j ∉ A
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (e k ka j b.2 kx b.1))]
        with y t using fun _ _ => t
    exact Eventually.of_forall fun _ t v => (b ⟨t,v⟩).elim
  obtain ⟨y,v,l⟩ := (keep.and (show ∀ᶠ y in 𝓝[>] u k x, u k x < y from self_mem_nhdsWithin)).exists
  exact ⟨y,fun j d => ⟨fun a => of_not_not fun t => (v j d t).not_ge (sub_neg.mp a.2).le,
    fun t => ⟨d,sub_neg.mpr ((cond _ d t).trans_lt l)⟩⟩⟩

theorem natural (same : Same F G) (h : reads q F G C x) (e : cut F F.f x A) :
    licensed q F G C x A := by
  intro i j ix jx hi hj u
  obtain ⟨y,r⟩ := cut_level (q := q) ix hi e
  have m : i ∈ passes q F F.f x y := (r i ix).mpr hi
  have n : j ∉ passes q F F.f x y := fun a => hj ((r _ jx).mp a)
  have z := h y
  rw [read_row same (fun _ _ _ _ _ => Iff.rfl) jx m n u] at z
  have eq : passes q F F.f x y ∩ row q F G x i = A ∩ row q F G x i := by
    ext k
    exact ⟨fun l => ⟨(r _ l.2.1).mp l.1,l.2⟩,fun l => ⟨(r _ l.2.1).mpr l.1,l.2⟩⟩
  rwa [eq] at z

omit [Fintype I] in
theorem one_sided (a : separated q F G x A) (b : separated q F G x B)
    (h : licensed q F G C x A) (ix : x ∈ F.dom i) (jx : x ∈ F.dom j)
    (ia : i ∈ A) (ib : i ∈ B) (ja : j ∉ A)
    (u : row q F G x i = row q F G x j) (r : ¬C ((A ∩ B) ∩ row q F G x i)) :
    ∃ j ∈ row q F G x i, j ∉ B ∧ row q F G x i = row q F G x j := by
  by_contra! v
  apply r
  have eq : (A ∩ B) ∩ row q F G x i = A ∩ row q F G x i := by
    ext l
    refine ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,?_⟩,m.2⟩⟩
    by_contra z
    apply v _ m.2 z
    refine Set.Subset.antisymm ?_ (b _ _ ix m.2.1 ib z)
    rw [u]
    exact a l j m.2.1 jx m.1 ja
  rw [eq]
  exact h i j ix jx ia ja u

omit [Fintype I] in
theorem covered (a : separated q F G x A)
    (jx : x ∈ F.dom j) (ja : j ∉ A)
    (u : row q F G x i = row q F G x j) :
    A ∩ row q F G x i ⊆ pool q F G x i := by
  intro l m
  exact ⟨m.2,by rw [u]; exact a l j m.2.1 jx m.1 ja⟩



theorem choose_piece (same : Same F G) (h : reads q F G C x) (meets : localMeet C)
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
  have good := meets _ _ _ (l i j ix jx ia ja u) (m i k ix r.1 ib n e)
    (h z) ((covered a jx ja u).trans c) ((covered b r.1 n e).trans c)
  convert good using 1
  ext v
  simp only [mem_inter_iff]
  tauto

theorem license_inter (same : Same F G) (h : reads q F G C x) (meets : localMeet C)
    (a : separated q F G x A) (b : separated q F G x B)
    (l : licensed q F G C x A) (m : licensed q F G C x B) :
    licensed q F G C x (A ∩ B) := by
  intro i j ix jx t n e
  by_cases eq : j ∈ A
  · rw [inter_comm A B]
    exact choose_piece same h meets b a m l ix jx t.2 t.1 (fun k => n ⟨eq,k⟩) e
  exact choose_piece same h meets a b l m ix jx t.1 t.2 eq e

end Outlet
end

#print axioms Outlet.natural
#print axioms Outlet.read_row
#print axioms Outlet.license_inter
