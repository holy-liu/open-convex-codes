import WidthCharge

/-! # Local overlaps bound all the corners of a single graph -/

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

/-- A finite family of knots bracketing all successful comparisons. -/
def encloses (F G : Family I) (s D : Finset ℝ) :=
  ∀ i j x w, F.atK s i x → G.atK s j x → signTest w (F.f i x + G.f j x) →
    ∃ l ∈ D, ∃ r ∈ D, l ≤ x ∧ x ≤ r ∧
      (l ∈ F.dom i ∧ l ∈ G.dom j ∧ signTest w (F.f i l + G.f j l)) ∧
      r ∈ F.dom i ∧ r ∈ G.dom j ∧ signTest w (F.f i r + G.f j r)

theorem mark_extremes (F G : Family I) (s : Finset ℝ) :
    ∃ t : Finset ℝ, t ⊆ s ∧ t.card ≤ 4*(Fintype.card I)^2 ∧
      ∀ {D : Finset ℝ}, t ⊆ D → encloses F G s D := by
  let p := fun (k : I × I × Bool) x =>
    x ∈ F.dom k.1 ∧ x ∈ G.dom k.2.1 ∧ signTest k.2.2 (F.f k.1 x + G.f k.2.1 x)
  obtain ⟨t,h,b,T⟩ := brackets s p
  refine ⟨t,h,b.trans (by simp; nlinarith),?_⟩
  intro D e i j x w a c m
  obtain ⟨l,ld,r,rd,k⟩ := T (i,j,w) x a.1 ⟨a.2,c.2,m⟩
  exact ⟨l,e ld,r,e rd,k⟩

omit [Fintype I] in
theorem reflect_tests (tr : encloses F G s D) : encloses G F s D := by
  intro i j x w c a m
  rw [add_comm] at m
  obtain ⟨l,ld,r,rd,b,f,⟨lf,lg,ls⟩,rf,rg,rs⟩ := tr j i x w a c m
  exact ⟨l,ld,r,rd,b,f,⟨lg,lf,by rwa [add_comm]⟩,rg,rf,by rwa [add_comm]⟩

omit [Fintype I] in
theorem transported (tr : encloses F G s D) (f : Allowed F s D u) (g : Allowed G s D v)
    (i j : I) (x : ℝ) (w : Bool) (a : F.atK s i x) (b : G.atK s j x)
    (m : signTest w (F.f i x + G.f j x)) : signTest w (u i x + v j x) := by
  obtain ⟨l,ld,r,rd,lx,xr,⟨lf,lg,ls⟩,rf,rg,rs⟩ := tr i j x w a b m
  let W := F.dom i ∩ G.dom j
  have cv : Convex ℝ W := (f.cv i).1.inter (g.cv j).1
  have C : ConvexOn ℝ W (u i + v j) :=
    ((f.cv i).subset inter_subset_left cv).add ((g.cv j).subset inter_subset_right cv)
  refine below (f := u i + v j) (x := x) C ⟨lf,lg⟩ ⟨rf,rg⟩ lx xr ?_ ?_
  · rw [Pi.add_apply,f.fix i l ld lf,g.fix j l ld lg]
    exact ls
  rw [Pi.add_apply,f.fix i r rd rf,g.fix j r rd rg]
  exact rs

omit [Fintype I] in
theorem invariant (same : Same F G) (tr : encloses F G s D)
    (f : Allowed F s D u) (g : Allowed G s D v) : preserve q F G s u v := by
  intro i j x a b
  have t : G.atK s j x := ⟨b.1,(same j) ▸ b.2⟩
  exact ⟨transported tr f g i j x q a t,monotone (add_le_add (f.ge i x a.2) (g.ge j x t.2))⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

def endsIn (F : Family I) (D : Finset ℝ) := ∀ i, F.l i ∈ D ∧ F.r i ∈ D

theorem flank (gap : Gap D a b) (hx : x ∈ Ioo a b) {l r : ℝ}
    (ld : l ∈ D) (rd : r ∈ D) (lx : l ≤ x) (xr : x ≤ r) :
    l ≤ a ∧ b ≤ r := by
  refine ⟨le_of_not_gt fun k => hx.2.not_ge ?_,gap.2.2.2 _ rd (hx.1.trans_le xr)⟩
  exact (gap.2.2.2 _ ld k).trans lx

omit [Fintype I] in
theorem spans (ed : endsIn F D) (gap : Gap D a b) (hx : x ∈ Ioo a b) {i : I}
    (hi : x ∈ F.dom i) : F.l i ≤ a ∧ b ≤ F.r i :=
  flank gap hx (ed i).1 (ed i).2 hi.1 hi.2

omit [Fintype I] in
theorem across (ed : endsIn F D) (gap : Gap D a b) (hx : x ∈ Ioo a b) {i : I}
    (hi : x ∈ F.dom i) (hy : y ∈ Ioo a b) : y ∈ F.dom i :=
  let h := spans ed gap hx hi
  ⟨h.1.trans hy.1.le,hy.2.le.trans h.2⟩

omit [Fintype I] in
theorem row_inclusion (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (gap : Gap D a b)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    {i : I} (f : F.atK s i x) : row q F G x i ⊆ row q F G y i := by
  rintro j ⟨hj,m⟩
  have t : G.atK s j x := ⟨f.1,(same j) ▸ hj⟩
  obtain ⟨l,ld,r,rd,lx,xr,⟨lf,lg,ls⟩,rf,rg,rs⟩ := tr i j x q f t m
  obtain ⟨la,br⟩ := flank gap hx ld rd lx xr
  let W := F.dom i ∩ G.dom j
  have cv : Convex ℝ W := (F.cv i).1.inter (G.cv j).1
  have C : ConvexOn ℝ W (F.f i + G.f j) :=
    ((F.cv i).subset inter_subset_left cv).add ((G.cv j).subset inter_subset_right cv)
  exact ⟨across ed gap hx hj hy,below (f := F.f i + G.f j) (x := y)
    C ⟨lf,lg⟩ ⟨rf,rg⟩ (la.trans hy.1.le) (hy.2.le.trans br) ls rs⟩

omit [Fintype I] in
theorem row_eq (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (gap : Gap D a b) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    {i : I} (f : F.atK s i x) (ys : y ∈ s) : row q F G x i = row q F G y i :=
  Subset.antisymm (row_inclusion same tr ed gap hx hy f)
    (row_inclusion same tr ed gap hy hx ⟨ys,across ed gap hx f.2 hy⟩)
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

/-- All nonempty slices are genuine at interior projection coordinates. -/
def viable (q : Bool) (F G : Family I) :=
  ∀ i x, F.l i < x → x < F.r i → signTest q (F.f i x + G.f i x)

/-- Each cap still fits below every opposite boundary of its word. -/
def properCap (q : Bool) (G : Family I) (B : Book I) :=
  ∀ W, B.ok W → ∀ i ∈ W, signTest q (B.lim W + G.f i (B.site W))

omit [Fintype I] in
theorem band_sub (ok : viable q F G) (ed : endsIn F D) (gap : Gap D a b)
    (hx : x ∈ Ioo a b) (i : I) : band q F G x i ⊆ pool q F G x i := by
  rintro j ⟨hj,e⟩
  obtain ⟨l,r⟩ := spans ed gap hx hj
  exact ⟨e.symm ▸ (show j ∈ row q F G x j from
    ⟨hj,ok _ _ (l.trans_lt hx.1) (hx.2.trans_le r)⟩),e.subset⟩

omit [Fintype I] in
theorem band_group (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s) (gap : Gap D a b) (hx : x ∈ Ioo a b)
    (xs : x ∈ s) (i : I) (f : Allowed F s D u) (p : preserve q F G s u v) :
    Group (change f) s a b (band q F G x i) := by
  constructor
  · intro j w
    obtain ⟨l,r⟩ := spans ed gap hx w.1
    exact ⟨ds gap.1,l,gap.2.2.1.le.trans r⟩
  · intro j w
    obtain ⟨l,r⟩ := spans ed gap hx w.1
    exact ⟨ds gap.2.1,l.trans gap.2.2.1.le,r⟩
  intro y ys hy j w k h e
  change u k y = u j y at e
  have jy : F.atK s j y := ⟨ys,across ed gap hx w.1 hy⟩
  have ky : F.atK s k y := ⟨ys,h⟩
  have jk : row q F G y j = row q F G y k :=
    Subset.antisymm (antitone p ky jy e.le) (antitone p jy ky e.ge)
  exact ⟨across ed gap hy ky.2 hx,w.2.trans
    ((row_eq same tr ed gap hx hy ⟨xs,w.1⟩ ys).trans
      (jk.trans (row_eq same tr ed gap hy hx ky xs)))⟩

omit [Fintype I] in
theorem word_in_pool (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (gap : Gap D a b) (hx : x ∈ Ioo a b) (xs : x ∈ s)
    {i : I} (f : Allowed F s D u) (p : preserve q F G s u v) (fit : Fits F s B)
    (safe : respects B u) (cap : properCap q G B)
    (j : I) (w : j ∈ band q F G x i) (y : ℝ) (ys : y ∈ s) (hy : y ∈ Ioo a b)
    (W : Set I) (bw : B.ok W) (ey : y = B.site W) (k : u j y = B.lim W) :
    W ⊆ pool q F G x i := by
  subst y
  have jy : F.atK s j (B.site W) := ⟨ys,across ed gap hx w.1 hy⟩
  have r : row q F G x i = row q F G (B.site W) j :=
    w.2.trans (row_eq same tr ed gap hx hy ⟨xs,w.1⟩ ys)
  intro m hm
  have my := (fit W bw m hm).1
  have le : F.f j (B.site W) ≤ B.lim W := (f.ge _ _ jy.2).trans_eq k
  have t : m ∈ row q F G (B.site W) j :=
    ⟨my.2,monotone (add_le_add_left le _) (cap W bw m hm)⟩
  have z : u m (B.site W) ≤ u j (B.site W) := (safe W bw m hm).trans_eq k.symm
  exact ⟨r.symm ▸ t,r.subset.trans ((antitone p my jy z).trans
    (row_eq same tr ed gap hy hx my xs).subset)⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

/-- Local overlap bound, phrased solely in terms of genuine vertical slices. -/
def overlap (q : Bool) (F G : Family I) (d : ℕ) :=
  ∀ x (A : Set I), (∀ i ∈ A, F.l i < x ∧ x < F.r i) →
    Covers q F G x A → Fintype.card A ≤ d

omit [Fintype I] in
theorem own_at {i : I} (m : x ∈ own F s i) : F.atK s i x := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := Finset.mem_filter.mp m
  exact h

theorem local_count (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s)
    (ok : viable q F G) (size : overlap q F G d)
    (fit : Fits F s B) (cap : properCap q G B)
    (f : Allowed F s D u) (g : Allowed G s D v)
    (safe : respects B u) (step : Step (change f) s D B)
    (gap : Gap D a b) (i : I) :
    (piece (change f) s i a b).card ≤ unitCost d := by
  rcases (piece (change f) s i a b).eq_empty_or_nonempty with h|⟨x,w⟩
  · simp [h]
  obtain ⟨m,hx⟩ := Finset.mem_filter.mp w
  have k : F.atK s i x := own_at (F := change f) m
  have p : preserve q F G s u v := invariant same tr f g
  have c : Fintype.card (pool q F G x i) ≤ d := by
    refine size x _ ?_ (pool_cut q F G x i)
    intro j h
    obtain ⟨l,r⟩ := spans ed gap hx h.1.1
    exact ⟨l.trans_lt hx.1,hx.2.trans_le r⟩
  exact slab (band_group same tr ed ds gap hx k.1 i f p) step i ⟨k.2,rfl⟩
    (band_sub ok ed gap hx i) gap (word_in_pool same tr ed gap hx k.1 f p fit safe cap) c
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

def gaps (D : Finset ℝ) := (D ×ˢ D).filter fun p => Gap D p.1 p.2

theorem gap_count (D : Finset ℝ) : (gaps D).card ≤ D.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun _ h => (Finset.mem_filter.mp h).2.1
  rintro ⟨a,b⟩ h ⟨c,d⟩ t (e : a = c)
  subst c
  have l : Gap D a b := (Finset.mem_filter.mp h).2
  have r : Gap D a d := (Finset.mem_filter.mp t).2
  exact Prod.ext rfl (le_antisymm (l.2.2.2 _ r.2.1 r.2.2.1) (r.2.2.2 _ l.2.1 l.2.2.1))

omit [Fintype I] in
theorem cover_knots (ed : endsIn F D) (i : I) :
    own F s i ⊆ D ∪ (gaps D).biUnion (fun p => piece F s i p.1 p.2) := by
  intro x m
  by_cases e : x ∈ D
  · exact Finset.mem_union_left _ e
  obtain ⟨l,r⟩ := (own_at m).2
  have a : F.l i < x := l.lt_of_ne fun t => e (t ▸ (ed i).1)
  have b : x < F.r i := r.lt_of_ne fun t => e (t.symm ▸ (ed i).2)
  obtain ⟨u,v,g,k,j⟩ := neighbours (ed i).1 (ed i).2 a b e
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u,v),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨g.1,g.2.1⟩,g⟩,
    Finset.mem_filter.mpr ⟨m,k,j⟩⟩)

theorem count_one (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s)
    (ok : viable q F G) (size : overlap q F G d)
    (fit : Fits F s B) (cap : properCap q G B)
    (f : Allowed F s D u) (g : Allowed G s D v)
    (safe : respects B u) (step : Step (change f) s D B) (i : I) :
    (own (change f) s i).card ≤ D.card * (1 + unitCost d) := by
  refine (Finset.card_le_card (cover_knots (F := change f) (D := D) ed i)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply le_trans Finset.card_biUnion_le
  have cost (p : ℝ × ℝ) (k : p ∈ gaps D) :
      (piece (change f) s i p.1 p.2).card ≤ unitCost d :=
    local_count same tr ed ds ok size fit cap f g safe step (Finset.mem_filter.mp k).2 i
  apply le_trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (gap_count D)
end Width
end

#print axioms Width.mark_extremes
#print axioms Width.invariant
#print axioms Width.row_eq
#print axioms Width.band_group
#print axioms Width.word_in_pool
#print axioms Width.local_count
#print axioms Width.count_one
