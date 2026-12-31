import ColumnBound

/-! # One-sided obstructions and intersections of cuts -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}

/-- The Boolean records whether the strict drop is on the right. -/
def side (r : Bool) (x y : ℝ) := if r then x < y else y < x

omit [Fintype I] in
theorem side.ne {r : Bool} (m : side r x y) : y ≠ x := by
  cases r
  · exact (show y < x from m).ne
  exact (show x < y from m).ne'

def dip (F : Family I) (s : Finset ℝ) (x p : ℝ) (i j : I) (r : Bool) :=
  F.atK s j x ∧ F.f j x = F.f i x ∧
  ∃ z, F.atK s j z ∧ value F p j z < value F p j x ∧ side r x z

omit [Fintype I] in
theorem dip.to_escape {r : Bool} (e : dip F s x p i j r) : escape F s x p i j := by
  obtain ⟨a,b,z,g,h,_⟩ := e
  exact ⟨a,b,z,g,h⟩

omit [Fintype I] in
theorem split (e : escape F s x p i j) :
    dip F s x p i j false ∨ dip F s x p i j true := by
  obtain ⟨a,b,z,g,h⟩ := e
  rcases lt_trichotomy z x with l|l|l
  · exact .inl ⟨a,b,z,g,h,l⟩
  · subst z
    exact (lt_irrefl _ h).elim
  exact .inr ⟨a,b,z,g,h,l⟩

/-- In the absence of an escape using a selected label both sides are forced. -/
def two (F : Family I) (s D R : Finset ℝ) (E : Finset I) :=
  Pinned F s D ∧ ∀ (A : Set I) x p i, x ∉ D → x ∉ R → regular F s p →
    Wins F s A x p i → (∃ j ∈ E, escape F s x p i j) ∨
      ∀ r, ∃ j, dip F s x p i j r

def along (r : Bool) (x : ℝ) := if r then 𝓝[>] x else 𝓝[<] x

omit [Fintype I] in
theorem dip.along_lt {r : Bool} (h : Allowed F T D u)
    (e : dip (change h) s x p i j r) :
    ∀ᶠ y in along r x, u j y < plank x (u i x) p y := by
  obtain ⟨l,E,z,w,g,sg⟩ := e
  change u j z - p*z < u j x - p*x at g
  change u j x = u i x at E
  cases r
  · have r : z < x := sg
    change ∀ᶠ y in 𝓝[<] x, _
    filter_upwards [Ioo_mem_nhdsLT r] with y k
    have t := (h.cv j).secant_mono_aux1 w.2 l.2 k.1 k.2
    have v := mul_lt_mul_of_pos_left g (sub_pos.mpr k.2)
    unfold plank
    rw [←E]
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.le)
    linarith only [t,v]
  have r : x < z := sg
  change ∀ᶠ y in 𝓝[>] x, _
  filter_upwards [Ioo_mem_nhdsGT r] with y k
  have t := (h.cv j).secant_mono_aux1 l.2 w.2 k.1 k.2
  have v := mul_lt_mul_of_pos_left g (sub_pos.mpr k.1)
  unfold plank
  rw [←E]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.le)
  linarith only [t,v]

theorem sample {r : Bool} (h : Allowed F T D u)
    (N : Set ℝ) (m : N ∈ 𝓝 x)
    (d : ∀ j ∈ packet F u x (u i x), j ∉ B → dip (change h) s x p i j r) :
    ∃ z ∈ N, z ≠ x ∧
      ∀ j ∈ packet F u x (u i x), j ∉ B → u j z < plank x (u i x) p z := by
  have instance' : (along r x).NeBot := by cases r <;> simp [along] <;> infer_instance
  have a : ∀ᶠ z in along r x, z ∈ N ∧ z ≠ x := by
    cases r
    · exact (eventually_nhdsWithin_of_eventually_nhds (s := Iio x) (show ∀ᶠ z in 𝓝 x, z ∈ N from m)).and
        ((show ∀ᶠ z in 𝓝[<] x, z < x from self_mem_nhdsWithin).mono fun _ l => l.ne)
    exact (eventually_nhdsWithin_of_eventually_nhds (s := Ioi x) (show ∀ᶠ z in 𝓝 x, z ∈ N from m)).and
      ((show ∀ᶠ z in 𝓝[>] x, x < z from self_mem_nhdsWithin).mono fun _ l => l.ne')
  have b : ∀ᶠ z in along r x, ∀ j ∈ packet F u x (u i x), j ∉ B →
      u j z < plank x (u i x) p z := by
    apply eventually_all.mpr
    intro j
    by_cases q : j ∈ packet F u x (u i x) ∧ j ∉ B
    · exact (dip.along_lt h (d j q.1 q.2)).mono fun _ l _ _ => l
    exact Eventually.of_forall fun _ a b => (q ⟨a,b⟩).elim
  obtain ⟨z,⟨w,n⟩,s⟩ := (a.and b).exists
  exact ⟨z,w,n,s⟩
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}

/- At a new cut, enlarge the selected set downwards in the unraised order. -/
omit [Fintype I] in
theorem downward {L : ℝ → ℝ} (k : cut F (raiseSet u B L) y A) :
    ∃ W, cut F u y W ∧ A ⊆ W ∧ W ⊆ A ∪ B := by
  let W := A ∪ {j | y ∈ F.dom j ∧ ∃ i ∈ A, y ∈ F.dom i ∧ u j y ≤ u i y}
  refine ⟨W,?_,subset_union_left,?_⟩
  · intro i a j b iy jy
    rcases a with a|⟨_,l,c,m,v⟩
    · exact lt_of_not_ge fun h => b (.inr ⟨jy,i,a,iy,h⟩)
    exact v.trans_lt (lt_of_not_ge fun h => b (.inr ⟨jy,l,c,m,h⟩))
  rintro j (m|⟨w,i,a,g,c⟩)
  · exact .inl m
  by_cases l : j ∈ A
  · exact .inl l
  exact .inr (raise_extra (c.trans_lt ((raiseSet_ge _ _ _ _ _).trans_lt (k i a j l g w)))).1

/- If every stationary obstruction dips on the same side, a new cut is
the meet of two actual cuts. Their selected traces are controlled. -/
omit [Fintype I] in
theorem recut {L : ℝ → ℝ} (M : closeAt F u x y)
    (U : ∀ k, x ∈ F.dom k → t < u k x → L y < u k y)
    (b : B ⊆ packet F u x t) (r : cut F (raiseSet u B L) y A) (n : ¬cut F u y A)
    (V : closeAt F u x z)
    (dip : ∀ c ∈ packet F u x t, c ∉ B → ∀ j ∈ B, u c z < u j z)
    (ok : ∀ j ∈ packet F u x t, j ∉ B → j ∉ E) :
    ∃ W H, cut F u y W ∧ cut F u z H ∧ W ∩ H = A ∧ H ∩ ↑E = A ∩ ↑E := by
  obtain ⟨i,j,ia,ja,ic,jc,ib,jb,le,k,e⟩ := violation r n
  have ix := (M.dom _).mpr ic
  have jx := (M.dom _).mpr jc
  have hj := (b jb).2
  have tz : u i x = t := by
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · exact fun v => (U i ix v).not_ge ((raiseSet_ge _ _ _ _ _).trans k.le)
    exact fun v => le.not_gt (M.lt i j ix jx (v.trans_eq hj.symm))
  let H := A ∪ (packet F u x t \ B)
  have sel (c) (ac : c ∈ A) (cx : x ∈ F.dom c) : c ∉ B ∧ u c x ≤ t := by
    have w := r c ac j ja ((M.dom _).mp cx) jc
    rw [e] at w
    exact ⟨fun l => w.not_ge (by rw [raiseSet,if_pos l]; exact le_max_right _ _),
      le_of_not_gt fun m => (U c cx m).not_ge ((raiseSet_ge _ _ _ _ _).trans w.le)⟩
  obtain ⟨W,a,f,g⟩ := downward r
  refine ⟨W,H,a,?_,?_,?_⟩
  · intro c ac d ad cz dz
    have cx := (V.dom _).mpr cz
    have dx := (V.dom _).mpr dz
    have ct : c ∉ B ∧ u c x ≤ t := by
      rcases ac with m|⟨m,l⟩
      · exact sel _ m cx
      exact ⟨l,m.2.le⟩
    have td : t ≤ u d x := by
      by_contra! m
      have bd : d ∉ B := fun v => m.ne (b v).2
      have g := r i ia d (fun v => ad (.inl v)) ic ((M.dom _).mp dx)
      rw [raiseSet,if_neg ib,raiseSet,if_neg bd] at g
      exact g.not_ge (M.lt _ _ dx ix (m.trans_eq tz.symm)).le
    rcases (ct.2.trans td).eq_or_lt with eq|z'
    · have pd : d ∈ packet F u x t := ⟨dx,(eq.ge.trans ct.2).antisymm td⟩
      exact dip c ⟨cx,ct.2.antisymm (td.trans eq.ge)⟩ ct.1 d
        (of_not_not fun l => ad (.inr ⟨pd,l⟩))
    exact V.lt _ _ cx dx z'
  · refine Subset.antisymm ?_ (fun i m => ⟨f m,.inl m⟩)
    rintro i ⟨w,h|⟨_,l⟩⟩
    · exact h
    exact Or.resolve_right (g w) l
  refine Subset.antisymm ?_ (fun i m => ⟨.inl m.1,m.2⟩)
  rintro i ⟨h|⟨w,l⟩,m⟩
  · exact ⟨h,m⟩
  exact (ok i w l m).elim
end Flank
end

#print axioms Flank.side.ne
#print axioms Flank.dip.to_escape
#print axioms Flank.split
#print axioms Flank.dip.along_lt
#print axioms Flank.sample
#print axioms Flank.downward
#print axioms Flank.recut
