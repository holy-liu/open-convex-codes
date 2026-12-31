import ReachRestrict

/-! # The two obstruction alternatives on a single band -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Reach

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}

def profile (d h : ℕ) (E : Finset I) (C : Set I → Prop) :=
  ∀ W, C W → Fintype.card W ≤ d ∧ (chosen E W).card ≤ h

def capAt (q : Bool) (F G : Family I) (E : Finset I) (d h : ℕ) :=
  ∀ x, clean F x → ∀ i, x ∈ F.dom i →
    Fintype.card (band q F G x i) ≤ d ∧ (chosen E (band q F G x i)).card ≤ h

theorem chosen_mono {B : Set I} (inc : A ⊆ B) (E : Finset I) :
    (chosen E A).card ≤ (chosen E B).card := by
  apply Finset.card_le_card_of_injOn (Set.inclusion inc)
  · intro i k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp k).2⟩
  exact (Set.inclusion_injective inc).injOn

theorem chosen_global (E : Finset I) (A : Set I) : (chosen E A).card ≤ E.card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · exact fun _ h => (Finset.mem_filter.mp h).2
  exact Subtype.val_injective.injOn

theorem profile.down (p : profile d h E C) {B : Set I} (w : C B) (inc : A ⊆ B) :
    Fintype.card A ≤ d ∧ (chosen E A).card ≤ h :=
  ⟨(Fintype.card_le_of_injective _ (Set.inclusion_injective inc)).trans (p B w).1,
    (chosen_mono inc E).trans (p B w).2⟩

theorem cap_from_code (p : profile d h E C) (same : Same F G)
    (ok : viable q F G) (r : ∀ x, clean F x → reads q F G C x) :
    capAt q F G E d h := by
  intro x c i _
  obtain ⟨y,t⟩ := pool_cut q F G x i
  have inc : band q F G x i ⊆ passes q F F.f x y ∩ passes q G G.f x (-y) := by
    rintro j ⟨m,z⟩
    have h : j ∈ row q F G x j := ⟨m,ok j x (c j m).1 (c j m).2⟩
    obtain ⟨a,b⟩ := t j ⟨z.symm ▸ h,z.subset⟩
    rw [←sub_neg_eq_add] at b
    exact ⟨⟨m,a⟩,⟨by rw [← same]; exact m,b⟩⟩
  exact p.down (r _ c y) inc

omit [Fintype I] in
theorem group_band (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (gap : Gap D a b) (hx : x ∈ Ioo a b)
    (i : I) (f : Allowed F T D u) (g : Allowed G T D v) :
    Group (change f) s a b (band q F G x i) := by
  constructor
  · intro j w
    obtain ⟨l,r⟩ := spans ed gap hx w.1
    exact ⟨ds gap.1,l,gap.2.2.1.le.trans r⟩
  · intro j w
    obtain ⟨l,r⟩ := spans ed gap hx w.1
    exact ⟨ds gap.2.1,l.trans gap.2.2.1.le,r⟩
  intro y ys hy j w k m e
  change u k y = u j y at e
  have jy : F.atK s j y := ⟨ys,across ed gap hx w.1 hy⟩
  have ky : F.atK s k y := ⟨ys,m⟩
  have pr : preserve q F G s u v := fun _ _ r e h => z.kept same f g r _ _ e.2 h.2 _
  have jk : row q F G y j = row q F G y k :=
    Subset.antisymm (antitone pr ky jy e.le) (antitone pr jy ky e.ge)
  have room : room D x y := room_gap gap (Finset.Subset.refl _) hx ⟨hy.1.le,hy.2.le⟩
    (fun m => hy.2.not_ge (gap.2.2.2 y m hy.1))
  exact ⟨across ed gap hy ky.2 hx,w.2.trans ((z.row_keep same ed room w.1).trans
      (jk.trans (z.row_keep same ed room.symm ky.2)))⟩

def each (d h m t : ℕ) := Outlet.unitCost d 2 m t * 2^h
def whole (n d h k m t : ℕ) := n*(k*(1+each d h m t))

theorem in_band {t : ℕ} (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : capAt q F G E d h)
    (f : Allowed F T D u) (g : Allowed G T D v)
    (paths : alternatives (change f) s D R E)
    (gap : Gap D a b) (r : R.card ≤ m) (c : 3^d ≤ 3^t*m) (i : I) :
    (Width.piece (change f) s i a b).card ≤ each d h m t := by
  rcases (Width.piece (change f) s i a b).eq_empty_or_nonempty with e|⟨x,w⟩
  · simp [e]
  obtain ⟨k,hx⟩ := Finset.mem_filter.mp w
  have b₁ : F.atK s i x := own_at (F := change f) k
  have act : clean F x := by
    intro j l
    obtain ⟨m,r⟩ := spans ed gap hx l
    exact ⟨m.trans_lt hx.1,hx.2.trans_le r⟩
  obtain ⟨n,w⟩ := cap x act i b₁.2
  let A := band q F G x i
  have h₁ := localized (group_band (q := q) same z ed ds gap hx i f g) gap paths
  have e : ({a,b} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have k' : 3 ^ Fintype.card A ≤ 3^t*m := (Nat.pow_le_pow_right (by decide) n).trans c
  apply (Finset.card_le_card (include_corner (show i ∈ A from ⟨b₁.2,rfl⟩))).trans
  apply (priced h₁ r e k').trans
  unfold each Outlet.unitCost
  gcongr <;> decide

theorem one_label {t : ℕ} (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : capAt q F G E d h)
    (f : Allowed F T D u) (g : Allowed G T D v)
    (paths : alternatives (change f) s D R E)
    (r : R.card ≤ m) (c : 3^d ≤ 3^t*m) (i : I) :
    (own (change f) s i).card ≤ D.card * (1+each d h m t) := by
  refine (Finset.card_le_card (cover_knots (F := change f) (D := D) ed i)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply le_trans Finset.card_biUnion_le
  have cost (p : ℝ × ℝ) (k : p ∈ gaps D) :
      (Width.piece (change f) s i p.1 p.2).card ≤ each d h m t :=
    in_band same z ed ds cap f g paths (Finset.mem_filter.mp k).2 r c i
  apply le_trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (gap_count D)

theorem all_labels {t k : ℕ} (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : capAt q F G E d h)
    (f : Allowed F T D u) (g : Allowed G T D v)
    (paths : alternatives (change f) s D R E)
    (r : R.card ≤ m) (c : 3^d ≤ 3^t*m) (b : D.card ≤ k) :
    (corners (change f) s).card ≤ whole (Fintype.card I) d h k m t := by
  let U := Finset.univ.biUnion (own (change f) s)
  have sub : corners (change f) s ⊆ U := by
    intro x hx
    obtain ⟨l,i,p,j,o,e,w,u⟩ := Finset.mem_filter.mp hx
    have eq : j = i := e
    subst j
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨l,(),p,(),?_,rfl,w,?_⟩⟩
    · exact fun _ y _ z a b e => o i y i z a b e
    exact fun _ _ y a => u i rfl y a
  apply (Finset.card_le_card sub).trans
  apply le_trans Finset.card_biUnion_le
  apply (Finset.sum_le_sum (fun i _ => one_label same z ed ds cap f g paths r c i)).trans
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,whole]
  gcongr
end Reach
end

#print axioms Reach.cap_from_code
#print axioms Reach.group_band
#print axioms Reach.in_band
#print axioms Reach.one_label
#print axioms Reach.all_labels
