import FlankTransfer

/-! # Ineligible extremes and reconstruction at the last contact -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}

/-- Candidates are labels which can be exposed at this height by a
regular slope with no obstruction from a selected label. -/
def eligible (F : Family I) (s : Finset ℝ) (E : Finset I) (x t : ℝ) (i : I) :=
  F.f i x = t ∧ ∃ p, regular F s p ∧ Wins F s {i} x p i ∧
    ¬∃ j ∈ E, escape F s x p i j

def order (r : Bool) (p : ℝ) := if r then -p else p

omit [Fintype I] in
theorem dip.lower (v : dip F s x p i j r) (m : order r q ≤ order r p)
    (e : F.f k x = F.f i x) : dip F s x q k j r := by
  obtain ⟨h,u,y,l,d,w⟩ := v
  refine ⟨h,u.trans e.symm,y,l,lt_of_not_ge ?_,w⟩
  intro le
  apply d.not_ge
  apply transport le
  cases r
  · exact mul_nonneg (sub_nonneg.mpr (show q ≤ p from m)) (sub_nonneg.mpr (show y < x from w).le)
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (neg_le_neg_iff.mp (show -q ≤ -p from m))) (sub_nonpos.mpr (show x < y from w).le)

omit [Fintype I] in
theorem omitted (w : Wins F s A x p i) (e : escape F s x p i j) : j ∉ A := by
  obtain ⟨_,g,y,m,h⟩ := e
  intro v
  exact h.not_ge ((show value F p j x = value F p i x by simp [value,g]).trans_le
    (w.2.2 j v y m))

theorem extremes (g : two F s D R E) (d : x ∉ D) (b : x ∉ R)
    (h : regular F s p) (w : Wins F s A x p i)
    (n : ¬∃ j ∈ E, escape F s x p i j) (r : Bool) :
    ∃ j, dip F s x p i j r ∧ ¬eligible F s E x (F.f i x) j := by
  by_contra bad
  let K := Finset.univ.filter fun j => dip F s x p i j r
  have e : ∀ j : I, ∃ q, j ∈ K → regular F s q ∧ Wins F s {j} x q j ∧
      ¬∃ l ∈ E, escape F s x q j l := by
    intro j
    by_cases v : j ∈ K
    · have u : eligible F s E x (F.f i x) j := of_not_not fun a =>
        bad ⟨j,(Finset.mem_filter.mp v).2,a⟩
      obtain ⟨q,f⟩ := u.2
      exact ⟨q,fun _ => f⟩
    exact ⟨p,fun l => (v l).elim⟩
  choose f hf using e
  let V := insert p (K.image f)
  obtain ⟨q,m,t⟩ := Finset.exists_max_image V (order r) (Finset.insert_nonempty _ _)
  have le := t p (Finset.mem_insert_self _ _)
  have pick : ∃ j, dip F s x q i j r := by
    rcases Finset.mem_insert.mp m with a|a
    · rw [a]
      exact (g.2 _ _ _ _ d b h w).resolve_left n r
    obtain ⟨j,u,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨reg,win,none⟩ := hf _ u
    obtain ⟨k,dip⟩ := (g.2 _ _ _ _ d b reg win).resolve_left none r
    exact ⟨k,dip.lower le_rfl (Finset.mem_filter.mp u).2.2.1.symm⟩
  obtain ⟨j,a⟩ := pick
  have u : j ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.lower le rfl⟩
  have v := a.lower (t _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f u))) a.2.1
  obtain ⟨_,_,z,l,c,_⟩ := v
  have win := (hf j u).2.1
  exact c.not_ge (win.2.2 j win.1 z l)
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}

/-- Reading a pair of possible origins in opposite orders on the two sides. -/
def earlier (r : Bool) (i k : I) :=
  if r then Fintype.equivFin I i ≤ Fintype.equivFin I k
  else Fintype.equivFin I k ≤ Fintype.equivFin I i

theorem earlier.self (r : Bool) (i : I) : earlier r i i := by simp [earlier]

theorem earlier.compare (i k : I) : ∃ r, earlier r i k := by
  rcases le_total (Fintype.equivFin I i) (Fintype.equivFin I k) with h|h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

theorem earlier.unique (a : earlier r i k) (b : earlier r k i) : i = k := by
  apply (Fintype.equivFin I).injective
  cases r
  · exact le_antisymm b a
  exact le_antisymm a b

def decode (P : I → Prop) (j : I) (r : Bool) (B : Finset I) (i : I) :=
  i ≠ j ∧ P i ∧ (i ∉ B → ∀ k, P k → k = i) ∧
    ∀ k ∈ B, k ≠ j → P k → earlier r i k

theorem decode.unique {P : I → Prop} (a : decode P j r B i) (b : decode P j r B k) : i = k := by
  by_cases u : i ∈ B
  · by_cases v : k ∈ B
    · exact earlier.unique (a.2.2.2 k v b.1 b.2.1) (b.2.2.2 i u a.1 a.2.1)
    exact b.2.2.1 v i a.2.1
  exact (a.2.2.1 u k b.2.1).symm

def tied (F : Family I) (s : Finset ℝ) (x t : ℝ) (k : I) :=
  F.atK s k x ∧ F.f k x = t

def content (F : Family I) (s : Finset ℝ) (E : Finset I) (x : ℝ) (j : I)
    (r : Bool) (A B : Finset I) :=
  if j ∈ E then B.erase j = A else
    ∃ i, decode (eligible F s E x (F.f j x)) j r B i ∧
      ∀ k, k ∈ A ↔ k = i ∨ (k ∈ B ∧ ¬tied F s x (F.f j x) k)

theorem content.unique (a : content F s E x j r A B) (b : content F s E x j r H B) : A = H := by
  unfold content at a b
  by_cases e : j ∈ E
  · rw [if_pos e] at a b
    exact a.symm.trans b
  rw [if_neg e] at a b
  obtain ⟨i,t,w⟩ := a
  obtain ⟨k,u,c⟩ := b
  obtain rfl := t.unique u
  exact Finset.ext fun l => (w l).trans (c l).symm

/-- The previous contact is the last tie with a second destination label
on the indicated side of the minimizing abscissa. -/
structure Passage (F : Family I) (s : Finset ℝ) (x : ℝ) (j : I)
    (B : Finset I) (y : ℝ) (r : Bool) : Prop where
  start : F.atK s j x
  dir : side r x y
  origin : Origin F s (flat B) y j
  contact : ∃ k ∈ B, k ≠ j ∧ tied F s x (F.f j x) k
  strict : ∀ z ∈ s, (z ∈ Ioo x y ∨ z ∈ Ioo y x) →
    ∀ k ∈ B, k ≠ j → z ∈ F.dom k → F.f j z < F.f k z

omit [Fintype I] in
theorem Passage.miss (a : Passage F s x j B y r) (b : Passage F s z j B y r) :
    ¬(z ∈ Ioo x y ∨ z ∈ Ioo y x) := by
  obtain ⟨k,m,e,h⟩ := b.contact
  exact fun t => (a.strict z b.start.1 t _ m e h.1.2).ne h.2.symm

omit [Fintype I] in
theorem Passage.unique (a : Passage F s x j B y r) (b : Passage F s z k B y r) :
    j = k ∧ x = z := by
  obtain rfl := unique_origin a.origin b.origin
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy x z with l|l|l
  · cases r
    · exact (b.miss a (.inr ⟨a.dir,l⟩)).elim
    exact (a.miss b (.inl ⟨l,b.dir⟩)).elim
  · exact l
  cases r
  · exact (a.miss b (.inr ⟨b.dir,l⟩)).elim
  exact (b.miss a (.inl ⟨l,a.dir⟩)).elim
end Flank
end

#print axioms Flank.dip.lower
#print axioms Flank.omitted
#print axioms Flank.extremes
#print axioms Flank.earlier.self
#print axioms Flank.earlier.compare
#print axioms Flank.earlier.unique
#print axioms Flank.decode.unique
#print axioms Flank.content.unique
#print axioms Flank.Passage.miss
#print axioms Flank.Passage.unique
