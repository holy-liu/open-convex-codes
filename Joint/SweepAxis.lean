import Mathlib

/-! # A finite sweep along the real axis

A local transition can be taken in either direction from its centre.
The shortest subdivision has no repeated state between protected cuts.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

def Gap (s : Finset ℝ) (a b : ℝ) :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ z ∈ s, a < z → b ≤ z

def Walk (E : ℝ → ℝ → Prop) (u v : ℝ) (s : Finset ℝ) :=
  u ∈ s ∧ v ∈ s ∧ (∀ z ∈ s, u ≤ z ∧ z ≤ v) ∧ ∀ a b, Gap s a b → E a b

variable {E : ℝ → ℝ → Prop} {u v x y : ℝ} {s : Finset ℝ}

theorem extend (p : Walk E u x s) (a : x < y) (h : E x y) :
    Walk E u y (insert y s) := by
  refine ⟨Finset.mem_insert_of_mem p.1,by simp,?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|t
    · exact ⟨(p.2.2.1 x p.2.1).1.trans a.le,le_rfl⟩
    exact ⟨(p.2.2.1 _ t).1,(p.2.2.1 _ t).2.trans a.le⟩
  rintro i j ⟨i',j',l,r⟩
  rcases Finset.mem_insert.mp i' with e|ii
  · rcases Finset.mem_insert.mp j' with f|f
    · exact (l.ne (e.trans f.symm)).elim
    exact (l.not_ge (((p.2.2.1 _ f).2.trans a.le).trans e.ge)).elim
  rcases Finset.mem_insert.mp j' with rfl|jj
  · rcases (p.2.2.1 _ ii).2.eq_or_lt with e|e
    · exact e.symm ▸ h
    exact (a.not_ge (r x (Finset.mem_insert_of_mem p.2.1) e)).elim
  exact p.2.2.2 _ _ ⟨ii,jj,l,fun z g => r z (Finset.mem_insert_of_mem g)⟩

def Local (E : ℝ → ℝ → Prop) :=
  ∀ x, ∀ᶠ y in 𝓝 x, (x < y → E x y) ∧ (y < x → E y x)

theorem walk (h : Local E) (a : u ≤ v) : ∃ s, Walk E u v s := by
  let A := {x : ℝ | x ≤ v ∧ ∃ s, Walk E u x s}
  have n : A.Nonempty := by
    refine ⟨u,a,{u},by simp,by simp,by simp,?_⟩
    rintro i j ⟨e,f,l,_⟩
    exact (l.ne ((Finset.mem_singleton.mp e).trans (Finset.mem_singleton.mp f).symm)).elim
  have b : BddAbove A := ⟨v,fun _ t => t.1⟩
  let c := sSup A
  have d : c ≤ v := csSup_le n fun _ t => t.1
  obtain ⟨l,r,⟨lc,cr⟩,t⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h c)
  obtain ⟨x,⟨_,s,g⟩,lx,xc⟩ := (isLUB_csSup n b).exists_between lc
  have m : ∃ s, Walk E u c s := by
    rcases xc.eq_or_lt with e|e
    · exact ⟨s,(show x = c from e) ▸ g⟩
    exact ⟨_,extend g e ((t ⟨lx,xc.trans_lt cr⟩).2 e)⟩
  rcases d.eq_or_lt with e|e
  · rwa [← e]
  obtain ⟨y,cy,yr⟩ := exists_between (lt_min cr e)
  obtain ⟨f,g'⟩ := m
  have m' : y ∈ A := ⟨(lt_min_iff.mp yr).2.le,_,extend g' cy
    ((t ⟨lc.trans cy,(lt_min_iff.mp yr).1⟩).1 cy)⟩
  exact (cy.not_ge (le_csSup b m')).elim

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {E : ℝ → ℝ → Prop} {u v x y : ℝ} {s : Finset ℝ}

theorem shorten (p : Walk E u v s) (a : x ∈ s) (b : y ∈ s) (l : x < y)
    (g : y < v) (tr : ∀ z, y < z → E y z → E x z) :
    ∃ r, Walk E u v r ∧ r.card < s.card := by
  let r := s.filter (fun z => z ≤ x ∨ y < z)
  have i : x ∈ r := Finset.mem_filter.mpr ⟨a,.inl le_rfl⟩
  refine ⟨r,⟨Finset.mem_filter.mpr ⟨p.1,.inl (p.2.2.1 _ a).1⟩,
    Finset.mem_filter.mpr ⟨p.2.1,.inr g⟩,fun z t => p.2.2.1 _ (Finset.mem_filter.mp t).1,?_⟩,
    Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h => ?_⟩⟩
  · rintro c d ⟨j,k,m,n⟩
    obtain ⟨j',cj⟩ := Finset.mem_filter.mp j
    obtain ⟨k',dk⟩ := Finset.mem_filter.mp k
    by_cases e : c = x
    · subst c
      have yd := dk.resolve_left m.not_ge
      apply tr d yd
      exact p.2.2.2 y d ⟨b,k',yd,fun z hz yz =>
        n z (Finset.mem_filter.mpr ⟨hz,.inr yz⟩) (l.trans yz)⟩
    apply p.2.2.2 c d
    refine ⟨j',k',m,fun z hz cz => ?_⟩
    rcases cj with h|h
    · have dx := n x i (lt_of_le_of_ne h e)
      rcases le_total d z with dz|zd
      · exact dz
      exact n z (Finset.mem_filter.mpr ⟨hz,.inl (zd.trans dx)⟩) cz
    exact n z (Finset.mem_filter.mpr ⟨hz,.inr (h.trans cz)⟩) cz
  exact ((Finset.mem_filter.mp (h b)).2.elim l.not_ge (lt_irrefl y))

theorem bounded_walk {A : Type} [Fintype A] (c : ℝ → A)
    (h : Local E) (a : u ≤ v)
    (step : ∀ x y, x < y → c x = c y → ∀ z, y < z → E y z → E x z) :
    ∃ s, Walk E u v s ∧ s.card ≤ Fintype.card A + 1 := by
  have b : ∃ n, ∃ s, Walk E u v s ∧ s.card = n := by
    obtain ⟨s,t⟩ := walk h a
    exact ⟨_,s,t,rfl⟩
  obtain ⟨s,t,r⟩ := Nat.find_spec b
  have d {x y : ℝ} (i : x ∈ s.erase v) (j : y ∈ s.erase v)
      (l : x < y) (e : c x = c y) : False := by
    obtain ⟨n,k⟩ := Finset.mem_erase.mp j
    obtain ⟨q,m,p⟩ := shorten t (Finset.mem_erase.mp i).2 k l
      (lt_of_le_of_ne (t.2.2.1 _ k).2 n) (step x y l e)
    exact p.not_ge (r.trans_le (Nat.find_min' b ⟨q,m,rfl⟩))
  have z : (s.erase v).card ≤ (Finset.univ : Finset A).card := by
    apply Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _)
    intro x i y j e
    exact le_antisymm (le_of_not_gt fun l => d j i l e.symm) (le_of_not_gt fun l => d i j l e)
  refine ⟨s,t,?_⟩
  rw [Finset.card_erase_of_mem t.2.1,Finset.card_univ] at z
  omega

theorem neighbours (a : u ∈ s) (b : v ∈ s) (l : u < x) (r : x < v) (n : x ∉ s) :
    ∃ i j, Gap s i j ∧ i < x ∧ x < j := by
  obtain ⟨i,t,e⟩ := Finset.exists_max_image (s.filter (· < x)) id
    ⟨u,Finset.mem_filter.mpr ⟨a,l⟩⟩
  obtain ⟨j,h,f⟩ := Finset.exists_min_image (s.filter (x < ·)) id
    ⟨v,Finset.mem_filter.mpr ⟨b,r⟩⟩
  obtain ⟨i',ix⟩ := Finset.mem_filter.mp t
  obtain ⟨j',xj⟩ := Finset.mem_filter.mp h
  refine ⟨i,j,⟨i',j',ix.trans xj,fun z hz iz => ?_⟩,ix,xj⟩
  rcases lt_trichotomy z x with d|d|d
  · exact (iz.not_ge (e z (Finset.mem_filter.mpr ⟨hz,d⟩))).elim
  · exact (n (d ▸ hz)).elim
  exact f z (Finset.mem_filter.mpr ⟨hz,d⟩)

end SweepAxis
end
#print axioms SweepAxis.bounded_walk
#print axioms SweepAxis.neighbours
