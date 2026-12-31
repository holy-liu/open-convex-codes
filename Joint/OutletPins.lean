import OutletCuts

/-! # Three protected positions per pair preserve both cross comparisons on the full line -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {S : Set ℝ} {f g : ℝ → ℝ}

def room (D : Finset ℝ) (x y : ℝ) :=
  ∀ z ∈ D, (z < x ↔ z < y) ∧ (x < z ↔ y < z)

def pinned (S : Set ℝ) (f : ℝ → ℝ) (D : Finset ℝ) :=
  ∀ x ∈ S, ∀ q, signTest q (f x) → x ∉ D →
    ∃ a ∈ D, ∃ b ∈ D, a < x ∧ x < b ∧ a ∈ S ∧ b ∈ S ∧
      f a ≤ 0 ∧ f b ≤ 0 ∧ (signTest q (f a) ∨ signTest q (f b))

theorem room.symm (r : room D x y) : room D y x :=
  fun z h => ⟨(r z h).1.symm,(r z h).2.symm⟩

theorem room.eq (r : room D x y) (m : x ∈ D) : y = x :=
  le_antisymm (le_of_not_gt (fun l => lt_irrefl x ((r x m).1.mpr l)))
    (le_of_not_gt (fun l => lt_irrefl x ((r x m).2.mpr l)))

theorem room.refl (D : Finset ℝ) (x : ℝ) : room D x x :=
  fun _ _ => ⟨Iff.rfl,Iff.rfl⟩

theorem pinned.mono (p : pinned S f D) (e : D ⊆ s) :
    pinned S f s := by
  intro x a q h k
  obtain ⟨l,m,r,n,t⟩ := p x a q h (fun d => k (e d))
  exact ⟨l,e m,r,e n,t⟩

theorem pinned.transport (p : pinned S f D) (v : ConvexOn ℝ S g)
    (k : ∀ t ∈ D, t ∈ S → g t = f t) (r : room D x y)
    (m : x ∈ S) (h : signTest q (f x)) : signTest q (g y) := by
  by_cases d : x ∈ D
  · rwa [r.eq d,k _ d m]
  obtain ⟨a,l,b,u,ax,xb,sa,sb,e,j,w⟩ := p x m q h d
  have ay := (r a l).1.mp ax
  have yb := (r b u).2.mp xb
  rw [← k a l sa] at e w
  rw [← k b u sb] at j w
  cases q
  · exact below (w := false) v sa sb ay.le yb.le e j
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr (ay.trans yb).le)
  apply (v.secant_mono_aux1 sa sb ay yb).trans_lt
  rcases w with h'|h'
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr yb) h')
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ay.le) j)
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr yb.le) e)
    (mul_neg_of_pos_of_neg (sub_pos.mpr ay) h')


theorem three_positions (k : IsCompact S) (v : ContinuousOn f S) :
    ∃ D : Finset ℝ, D.card ≤ 3 ∧ pinned S f D := by
  let W := S ∩ f ⁻¹' Iic 0
  by_cases n : W.Nonempty
  · have m : IsCompact W := k.of_isClosed_subset
      (v.preimage_isClosed_of_isClosed k.isClosed isClosed_Iic) inter_subset_left
    obtain ⟨a,ha,lo⟩ := m.exists_isMinOn n continuousOn_id
    obtain ⟨b,hb,hi⟩ := m.exists_isMaxOn n continuousOn_id
    have ex : ∃ t ∈ W, ∀ x ∈ W, f x < 0 → f t < 0 := by
      by_cases h : ∃ t ∈ W, f t < 0
      · obtain ⟨t,ht,q⟩ := h
        exact ⟨t,ht,fun _ _ _ => q⟩
      exact ⟨a,ha,fun x h₁ h₂ => (h ⟨x,h₁,h₂⟩).elim⟩
    obtain ⟨t,ht,good⟩ := ex
    refine ⟨{a,t,b},?_,?_⟩
    · exact (Finset.card_insert_le ..).trans
        (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    intro x hx q h d
    have w : x ∈ W := ⟨hx,show f x ≤ 0 from by
      cases q
      · exact h
      exact LT.lt.le h⟩
    have at' : signTest q (f t) := by
      cases q
      · exact ht.2
      exact good x w h
    have ax : a < x := (show a ≤ x from lo w).lt_of_ne (by
      intro e; exact d (by rw [← e]; simp))
    have xb : x < b := (show x ≤ b from hi w).lt_of_ne (by
      intro e; exact d (by rw [e]; simp))
    rcases lt_or_gt_of_ne (show x ≠ t by intro e; exact d (by rw [e]; simp)) with xt|tx
    · exact ⟨a,by simp,t,by simp,ax,xt,ha.1,ht.1,ha.2,ht.2,.inr at'⟩
    exact ⟨t,by simp,b,by simp,tx,xb,ht.1,hb.1,ht.2,hb.2,.inl at'⟩
  refine ⟨∅,by simp,?_⟩
  intro x hx q h
  exfalso
  apply n
  refine ⟨x,hx,show f x ≤ 0 from ?_⟩
  cases q
  · exact h
  exact LT.lt.le h


def pins (F G : Family I) (D : Finset ℝ) :=
  ∀ i j, pinned (F.dom i ∩ G.dom j) (F.f i + G.f j) D

omit [Fintype I] in
theorem pins.mono (p : pins F G D) (e : D ⊆ s) : pins F G s :=
  fun i j => (p i j).mono e

omit [Fintype I] in
theorem pins.flip (p : pins F G D) : pins G F D := by
  intro i j
  rw [inter_comm,add_comm]
  exact p j i

theorem make_pins (F G : Family I) :
    ∃ D : Finset ℝ, D.card ≤ 3*(Fintype.card I)^2 ∧ pins F G D := by
  have h (e : I × I) : ∃ r : Finset ℝ, r.card ≤ 3 ∧
      pinned (F.dom e.1 ∩ G.dom e.2) (F.f e.1 + G.f e.2) r :=
    three_positions (isCompact_Icc.inter isCompact_Icc)
      (((F.ct _).mono inter_subset_left).add ((G.ct _).mono inter_subset_right))
  choose r small ok using h
  refine ⟨Finset.univ.biUnion r,?_,fun i j => (ok (i,j)).mono ?_⟩
  · apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 3)
      (fun e _ => small e)).trans
    simp [sq,mul_comm]
  exact Finset.subset_biUnion_of_mem r (Finset.mem_univ _)

omit [Fintype I] in
theorem pins.move (p : pins F G D) (f : Allowed F T D u) (g : Allowed G T D v)
    (r : room D x y) (ix : x ∈ F.dom i) (jx : x ∈ G.dom j)
    (h : signTest q (F.f i x + G.f j x)) : signTest q (u i y + v j y) := by
  have cv := (f.cv i).1.inter (g.cv j).1
  have z := ((f.cv i).subset inter_subset_left cv).add ((g.cv j).subset inter_subset_right cv)
  exact (p i j).transport (g := u i + v j) z (by
    intro t d k
    rw [Pi.add_apply,f.fix _ _ d k.1,g.fix _ _ d k.2]; rfl) r ⟨ix,jx⟩ h

omit [Fintype I] in
theorem pins.kept (p : pins F G D) (same : Same F G)
    (f : Allowed F T D u) (g : Allowed G T D v) (x : ℝ) : crossing F G u v x := by
  intro i j ix jx b
  rw [same j] at jx
  exact ⟨p.move f g (.refl _ _) ix jx,
    Width.monotone (add_le_add (f.ge i x ix) (g.ge j x jx))⟩
end Outlet
end

#print axioms Outlet.three_positions
#print axioms Outlet.make_pins
#print axioms Outlet.pins.kept
