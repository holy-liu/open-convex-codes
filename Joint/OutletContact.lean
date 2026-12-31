import OutletOutput

/-! # Compressing the maximum of the old side and the perturbed side -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}
open Restore
variable {f g : ℝ → ℝ} {δ ε : ℝ}
variable {K : I → ℝ → ℝ}
variable {r M : Finset ℝ} {c d z : ℝ}

theorem compress_line (h : straight F s F.f)
    (e : endsIn F r) (cr : corners F s ⊆ r) (rs : r ⊆ s) : straight F r F.f := by
  intro a b g i x k m
  obtain ⟨u,v⟩ := spans e g k m
  have ha : a ∈ F.dom i := ⟨u,g.2.2.1.le.trans v⟩
  have hb : b ∈ F.dom i := ⟨u.trans g.2.2.1.le,v⟩
  by_cases p : x ∈ s
  · exact ExpSweep.straight cr rs i g ha hb p k.1.le k.2.le
  obtain ⟨c,d,t,l,q⟩ := neighbours (rs g.1) (rs g.2.1) k.1 k.2 p
  have ac : a ≤ c := le_of_not_gt fun z => (k.1.trans q).not_ge (t.2.2.2 _ (rs g.1) z)
  have db := t.2.2.2 _ (rs g.2.1) (l.trans k.2)
  rw [← affine_chord _ g.2.2.1 l q,ExpSweep.straight cr rs i g ha hb t.1 ac
    (l.trans k.2).le,ExpSweep.straight cr rs i g ha hb t.2.1 (k.1.trans q).le db]
  exact h _ _ t _ _ ⟨l,q⟩ m

omit [Fintype I] in
theorem sub_gap (e : endsIn F r) (rs : r ⊆ s) (h : Gap s a b)
    (k : x ∈ Ioo a b) (m : x ∈ F.dom i) :
    ∃ c d, Gap r c d ∧ c ≤ a ∧ b ≤ d ∧ c ∈ F.dom i ∧ d ∈ F.dom i := by
  obtain ⟨u,v⟩ := spans (ends_mono e rs) h k m
  have p : x ∉ r := fun z => k.2.not_ge (h.2.2.2 _ (rs z) k.1)
  obtain ⟨c,d,g,l,q⟩ := neighbours (e i).1 (e i).2 (u.trans_lt k.1)
    (k.2.trans_le v) p
  obtain ⟨t,w⟩ := spans e g ⟨l,q⟩ m
  have ca := le_of_not_gt fun z => (l.trans k.2).not_ge (h.2.2.2 _ (rs g.1) z)
  exact ⟨c,d,g,ca,h.2.2.2 _ (rs g.2.1) (k.1.trans q),
    ⟨t,g.2.2.1.le.trans w⟩,t.trans g.2.2.1.le,w⟩

omit [Fintype I] in
theorem line_closed (h : straight F r u) (p : Gap r c d) (l : c ∈ F.dom i)
    (t : d ∈ F.dom i) (a : c ≤ x) (b : x ≤ d) : chord (u i) c d x = u i x := by
  rcases a.eq_or_lt with e|z
  · rw [←e,chord_left _ p.2.2.1]
  rcases b.eq_or_lt with e|y
  · rw [e,chord_right _ p.2.2.1]
  exact h _ _ p i x ⟨z,y⟩ ⟨l.1.trans a,b.trans t.2⟩

omit [Fintype I] in
theorem straight.refine (h : straight F r u) (e : endsIn F r) (rs : r ⊆ s) :
    straight F s u := by
  intro a b g i x k m
  obtain ⟨c,d,p,l,t,v,w⟩ := sub_gap e rs g k m
  have z := line_closed h p v w (l.trans k.1.le) (k.2.le.trans t)
  rw [← z,← affine_chord _ p.2.2.1 k.1 k.2,line_closed h p v w l
    (g.2.2.1.le.trans t),line_closed h p v w (l.trans g.2.2.1.le) t]
  rfl


omit [Fintype I] in
theorem straight.add_shift (h : straight F r u) (v : straight F r K) :
    straight F r (shift u K ε) := by
  intro a b g i x k m
  unfold chord shift
  rw [← h _ _ g i x k m,← v _ _ g i x k m]
  unfold chord mix
  ring

omit [Fintype I] in
theorem touch {S : Set ℝ} (cv : ConvexOn ℝ S f) (cap : ∀ t ∈ S, f t ≤ g t)
    (l : c ∈ S) (r : d ∈ S) (m : c < a) (n : a < d) (e : g a ≤ f a)
    (ff : ∀ t, c ≤ t → t ≤ d → chord g c d t = g t)
    (hx : x ∈ S) (u : c ≤ x) (v : x ≤ d) : f x = g x := by
  apply le_antisymm (cap x hx)
  have z : g a ≤ f a := e
  rcases lt_trichotomy x a with k|k|k
  · have y := affine_chord g (c := c) (d := d) (m.trans n) k n
    rw [ff x u v,ff d (m.trans n).le le_rfl,ff a m.le n.le] at y
    have y' : (d-x) * g a = (d-a)*g x + (a-x)*g d := by
      rw [mul_comm]
      exact ((div_eq_iff (sub_ne_zero.mpr (k.trans n).ne')).mp y).symm
    have h := cv.secant_mono_aux1 hx r k n
    apply le_of_mul_le_mul_left _ (sub_pos.mpr n)
    linarith only [h,y',mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (k.trans n).le),
      mul_le_mul_of_nonneg_left (cap d r) (sub_nonneg.mpr k.le)]
  · exact k.symm ▸ e
  have y := affine_chord g (c := c) (d := d) (m.trans n) m k
  rw [ff c le_rfl (m.trans n).le,ff x u v,ff a m.le n.le] at y
  have y' : (x-c) * g a = (x-a)*g c + (a-c)*g x := by
    rw [mul_comm]
    exact ((div_eq_iff (sub_ne_zero.mpr (m.trans k).ne')).mp y).symm
  have h := cv.secant_mono_aux1 l hx m k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr m)
  linarith only [h,y',mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (m.trans k).le),
    mul_le_mul_of_nonneg_left (cap c l) (sub_nonneg.mpr k.le)]


theorem interior_edges (rs : r ⊆ s) (h : Gap (enlarge s r) a b)
    (m : ¬Gap s a b) : a ∉ r ∧ b ∉ r := by
  have e := enlarged_sub rs
  have u := e h.1
  have v := e h.2.1
  constructor
  · intro p
    obtain ⟨t,z,w⟩ := next_gap u v h.2.2.1
    have l := h.2.2.2 t (next_in z (.inl p)
      (Finset.Subset.refl (enlarge s r))).2 z.2.2.1
    exact m ((w.antisymm l) ▸ z)
  intro p
  obtain ⟨t,z,w⟩ := prev_gap v u h.2.2.1
  have l : t ≤ a := le_of_not_gt fun k => z.2.2.1.not_ge
    (h.2.2.2 t (next_in z (.inr p) (Finset.Subset.refl (enlarge s r))).1 k)
  exact m ((l.antisymm w) ▸ z)

theorem core_in (s r : Finset ℝ) : r ⊆ enlarge s r :=
  Finset.subset_union_left.trans Finset.subset_union_left

omit [Fintype I] in
theorem contact_line (ed : endsIn F r) (rs : r ⊆ s)
    (f₀ : straight F s F.f) (ord : less F F.f u)
    (w : straight F r u) (j : straight F r v)
    (small : ∀ i, ∀ x ∈ s, F.f i x < u i x → F.f i x ≤ v i x)
    (p : Gap (enlarge s r) a b) (k : x ∈ Ioo a b) (m : x ∈ F.dom i) :
    max (chord (F.f i) a b x) (chord (v i) a b x) = max (F.f i x) (v i x) := by
  have em := core_in s r
  have e := enlarged_sub rs
  rw [straight.refine j ed em _ _ p _ _ k m]
  by_cases g : Gap s a b
  · rw [f₀ _ _ g _ _ k m]
  obtain ⟨l,t⟩ := interior_edges rs p g
  obtain ⟨c,d,g₀,ca,bd,cl,dl⟩ := sub_gap ed em p k m
  have ca' : c < a := ca.lt_of_ne (fun q => l (q ▸ g₀.1))
  have bd' : b < d := bd.lt_of_ne (fun q => t (q.symm ▸ g₀.2.1))
  have ab := p.2.2.1
  have ha : a ∈ F.dom i := ⟨cl.1.trans ca,(ab.le.trans bd).trans dl.2⟩
  have hb : b ∈ F.dom i := ⟨cl.1.trans (ca.trans ab.le),bd.trans dl.2⟩
  have solve (y : ℝ) (cy : c < y) (yd : y < d) (f : u i y ≤ F.f i y) :
      chord (F.f i) a b x = F.f i x := by
    have eq (z) (n : z ∈ F.dom i) (q : c ≤ z) (o : z ≤ d) :=
      touch (F.cv i) (ord i) cl dl cy yd f (fun _ => line_closed w g₀ cl dl) n q o
    unfold chord
    rw [eq a ha ca (ab.le.trans bd),eq b hb (ca.trans ab.le) bd,
      eq x m (ca.trans k.1.le) (k.2.le.trans bd)]
    exact straight.refine w ed em _ _ p _ _ k m
  by_cases z : F.f i a < u i a
  · by_cases y : F.f i b < u i b
    · have cmp : chord (F.f i) a b x ≤ v i x := (mix_mono k.1 k.2
        (small i a (e p.1) z) (small i b (e p.2.1) y)).trans_eq
        (straight.refine j ed em _ _ p _ _ k m)
      rw [max_eq_right cmp,max_eq_right ((convex_chord (F.cv i) ha hb k).trans cmp)]
    rw [solve b (ca.trans_lt ab) bd' (le_of_not_gt y)]
  rw [solve a ca' (ab.trans_le bd) (le_of_not_gt z)]
end Outlet
end

#print axioms Outlet.compress_line
#print axioms Outlet.touch
#print axioms Outlet.interior_edges
#print axioms Outlet.contact_line
