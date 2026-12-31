import OutletMax

/-! # Continuous separation near a common exposed height -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}

/-- The obstruction predicate is allowed to change at the finite set of marks. -/
def locally (Q : ℝ → Set I → Prop) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, ∀ A, Q x A ↔ Q y A

def plank (x t p : ℝ) (y : ℝ) := t + p*(y-x)

def packet (F : Family I) (u : I → ℝ → ℝ) (x t : ℝ) :=
  {j | x ∈ F.dom j ∧ u j x = t}

def climbs (F : Family I) (u : I → ℝ → ℝ) (x t p : ℝ) :=
  {j | j ∈ packet F u x t ∧ ∀ y ∈ F.dom j, y ≠ x → plank x t p y < u j y}

omit [Fintype I] in
theorem plank_mix (l : a < y) (r : y < b) :
    mix a b y (plank x t p a) (plank x t p b) = plank x t p y := by
  unfold plank mix
  field_simp [sub_ne_zero.mpr (l.trans r).ne']
  ring

omit [Fintype I] in
theorem recognize (u₀ : Allowed F T D u) (ed : endsIn F s) (ff : straight F s u)
    (hx : x ∈ s) (e : regular (change u₀) s p) (q : j ∈ packet F u x (u i x))
    (n : ¬escape (change u₀) s x p i j) : j ∈ climbs F u x (u i x) p := by
  have lt (z : ℝ) (m : F.atK s j z) (r : z ≠ x) : plank x (u i x) p z < u j z := by
    have k : (change u₀).atK s j x := ⟨hx,q.1⟩
    have t : value (change u₀) p j x < value (change u₀) p j z :=
      (le_of_not_gt fun v => n ⟨k,q.2,z,m,v⟩).lt_of_ne (e _ _ _ _ k m r.symm)
    change u j x - p*x < u j z - p*z at t
    have w : u j x = u i x := q.2
    unfold plank
    linarith only [w,t]
  refine ⟨q,?_⟩
  intro z m v
  by_cases k : z ∈ s
  · exact lt z ⟨k,m⟩ v
  have bnd := ed j
  have l := m.1.lt_of_ne fun a => k (a ▸ bnd.1)
  have r := m.2.lt_of_ne fun b => k (b.symm ▸ bnd.2)
  obtain ⟨c,d,g,h,w⟩ := neighbours bnd.1 bnd.2 l r k
  obtain ⟨b,c'⟩ := spans ed g ⟨h,w⟩ m
  have ql : F.atK s j c := ⟨g.1,b,h.le.trans m.2⟩
  have qr : F.atK s j d := ⟨g.2.1,m.1.trans w.le,c'⟩
  rw [←ff c d g j z ⟨h,w⟩ m,←plank_mix h w]
  have weak (a) (s₀ : F.atK s j a) : plank x (u i x) p a ≤ u j a := by
    by_cases t : a = x
    · subst a
      simpa [plank] using q.2.symm.le
    exact (lt a s₀ t).le
  refine mix_order h w _ _ _ _ (weak _ ql) (weak _ qr) ?_
  by_cases t : c = x
  · exact .inr (lt _ qr (g.2.2.1.ne' ∘ (·.trans t.symm)))
  exact .inl (lt _ ql t)



structure closeAt (F : Family I) (u : I → ℝ → ℝ) (x y : ℝ) : Prop where
  dom : ∀ i, x ∈ F.dom i ↔ y ∈ F.dom i
  lt : ∀ i j, x ∈ F.dom i → x ∈ F.dom j → u i x < u j x → u i y < u j y

omit [Fintype I] in
theorem interior (ed : endsIn F D) (d : x ∉ D) (m : x ∈ F.dom i) :
    F.dom i ∈ 𝓝 x :=
  Icc_mem_nhds (m.1.lt_of_ne fun h => d (h ▸ (ed i).1))
    (m.2.lt_of_ne fun h => d (h.symm ▸ (ed i).2))

theorem close_near (ed : endsIn F D) (d : x ∉ D) (h : Allowed F T D u) :
    ∀ᶠ y in 𝓝 x, closeAt F u x y := by
  have a : ∀ᶠ y in 𝓝 x, ∀ i, x ∈ F.dom i ↔ y ∈ F.dom i := by
    apply eventually_all.mpr
    intro i
    by_cases m : x ∈ F.dom i
    · filter_upwards [interior ed d m] with y hy using iff_of_true m hy
    have k : IsClosed (F.dom i) := isClosed_Icc
    filter_upwards [k.isOpen_compl.mem_nhds (mem_compl m)] with y hy using iff_of_false m hy
  have b : ∀ᶠ y in 𝓝 x, ∀ i j, x ∈ F.dom i → x ∈ F.dom j →
      u i x < u j x → u i y < u j y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases l : x ∈ F.dom i ∧ x ∈ F.dom j ∧ u i x < u j x
    · have z := ((h.ct i _ l.1).continuousAt (interior ed d l.1)).eventually_lt
        ((h.ct j _ l.2.1).continuousAt (interior ed d l.2.1)) l.2.2
      filter_upwards [z] with y e using fun _ _ _ => e
    exact Eventually.of_forall fun _ r t q => (l ⟨r,t,q⟩).elim
  filter_upwards [a,b] with y k l using ⟨k,l⟩

theorem shield (ed : endsIn F D) (d : x ∉ D) (h : Allowed F T D u) (t p : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ i, x ∈ F.dom i → t < u i x →
      plank x t p y + δ < u i y := by
  have bound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, t < u i x → t + δ < u i x := by
    apply eventually_all.mpr
    intro i
    by_cases e : t < u i x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr e))]
        with y hy using fun _ => by rw [add_comm]; exact lt_sub_iff_add_lt.mp hy
    exact Eventually.of_forall fun _ m => (e m).elim
  obtain ⟨δ,r,k⟩ := (bound.and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin)).exists
  refine ⟨δ,k,eventually_all.mpr fun i => ?_⟩
  by_cases l : x ∈ F.dom i ∧ t < u i x
  · have c : ContinuousAt (fun y => plank x t p y + δ) x := by unfold plank; fun_prop
    have z := c.eventually_lt ((h.ct i _ l.1).continuousAt (interior ed d l.1))
      (by simpa [plank] using r i l.2)
    filter_upwards [z] with y e using fun _ _ => e
  exact Eventually.of_forall fun _ m h => (l ⟨m,h⟩).elim



theorem thin (h : Allowed F T D u) (t p : ℝ) {N : Set ℝ} (o : IsOpen N) (m : x ∈ N) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j ∈ climbs F u x t p, ∀ y ∈ F.dom j, y ∉ N →
      plank x t p y + δ ≤ u j y := by
  apply eventually_all.mpr
  intro j
  by_cases e : j ∈ climbs F u x t p ∧ (F.dom j \ N).Nonempty
  · have k : IsCompact (F.dom j \ N) := isCompact_Icc.diff o
    have ct : ContinuousOn (fun z => u j z - plank x t p z) (F.dom j \ N) :=
      ((h.ct j).mono Set.sdiff_subset).sub (by unfold plank; fun_prop)
    obtain ⟨y,i,l⟩ := k.exists_isMinOn e.2 ct
    have r := e.1.2 y i.1 (fun v => i.2 (v.symm ▸ m))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr r))]
      with δ d
    intro _ z a b
    have f : δ ≤ u j z - plank x t p z :=
      (show δ < u j y - plank x t p y from d).le.trans (l ⟨a,b⟩)
    linarith only [f]
  exact Eventually.of_forall fun _ r z i a => (e ⟨r,z,i,a⟩).elim

omit [Fintype I] in
theorem cross_near (h : Allowed F T D u) (q : j ∈ packet F u x (u i x))
    (e : escape (change h) s x p i j) {M : ℝ → Prop} (m : ∀ᶠ y in 𝓝 x, M y) :
    ∃ y, M y ∧ y ≠ x ∧ u j y < plank x (u i x) p y := by
  obtain ⟨l,_,z,w,g⟩ := e
  change u j z - p*z < u j x - p*x at g
  have E : u j x = u i x := q.2
  rcases lt_trichotomy z x with r|r|r
  · obtain ⟨y,b,k⟩ := ((eventually_nhdsWithin_of_eventually_nhds m).and
        (show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo z x from Ioo_mem_nhdsLT r)).exists
    have t := (h.cv j).secant_mono_aux1 w.2 l.2 k.1 k.2
    have v := mul_lt_mul_of_pos_left g (sub_pos.mpr k.2)
    refine ⟨y,b,k.2.ne,?_⟩
    unfold plank
    rw [←E]
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.le)
    linarith only [t,v]
  · subst z
    exact (lt_irrefl _ g).elim
  obtain ⟨y,b,k⟩ := ((eventually_nhdsWithin_of_eventually_nhds m).and
      (show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x z from Ioo_mem_nhdsGT r)).exists
  have t := (h.cv j).secant_mono_aux1 l.2 w.2 k.1 k.2
  have v := mul_lt_mul_of_pos_left g (sub_pos.mpr k.1)
  refine ⟨y,b,k.1.ne',?_⟩
  unfold plank
  rw [←E]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr r.le)
  linarith only [t,v]

end Outlet
end

#print axioms Outlet.recognize
#print axioms Outlet.close_near
#print axioms Outlet.shield
#print axioms Outlet.thin
#print axioms Outlet.cross_near
