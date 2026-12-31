import OutletProfile

/-! # Restoring strict order at witnesses without introducing forbidden cuts -/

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

def shift (u K : I → ℝ → ℝ) (ε : ℝ) (i : I) (x : ℝ) :=
  u i x + ε * K i x

def blend (F : Family I) (u K : I → ℝ → ℝ) (ε : ℝ) (i : I) (x : ℝ) :=
  max (F.f i x) (shift u K ε i x)

omit [Fintype I] in
theorem Profile.shift_cv (k : Profile F T R K) (f : Allowed F T D u)
    (d : 0 < ε) (i) : ConvexOn ℝ (F.dom i) (shift u K ε i) :=
  (f.cv i).add (ConvexOn.smul d.le ((k.cv i).subset (subset_univ _) (f.cv i).1))

omit [Fintype I] in
theorem Profile.shift_ct (k : Profile F T R K) (f : Allowed F T D u)
    (ε : ℝ) (i) : ContinuousOn (shift u K ε i) (F.dom i) :=
  (f.ct i).add ((k.ct i).continuousOn.const_smul ε)

omit [Fintype I] in
theorem Profile.below (k : Profile F T R K) (e : endsIn F R) (d : 0 < ε)
    (u : I → ℝ → ℝ) (i) (m : x ∈ F.dom i) : shift u K ε i x < u i x :=
  add_lt_of_neg_right _ (mul_neg_of_pos_of_neg d (k.negative e m))

omit [Fintype I] in
theorem Profile.moves (k : Profile F T R K) (e : endsIn F R) (tr : T ⊆ R)
    (f : Allowed F T D u) (d : 0 < ε) : Allowed F T D (blend F u K ε) := by
  refine ⟨fun i => (F.cv i).sup (k.shift_cv f d i),
    fun i => (F.ct i).sup (k.shift_ct f ε i),fun _ _ _ => le_max_left _ _,?_,?_⟩
  · intro i x a h
    exact max_eq_left ((k.below e d u i h).le.trans_eq (f.fix _ _ a h))
  intro i j x a b z
  apply max_le_max z
  exact add_le_add (f.ord _ _ _ a b z) (mul_le_mul_of_nonneg_left (k.weak (tr a.1) z) d.le)

omit [Fintype I] in
theorem Profile.strict (k : Profile F T R K) (f : Allowed F T D u)
    (d : 0 < ε) : strictAt F T T (blend F u K ε) := by
  intro i j x a b z w
  exact max_lt_max w (add_lt_add_of_le_of_lt (f.ord _ _ _ a b w.le)
    (mul_lt_mul_of_pos_left ((k.code i j x z).mp w) d))

theorem gentle (s : Finset ℝ) (F : Family I) (u K : I → ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ x ∈ s, F.f i x < u i x →
      F.f i x ≤ shift u K ε i x := by
  have m : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ s, F.f i x < u i x →
      F.f i x ≤ shift u K ε i x := by
    refine eventually_all.mpr fun i => s.eventually_all.mpr fun x _ => ?_
    by_cases k : F.f i x < u i x
    · filter_upwards [near_lt k 0 (K i x)] with _ h
      exact fun _ => by simpa only [shift,mul_zero,add_zero] using h.le
    exact Eventually.of_forall fun _ p => (k p).elim
  exact ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and m).exists


omit [Fintype I] in
theorem Profile.nearby (k : Profile F T R K) (c : consistent F R T)
    (m : corridor R T x) (i j) (ix : x ∈ F.dom i) (jx : x ∈ F.dom j)
    (v : F.f i x ≤ F.f j x) : K i x ≤ K j x := by
  obtain ⟨a,b,g,h,t⟩ := m
  obtain ⟨l,r,_⟩ := c _ _ g h i j _ t ix jx v
  rw [← k.linear i _ _ g x t,← k.linear j _ _ g x t]
  exact mix_mono t.1 t.2 (k.weak g.1 l) (k.weak g.2.1 r)

omit [Fintype I] in
theorem Profile.common (k : Profile F T R K) (ed : endsIn F R)
    (n : x ∉ T) (m : ¬corridor R T x) (i j) (ix : x ∈ F.dom i) :
    K i x = K j x := by
  by_cases r : x ∈ R
  · exact k.away i j x r n
  obtain ⟨a,b,g,l,h⟩ := neighbours (ed i).1 (ed i).2
    (ix.1.lt_of_ne (fun z => r (z ▸ (ed i).1)))
    (ix.2.lt_of_ne (fun z => r (z.symm ▸ (ed i).2))) r
  have c : x ∈ Ioo a b := ⟨l,h⟩
  rw [← k.linear i _ _ g x c,← k.linear j _ _ g x c]
  unfold chord
  rw [k.away i j a g.1 (fun v => m ⟨a,b,g,.inl v,c⟩),
    k.away i j b g.2.1 (fun v => m ⟨a,b,g,.inr v,c⟩)]

omit [Fintype I] in
theorem inside_cut (d : 0 < ε)
    (k : Profile F T R K) (c : consistent F R T)
    (h : Good F T D (permit q F G C D R T) u) (n : x ∉ D)
    (m : corridor R T x) (p : cut F (blend F u K ε) x A) :
    cut F F.f x A := by
  intro i l j r ix jx
  by_contra! v
  have ord : u j x ≤ u i x := by
    by_contra! z
    let B := {b | u b x < u j x}
    have a : cut F u x B := fun _ y _ w _ _ => lt_of_lt_of_le y (le_of_not_gt w)
    exact v.not_gt ((h.cuts x B a n).2 m i z j (lt_irrefl (u j x)) ix jx)
  exact (p _ l _ r ix jx).not_ge (max_le_max v (add_le_add ord
    (mul_le_mul_of_nonneg_left (k.nearby c m j i jx ix v) d.le)))


omit [Fintype I] in
theorem blend_pass (F : Family I) (u K : I → ℝ → ℝ) (ε x y : ℝ) (q : Bool) :
    passes q F (blend F u K ε) x y =
      passes q F F.f x y ∩ passes q F (shift u K ε) x y := by
  ext i
  cases q <;> simp only [passes,mem_inter_iff,mem_ofPred_eq,blend,signTest,
    Bool.false_eq_true,↓reduceIte,sub_neg,sub_nonpos,max_lt_iff,max_le_iff] <;> tauto

omit [Fintype I] in
theorem outside_cut (k : Profile F T R K) (ed : endsIn F R)
    (n : x ∉ T) (m : ¬corridor R T x)
    (p : cut F (shift u K ε) x A) : cut F u x A := by
  intro i a j b w z
  have l := p _ a _ b w z
  unfold shift at l
  rw [k.common ed n m i j w,add_lt_add_iff_right] at l
  exact l

omit [Fintype I] in
theorem at_mark (f : Allowed F T D w) (h : x ∈ T) (p : cut F w x A) :
    cut F F.f x A := by
  intro i a j b ix jx
  exact lt_of_not_ge fun z => (p i a j b ix jx).not_ge
    (f.ord j i x ⟨h,jx⟩ ⟨h,ix⟩ z)

theorem safe_blend (same : Same F G) (me : localMeet C)
    (r : reads q F G C x) (e : endsIn F R) (tr : T ⊆ R)
    (h : Good F T D (permit q F G C D R T) u)
    (co : crossing F G u v x) (n : x ∉ D)
    (k : Profile F T R K) (c : consistent F R T) (d : 0 < ε) (y : ℝ) :
    licensed q F G C x (passes q F (blend F u K ε) x y) := by
  by_cases t : x ∈ T
  · exact natural same r (at_mark (k.moves e tr h.ok d) t (passes_cut _ _ _ _ _))
  by_cases m : corridor R T x
  · exact natural same r (inside_cut d k c h n m (passes_cut _ _ _ _ _))
  have p := passes_cut q F F.f x y
  have z := outside_cut k e t m (passes_cut q F (shift u K ε) x y)
  have orig' : crossing F G F.f G.f x := fun _ _ _ _ _ => Iff.rfl
  rw [blend_pass]
  exact license_inter same r me (splits_row orig' p) (splits_row co z)
    (natural same r p) (h.cuts x _ z n).1
end Outlet
end

#print axioms Outlet.Profile.moves
#print axioms Outlet.Profile.strict
#print axioms Outlet.gentle
#print axioms Outlet.inside_cut
#print axioms Outlet.safe_blend
