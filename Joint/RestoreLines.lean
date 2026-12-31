import RestoreData

/-! # Extending the sampled data without introducing distant corners -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

omit [Fintype I] in
theorem lower_line (cv : dataConvex F s w) (i : I)
    (ha : F.atK s i a) (hb : F.atK s i b) (g : Gap s a b) (z : ℝ)
    (hz : F.atK s i z) : chord (w i) a b z ≤ w i z := by
  have k := g.2.2.1
  rcases lt_trichotomy z a with l|l|l
  · have t := cv i z a b hz ha hb l k
    unfold bend at t
    apply (div_le_iff₀ (sub_pos.mpr k)).mpr
    linarith only [t]
  · rw [l,chord_left _ k]
  rcases (g.2.2.2 _ hz.1 l).eq_or_lt with r|r
  · rw [←r,chord_right _ k]
  have t := cv i a b z ha hb hz k r
  unfold bend at t
  apply (div_le_iff₀ (sub_pos.mpr k)).mpr
  linarith only [t]

theorem chord_convex (f : ℝ → ℝ) (a b : ℝ) {A : Set ℝ} (h : Convex ℝ A) :
    ConvexOn ℝ A (chord f a b) := by
  refine ⟨h,?_⟩
  intro y _ z _ m n _ _ e
  simp only [chord,mix,smul_eq_mul]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  linear_combination -((b*f a - a*f b) * (b-a)⁻¹) * e

theorem next_gap (hx : x ∈ s) (hr : b ∈ s) (k : x < b) :
    ∃ y, Gap s x y ∧ y ≤ b := by
  obtain ⟨y,t,m⟩ := Finset.exists_min_image (s.filter (x < ·)) id
    ⟨b,Finset.mem_filter.mpr ⟨hr,k⟩⟩
  obtain ⟨h,j⟩ := Finset.mem_filter.mp t
  exact ⟨y,⟨hx,h,j,fun _ w l => m _ (Finset.mem_filter.mpr ⟨w,l⟩)⟩,
    m _ (Finset.mem_filter.mpr ⟨hr,k⟩)⟩

theorem prev_gap (hx : x ∈ s) (hl : a ∈ s) (k : a < x) :
    ∃ y, Gap s y x ∧ a ≤ y := by
  obtain ⟨y,t,m⟩ := Finset.exists_max_image (s.filter (· < x)) id
    ⟨a,Finset.mem_filter.mpr ⟨hl,k⟩⟩
  obtain ⟨h,j⟩ := Finset.mem_filter.mp t
  exact ⟨y,⟨h,hx,j,fun z w l => le_of_not_gt fun o =>
    l.not_ge (m z (Finset.mem_filter.mpr ⟨w,o⟩))⟩,m _ (Finset.mem_filter.mpr ⟨hl,k⟩)⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

omit [Fintype I] in
theorem extend_one (ds : D ⊆ s) (ed : endsIn F D) (h : Allowed F s D u)
    (t : Data F s D T u w) (i : I) (r : Finset ℝ) :
    ∃ f, ConvexOn ℝ (F.dom i) f ∧ ContinuousOn f (F.dom i) ∧
      (∀ x ∈ F.dom i, F.f i x ≤ f x) ∧
      (∀ x, F.atK s i x → f x ≤ w i x) ∧
      (∀ x ∈ r, F.atK s i x → w i x ≤ f x) := by
  induction r using Finset.induction_on with
  | empty => exact ⟨F.f i,F.cv i,F.ct i,fun _ _ => le_rfl,fun x k => (t.box i x k).1,
      fun x m => (Finset.notMem_empty x m).elim⟩
  | @insert x r _ ih =>
    obtain ⟨f,c,a,p,q,z⟩ := ih
    by_cases k : F.atK s i x ∧ x < F.r i
    · obtain ⟨y,g,e⟩ := next_gap k.1.1 (ds (ed i).2) k.2
      have ky : F.atK s i y := ⟨g.2.1,k.1.2.1.trans g.2.2.1.le,e⟩
      let L := chord (w i) x y
      have lc : ContinuousOn L (F.dom i) := by unfold L chord mix; fun_prop
      refine ⟨f ⊔ L,c.sup (chord_convex _ _ _ c.1),a.sup lc,
        fun b t => (p b t).trans (le_max_left _ _),
        fun b m => max_le (q b m) (lower_line t.cv i k.1 ky g b m),?_⟩
      intro b j m
      rcases Finset.mem_insert.mp j with rfl|v
      · exact (chord_left _ g.2.2.1).symm.le.trans (le_max_right _ _)
      exact (z _ v m).trans (le_max_left _ _)
    refine ⟨f,c,a,p,q,?_⟩
    intro b j m
    rcases Finset.mem_insert.mp j with eq|v
    · subst b
      have o : x = F.r i := m.2.2.eq_of_not_lt fun l => k ⟨m,l⟩
      have r : x ∈ D := o.symm ▸ (ed i).2
      exact (t.box i x m).2.trans ((h.fix _ _ r m.2).le.trans (p x m.2))
    exact z b v m

omit [Fintype I] in
theorem extend_samples (ds : D ⊆ s) (ed : endsIn F D) (h : Allowed F s D u)
    (t : Data F s D T u w) :
    ∃ v, Allowed F s D v ∧ ∀ i x, F.atK s i x → v i x = w i x := by
  choose v c a p q z using fun i => extend_one ds ed h t i s
  have e (i x) (m : F.atK s i x) : v i x = w i x := le_antisymm (q i x m) (z i x m.1 m)
  refine ⟨v,⟨c,a,p,?_,?_⟩,e⟩
  · intro i x r m
    exact le_antisymm ((q i x ⟨ds r,m⟩).trans ((t.box i x ⟨ds r,m⟩).2.trans
      (h.fix _ _ r m).le)) (p i x m)
  intro i j x b k m
  rw [e i x b,e j x k]
  exact t.weak i j x b k m
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

omit [Fintype I] in
theorem smooth {i : I} (l : Gap s a x) (r : Gap s x b)
    (ha : a ∈ F.dom i) (hb : b ∈ F.dom i) (z : x ∉ own F s i) :
    bend (F.f i) a x b = 0 := by
  have e : Gap (s.erase x) a b := by
    refine ⟨Finset.mem_erase.mpr ⟨l.2.2.1.ne,l.1⟩,Finset.mem_erase.mpr
      ⟨r.2.2.1.ne',r.2.1⟩,l.2.2.1.trans r.2.2.1,?_⟩
    intro y m t
    obtain ⟨k,v⟩ := Finset.mem_erase.mp m
    exact r.2.2.2 _ v ((l.2.2.2 _ v t).lt_of_ne k.symm)
  have k : corners (alone F i) s ⊆ s.erase x := by
    intro y m
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact z m,corners_sub _ _ m⟩
  exact (no_bend l.2.2.1 r.2.2.1).mpr
    (straight k (Finset.erase_subset _ _) () e ha hb l.2.1 l.2.2.1.le r.2.2.1.le)

theorem corner_bends {i : I} (l : Gap s a x) (r : Gap s x b)
    (ha : a ∈ F.dom i) (hb : b ∈ F.dom i) (z : x ∈ own F s i) :
    0 < bend (F.f i) a x b := by
  obtain ⟨p,j,reg,c,h,w⟩ := lift_slope z
  have e : j = i := c
  subst j
  have lo := (w _ rfl a ⟨l.1,ha⟩).lt_of_ne (reg i _ i a h ⟨l.1,ha⟩ l.2.2.1.ne')
  have hi := (w _ rfl b ⟨r.2.1,hb⟩).lt_of_ne (reg i _ i b h ⟨r.2.1,hb⟩ r.2.2.1.ne)
  unfold value at lo hi
  unfold bend
  linarith only [mul_lt_mul_of_pos_left lo (sub_pos.mpr r.2.2.1),
    mul_lt_mul_of_pos_left hi (sub_pos.mpr l.2.2.1)]
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def seeds (F : Family I) (s D T : Finset ℝ) (i : I) := D ∪ T ∪ own F s i

omit [Fintype I] in
theorem off_seed {i : I} (z : x ∉ seeds F s D T i) :
    x ∉ D ∧ x ∉ T ∧ x ∉ own F s i := by
  simp only [seeds,Finset.mem_union,not_or] at z
  exact ⟨z.1.1,z.1.2,z.2⟩

omit [Fintype I] in
theorem free_triple (ds : D ⊆ s) (ed : endsIn F D) (h : Allowed F s D u)
    (i : I) (l : Gap s a x) (r : Gap s x b) (ha : a ∈ F.dom i) (hb : b ∈ F.dom i)
    (z : x ∉ seeds (change h) s D T i) (za : a ∉ seeds (change h) s D T i)
    (zb : b ∉ seeds (change h) s D T i) :
    (F.f i a = u i a ∧ F.f i x = u i x ∧ F.f i b = u i b) ∨
    (F.f i a < u i a ∧ F.f i x < u i x ∧ F.f i b < u i b) := by
  have xl := l.2.2.1
  have xr := r.2.2.1
  have hx : x ∈ F.dom i := ⟨ha.1.trans xl.le,xr.le.trans hb.2⟩
  have k : bend (u i) a x b = 0 :=
    smooth (F := change h) l r ha hb (off_seed z).2.2
  rcases (h.ge i x hx).eq_or_lt with eq|t
  · have v := fixed_across h i xl xr ha hb k eq
    exact .inl ⟨v.1,eq,v.2⟩
  right
  refine ⟨(h.ge _ _ ha).lt_of_ne ?_,t,(h.ge _ _ hb).lt_of_ne ?_⟩
  · intro e
    have al : F.l i < a := ha.1.lt_of_ne fun d => (off_seed za).1 (d ▸ (ed i).1)
    obtain ⟨c,g,b⟩ := prev_gap l.1 (ds (ed i).1) al
    have hc : c ∈ F.dom i := ⟨b,g.2.2.1.le.trans ha.2⟩
    have j := smooth (F := change h) g l hc hx (off_seed za).2.2
    exact t.ne (fixed_across h i g.2.2.1 xl hc hx j e).2
  intro e
  have br : b < F.r i := hb.2.lt_of_ne fun d => (off_seed zb).1 (d.symm ▸ (ed i).2)
  obtain ⟨c,g,k⟩ := next_gap r.2.1 (ds (ed i).2) br
  have hc : c ∈ F.dom i := ⟨hb.1.trans g.2.2.1.le,k⟩
  have j := smooth (F := change h) r g hx hc (off_seed zb).2.2
  exact t.ne (fixed_across h i xr g.2.2.1 hx hc j e).1
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

omit [Fintype I] in
theorem stays_flat (ds : D ⊆ s) (ed : endsIn F D) (ts : T ⊆ s)
    (h : Allowed F s D u) (t : Data F s D T u w) (i : I)
    (l : Gap s a x) (r : Gap s x b) (ha : a ∈ F.dom i) (hb : b ∈ F.dom i)
    (z : x ∉ seeds (change h) s D T i) (za : a ∉ seeds (change h) s D T i)
    (zb : b ∉ seeds (change h) s D T i) : bend (w i) a x b = 0 := by
  obtain ⟨e,p⟩ := t.flat
  have ax := l.2.2.1
  have xb := r.2.2.1
  have k : bend (u i) a x b = 0 :=
    smooth (F := change h) l r ha hb (off_seed z).2.2
  have j : bend (base s T) a x b = 0 := by
    apply base_flat s ax xb
    intro y m ay
    have yx : x < y := (l.2.2.2 y (ts m) ay).lt_of_ne fun eq =>
      (off_seed z).2.1 (eq.symm ▸ m)
    exact r.2.2.2 y (ts m) yx
  unfold bend
  rw [p i a l.1 (off_seed za).2.1,p i x l.2.1 (off_seed z).2.1,p i b r.2.1 (off_seed zb).2.1]
  rcases free_triple ds ed h i l r ha hb z za zb with ⟨i₁,i₂,i₃⟩|⟨i₁,i₂,i₃⟩
  · simpa only [bend,if_neg i₁.not_lt,if_neg i₂.not_lt,if_neg i₃.not_lt,mul_zero,add_zero] using k
  rw [if_pos i₁,if_pos i₂,if_pos i₃]
  exact (slide_bend (u i) (base s T) e a x b).trans (by rw [k,j,mul_zero,zero_add])
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Restore

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y t : ℝ} {u v w : I → ℝ → ℝ}

def prevEdges (s R : Finset ℝ) := (gaps s).filter fun p => p.2 ∈ R

def nextEdges (s R : Finset ℝ) := (gaps s).filter fun p => p.1 ∈ R

def enlarge (s R : Finset ℝ) :=
  R ∪ (prevEdges s R).image Prod.fst ∪ (nextEdges s R).image Prod.snd

theorem enlarge_size (s R : Finset ℝ) : (enlarge s R).card ≤ 3*R.card := by
  have p : (prevEdges s R).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun _ h => (Finset.mem_filter.mp h).2
    rintro ⟨a,b⟩ h ⟨c,d⟩ t (e : b = d)
    subst d
    have l : Gap s a b := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have r : Gap s c b := (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).2
    rcases lt_trichotomy a c with x|x|x
    · exact (r.2.2.1.not_ge (l.2.2.2 _ r.1 x)).elim
    · exact Prod.ext x rfl
    exact (l.2.2.1.not_ge (r.2.2.2 _ l.1 x)).elim
  have q : (nextEdges s R).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun _ h => (Finset.mem_filter.mp h).2
    rintro ⟨a,b⟩ h ⟨c,d⟩ t (e : a = c)
    subst c
    have l : Gap s a b := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have r : Gap s a d := (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).2
    exact Prod.ext rfl (le_antisymm (l.2.2.2 _ r.2.1 r.2.2.1) (r.2.2.2 _ l.2.1 l.2.2.1))
  unfold enlarge
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_union_le _ _)
    (Finset.card_image_le.trans q)).trans ?_)
  have a := (Finset.card_image_le (f := Prod.fst) (s := prevEdges s R)).trans p
  omega

theorem corner_cover (ds : D ⊆ s) (ed : endsIn F D) (ts : T ⊆ s)
    (h : Allowed F s D u) (t : Data F s D T u w) (g : Allowed F s D v)
    (k : ∀ i x, F.atK s i x → v i x = w i x) (i : I) :
    own (change g) s i ⊆ enlarge s (seeds (change h) s D T i) := by
  let R := seeds (change h) s D T i
  intro x m
  have hx : F.atK s i x := own_at (F := change g) m
  by_cases z : x ∈ R
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ z)
  have ax := hx.2.1.lt_of_ne fun d => (off_seed z).1 (d ▸ (ed i).1)
  have xb := hx.2.2.lt_of_ne fun d => (off_seed z).1 (d.symm ▸ (ed i).2)
  obtain ⟨a,l,al⟩ := prev_gap hx.1 (ds (ed i).1) ax
  obtain ⟨b,r,br⟩ := next_gap hx.1 (ds (ed i).2) xb
  by_cases za : a ∈ R
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,x),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨l.1,l.2.1⟩,l⟩,za⟩,rfl⟩)
  by_cases zb : b ∈ R
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,b),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨r.1,r.2.1⟩,r⟩,zb⟩,rfl⟩))
  have ha : a ∈ F.dom i := ⟨al,l.2.2.1.le.trans hx.2.2⟩
  have hb : b ∈ F.dom i := ⟨hx.2.1.trans r.2.2.1.le,br⟩
  have lt : 0 < bend (v i) a x b := corner_bends (F := change g) l r ha hb m
  have eq := stays_flat ds ed ts h t i l r ha hb z za zb
  unfold bend at lt eq
  rw [k i a ⟨l.1,ha⟩,k i x hx,k i b ⟨r.2.1,hb⟩,eq] at lt
  exact (lt_irrefl _ lt).elim
end Restore
end

#print axioms Restore.extend_samples
#print axioms Restore.stays_flat
#print axioms Restore.enlarge_size
#print axioms Restore.corner_cover
