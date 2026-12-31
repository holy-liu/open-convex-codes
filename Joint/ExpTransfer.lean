import ExpCorners

/-! # Keeping the exact code under independent changes of both boundaries -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

def botF (P : Fin n → Strip) : Family (Fin n) :=
  ⟨fun i => (P i).l,fun i => (P i).r,fun i => (P i).f,fun i => (P i).fg,fun i => (P i).fc⟩

def topF (P : Fin n → Strip) : Family (Fin n) :=
  ⟨fun i => (P i).l,fun i => (P i).r,fun i => (P i).g,fun i => (P i).gg,fun i => (P i).gc⟩

def revise (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v) (i : Fin n) : Strip :=
  ⟨(P i).l,(P i).r,u i,v i,f.cv i,g.cv i,f.ct i,g.ct i⟩

def crosses (P : Fin n → Strip) (s : Finset ℝ) (u v : Fin n → ℝ → ℝ) :=
  ∀ i j x w, (botF P).atK s i x → (topF P).atK s j x →
    signTest w ((P i).f x + (P j).g x) → signTest w (u i x + v j x)

theorem protect (P : Fin n → Strip) (s : Finset ℝ) :
    ∃ d : Finset ℝ, d ⊆ s ∧ d.card ≤ 4*n^2 ∧
      ∀ {D : Finset ℝ} {u v}, d ⊆ D → Allowed (botF P) s D u →
        Allowed (topF P) s D v → crosses P s u v := by
  let p := fun (k : Fin n × Fin n × Bool) x =>
    x ∈ (botF P).dom k.1 ∧ x ∈ (topF P).dom k.2.1 ∧
      signTest k.2.2 ((P k.1).f x + (P k.2.1).g x)
  obtain ⟨d,h,b,t⟩ := brackets s p
  refine ⟨d,h,b.trans (by simp; nlinarith),?_⟩
  intro D u v e f g i j x w a c m
  obtain ⟨l,ld,r,rd,lx,xr,⟨lf,lg,ls⟩,rf,rg,rs⟩ :=
    t (i,j,w) x a.1 ⟨a.2,c.2,m⟩
  let W := (botF P).dom i ∩ (topF P).dom j
  have cv : Convex ℝ W := (f.cv i).1.inter (g.cv j).1
  have C : ConvexOn ℝ W (u i + v j) :=
    ((f.cv i).subset inter_subset_left cv).add ((g.cv j).subset inter_subset_right cv)
  refine below (f := u i + v j) (x := x) C ⟨lf,lg⟩ ⟨rf,rg⟩ lx xr ?_ ?_
  · rw [Pi.add_apply,f.fix i l (e ld) lf,g.fix j l (e ld) lg]
    exact ls
  rw [Pi.add_apply,f.fix i r (e rd) rf,g.fix j r (e rd) rg]
  exact rs
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

variable {a b x : ℝ}

theorem endpoints {T : Finset ℝ} (e : edge P T a b) (l : a < x) (r : x < b)
    (i j : Tip n) (w : live P a b i.1) (z : live P a b j.1)
    (m : levels P a b x i ≤ levels P a b x j) :
    height P a i ≤ height P a j ∧ height P b i ≤ height P b j := by
  obtain ⟨c,d,u,h⟩ : ∃ c d, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧ fine P a b c d :=
    e.2.elim (fun t => ⟨a,b,.inl ⟨rfl,rfl⟩,t⟩) (fun t => ⟨b,a,.inr ⟨rfl,rfl⟩,t⟩)
  have v : height P d i ≤ height P d j :=
    le_of_not_gt fun t => m.not_gt ((finer l r u h j z i w).mpr t)
  have t := le_of_not_gt fun g => v.not_gt (h.2 j i (h.1 _ z) (h.1 _ w) g)
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t,v⟩
  exact ⟨v,t⟩

theorem mix_mono (l : a < x) (r : x < b) {u v s t : ℝ} (i : u ≤ s) (j : v ≤ t) :
    mix a b x u v ≤ mix a b x s t :=
  div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr r.le))
    (mul_le_mul_of_nonneg_left j (sub_nonneg.mpr l.le))) (sub_nonneg.mpr (l.trans r).le)

theorem upper (P : Fin n → Strip) (i : Fin n) (a b x : ℝ) :
    levels P a b x (i,true) = -chord (P i).g a b x := by
  change mix a b x (-(P i).g a) (-(P i).g b) = _
  unfold chord mix
  ring

theorem mix_cross {T : Finset ℝ} (e : edge P T a b) (l : a < x) (r : x < b)
    (w : ∀ i, live P a b i → (botF P).atK s i a ∧ (botF P).atK s i b)
    (c : crosses P s u v) (i j) (h : live P a b i) (k : live P a b j)
    (t : chord (P i).f a b x + chord (P j).g a b x < 0) :
    chord (u i) a b x + chord (v j) a b x < 0 := by
  have m : levels P a b x (i,false) < levels P a b x (j,true) := by
    rw [upper]
    change chord (P i).f a b x < _
    linarith only [t]
  obtain ⟨p,q⟩ := endpoints e l r _ _ h k m.le
  change (P i).f a ≤ -(P j).g a at p
  change (P i).f b ≤ -(P j).g b at q
  have pa : u i a + v j a ≤ 0 := c i j a false (w i h).1 (w j k).1 (by
    change (P i).f a + (P j).g a ≤ 0; linarith only [p])
  have qb : u i b + v j b ≤ 0 := c i j b false (w i h).2 (w j k).2 (by
    change (P i).f b + (P j).g b ≤ 0; linarith only [q])
  have one : u i a + v j a < 0 ∨ u i b + v j b < 0 := by
    rcases p.lt_or_eq with p|p
    · exact .inl (c i j a true (w i h).1 (w j k).1 (by
        change (P i).f a + (P j).g a < 0; linarith only [p]))
    rcases q.lt_or_eq with q|q
    · exact .inr (c i j b true (w i h).2 (w j k).2 (by
        change (P i).f b + (P j).g b < 0; linarith only [q]))
    change mix a b x ((P i).f a) ((P i).f b) <
      mix a b x (-(P j).g a) (-(P j).g b) at m
    simp [p,q] at m
  have o := mix_order l r _ _ 0 0 pa qb one
  have eq : chord (u i) a b x + chord (v j) a b x =
      mix a b x (u i a + v j a) (u i b + v j b) := by unfold chord mix; ring
  rw [eq]
  simpa [mix] using o
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

variable {a b x : ℝ}

theorem between' (P : Fin n → Strip) (i : Fin n) (a b x y : ℝ) :
    Between P a b x y i ↔ live P a b i ∧ chord (P i).f a b x < y ∧
      chord (P i).g a b x < -y := by
  rw [Between,upper]
  exact and_congr Iff.rfl (and_congr Iff.rfl (by constructor <;> intro h <;> linarith))

theorem new_mix (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) {T : Finset ℝ} (e : edge P T a b)
    (l : a < x) (r : x < b)
    (w : ∀ i, live P a b i → (botF P).atK s i a ∧ (botF P).atK s i b)
    (y : ℝ) : ∃ z, ∀ i, Between (revise f g) a b x y i ↔ Between P a b x z i := by
  have lo (i) (h : live P a b i) : chord (P i).f a b x ≤ chord (u i) a b x :=
    mix_mono l r (f.ge _ _ (w i h).1.2) (f.ge _ _ (w i h).2.2)
  have hi (i) (h : live P a b i) : chord (P i).g a b x ≤ chord (v i) a b x :=
    mix_mono l r (g.ge i _ (w i h).1.2) (g.ge i _ (w i h).2.2)
  have A (i j) (h : live P a b i) (k : live P a b j)
      (t : chord (P i).f a b x ≤ chord (P j).f a b x) :
      chord (u i) a b x ≤ chord (u j) a b x := by
    obtain ⟨d,m⟩ := endpoints e l r (i,false) (j,false) h k t
    exact mix_mono l r (f.ord i j _ (w i h).1 (w j k).1 d)
      (f.ord i j _ (w i h).2 (w j k).2 m)
  have B (i j) (h : live P a b i) (k : live P a b j)
      (t : chord (P i).g a b x ≤ chord (P j).g a b x) :
      chord (v i) a b x ≤ chord (v j) a b x := by
    obtain ⟨d,m⟩ := endpoints e l r (j,true) (i,true) k h (by rw [upper,upper]; exact neg_le_neg t)
    exact mix_mono l r (g.ord i j _ (w i h).1 (w j k).1 (neg_le_neg_iff.mp d))
      (g.ord i j _ (w i h).2 (w j k).2 (neg_le_neg_iff.mp m))
  obtain ⟨z,m⟩ := cut (f := fun i => chord (P i).f a b x)
    (g := fun i => chord (P i).g a b x) (u := fun i => chord (u i) a b x)
    (v := fun i => chord (v i) a b x) y lo hi A B (mix_cross e l r w c)
  refine ⟨z,fun i => ?_⟩
  rw [between',between']
  exact and_congr_right fun h => and_congr (m i h).1 (m i h).2
end ExpSweep
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem site (P : Fin n → Strip) (i : Fin n) (x y : ℝ) :
    (P i).inside x y ↔ (P i).active x ∧ (P i).f x < y ∧ (P i).g x < -y :=
  and_congr Iff.rfl (and_congr Iff.rfl (by constructor <;> intro h <;> linarith))

theorem new_knot (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) {x : ℝ} (hx : x ∈ s) (y : ℝ) :
    ∃ z, ∀ i, (revise f g i).inside x y ↔ (P i).inside x z := by
  have a (i) (t : (P i).active x) : (botF P).atK s i x := ⟨hx,t.1.le,t.2.le⟩
  obtain ⟨z,h⟩ := cut (J := fun i => (P i).active x)
    (f := fun i => (P i).f x) (g := fun i => (P i).g x)
    (u := fun i => u i x) (v := fun i => v i x) y
    (fun i k => f.ge i x (a i k).2) (fun i k => g.ge i x (a i k).2)
    (fun i j k l => f.ord i j x (a i k) (a j l)) (fun i j k l => g.ord i j x (a i k) (a j l))
    (fun i j k l => c i j x true (a i k) (a j l))
  refine ⟨z,fun i => ?_⟩
  rw [site,site]
  exact and_congr_right fun t => and_congr (h i t).1 (h i t).2

theorem sound (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) (L : ∀ i, (P i).l ∈ s) (R : ∀ i, (P i).r ∈ s)
    {T : Finset ℝ} (e : ∀ a b, Gap s a b → edge P T a b)
    (x y : ℝ) : ∃ z w, ∀ i, polygon s (revise f g i) x y ↔ (P i).inside z w := by
  let Q := revise f g
  have B (i) : (Q i).r ∈ s := R i
  by_cases m : x ∈ s
  · obtain ⟨z,t⟩ := new_knot f g c m y
    exact ⟨x,z,fun i => (knot (B i) m).trans (t i)⟩
  by_cases p : ∃ i, (P i).active x
  · obtain ⟨i,t⟩ := p
    obtain ⟨a,b,h,l,r⟩ := neighbours (L i) (R i) t.1 t.2 m
    have w (j) (k : live P a b j) : (botF P).atK s j a ∧ (botF P).atK s j b := by
      have o : (P j).l ≤ a := le_of_not_gt fun z => k.1.not_ge (h.2.2.2 _ (L j) z)
      have q := h.2.2.2 _ (R j) k.2
      exact ⟨⟨h.1,o,k.2.le⟩,h.2.1,k.1.le,q⟩
    obtain ⟨d,j⟩ := new_mix f g c (e _ _ h) l r w y
    obtain ⟨z,v,o⟩ := match_slice l r d (e _ _ h)
    exact ⟨z,v,fun i => (polygon_between Q i h l r (L i) (B i)).trans ((j i).trans (o i))⟩
  exact ⟨x,y,fun i => iff_of_false (fun a => p ⟨i,a.1⟩) (fun a => p ⟨i,a.1⟩)⟩
end ExpSweep
end
#print axioms ExpSweep.protect
#print axioms ExpSweep.sound
