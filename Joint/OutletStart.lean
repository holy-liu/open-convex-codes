import OutletPair

/-! # Polygonal initialization without a cardinality cost -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {C : Set (Fin n) → Prop} {P' : Fin n → Strip}

def hit (q : Bool) (S : Strip) (x y : ℝ) :=
  if q then S.inside x y else CompactSweep.inside S x y

def safe (q : Bool) (P : Fin n → Strip) (C : Set (Fin n) → Prop) :=
  ∀ x y, C {i | hit q (P i) x y}

def piece (P : Fin n → Strip) (s : Finset ℝ) :=
  endsIn (botF P) s ∧ straight (botF P) s (botF P).f ∧ straight (topF P) s (topF P).f

def sorted (P : Fin n → Strip) (s : Finset ℝ) :=
  arranged (botF P) s ∧ arranged (topF P) s

def smaller (P P' : Fin n → Strip) :=
  ∀ i q x y, hit q (P' i) x y → hit q (P i) x y

theorem sit (k : clean (botF P) x) :
    {i | hit q (P i) x y} =
    passes q (botF P) (botF P).f x y ∩ passes q (topF P) (topF P).f x (-y) := by
  ext i
  cases q
  · simp only [hit, Bool.false_eq_true,↓reduceIte, CompactSweep.inside,
      passes,mem_inter_iff,mem_ofPred_eq,signTest,sub_nonpos]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  simp only [hit,↓reduceIte,mem_ofPred_eq,site,passes,mem_inter_iff,signTest,sub_neg]
  exact ⟨fun h => ⟨⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1⟩,⟨h.1.1.le,h.1.2.le⟩,h.2.2⟩,
    fun h => ⟨k i h.1.1,h.1.2,h.2.2⟩⟩

theorem safe.read (h : safe q P C) : ∀ x, clean (botF P) x → reads q (botF P) (topF P) C x :=
  fun x k y => (sit (q := q) (y := y) k) ▸ h x y

theorem piece.matches (h : piece P s) (i) (x y : ℝ) :
    (polygon s (P i) x y ↔ (P i).inside x y) ∧
    (CompactSweep.poly s (P i) x y ↔ CompactSweep.inside (P i) x y) := by
  obtain ⟨e,u,v⟩ := h
  by_cases hx : x ∈ s
  · exact ⟨knot (e i).2 hx,CompactSweep.sample (e i).1 (e i).2 hx⟩
  have z (m : x ∈ (botF P).dom i) :
      (lower s (P i) (P i).f x y ↔ (P i).f x < y) ∧
      (lower s (P i) (P i).g x (-y) ↔ (P i).g x < -y) ∧
      (CompactSweep.floorAt s (P i) (P i).f x y ↔ (P i).f x ≤ y) ∧
      (CompactSweep.floorAt s (P i) (P i).g x (-y) ↔ (P i).g x ≤ -y) := by
    obtain ⟨a,b,g,l,r⟩ := neighbours (e i).1 (e i).2
      (m.1.lt_of_ne (fun d => hx (d ▸ (e i).1)))
      (m.2.lt_of_ne (fun d => hx (d.symm ▸ (e i).2))) hx
    obtain ⟨p,t⟩ := spans e g ⟨l,r⟩ m
    have L : chord (P i).f a b x = (P i).f x := u _ _ g _ _ ⟨l,r⟩ m
    have U : chord (P i).g a b x = (P i).g x := v _ _ g _ _ ⟨l,r⟩ m
    rw [lower_between (P i).fg g p t l r,lower_between (P i).gg g p t l r,
      CompactSweep.inside_floor (P i).fg g p t l r,
      CompactSweep.inside_floor (P i).gg g p t l r,L,U]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  rw [site]
  refine ⟨and_congr_right ?_,and_congr_right ?_⟩
  · intro t
    have w := z ⟨t.1.le,t.2.le⟩
    exact and_congr w.1 w.2.1
  intro t
  exact and_congr (z t).2.2.1 (z t).2.2.2


theorem interpolate (h : endsIn F s) :
    ∃ u, Allowed F s s u ∧ straight F s u := by
  obtain ⟨u,w⟩ := attain h s (Q := fun _ _ => True) (fun _ _ _ => trivial)
  have a := w.1.ok
  refine ⟨u,a,?_⟩
  intro l r g i y k m
  obtain ⟨b,d⟩ := fill_good a (Finset.Subset.refl s) (Finset.Subset.refl s) g
  exact (fill_inside a h g k m).symm.trans (le_antisymm
    (w.2 _ ⟨b,fun _ _ _ => trivial⟩ d i y m) (d i y m))

theorem sub_revise {u v : Fin n → ℝ → ℝ} (f : Allowed (botF P) T D u)
    (g : Allowed (topF P) T D v) : smaller P (revise f g) := by
  intro i q x y
  cases q
  · intro z
    exact ⟨z.1,(f.ge i x z.1).trans z.2.1,(g.ge i x z.1).trans z.2.2⟩
  change (revise f g i).inside x y → (P i).inside x y
  rw [site,site]
  intro z
  have t : x ∈ (botF P).dom i := ⟨z.1.1.le,z.1.2.le⟩
  exact ⟨z.1,(f.ge i x t).trans_lt z.2.1,(g.ge i x t).trans_lt z.2.2⟩

theorem fixed_order {u v : Fin n → ℝ → ℝ} (f : Allowed (botF P) s s u)
    (g : Allowed (topF P) s s v) (e : endsIn (botF P) s)
    (k : ∀ a b, Gap s a b → CompactSweep.directed P T a b) :
    sorted (revise f g) s := by
  have guide_fix {H : Family (Fin n)} {w : Fin n → ℝ → ℝ} (z : Allowed H s s w)
      (l : endsIn H s) (a b : ℝ) (d : ℝ) (m : d = a ∨ d = b) (r : Gap s a b)
      (ga : guide H a b d) : guide (change z) a b d := by
    intro i j v t q
    have sides (i) (h : H.l i < b ∧ a < H.r i) :
        w i a = H.f i a ∧ w i b = H.f i b ∧ w i d = H.f i d := by
      have p : H.l i ≤ a :=
        le_of_not_gt fun n => h.1.not_ge (r.2.2.2 _ (l i).1 n)
      have u := r.2.2.2 _ (l i).2 h.2
      have aa := z.fix i a r.1 ⟨p,h.2.le⟩
      have bb := z.fix i b r.2.1 ⟨h.1.le,u⟩
      exact ⟨aa,bb,by rcases m with rfl|rfl <;> assumption⟩
    obtain ⟨a₁,b₁,d₁⟩ := sides i v
    obtain ⟨a₂,b₂,d₂⟩ := sides j t
    change w i d ≤ w j d at q
    change w i a ≤ w j a ∧ w i b ≤ w j b
    rw [d₁,d₂] at q
    rw [a₁,b₁,a₂,b₂]
    exact ga i j v t q
  constructor
  · intro a b r
    obtain ⟨d,_,m,c,_⟩ := directed_guide (k _ _ r)
    exact ⟨d,m,guide_fix f e a b d m r c⟩
  intro a b r
  obtain ⟨d,_,m,_,c⟩ := directed_guide (k _ _ r)
  exact ⟨d,m,guide_fix g e a b d m r c⟩


/-- The preparatory polygonal realization can use an arbitrarily large
directed grid. No term involving its size is included in the final price. -/
theorem start (e : endsIn (botF P) T) (ne : T.Nonempty) (a : safe q P C) :
    ∃ P' s, T ⊆ s ∧ piece P' s ∧ sorted P' s ∧ endsIn (botF P') T ∧
      safe q P' C ∧ smaller P P' ∧ Restore.keepsCuts P P' T := by
  obtain ⟨s,ts,k⟩ := CompactSweep.subdivide P T ne
  have es := ends_mono e ts
  obtain ⟨u,f,l⟩ := interpolate es
  obtain ⟨v,g,r⟩ := interpolate (F := topF P) es
  let P' := revise f g
  have p : piece P' s := ⟨es,l,r⟩
  have c : crosses P s u v := by
    intro i j x b t w
    rw [f.fix i x t.1 t.2,g.fix j x w.1 w.2]
    exact id
  refine ⟨P',s,ts,p,fixed_order f g es k,e,?_,sub_revise f g,?_⟩
  · intro x y
    cases q
    · obtain ⟨z,w,h⟩ := CompactSweep.correct f g c (fun i => (e i).1)
        (fun i => (e i).2) ts k x y
      convert a z w using 1
      ext i
      exact (p.matches i x y).2.symm.trans (h i)
    obtain ⟨z,w,h⟩ := sound f g c (fun i => (es i).1)
      (fun i => (es i).2) (fun i j t => CompactSweep.step_edge (k i j t)) x y
    convert a z w using 1
    ext i
    exact (p.matches i x y).1.symm.trans (h i)
  intro x m y
  refine ⟨y,?_⟩
  intro i
  have eq (t : x ∈ (botF P).dom i) :
      (P i).f x = u i x ∧ (P i).g x = v i x :=
    ⟨(f.fix _ _ (ts m) t).symm,(g.fix _ _ (ts m) t).symm⟩
  constructor
  · apply and_congr_right
    intro o
    obtain ⟨l,r⟩ := eq ⟨o.1.le,o.2.le⟩
    rw [l,r]; exact Iff.rfl
  apply and_congr_right
  intro o
  rw [(eq o).1,(eq o).2]
  exact Iff.rfl
end Outlet
end

#print axioms Outlet.piece.matches
#print axioms Outlet.interpolate
#print axioms Outlet.start
