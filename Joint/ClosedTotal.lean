import ClosedWalls

/-! # Exact closed cuts on knots and open gaps -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
variable {u v : Fin n → ℝ → ℝ}

def between (P : Fin n → Strip) (a b x y : ℝ) (i : Fin n) :=
  live P a b i ∧ chord (P i).f a b x ≤ y ∧ chord (P i).g a b x ≤ -y

theorem on_gap (P : Fin n → Strip) (i) (L : (P i).l ∈ s) (R : (P i).r ∈ s)
    (g : Gap s a b) (l : a < x) (t : x < b) :
    poly s (P i) x y ↔ between P a b x y i := by
  have act : x ∈ Icc (P i).l (P i).r ↔ live P a b i := by
    refine ⟨fun h => ⟨h.1.trans_lt t,l.trans_le h.2⟩,fun h => ?_⟩
    have z := (within_gap g l t L R).mpr h
    exact ⟨z.1.le,z.2.le⟩
  rw [poly,between,act]
  apply and_congr_right
  intro m
  have j : (P i).l ≤ a := le_of_not_gt fun z => m.1.not_ge (g.2.2.2 _ L z)
  have k := g.2.2.2 _ R m.2
  rw [inside_floor (P i).fg g j k l t,inside_floor (P i).gg g j k l t]

theorem weak_mix (e : edge P T a b) (l : a < x) (r : x < b)
    (w : ∀ i, live P a b i → (botF P).atK s i a ∧ (botF P).atK s i b)
    (c : crosses P s u v) (i j) (h : live P a b i) (k : live P a b j)
    (t : chord (P i).f a b x + chord (P j).g a b x ≤ 0) :
    chord (u i) a b x + chord (v j) a b x ≤ 0 := by
  have m : levels P a b x (i,false) ≤ levels P a b x (j,true) := by
    rw [ExpSweep.upper]
    change chord (P i).f a b x ≤ _
    linarith only [t]
  obtain ⟨p,q⟩ := endpoints e l r _ _ h k m
  change (P i).f a ≤ -(P j).g a at p
  change (P i).f b ≤ -(P j).g b at q
  have pa : u i a + v j a ≤ 0 := c i j a false (w i h).1 (w j k).1 (by
    change (P i).f a + (P j).g a ≤ 0; linarith only [p])
  have qb : u i b + v j b ≤ 0 := c i j b false (w i h).2 (w j k).2 (by
    change (P i).f b + (P j).g b ≤ 0; linarith only [q])
  have o := mix_mono l r pa qb
  have eq : chord (u i) a b x + chord (v j) a b x =
      mix a b x (u i a + v j a) (u i b + v j b) := by unfold chord mix; ring
  rw [eq]
  simpa [mix] using o

theorem gap_cut (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) {T : Finset ℝ} (e : edge P T a b)
    (l : a < x) (r : x < b)
    (w : ∀ i, live P a b i → (botF P).atK s i a ∧ (botF P).atK s i b)
    (y : ℝ) : ∃ z, ∀ i, between (revise f g) a b x y i ↔ between P a b x z i := by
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
    obtain ⟨d,m⟩ := endpoints e l r (j,true) (i,true) k h (by rw [ExpSweep.upper,ExpSweep.upper]; exact neg_le_neg t)
    exact mix_mono l r (g.ord i j _ (w i h).1 (w j k).1 (neg_le_neg_iff.mp d))
      (g.ord i j _ (w i h).2 (w j k).2 (neg_le_neg_iff.mp m))
  obtain ⟨z,m⟩ := close_cut (f := fun i => chord (P i).f a b x)
    (g := fun i => chord (P i).g a b x) (u := fun i => chord (u i) a b x)
    (v := fun i => chord (v i) a b x) y lo hi A B (weak_mix e l r w c)
  refine ⟨z,fun i => ?_⟩
  rw [between,between]
  exact and_congr_right fun h => and_congr (m i h).1 (m i h).2
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem step_edge (e : directed P T a b) : edge P T a b :=
  ⟨e.1,e.2.imp And.right And.right⟩

theorem match_weak (l : a < x) (r : x < b) (y : ℝ)
    (L : ∀ i, (P i).l ∈ T) (R : ∀ i, (P i).r ∈ T) (e : directed P T a b) :
    ∃ d z, ∀ i, between P a b x y i ↔ inside (P i) d z := by
  obtain ⟨c,d,u,j,h⟩ : ∃ c d, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧
      d ∉ T ∧ fine P a b c d :=
    e.2.elim (fun t => ⟨a,b,.inl ⟨rfl,rfl⟩,t⟩) (fun t => ⟨b,a,.inr ⟨rfl,rfl⟩,t⟩)
  obtain ⟨z,t⟩ := transport _ _ _ (finer l r u h) y
  refine ⟨d,z,fun i => ?_⟩
  have w : live P a b i ↔ d ∈ Icc (P i).l (P i).r := by
    refine ⟨fun k => ⟨(h.1 i k).1.le,(h.1 i k).2.le⟩,fun k => ?_⟩
    have p := lt_of_le_of_ne k.1 (by rintro rfl; exact j (L i))
    have q := lt_of_le_of_ne k.2 (by rintro rfl; exact j (R i))
    rcases u with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨p,(l.trans r).trans q⟩
    exact ⟨p.trans (l.trans r),q⟩
  rw [between,inside,←w]
  apply and_congr_right
  intro o
  have v := not_congr (t (i,false) o).2
  have k := not_congr (t (i,true) o).1
  rw [not_lt,not_lt] at v
  rw [not_lt,not_lt,ExpSweep.upper] at k
  change y ≤ -chord (P i).g a b x ↔ z ≤ -(P i).g d at k
  refine and_congr v ?_
  exact Iff.trans (by constructor <;> intro b <;> linarith only [b])
    (k.trans (by constructor <;> intro b <;> linarith only [b]))

theorem knot_cut (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) {x : ℝ} (hx : x ∈ s) (y : ℝ) :
    ∃ z, ∀ i, inside (revise f g i) x y ↔ inside (P i) x z := by
  have a (i) (t : x ∈ Icc (P i).l (P i).r) : (botF P).atK s i x := ⟨hx,t⟩
  obtain ⟨z,h⟩ := close_cut (J := fun i => x ∈ Icc (P i).l (P i).r)
    (f := fun i => (P i).f x) (g := fun i => (P i).g x)
    (u := fun i => u i x) (v := fun i => v i x) y
    (fun i k => f.ge i x (a i k).2) (fun i k => g.ge i x (a i k).2)
    (fun i j k l => f.ord i j x (a i k) (a j l)) (fun i j k l => g.ord i j x (a i k) (a j l))
    (fun i j k l => c i j x false (a i k) (a j l))
  refine ⟨z,fun i => ?_⟩
  rw [inside,inside]
  exact and_congr_right fun t => and_congr (h i t).1 (h i t).2

end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem correct (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (c : crosses P s u v) (L : ∀ i, (P i).l ∈ T) (R : ∀ i, (P i).r ∈ T)
    (ts : T ⊆ s) (e : ∀ a b, Gap s a b → directed P T a b)
    (x y : ℝ) : ∃ z w, ∀ i, poly s (revise f g i) x y ↔ inside (P i) z w := by
  let Q := revise f g
  have A (i) : (Q i).l ∈ s := ts (L i)
  have B (i) : (Q i).r ∈ s := ts (R i)
  by_cases m : x ∈ s
  · obtain ⟨z,t⟩ := knot_cut f g c m y
    exact ⟨x,z,fun i => (sample (A i) (B i) m).trans (t i)⟩
  by_cases p : ∃ i, x ∈ Icc (P i).l (P i).r
  · obtain ⟨i,t⟩ := p
    have lx := lt_of_le_of_ne t.1 (by rintro rfl; exact m (A i))
    have xr := lt_of_le_of_ne t.2 (by rintro rfl; exact m (B i))
    obtain ⟨a,b,h,l,r⟩ := neighbours (A i) (B i) lx xr m
    have w (j) (k : live P a b j) : (botF P).atK s j a ∧ (botF P).atK s j b := by
      have o : (P j).l ≤ a := le_of_not_gt fun z => k.1.not_ge (h.2.2.2 _ (A j) z)
      have q := h.2.2.2 _ (B j) k.2
      exact ⟨⟨h.1,o,k.2.le⟩,h.2.1,k.1.le,q⟩
    obtain ⟨d,j⟩ := gap_cut f g c (step_edge (e _ _ h)) l r w y
    obtain ⟨z,v,o⟩ := match_weak l r d L R (e _ _ h)
    exact ⟨z,v,fun i => (on_gap Q i (A i) (B i) h l r).trans ((j i).trans (o i))⟩
  exact ⟨x,y,fun i => iff_of_false (fun a => p ⟨i,a.1⟩) (fun a => p ⟨i,a.1⟩)⟩
end CompactSweep
end
#print axioms CompactSweep.match_weak
#print axioms CompactSweep.correct

/-! # Counting closed facets and preserving exact words -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem compress_poly {F G : Family (Fin n)} {r : Finset ℝ} (i : Fin n)
    (S : Strip) (lf : S.l = F.l i) (rf : S.r = F.r i)
    (lg : S.l = G.l i) (rg : S.r = G.r i)
    (f : S.f = F.f i) (g : S.g = G.f i)
    (b : corners (alone F i) s ⊆ r) (c : corners (alone G i) s ⊆ r)
    (rs : r ⊆ s) (l : S.l ∈ r) (z : S.r ∈ r) :
    poly r S x y ↔ poly s S x y := by
  by_cases t : x ∈ r
  · rw [sample l z t,sample (rs l) (rs z) (rs t)]
  apply and_congr_right
  intro h
  have a : S.active x := ⟨lt_of_le_of_ne h.1 (by rintro rfl; contradiction),
    lt_of_le_of_ne h.2 (by rintro rfl; contradiction)⟩
  rw [active_test a,active_test a,active_test a,active_test a,f,g]
  exact and_congr (forall_congr' fun _ => forall_congr' fun _ =>
    compress b rs () S lf rf l z a) (forall_congr' fun _ => forall_congr' fun _ =>
    compress c rs () S lg rg l z a)
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem separate (P : Fin n → Strip) (T : Finset ℝ) (L : ∀ i, (P i).l ∈ T)
    (R : ∀ i, (P i).r ∈ T) (ts : T ⊆ s) (e : ∀ a b, Gap s a b → directed P T a b) :
    ∃ (Q : Fin n → Strip) (r : Fin n → Finset ℝ),
      (∑ i, (2 + 2 * (r i).card)) ≤ 6*n+2*3^n*(T.card+4*n^2) ∧
      (∀ x y i, poly (r i) (Q i) x y → inside (P i) x y) ∧
      (∀ x ∈ T, ∀ y i, poly (r i) (Q i) x y ↔ inside (P i) x y) ∧
      ∀ x y, ∃ z w, ∀ i, poly (r i) (Q i) x y ↔ inside (P i) z w := by
  obtain ⟨d,ds,dc,a⟩ := protect P s
  let D := T ∪ d
  have td : T ⊆ D := Finset.subset_union_left
  have sub : D ⊆ s := Finset.union_subset ts ds
  have ed (i) : (P i).l ∈ D ∧ (P i).r ∈ D := ⟨td (L i),td (R i)⟩
  obtain ⟨u,f,m⟩ := greatest (F := botF P) ed s
  obtain ⟨v,g,k⟩ := greatest (F := topF P) ed s
  let Q := revise f g
  let r := mesh (change f) (change g) s
  have bound : (∑ i, (2 + 2 * (r i).card)) ≤ 6*n+2*3^n*(T.card+4*n^2) :=
    (mesh_cost (pin sub f m) (pin sub g k)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left dc _))) _)
  have compact (x y : ℝ) (i) : poly (r i) (Q i) x y ↔ poly s (Q i) x y := by
    have endpoints : ({(P i).l,(P i).r} : Finset ℝ) ⊆ s := by
      simp [Finset.insert_subset_iff,ts (L i),ts (R i)]
    have rs : r i ⊆ s := Finset.union_subset (Finset.union_subset endpoints
      (corners_sub _ _)) (corners_sub _ _)
    have l : (Q i).l ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have z : (Q i).r ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have b : corners (alone (change f) i) s ⊆ r i :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have c : corners (alone (change g) i) s ⊆ r i := Finset.subset_union_right
    exact compress_poly (F := change f) (G := change g) i (Q i) rfl rfl rfl rfl
      rfl rfl b c rs l z
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  refine ⟨Q,r,bound,?_,?_,?_⟩
  · intro x y i h
    obtain ⟨w,l,j⟩ := shrink (ls i) (us i) ((compact x y i).mp h)
    exact ⟨w,(f.ge i x w).trans l,(g.ge i x w).trans j⟩
  · intro x h y i
    rw [compact,sample (ls i) (us i) (ts h)]
    apply and_congr_right
    intro z
    change u i x ≤ y ∧ v i x ≤ -y ↔ _
    rw [f.fix i x (td h) z,g.fix i x (td h) z]
    rfl
  intro x y
  obtain ⟨z,w,o⟩ := correct f g (a Finset.subset_union_right f g) L R ts e x y
  exact ⟨z,w,fun i => (compact x y i).trans (o i)⟩
end CompactSweep
end
#print axioms CompactSweep.separate

open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
open NeuralCode PlaneCode
variable {p : Instance}

def Exact (p : Instance) (U : Fin p.1 → Set Pt) :=
  ∀ W, Occurs p W ↔ ∃ z, ∀ i, i ∈ W ↔ z ∈ U i

def ClosedModel (p : Instance) (U : Fin p.1 → Set Pt) :=
  (∀ i, IsClosed (U i)) ∧ (∀ i, Convex ℝ (U i)) ∧ Exact p U

theorem geometry (H : Finset Wall) : IsClosed (region H) ∧ Convex ℝ (region H) := by
  have e : region H = ⋂ w : H, {z | w.val.a * X z + w.val.b * Y z ≤ w.val.c} := by
    ext z
    simp [region,holds]
  rw [e]
  constructor
  · exact isClosed_iInter (fun w => isClosed_le (by fun_prop) continuous_const)
  apply convex_iInter
  intro w
  apply convex_halfSpace_le
  constructor
  · intro x y
    simp only [map_add]
    ring
  intro c x
  simp only [map_smul,smul_eq_mul]
  ring

theorem choose_points {U : Fin p.1 → Set Pt} (h : Exact p U) :
    ∃ f : Set (Fin p.1) → Pt, ∀ A, Occurs p A → ∀ i, i ∈ A ↔ f A ∈ U i := by
  have k (A : Set (Fin p.1)) : ∃ x, Occurs p A → ∀ i, i ∈ A ↔ x ∈ U i := by
    by_cases e : Occurs p A
    · obtain ⟨x,v⟩ := (h A).mp e
      exact ⟨x,fun _ => v⟩
    exact ⟨0,fun t => (e t).elim⟩
  exact Classical.axiomOfChoice k

theorem clip_closed {U : Fin p.1 → Set Pt} (h : ClosedModel p U) :
    ∃ V, ClosedModel p V ∧ ∀ i, IsCompact (V i) ∧ V i ⊆ U i := by
  obtain ⟨f,t⟩ := choose_points h.2.2
  obtain ⟨R,b⟩ := (Set.finite_range (fun A => dist (f A) 0)).bddAbove
  have g (A) : f A ∈ Metric.closedBall (0 : Pt) R :=
    Metric.mem_closedBall.mpr (b (mem_range_self _))
  let V := fun i => U i ∩ Metric.closedBall (0 : Pt) R
  refine ⟨V,⟨fun i => (h.1 i).inter Metric.isClosed_closedBall,fun i =>
    (h.2.1 i).inter (convex_closedBall _ _),fun A => ?_⟩,
    fun i => ⟨(isCompact_closedBall _ _).inter_left (h.1 i),inter_subset_left⟩⟩
  constructor
  · exact fun u => ⟨f A,fun i => (t A u i).trans (and_iff_left (g A)).symm⟩
  rintro ⟨x,k⟩
  by_cases a : x ∈ Metric.closedBall (0 : Pt) R
  · exact (h.2.2 A).mpr ⟨x,fun i => (k i).trans (and_iff_left a)⟩
  exact ⟨[],by simp,Set.ext fun i => iff_of_false (by simp) (fun v => a ((k i).mp v).2)⟩
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
open NeuralCode PlaneCode
variable {p : Instance}

theorem compact_form {U : Fin p.1 → Set Pt} (h : ClosedModel p U)
    (c : ∀ i, IsCompact (U i)) :
    ∃ H : Fin p.1 → Finset Wall, Exact p (fun i => region (H i)) ∧
      (∀ i, region (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ 2*p.1 + sumBound p.1 (words p) := by
  choose P desc using fun i => describe_closed (c i) (h.2.1 i)
  obtain ⟨f,t⟩ := choose_points h.2.2
  let F := (Finset.univ.filter (Occurs p)).image (fun A => X (f A))
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let T := F ∪ L ∪ R
  have l (m) : (P m).l ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have g (m) : (P m).r ∈ T := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have card : T.card ≤ words p + p.1 + p.1 := by
    have m : F.card ≤ words p := Finset.card_image_le
    have n : L.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    have o : R.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add m n)) o)
  have witness (A) (o : Occurs p A) : X (f A) ∈ T := Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,o⟩)))
  obtain ⟨s,q,e⟩ := subdivide P T ⟨_,witness ∅ ⟨[],by simp,by ext; simp⟩⟩
  obtain ⟨Q,r,k,j,m,d⟩ := separate P T l g q e
  let H := fun i => boundary (r i) (Q i)
  have B (i) (z : Pt) : z ∈ region (H i) ↔ poly (r i) (Q i) (X z) (Y z) :=
    represent _ _ _
  refine ⟨H,?_,?_,?_⟩
  · intro A
    constructor
    · intro o
      exact ⟨f A,fun i => (t A o i).trans ((desc i (f A)).trans
        ((B i (f A)).trans (m _ (witness A o) _ i)).symm)⟩
    rintro ⟨z,hz⟩
    obtain ⟨x,y,O⟩ := d (X z) (Y z)
    exact (h.2.2 A).mpr ⟨pt x y,fun i => (hz i).trans ((B i z).trans
      ((O i).trans (desc i (pt x y)).symm))⟩
  · exact fun i z hz => (desc i z).mpr (j _ _ i ((B i z).mp hz))
  have w (i) : (H i).card ≤ 2 + (2 + 2*(r i).card) := by
    change (boundary (r i) (Q i)).card ≤ _
    have u := CompactSweep.size (r i) (Q i)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => w i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_comm p.1]
  exact Nat.add_le_add_left (k.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right card _)) _)) _

theorem total_closed {U : Fin p.1 → Set Pt} (h : ClosedModel p U) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => region (H i)) ∧
      (∀ i, IsCompact (region (H i)) ∧ region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ 2*p.1 + sumBound p.1 (words p) ∧
      (∑ i, (H i).card) ≤ 22*6^p.1 := by
  obtain ⟨V,a,c⟩ := clip_closed h
  obtain ⟨H,b,k,j⟩ := compact_form a (fun i => (c i).1)
  have d (n : ℕ) : n ≤ 6^n := by
    induction n with
    | zero => decide
    | succ n h =>
      have o : 1 ≤ 6^n := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
  exact ⟨H,⟨fun i => (geometry _).1,fun i => (geometry _).2,b⟩,
    fun i => ⟨(c i).1.of_isClosed_subset (geometry _).1 (k i),(k i).trans (c i).2⟩,
    j,j.trans (by have u := total_cost p; have v := d p.1; omega)⟩
end CompactSweep
end
#print axioms CompactSweep.compact_form
#print axioms CompactSweep.total_closed
