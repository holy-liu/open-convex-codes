import WidthRows

/-! # Preserving all word witnesses on a smaller grid -/

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

theorem set_caps (good : Set I → Prop) (x : Set I → ℝ)
    (G : Family I) (q : Bool)
    (ok : ∀ W, good W → ∀ i ∈ W, ∀ j ∈ W, signTest q (F.f i (x W) + G.f j (x W)))
    (d : ∀ W, good W → ∀ i ∈ W, F.atK s i (x W)) :
    ∃ B, Fits F s B ∧ properCap q G B ∧ ∀ u, respects B u → ∀ W, good W → ∀ i ∈ W,
      ∃ j ∈ W, u i (x W) ≤ F.f j (x W) := by
  have ex (W : Set I) : ∃ b, ∀ i ∈ W,
      F.f i (x W) ≤ b ∧ ∃ j ∈ W, b = F.f j (x W) := by
    by_cases e : W.Nonempty
    · obtain ⟨i,h⟩ := e
      obtain ⟨j,m,t⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ W))
        (fun k => F.f k (x W)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      exact ⟨F.f j (x W),fun k b => ⟨t k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩),
        j,(Finset.mem_filter.mp m).2,rfl⟩⟩
    exact ⟨0,fun i k => (e ⟨i,k⟩).elim⟩
  choose b prop using ex
  refine ⟨⟨good,x,b⟩,fun W k i a => ⟨d W k i a,(prop W i a).1⟩,?_,?_⟩
  · intro W w i a
    obtain ⟨j,t,h⟩ := (prop W i a).2
    change signTest q (b W + G.f i (x W))
    rw [h]
    exact ok W w j t i a
  intro u h W k i a
  obtain ⟨j,w,m⟩ := (prop W i a).2
  exact ⟨j,w,(h W k i a).trans_eq m⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

def grid (n : ℕ) := n+n+4*n^2
def budget (n d : ℕ) := n * (6 + 4 * (grid n * (1 + unitCost d)))
def cap (n d : ℕ) := 2*n + budget n d

theorem cost_grid {F G : Family (Fin n)}
    (f : ∀ i, (own F s i).card ≤ D.card * (1 + unitCost d))
    (g : ∀ i, (own G s i).card ≤ D.card * (1 + unitCost d))
    (dc : D.card ≤ grid n) :
    (∑ i, (2 + 2 * (mesh F G s i).card)) ≤ budget n d := by
  have k (i : Fin n) : 2 + 2 * (mesh F G s i).card ≤
      6 + 4 * (grid n * (1 + unitCost d)) := by
    have p : ({F.l i,F.r i} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have m : (mesh F G s i).card ≤ 2 + (own F s i).card + (own G s i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right p _)) _)
    have l := (f i).trans (Nat.mul_le_mul_right _ dc)
    have r := (g i).trans (Nat.mul_le_mul_right _ dc)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => k i)
  simp [budget]
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F G : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

structure controlled (q : Bool) (F G : Family I) (d : ℕ) : Prop where
  hasSlices : viable q F G
  bound : overlap q F G d

theorem flip {n : ℕ} {P : Fin n → Strip} (c : controlled q (botF P) (topF P) d) :
    controlled q (topF P) (botF P) d := by
  constructor
  · intro i x l r
    rw [add_comm]
    exact c.hasSlices i x l r
  rintro x A h ⟨y,t⟩
  refine c.bound x A h ⟨-y,fun i m => ?_⟩
  rw [sub_neg_eq_add,←sub_eq_add_neg]
  exact ⟨(t i m).2,(t i m).1⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

theorem build (P : Fin n → Strip) (L : ∀ i, (P i).l ∈ s) (R : ∀ i, (P i).r ∈ s)
    (ctl : controlled q (botF P) (topF P) d)
    (w : Set (Fin n) → Prop) (x : Set (Fin n) → ℝ)
    (ok : ∀ W, w W → ∀ i ∈ W, ∀ j ∈ W, signTest q ((P i).f (x W) + (P j).g (x W)))
    (dom : ∀ W, w W → ∀ i ∈ W, (botF P).atK s i (x W)) :
    ∃ D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin n → Finset ℝ),
      crosses P s u v ∧ retains w x (botF P) u ∧ retains w x (topF P) v ∧
      (∑ i, (2+2*(r i).card)) ≤ budget n d ∧
      (∀ a b i, polygon (r i) (revise f g i) a b ↔ polygon s (revise f g i) a b) ∧
      (∀ a b i, CompactSweep.poly (r i) (revise f g i) a b ↔
        CompactSweep.poly s (revise f g i) a b) := by
  obtain ⟨B,h,hb,y⟩ := set_caps (F := botF P) w x (topF P) q ok dom
  have sw : ∀ W, w W → ∀ i ∈ W, ∀ j ∈ W, signTest q ((P i).g (x W) + (P j).f (x W)) :=
    fun W e i r j t => by rw [add_comm]; exact ok W e j t i r
  obtain ⟨C,t,tc,z⟩ := set_caps (F := topF P) (s := s) w x (botF P) q sw dom
  obtain ⟨p,b,c,a⟩ := mark_extremes (botF P) (topF P) s
  rw [Fintype.card_fin] at c
  let M := Finset.univ.image (fun i => (P i).l)
  let N := Finset.univ.image (fun i => (P i).r)
  let D := M ∪ N ∪ p
  have ds : D ⊆ s := Finset.union_subset (Finset.union_subset
    (Finset.image_subset_iff.mpr fun i _ => L i) (Finset.image_subset_iff.mpr fun i _ => R i)) b
  have dc : D.card ≤ n+n+4*n^2 := (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))) c)
  have ed (i) : (P i).l ∈ D ∧ (P i).r ∈ D :=
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  obtain ⟨u,f,F,m⟩ := maximum h ed
  obtain ⟨v,g,G,k⟩ := maximum t ed
  let Q := revise f g
  let r := mesh (change f) (change g) s
  have tr : encloses (botF P) (topF P) s D := a Finset.subset_union_right
  have cr : crosses P s u v := transported tr f g
  have bound : (∑ i, (2+2*(r i).card)) ≤ budget n d :=
    cost_grid (D := D)
      (count_one (F := botF P) (G := topF P) (fun _ => rfl) tr ed ds ctl.hasSlices ctl.bound h hb f g F (sharp_step ds h f F m))
      (count_one (F := topF P) (G := botF P) (fun _ => rfl) (reflect_tests tr) ed ds (flip ctl).hasSlices (flip ctl).bound
        t tc g f G (sharp_step ds t g G k)) dc
  have pair (a b : ℝ) (i) :
      (polygon (r i) (Q i) a b ↔ polygon s (Q i) a b) ∧
      (CompactSweep.poly (r i) (Q i) a b ↔ CompactSweep.poly s (Q i) a b) := by
    have endpoints : ({(P i).l,(P i).r} : Finset ℝ) ⊆ s := by
      simp [Finset.insert_subset_iff,L i,R i]
    have rs : r i ⊆ s := Finset.union_subset (Finset.union_subset endpoints
      (corners_sub _ _)) (corners_sub _ _)
    have l : (Q i).l ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have z : (Q i).r ∈ r i := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Q,revise,change,botF]))
    have b : corners (alone (change f) i) s ⊆ r i :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have c : corners (alone (change g) i) s ⊆ r i := Finset.subset_union_right
    refine ⟨and_congr_right fun t => and_congr
      (compress b rs () (Q i) rfl rfl l z t) (compress c rs () (Q i) rfl rfl l z t),?_⟩
    exact CompactSweep.compress_poly (F := change f) (G := change g) i (Q i) rfl rfl rfl rfl
      rfl rfl b c rs l z
  exact ⟨D,u,v,f,g,r,cr,y _ F,z _ G,bound,
    fun a b i => (pair a b i).1,fun a b i => (pair a b i).2⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

theorem prepare (P : Fin p.1 → Strip) (z : Set (Fin p.1) → Pt)
    (ctl : controlled q (botF P) (topF P) d)
    (ok : ∀ W, Occurs p W → ∀ i ∈ W, ∀ j ∈ W,
      signTest q ((P i).f (X (z W)) + (P j).g (X (z W))))
    (dom : ∀ A, Occurs p A → ∀ i ∈ A, X (z A) ∈ Icc (P i).l (P i).r) :
    ∃ T s D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin p.1 → Finset ℝ),
      crosses P s u v ∧ retains (Occurs p) (fun A => X (z A)) (botF P) u ∧
      retains (Occurs p) (fun A => X (z A)) (topF P) v ∧
      (∑ i, (2+2*(r i).card)) ≤ budget p.1 d ∧
      (∀ a b i, polygon (r i) (revise f g i) a b ↔ polygon s (revise f g i) a b) ∧
      (∀ a b i, CompactSweep.poly (r i) (revise f g i) a b ↔
        CompactSweep.poly s (revise f g i) a b) ∧
      (∀ i, (P i).l ∈ T) ∧ (∀ i, (P i).r ∈ T) ∧ T ⊆ s ∧
      (∀ a b, Gap s a b → CompactSweep.directed P T a b) ∧
      ∀ A, X (z A) ∈ s := by
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let T := Finset.univ.image (fun A => X (z A)) ∪ L ∪ R
  have l (m) : (P m).l ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have g (m) : (P m).r ∈ T := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have q (A) : X (z A) ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨s,ts,e⟩ := CompactSweep.subdivide P T ⟨_,q ∅⟩
  obtain ⟨D,u,v,f,h,r,c,a,b,k,U,V⟩ := build P (fun i => ts (l i)) (fun i => ts (g i))
    ctl (Occurs p) (fun A => X (z A)) ok (fun A o i w => ⟨ts (q A),dom A o i w⟩)
  exact ⟨T,s,D,u,v,f,h,r,c,a,b,k,U,V,l,g,ts,e,fun A => ts (q A)⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

/-- Every word, including the empty one, has size at most d. -/
def depth (p : Instance) (d : ℕ) := ∀ W, Occurs p W → Fintype.card W ≤ d

theorem crowd {U : Fin p.1 → Set Pt}
    (h : ∀ W, Occurs p W ↔ ∃ z, ∀ i, i ∈ W ↔ z ∈ U i) (l : depth p d)
    {A : Set (Fin p.1)} (z : Pt) (t : ∀ i ∈ A, z ∈ U i) : Fintype.card A ≤ d := by
  let W := {i | z ∈ U i}
  have m : Occurs p W := (h W).mpr ⟨z,fun _ => Iff.rfl⟩
  have k : A ⊆ W := fun i v => t i v
  exact (Fintype.card_le_of_injective (Set.inclusion k) (Set.inclusion_injective k)).trans (l W m)

theorem open_control {P : Fin p.1 → Strip} {U : Fin p.1 → Set Pt}
    (h : Realizes p U) (l : depth p d)
    (desc : ∀ i z, z ∈ U i ↔ (P i).inside (X z) (Y z))
    (vi : ∀ i x, (P i).active x → (P i).f x + (P i).g x < 0) :
    controlled true (botF P) (topF P) d := by
  refine ⟨fun i x a b => vi i x ⟨a,b⟩,?_⟩
  rintro x A k ⟨y,w⟩
  apply crowd h.2.2 l (pt x y)
  intro i m
  obtain ⟨a,b⟩ := w i m
  change (P i).f x - y < 0 at a
  change (P i).g x + y < 0 at b
  exact (desc i _).mpr ⟨k i m,sub_neg.mp a,show y < -(P i).g x by linarith⟩

theorem closed_control {P : Fin p.1 → Strip} {U : Fin p.1 → Set Pt}
    (h : CompactSweep.ClosedModel p U) (l : depth p d)
    (desc : ∀ i z, z ∈ U i ↔ CompactSweep.inside (P i) (X z) (Y z))
    (vi : ∀ i x, (P i).active x → (P i).f x + (P i).g x ≤ 0) :
    controlled false (botF P) (topF P) d := by
  refine ⟨fun i x a b => vi i x ⟨a,b⟩,?_⟩
  rintro x A k ⟨y,w⟩
  apply crowd h.2.2 l (pt x y)
  intro i m
  obtain ⟨a,b⟩ := w i m
  change (P i).f x - y ≤ 0 at a
  change (P i).g x + y ≤ 0 at b
  exact (desc i _).mpr ⟨⟨(k i m).1.le,(k i m).2.le⟩,sub_nonpos.mp a,
    show (P i).g x ≤ -y by linarith⟩
end Width
end

#print axioms Width.set_caps
#print axioms Width.cost_grid
#print axioms Width.build
#print axioms Width.prepare
#print axioms Width.open_control
#print axioms Width.closed_control
