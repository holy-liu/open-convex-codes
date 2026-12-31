import ClosedOrder
import FourCount

open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace Four

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ}

theorem capbook (good : Set I → Prop) (x : Set I → ℝ)
    (d : ∀ W, good W → ∀ i ∈ W, F.atK s i (x W)) :
    ∃ B, Fits F s B ∧ ∀ u, respects B u → ∀ W, good W → ∀ i ∈ W,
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
  refine ⟨⟨good,x,b⟩,fun W k i a => ⟨d W k i a,(prop W i a).1⟩,?_⟩
  intro u h W k i a
  obtain ⟨j,w,m⟩ := (prop W i a).2
  exact ⟨j,w,(h W k i a).trans_eq m⟩
end Four
end


/-! # A uniform grid estimate for open and closed families -/
open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}

def price (n k : ℕ) := 6*n + 2*3^n*k + 2*4^n*(n*3)

def limit (n : ℕ) := price n (n+n+4*n^2)

theorem cost_grid {B C : Book (Fin n)} {F G : Family (Fin n)}
    (f : FreeLink F s D B) (g : FreeLink G s D C) :
    (∑ i, (2 + 2 * (mesh F G s i).card)) ≤ price n D.card := by
  have a := aggregate f
  have b := aggregate g
  rw [Fintype.card_fin] at a b
  have k (i : Fin n) : 2 + 2 * (mesh F G s i).card ≤
      6 + 2 * (own F s i).card + 2 * (own G s i).card := by
    have p : ({F.l i,F.r i} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have m : (mesh F G s i).card ≤ 2 + (own F s i).card + (own G s i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right p _)) _)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => k i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  unfold price
  linarith only [a,b]

end Four
end


open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}

def retains (w : Set (Fin n) → Prop) (x : Set (Fin n) → ℝ)
    (F : Family (Fin n)) (u : Fin n → ℝ → ℝ) :=
  ∀ W, w W → ∀ i ∈ W, ∃ j ∈ W, u i (x W) ≤ F.f j (x W)

theorem build (P : Fin n → Strip) (L : ∀ i, (P i).l ∈ s) (R : ∀ i, (P i).r ∈ s)
    (w : Set (Fin n) → Prop) (x : Set (Fin n) → ℝ)
    (d : ∀ W, w W → ∀ i ∈ W, (botF P).atK s i (x W)) :
    ∃ D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin n → Finset ℝ),
      crosses P s u v ∧ retains w x (botF P) u ∧ retains w x (topF P) v ∧
      (∑ i, (2+2*(r i).card)) ≤ limit n ∧
      (∀ a b i, polygon (r i) (revise f g i) a b ↔ polygon s (revise f g i) a b) ∧
      (∀ a b i, CompactSweep.poly (r i) (revise f g i) a b ↔
        CompactSweep.poly s (revise f g i) a b) := by
  obtain ⟨B,h,y⟩ := capbook (F := botF P) w x d
  obtain ⟨C,t,z⟩ := capbook (F := topF P) (s := s) w x d
  obtain ⟨p,b,c,a⟩ := protect P s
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
  have bound : (∑ i, (2+2*(r i).card)) ≤ limit n :=
    (cost_grid (advance ds h f F m) (advance ds t g G k)).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ dc) _) _)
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
  exact ⟨D,u,v,f,g,r,a Finset.subset_union_right f g,y _ F,z _ G,bound,
    fun a b i => (pair a b i).1,fun a b i => (pair a b i).2⟩
end Four
end
#print axioms Four.build

open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}

theorem prepare (P : Fin p.1 → Strip) (z : Set (Fin p.1) → Pt)
    (dom : ∀ A, Occurs p A → ∀ i ∈ A, X (z A) ∈ Icc (P i).l (P i).r) :
    ∃ T s D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin p.1 → Finset ℝ),
      crosses P s u v ∧ retains (Occurs p) (fun A => X (z A)) (botF P) u ∧
      retains (Occurs p) (fun A => X (z A)) (topF P) v ∧
      (∑ i, (2+2*(r i).card)) ≤ limit p.1 ∧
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
    (Occurs p) (fun A => X (z A)) (fun A o i w => ⟨ts (q A),dom A o i w⟩)
  exact ⟨T,s,D,u,v,f,h,r,c,a,b,k,U,V,l,g,ts,e,fun A => ts (q A)⟩
end Four
end


open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}

theorem open_contained {U : Fin p.1 → Set Pt} (h : Realizes p U)
    (c : ∀ i, IsCompact (closure (U i))) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, facets (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ limit p.1 := by
  choose P desc using fun i => describe (h.1 i) (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := PlaneCode.representatives h
  have old (W) (o : Occurs p W) (i) (m : i ∈ W) := (desc i (z W)).mp ((t W o i).mp m)
  obtain ⟨T,s,D,u,v,f,g,r,k,l,a,b,d,_,L,R,ts,e,w⟩ := prepare P z
    (fun W o i m => ⟨(old W o i m).1.1.le,(old W o i m).1.2.le⟩)
  let Q := revise f g
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  obtain ⟨H,B⟩ := encode (p := p) Q r
  have new (i) (Z : Pt) : Z ∈ facets (H i) ↔ polygon s (Q i) (X Z) (Y Z) :=
    ((B i).2.2.2 Z).trans (d _ _ i)
  have sub (i) : facets (H i) ⊆ U i := by
    intro Z o
    obtain ⟨m,y,j⟩ := inner Q ls us _ _ i ((new i Z).mp o)
    have q : X Z ∈ Icc (P i).l (P i).r := ⟨m.1.le,m.2.le⟩
    exact (desc i Z).mpr ⟨m,(f.ge i _ q).trans_lt y,j.trans_le (neg_le_neg (g.ge i _ q))⟩
  refine ⟨H,⟨fun i => (B i).2.1,fun i => (B i).2.2.1,?_⟩,sub,
    (Finset.sum_le_sum fun i _ => (B i).1).trans b⟩
  intro W
  constructor
  · intro o
    refine ⟨z W,fun i => ⟨fun m => (new i _).mpr ((knot (us i) (w W)).mpr ?_),
      fun m => (t W o i).mpr (sub i m)⟩⟩
    obtain ⟨j,mj,q⟩ := l W o i m
    obtain ⟨j',mj',q'⟩ := a W o i m
    exact ⟨(old W o i m).1,q.trans_lt (old W o j mj).2.1,
      (old W o j' mj').2.2.trans_le (neg_le_neg q')⟩
  rintro ⟨Z,m⟩
  obtain ⟨x,y,j⟩ := sound f g k (fun i => ts (L i)) (fun i => ts (R i))
    (fun a b gap => CompactSweep.step_edge (e a b gap)) (X Z) (Y Z)
  exact (h.2.2 W).mpr ⟨pt x y,fun i => (m i).trans ((new i Z).trans
    ((j i).trans (desc i (pt x y)).symm))⟩
end Four
end


open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}
open CompactSweep

theorem closed_contained {U : Fin p.1 → Set Pt} (h : ClosedModel p U)
    (c : ∀ i, IsCompact (U i)) :
    ∃ H : Fin p.1 → Finset Wall, Exact p (fun i => region (H i)) ∧
      (∀ i, region (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ 2*p.1+limit p.1 := by
  choose P desc using fun i => describe_closed (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := choose_points h.2.2
  have old (W) (o : Occurs p W) (i) (m : i ∈ W) := (desc i (z W)).mp ((t W o i).mp m)
  obtain ⟨T,s,D,u,v,f,g,r,k,l,a,b,_,d,L,R,ts,e,w⟩ := prepare P z
    (fun W o i m => (old W o i m).1)
  let Q := revise f g
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  let H := fun i => boundary (r i) (Q i)
  have new (i) (Z : Pt) : Z ∈ region (H i) ↔ poly s (Q i) (X Z) (Y Z) :=
    (represent (r i) (Q i) Z).trans (d _ _ i)
  have sub (i) : region (H i) ⊆ U i := by
    intro Z o
    obtain ⟨m,y,j⟩ := shrink (ls i) (us i) ((new i Z).mp o)
    exact (desc i Z).mpr ⟨m,(f.ge i _ m).trans y,(g.ge i _ m).trans j⟩
  refine ⟨H,?_,sub,?_⟩
  · intro W
    constructor
    · intro o
      refine ⟨z W,fun i => ⟨fun m => (new i _).mpr ((sample (ls i) (us i) (w W)).mpr ?_),
        fun m => (t W o i).mpr (sub i m)⟩⟩
      obtain ⟨j,mj,q⟩ := l W o i m
      obtain ⟨j',mj',q'⟩ := a W o i m
      exact ⟨(old W o i m).1,q.trans (old W o j mj).2.1,q'.trans (old W o j' mj').2.2⟩
    rintro ⟨Z,m⟩
    obtain ⟨x,y,j⟩ := correct f g k L R ts e (X Z) (Y Z)
    exact (h.2.2 W).mpr ⟨pt x y,fun i => (m i).trans ((new i Z).trans
      ((j i).trans (desc i (pt x y)).symm))⟩
  have m (i) : (H i).card ≤ 2 + (2 + 2*(r i).card) := by
    change (boundary (r i) (Q i)).card ≤ _
    have u := CompactSweep.size (r i) (Q i)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => m i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_comm p.1]
  exact Nat.add_le_add_left b _
end Four
end


open Set Filter Topology SweepAxis ExpSweep NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Four

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance}

theorem pow_estimate (n : ℕ) : n*3^n ≤ 2*4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases k : n < 3
    · interval_cases n <;> decide
    rw [pow_succ,pow_succ]
    have b : 3*3^n ≤ n*3^n := Nat.mul_le_mul_right _ (le_of_not_gt k)
    linarith only [b,ih]

theorem simplify (n : ℕ) : 2*n+limit n ≤ 34*n*4^n := by
  have a : 3^n ≤ (4:ℕ)^n := Nat.pow_le_pow_left (by decide) _
  have b : 1 ≤ 4^n := Nat.one_le_pow _ _ (by decide)
  have c := pow_estimate n
  unfold limit price
  linarith only [Nat.mul_le_mul_left n a,Nat.mul_le_mul_left n b,Nat.mul_le_mul_left n c]

theorem open_bound (h : Ordinary 2 p) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ limit p.1 ∧
      (∑ i, (H i).card) ≤ 34*p.1*4^p.1 := by
  obtain ⟨U,g,c⟩ := clip h
  obtain ⟨H,w,t,b⟩ := open_contained g c
  exact ⟨H,w,fun i => (c i).of_isClosed_subset isClosed_closure (closure_mono (t i)),
    b,b.trans ((Nat.le_add_left _ (2*p.1)).trans (simplify p.1))⟩

open CompactSweep

theorem closed_bound {U : Fin p.1 → Set Pt} (h : ClosedModel p U) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => region (H i)) ∧
      (∀ i, IsCompact (region (H i)) ∧ region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ 2*p.1+limit p.1 ∧
      (∑ i, (H i).card) ≤ 34*p.1*4^p.1 := by
  obtain ⟨V,a,c⟩ := clip_closed h
  obtain ⟨H,b,k,j⟩ := closed_contained a (fun i => (c i).1)
  exact ⟨H,⟨fun i => (CompactSweep.geometry _).1,fun i => (CompactSweep.geometry _).2,b⟩,
    fun i => ⟨(c i).1.of_isClosed_subset (CompactSweep.geometry _).1 (k i),(k i).trans (c i).2⟩,
    j,j.trans (simplify p.1)⟩

def estimates (n s : ℕ) := 2^n ≤ (2*s+1)*(2*n+1) ∧ s ≤ 34*n*4^n

theorem two_models (n : ℕ) :
    estimates n (ExpLower.leastTotal n) ∧ estimates n (CompactSweep.least n) := by
  have o : ExpLower.budget n (34*n*4^n) := by
    intro p a h
    subst n
    obtain ⟨H,w,t,_,b⟩ := open_bound h
    exact ⟨H,w,t,b⟩
  have c : works n (34*n*4^n) := by
    rintro p a ⟨U,h⟩
    subst n
    obtain ⟨H,w,t,_,b⟩ := closed_bound h
    exact ⟨H,w,fun i => (t i).1,b⟩
  exact ⟨⟨(ExpLower.sharp_order n).1,Nat.find_min' ⟨_,o⟩ o⟩,
    (closed_order n).1,Nat.find_min' ⟨_,c⟩ c⟩
end Four
end
#print axioms Four.open_contained
#print axioms Four.closed_contained
#print axioms Four.simplify
#print axioms Four.open_bound
#print axioms Four.closed_bound
#print axioms Four.two_models
