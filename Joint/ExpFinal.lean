import ExpTransfer
import SweepPlane

/-! # Single exponential polygonal presentations of arbitrary planar open convex codes -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExpSweep
open SweepAxis

variable {n : ℕ} {P : Fin n → Strip} {s D : Finset ℝ}
variable {u v : Fin n → ℝ → ℝ}

theorem corners_sub {I : Type} [Fintype I] (F : Family I) (s : Finset ℝ) :
    corners F s ⊆ s := Finset.filter_subset _ _

theorem reduce (P : Fin n → Strip) (T : Finset ℝ) (L : ∀ i, (P i).l ∈ T)
    (R : ∀ i, (P i).r ∈ T) (ts : T ⊆ s) (e : ∀ a b, Gap s a b → edge P T a b) :
    ∃ (Q : Fin n → Strip) (r : Finset ℝ),
      r.card ≤ (1+2*3^n)*(T.card+4*n^2) ∧
      (∀ x ∈ T, ∀ y i, polygon r (Q i) x y ↔ (P i).inside x y) ∧
      ∀ x y, ∃ z w, ∀ i, polygon r (Q i) x y ↔ (P i).inside z w := by
  obtain ⟨d,ds,dc,a⟩ := protect P s
  let D := T ∪ d
  have td : T ⊆ D := Finset.subset_union_left
  have sub : D ⊆ s := Finset.union_subset ts ds
  have ed (i) : (P i).l ∈ D ∧ (P i).r ∈ D := ⟨td (L i),td (R i)⟩
  obtain ⟨u,f,m⟩ := greatest (F := botF P) ed s
  obtain ⟨v,g,k⟩ := greatest (F := topF P) ed s
  let Q := revise f g
  let B := corners (change f) s
  let C := corners (change g) s
  let r := D ∪ B ∪ C
  have dr : D ⊆ r := (Finset.subset_union_left (s₁ := D) (s₂ := B)).trans
    Finset.subset_union_left
  have br : B ⊆ r := Finset.subset_union_right.trans Finset.subset_union_left
  have cr : C ⊆ r := Finset.subset_union_right
  have rs : r ⊆ s := Finset.union_subset (Finset.union_subset sub
    (corners_sub _ s)) (corners_sub _ s)
  have bound : r.card ≤ (1+2*3^n)*(T.card+4*n^2) := by
    have b : B.card ≤ 3^n * D.card := by simpa only [Fintype.card_fin] using count (pin sub f m)
    have c : C.card ≤ 3^n * D.card := by simpa only [Fintype.card_fin] using count (pin sub g k)
    calc
      _ ≤ D.card + 3^n*D.card + 3^n*D.card := (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left b _)) c)
      _ = (1+2*3^n)*D.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left dc _))
  have compact (x y : ℝ) (i) : polygon r (Q i) x y ↔ polygon s (Q i) x y := by
    have l := dr (ed i).1
    have z := dr (ed i).2
    exact and_congr_right fun t => and_congr
      (compress br rs i (Q i) rfl rfl l z t) (compress cr rs i (Q i) rfl rfl l z t)
  refine ⟨Q,r,bound,?_,?_⟩
  · intro x h y i
    rw [knot (s := Q i) (dr (ed i).2) (dr (td h))]
    apply and_congr_right
    intro z
    have t : x ∈ Icc (P i).l (P i).r := ⟨z.1.le,z.2.le⟩
    change u i x < y ∧ y < -v i x ↔ _
    rw [f.fix i x (td h) t,g.fix i x (td h) t]
    rfl
  intro x y
  obtain ⟨z,w,o⟩ := sound f g (a Finset.subset_union_right f g) (fun i => ts (L i))
    (fun i => ts (R i)) e x y
  exact ⟨z,w,fun i => (compact x y i).trans (o i)⟩
end ExpSweep
end


open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace ExpSweep
open PlaneCode

open SweepAxis Set

variable {p : Instance}

def knots (n : ℕ) := (1+2*3^n)*(2^n+n+n+4*n^2)
def wallsPerLabel (n : ℕ) := 2 + 2 * knots n

theorem realization (P : Fin p.1 → Strip) (h : Sweepable p P) :
    ∃ (Q : Fin p.1 → Strip) (r : Finset ℝ), r.card ≤ knots p.1 ∧
      ∀ A, Occurs p A ↔ ∃ z : Pt, ∀ i, i ∈ A ↔ polygon r (Q i) (X z) (Y z) := by
  unfold Sweepable at h
  obtain ⟨f,t⟩ := PlaneCode.representatives h
  let F := Finset.univ.image (fun A => X (f A))
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let s := F ∪ L ∪ R
  have k (A) : X (f A) ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ A)
  have i (j) : (P j).l ∈ L := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have j (a) : (P a).r ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have card : s.card ≤ 2 ^ p.1 + p.1 + p.1 := by
    have m : F.card ≤ 2 ^ p.1 := Finset.card_image_le.trans
      (by rw [Finset.card_univ,Fintype.card_set,Fintype.card_fin])
    have n : L.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    have o : R.card ≤ p.1 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add m n)) o)
  obtain ⟨u,a⟩ := s.finite_toSet.bddBelow
  obtain ⟨v,b⟩ := s.finite_toSet.bddAbove
  have ne : X (f ∅) ∈ s := Finset.mem_union_left _ (Finset.mem_union_left _ (k _))
  obtain ⟨s',q,_,e⟩ := subdivision P s u v ((a ne).trans (b ne))
    (fun _ z => ⟨a z,b z⟩)
  have l (m) : (P m).l ∈ s := Finset.mem_union_left _ (Finset.mem_union_right _ (i m))
  have g (m) : (P m).r ∈ s := Finset.mem_union_right _ (j m)
  obtain ⟨Q,r,c,o,b'⟩ := reduce P s l g q e
  refine ⟨Q,r,c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right card _)),fun A => ?_⟩
  constructor
  · intro w
    have u' : X (f A) ∈ s := Finset.mem_union_left _ (Finset.mem_union_left _ (k _))
    exact ⟨f A,fun m => (t A w m).trans (o _ u' _ m).symm⟩
  rintro ⟨z,y⟩
  obtain ⟨x,w,m⟩ := b' (X z) (Y z)
  exact (h.2.2 A).mpr ⟨pt x w,fun i => (y i).trans (m i)⟩

theorem present (h : Ordinary 2 p) {k : ℕ} (hk : wallsPerLabel p.1 ≤ k) : TableModel k p := by
  obtain ⟨P,b⟩ := strips h
  obtain ⟨Q,r,c,e⟩ := realization P b
  obtain ⟨w,u⟩ := pack_walls Q r (k := k)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 c) 2).trans hk)
  refine ⟨w,fun i => (geometry _ _ _).1,fun i => (geometry _ _ _).2,fun A => ?_⟩
  exact (e A).trans (exists_congr fun z => forall_congr' fun i => iff_congr Iff.rfl (u i z).symm)

theorem exact_budget (p : Instance) : Ordinary 2 p ↔ TableModel (wallsPerLabel p.1) p :=
  ⟨fun h => present h le_rfl,fun h => ordinary ⟨_,h⟩⟩

theorem polynomial_cost (n : ℕ) : 2^n+n+n+4*n^2 ≤ 7*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with k|k
    · interval_cases n <;> decide
    rw [pow_succ]
    nlinarith

theorem cost (n : ℕ) : wallsPerLabel n ≤ 44*6^n := by
  have a : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
  have b : 1 ≤ 6^n := Nat.one_le_pow _ _ (by decide)
  unfold wallsPerLabel knots
  calc
    _ ≤ 2 + 2 * ((3*3^n)*(7*2^n)) := Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by omega) (polynomial_cost n))) _
    _ = 2 + 42 * 6^n := by rw [show (6 : ℕ) = 3*2 from rfl,mul_pow]; ring
    _ ≤ _ := by omega

theorem single_exponential (p : Instance) :
    Ordinary 2 p ↔ TableModel (44*6^p.1) p :=
  ⟨fun h => present h (cost _),fun h => ordinary ⟨_,h⟩⟩

end ExpSweep
end
#print axioms ExpSweep.reduce
#print axioms ExpSweep.realization
#print axioms ExpSweep.exact_budget
#print axioms ExpSweep.cost
#print axioms ExpSweep.single_exponential
