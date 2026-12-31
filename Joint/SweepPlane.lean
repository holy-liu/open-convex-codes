import SweepLines
import PlaneCode

/-! # Polygonal presentation of arbitrary open convex codes in the plane

Here the geometric model can be unbounded. We preserve representatives
for all exact words, including any attained only at boundary points.
-/
open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SweepAxis Set

variable {n k : ℕ} {p : Instance}

def coeff (u : Wall) (t : ℕ) := if t = 0 then u.a else if t = 1 then u.b else u.c

def params (n k : ℕ) (W : Fin n → Fin k → Wall) : Env := fun z =>
  let t : ℕ × ℕ × ℕ := parseN z
  if i : t.1 < n then
    if j : t.2.1 < k then coeff (W ⟨t.1,i⟩ ⟨t.2.1,j⟩) t.2.2 else 0
  else 0

theorem coeff_eq (W : Fin n → Fin k → Wall) (i : Fin n) (j : Fin k) (t : ℕ) :
    params n k W (packN (i.val,j.val,t)) = coeff (W i j) t := by
  simp [params,parse_pack,i.isLt,j.isLt]

theorem decode_wall (W : Fin n → Fin k → Wall) (i : Fin n) (z : Pt) :
    z ∈ patch k (params n k W) i.val ↔ ∀ j, (W i j).ok (X z) (Y z) := by
  have h (j : Fin k) :
      (params n k W (packN (i.val,j.val,(0:ℕ))) * z 0 +
        params n k W (packN (i.val,j.val,(1:ℕ))) * z 1 <
        params n k W (packN (i.val,j.val,(2:ℕ)))) ↔ (W i j).ok (X z) (Y z) := by
    rw [coeff_eq,coeff_eq,coeff_eq]
    rfl
  exact ⟨fun t j => (h j).mp (t _ (List.mem_range.mpr j.isLt)),
    fun t j a => (h ⟨j,List.mem_range.mp a⟩).mpr (t _)⟩

theorem pack_walls (P : Fin n → Strip) (r : Finset ℝ) (b : 2 + 2 * r.card ≤ k) :
    ∃ w, ∀ (i : Fin n) (z : Pt),
        z ∈ patch k w i.val ↔ polygon r (P i) (X z) (Y z) := by
  have m : Fintype.card (Index r) ≤ Fintype.card (Fin k) := by
    simpa only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_bool,Fintype.card_fin] using b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le m
  let W := fun i => Function.extend e (wall r (P i)) (fun _ => blank)
  refine ⟨params n k W,fun i z => ?_⟩
  rw [decode_wall,← walls]
  constructor
  · intro h j
    simpa only [W,e.injective.extend_apply] using h (e j)
  intro h j
  by_cases u : ∃ t, e t = j
  · obtain ⟨t,rfl⟩ := u
    simpa only [W,e.injective.extend_apply] using h t
  unfold W
  rw [Function.extend_apply' _ _ _ u]
  exact blank_ok _ _

end PlaneCode
end


open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SweepAxis Set

variable {p : Instance}

def Occurs (p : Instance) (A : Set (Fin p.1)) :=
  ∃ l ∈ [] :: p.2, {i : Fin p.1 | i.val ∈ l} = A

theorem representatives {U : Fin p.1 → Set Pt} (h : Realizes p U) :
    ∃ f : Set (Fin p.1) → Pt, ∀ A, Occurs p A → ∀ i, i ∈ A ↔ f A ∈ U i := by
  have k (A : Set (Fin p.1)) : ∃ x, Occurs p A → ∀ i, i ∈ A ↔ x ∈ U i := by
    by_cases e : Occurs p A
    · obtain ⟨x,v⟩ := (h.2.2 A).mp e
      exact ⟨x,fun _ => v⟩
    exact ⟨0,fun t => (e t).elim⟩
  exact Classical.axiomOfChoice k

theorem clip (h : Ordinary 2 p) :
    ∃ U : Fin p.1 → Set Pt, Realizes p U ∧ ∀ i, IsCompact (closure (U i)) := by
  obtain ⟨U,h⟩ := h
  obtain ⟨f,t⟩ := representatives h
  obtain ⟨R,b⟩ := (Set.finite_range (fun A => dist (f A) 0)).bddAbove
  have g (A) : f A ∈ Metric.ball (0 : Pt) (R+1) :=
    (show dist (f A) 0 ≤ R from b (mem_range_self _)).trans_lt (lt_add_one _)
  let V := fun i => U i ∩ Metric.ball (0 : Pt) (R+1)
  refine ⟨V,⟨fun i => (h.1 i).inter Metric.isOpen_ball,fun i =>
    (h.2.1 i).inter (convex_ball _ _),fun A => ?_⟩,fun i =>
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)⟩
  constructor
  · exact fun u => ⟨f A,fun i => (t A u i).trans (and_iff_left (g A)).symm⟩
  rintro ⟨x,k⟩
  by_cases a : x ∈ Metric.ball (0 : Pt) (R+1)
  · exact (h.2.2 A).mpr ⟨x,fun i => (k i).trans (and_iff_left a)⟩
  exact ⟨[],by simp,Set.ext fun i => iff_of_false (by simp) (fun v => a ((k i).mp v).2)⟩

def Sweepable (p : Instance) (P : Fin p.1 → Strip) :=
  Realizes p (fun i => {z : Pt | (P i).inside (X z) (Y z)})

theorem strips (h : Ordinary 2 p) : ∃ P, Sweepable p P := by
  obtain ⟨U,b,c⟩ := clip h
  choose P e using fun i => describe (b.1 i) (c i) (b.2.1 i)
  have a : U = (fun i => {z : Pt | (P i).inside (X z) (Y z)}) :=
    funext fun i => Set.ext (e i)
  rw [a] at b
  exact ⟨P,b⟩

end PlaneCode
end


open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SweepAxis Set

variable {p : Instance}

def cuts (n : ℕ) := SweepAxis.size n (2 ^ n + n + n)
def budget (n : ℕ) := 2 + 2 * cuts n

theorem partition (P : Fin p.1 → Strip) (h : Sweepable p P) :
    ∃ r : Finset ℝ, r.card ≤ cuts p.1 ∧
      ∀ A, Occurs p A ↔ ∃ z : Pt, ∀ i, i ∈ A ↔ polygon r (P i) (X z) (Y z) := by
  unfold Sweepable at h
  obtain ⟨f,t⟩ := representatives h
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
  obtain ⟨r,q,c,e⟩ := subdivision P s u v ((a ne).trans (b ne))
    (fun _ z => ⟨a z,b z⟩)
  have l (m) : (P m).l ∈ r := q (Finset.mem_union_left _ (Finset.mem_union_right _ (i m)))
  have g (m) : (P m).r ∈ r := q (Finset.mem_union_right _ (j m))
  refine ⟨r,c.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right card 1)) 1),fun A => ?_⟩
  constructor
  · intro o
    have u' : X (f A) ∈ r := q (Finset.mem_union_left _ (Finset.mem_union_left _ (k _)))
    exact ⟨f A,fun m => (t A o m).trans (knot (g m) u').symm⟩
  rintro ⟨z,y⟩
  obtain ⟨x,w,o⟩ := projected P l g e (X z) (Y z)
  exact (h.2.2 A).mpr ⟨pt x w,fun m => (y m).trans (o m)⟩

theorem polygonal (h : Ordinary 2 p) : TableModel (budget p.1) p := by
  obtain ⟨P,b⟩ := strips h
  obtain ⟨r,c,e⟩ := partition P b
  obtain ⟨w,u⟩ := pack_walls P r (k := budget p.1)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 c) 2)
  refine ⟨w,fun i => (geometry _ _ _).1,fun i => (geometry _ _ _).2,fun A => ?_⟩
  exact (e A).trans (exists_congr fun z => forall_congr' fun i => iff_congr Iff.rfl (u i z).symm)

theorem bounded_iff (p : Instance) : Ordinary 2 p ↔ TableModel (budget p.1) p :=
  ⟨polygonal,fun h => ordinary ⟨_,h⟩⟩

theorem polyhedral_iff (p : Instance) : Ordinary 2 p ↔ Polyhedral p :=
  ⟨fun h => ⟨_,polygonal h⟩,ordinary⟩

end PlaneCode
end
#print axioms PlaneCode.clip
#print axioms PlaneCode.pack_walls
#print axioms PlaneCode.partition
#print axioms PlaneCode.polygonal
#print axioms PlaneCode.bounded_iff
