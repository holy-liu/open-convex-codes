import RestoreBands

/-! # An additive cost for the witness abscissas -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

/-- Three times the protected sites, witness abscissas and preliminary corners. -/
def sides (n m d : ℕ) := 3 * (grid n + m + grid n * (1 + 3^d))
def cost (n m d : ℕ) := n * (6 + 4 * sides n m d)
def totalCost (n m d : ℕ) := 2*n + cost n m d

theorem bound_side {F G : Family (Fin n)} (same : Same F G) (tr : encloses F G s D)
    (ed : endsIn F D) (ds : D ⊆ s) (size : bands q F G d)
    (f : Allowed F s D u) (g : Allowed G s D v) (pin0 : Pinned (change f) s D)
    (dc : D.card ≤ grid n) (ts : T ⊆ s) (tc : T.card ≤ m) :
    ∃ w, ∃ k : Allowed F s D w, strictAt F s T w ∧
      ∀ i, (own (change k) s i).card ≤ sides n m d := by
  obtain ⟨w,k,t,b⟩ := refine_one ds ed ts f
  refine ⟨w,k,t,fun i => (b i).trans ?_⟩
  have pc := primitive_count same tr ed ds size f g pin0 i
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add dc tc)
    (pc.trans (Nat.mul_le_mul_right _ dc)))

theorem price {F G : Family (Fin n)}
    (f : ∀ i, (own F s i).card ≤ sides n m d)
    (g : ∀ i, (own G s i).card ≤ sides n m d) :
    (∑ i, (2 + 2 * (mesh F G s i).card)) ≤ cost n m d := by
  have k (i : Fin n) : 2 + 2 * (mesh F G s i).card ≤ 6 + 4 * sides n m d := by
    have p : ({F.l i,F.r i} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have t : (mesh F G s i).card ≤ 2 + (own F s i).card + (own G s i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right p _)) _)
    have l := f i
    have r := g i
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => k i)
  simp [cost]
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem construct (P : Fin n → Strip) (L : ∀ i, (P i).l ∈ s) (R : ∀ i, (P i).r ∈ s)
    (ts : T ⊆ s) (tc : T.card ≤ m) (lo : bands q (botF P) (topF P) d)
    (hi : bands q (topF P) (botF P) d) :
    ∃ D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin n → Finset ℝ), crosses P s u v ∧ keepsCuts P (revise f g) T ∧
      (∑ i, (2+2*(r i).card)) ≤ cost n m d ∧
      (∀ a b i, polygon (r i) (revise f g i) a b ↔ polygon s (revise f g i) a b) ∧
      (∀ a b i, CompactSweep.poly (r i) (revise f g i) a b ↔
        CompactSweep.poly s (revise f g i) a b) := by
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
  obtain ⟨u₀,f₀,m₀⟩ := greatest (F := botF P) ed s
  obtain ⟨v₀,g₀,k₀⟩ := greatest (F := topF P) ed s
  have tr : encloses (botF P) (topF P) s D := a Finset.subset_union_right
  obtain ⟨u,f,j,h⟩ := bound_side (F := botF P) (G := topF P) (fun _ => rfl) tr
    ed ds lo f₀ g₀ (pin ds f₀ m₀) dc ts tc
  obtain ⟨v,g,z,t⟩ := bound_side (F := topF P) (G := botF P) (fun _ => rfl) (reflect_tests tr)
    ed ds hi g₀ f₀ (pin ds g₀ k₀) dc ts tc
  let Q := revise f g
  let r := mesh (change f) (change g) s
  have cr : crosses P s u v := transported tr f g
  have total : (∑ i, (2+2*(r i).card)) ≤ cost n m d := price h t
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
  exact ⟨D,u,v,f,g,r,cr,transfer f g j z tr ts,total,
    fun a b i => (pair a b i).1,fun a b i => (pair a b i).2⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem ready (P : Fin p.1 → Strip) (z : Set (Fin p.1) → Pt)
    (lo : bands q (botF P) (topF P) d) (hi : bands q (topF P) (botF P) d) :
    ∃ T s D u v, ∃ (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
      (r : Fin p.1 → Finset ℝ),
      crosses P s u v ∧
      (∀ W, Occurs p W → ∃ y, ∀ i,
        ((P i).inside (X (z W)) (Y (z W)) ↔ (revise f g i).inside (X (z W)) y) ∧
        (CompactSweep.inside (P i) (X (z W)) (Y (z W)) ↔
          CompactSweep.inside (revise f g i) (X (z W)) y)) ∧
      (∑ i, (2+2*(r i).card)) ≤ cost p.1 (words p) d ∧
      (∀ a b i, polygon (r i) (revise f g i) a b ↔ polygon s (revise f g i) a b) ∧
      (∀ a b i, CompactSweep.poly (r i) (revise f g i) a b ↔
        CompactSweep.poly s (revise f g i) a b) ∧
      (∀ i, (P i).l ∈ T) ∧ (∀ i, (P i).r ∈ T) ∧ T ⊆ s ∧
      (∀ a b, Gap s a b → CompactSweep.directed P T a b) ∧
      ∀ W, Occurs p W → X (z W) ∈ s := by
  let F := (Finset.univ.filter (Occurs p)).image (fun W => X (z W))
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let T := F ∪ L ∪ R
  have l (m) : (P m).l ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have g (m) : (P m).r ∈ T := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have fs : F ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have card : F.card ≤ words p := Finset.card_image_le
  have w (W) (o : Occurs p W) : X (z W) ∈ F := Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩)
  have ne := fs (w ∅ ⟨[],by simp,by ext; simp⟩)
  obtain ⟨s,ts,e⟩ := CompactSweep.subdivide P T ⟨_,ne⟩
  obtain ⟨D,u,v,f,h,r,c,b,k,U,V⟩ := construct P (fun i => ts (l i)) (fun i => ts (g i))
    (fs.trans ts) card lo hi
  exact ⟨T,s,D,u,v,f,h,r,c,fun W o => b _ (w W o) _,k,U,V,l,g,ts,e,
    fun W o => ts (fs (w W o))⟩
end Restore
end

#print axioms Restore.bound_side
#print axioms Restore.price
#print axioms Restore.construct
#print axioms Restore.ready
