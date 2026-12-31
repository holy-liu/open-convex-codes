import OutletModel

/-! # An end-to-end bound in terms of the number of codewords -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep
open scoped Classical
noncomputable section
namespace Outlet

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}

def marks (p : Instance) := 3*(words p+2*p.1)
def budget (n m t : ℕ) := n*(8+4*coarseCost n m t)

theorem marked (P : Fin p.1 → Strip) (z : Set (Fin p.1) → Pt) :
    ∃ T : Finset ℝ, T.Nonempty ∧ endsIn (botF P) T ∧ 3*T.card ≤ marks p ∧
      ∀ W, Occurs p W → X (z W) ∈ T := by
  let F := (Finset.univ.filter (Occurs p)).image (fun W => X (z W))
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let T := F ∪ L ∪ R
  have e : endsIn (botF P) T := by
    intro i
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))),Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have fs : F ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have cf : F.card ≤ words p := Finset.card_image_le
  have cl : L.card ≤ p.1 := Finset.card_image_le.trans (by simp)
  have cr : R.card ≤ p.1 := Finset.card_image_le.trans (by simp)
  have w (W) (o : Occurs p W) : X (z W) ∈ T := fs (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩))
  refine ⟨T,⟨_,w ∅ ⟨[],by simp,by ext; simp⟩⟩,e,?_,w⟩
  unfold marks T
  apply Nat.mul_le_mul_left
  have i := Finset.card_union_le F L
  exact (Finset.card_union_le ..).trans (by omega)

theorem code_ready (h : Exact p U)
    (f : ∀ i (z : Pt), z ∈ U i ↔ hit q (P i) (X z) (Y z))
    (me : localMeet (Occurs p)) (r : marks p ≤ m) (a : 3^p.1 ≤ 3^t*m) :
    ∃ (A B W : Fin p.1 → Strip) (s : Finset ℝ), s.card ≤ coarseCost p.1 m t ∧
      twoSides A B W s ∧
      Exact p (fun i => {z : Pt | hit q (W i) (X z) (Y z)}) ∧
      ∀ i, {z : Pt | hit q (W i) (X z) (Y z)} ⊆ U i := by
  obtain ⟨z,e⟩ := choose_points h
  obtain ⟨T,ne,l,b,x⟩ := marked (p := p) P z
  have ok : safe q P (Occurs p) :=
    fun x y => (h _).mpr ⟨pt x y,fun i => (f i (pt x y)).symm⟩
  obtain ⟨A,B,W,s,sz,V⟩ := thin_model a ok me ne l (b.trans r)
  refine ⟨A,B,W,s,sz,V.exactCuts,?_,fun i u w => (f i u).mpr (V.sub i q _ _ w)⟩
  intro Z
  constructor
  · intro o
    obtain ⟨y,k⟩ := V.keep _ (x Z o) (Y (z Z))
    refine ⟨pt (X (z Z)) y,fun i => (e Z o i).trans ((f i (z Z)).trans ?_)⟩
    cases q
    · exact (k i).2
    exact (k i).1
  rintro ⟨v,z⟩
  have eq : Z = {i | hit q (W i) (X v) (Y v)} := Set.ext z
  rw [eq]
  exact V.ok _ _


theorem joint_cost {H J : Fin p.1 → Finset Wall} (l : s.card ≤ coarseCost p.1 m t)
    (h : ∀ i, (H i).card ≤ 4+2*s.card)
    (k : ∀ i, (J i).card ≤ 4+2*s.card) :
    (∑ i, (H i ∪ J i).card) ≤ budget p.1 m t := by
  have z (i) : (H i ∪ J i).card ≤ 8+4*coarseCost p.1 m t := by
    have a := h i
    have b := k i
    exact (Finset.card_union_le ..).trans (by omega)
  exact (Finset.sum_le_sum fun i _ => z i).trans (by simp [budget])

theorem exact_change {V : Fin p.1 → Set Pt} (h : Exact p U)
    (r : ∀ i, U i ⊆ V i) {J : Fin p.1 → Set Pt}
    (f : ∀ i x, x ∈ J i ↔ x ∈ U i) : Exact p J ∧ ∀ i, J i ⊆ V i := by
  have u : J = U := funext fun i => Set.ext (f i)
  rwa [u,and_iff_left r]

theorem open_bound (h : Ordinary 2 p) (me : localMeet (Occurs p))
    (r : marks p ≤ m) (a : 3^p.1 ≤ 3^t*m) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ budget p.1 m t := by
  obtain ⟨U,g,c⟩ := clip h
  choose P desc _ using fun i => open_strip (g.1 i) (c i) (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := code_ready (p := p) (P := P) (q := true)
    (U := U) g.2.2 desc me r a
  obtain ⟨H,u⟩ := encode (p := p) A (fun _ => s)
  obtain ⟨J,v⟩ := encode (p := p) B (fun _ => s)
  have union (i) : facets (H i ∪ J i) = facets (H i) ∩ facets (J i) := by
    ext x
    simp only [facets,mem_inter_iff,mem_ofPred_eq,Finset.forall_mem_union]
  obtain ⟨m',e⟩ := exact_change (J := fun i => facets (H i ∪ J i)) l z (by
    intro i y
    rw [union,mem_inter_iff,(u i).2.2.2 y,(v i).2.2.2 y]
    exact (k i (X y) (Y y)).1)
  refine ⟨fun i => H i ∪ J i,⟨?_,?_,m'⟩,fun i =>
    (c i).of_isClosed_subset isClosed_closure (closure_mono (e i)),joint_cost b ?_ ?_⟩
  · intro i
    simp only [union]
    exact (u i).2.1.inter (v i).2.1
  · intro i
    simp only [union]
    exact (u i).2.2.1.inter (v i).2.2.1
  · exact fun i => (u i).1.trans (by omega)
  exact fun i => (v i).1.trans (by omega)


theorem closed_bound (h : ClosedModel p U) (me : localMeet (Occurs p))
    (r : marks p ≤ m) (a : 3^p.1 ≤ 3^t*m) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => CompactSweep.region (H i)) ∧
      (∀ i, IsCompact (CompactSweep.region (H i)) ∧ CompactSweep.region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ budget p.1 m t := by
  obtain ⟨V,g,c⟩ := clip_closed h
  choose P desc _ using fun i => closed_strip (c i).1 (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := code_ready (p := p) (P := P) (q := false)
    (U := V) g.2.2 desc me r a
  let H := fun i => boundary s (A i)
  let J := fun i => boundary s (B i)
  have union (i) : CompactSweep.region (H i ∪ J i) = CompactSweep.region (H i) ∩ CompactSweep.region (J i) := by
    ext x
    simp only [CompactSweep.region,mem_inter_iff,mem_ofPred_eq,Finset.forall_mem_union]
  obtain ⟨m',e⟩ := exact_change (J := fun i => CompactSweep.region (H i ∪ J i)) l z (by
    intro i y
    rw [union,mem_inter_iff,represent,represent]
    exact (k i (X y) (Y y)).2)
  exact ⟨fun i => H i ∪ J i,⟨fun _ => (CompactSweep.geometry _).1,fun _ => (CompactSweep.geometry _).2,m'⟩,
    fun i => ⟨(c i).1.of_isClosed_subset (CompactSweep.geometry _).1 (e i),(e i).trans (c i).2⟩,
    joint_cost (H := H) (J := J) b (fun i => CompactSweep.size s (A i))
      (fun i => CompactSweep.size s (B i))⟩

theorem bound (me : localMeet (Occurs p))
    (r : marks p ≤ m) (a : 3^p.1 ≤ 3^t*m) : both p (budget p.1 m t) :=
  ⟨fun h => open_bound h me r a,fun _ h => closed_bound h me r a⟩
end Outlet
end

#print axioms Outlet.code_ready
#print axioms Outlet.open_bound
#print axioms Outlet.closed_bound
#print axioms Outlet.bound
