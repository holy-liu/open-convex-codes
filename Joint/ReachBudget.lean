import ReachModel

/-! # A local bound for bounded open and closed planar realizations -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
namespace Reach

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}

def need (n d : ℕ) := 3*(nameCost n (guardCost n) d+2*n)

theorem at_most (h : Exact p U)
    (f : ∀ i (u : Pt), u ∈ U i ↔ hit q (P i) (X u) (Y u))
    (cap : depth p d) : words p ≤ nameCost p.1 (guardCost p.1) d := by
  have ok : safe q P (Occurs p) :=
    fun x y => (h _).mpr ⟨pt x y,fun i => (f i (pt x y)).symm⟩
  apply name_bound q P (Occurs p) ok _ d cap
  intro W r
  obtain ⟨u,b⟩ := (h W).mp r
  exact ⟨X u,Y u,fun i m => (f i u).mp ((b i).mp m)⟩

theorem code (h : Exact p U)
    (f : ∀ i (z : Pt), z ∈ U i ↔ hit q (P i) (X z) (Y z))
    (cap : profile d z E (Occurs p)) (v : viable q (botF P) (topF P))
    (me : meets E (Occurs p)) (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : 3^d ≤ 3^t*m) :
    ∃ (A B W : Fin p.1 → Strip) (s : Finset ℝ), s.card ≤ storeCost p.1 d z m t ∧
      twoSides A B W s ∧
      Exact p (fun i => {z : Pt | hit q (W i) (X z) (Y z)}) ∧
      ∀ i, {z : Pt | hit q (W i) (X z) (Y z)} ⊆ U i := by
  have price : marks p ≤ m := by
    rcases r with g|g
    · exact g
    have c := at_most h f (d := d) (fun W w => (cap W w).1)
    exact (Nat.mul_le_mul_left 3 (Nat.add_le_add_right c (2*p.1))).trans g
  obtain ⟨z,e⟩ := choose_points h
  obtain ⟨T,ne,l,b,x⟩ := Outlet.marked (p := p) P z
  have ok : safe q P (Occurs p) :=
    fun x y => (h _).mpr ⟨pt x y,fun i => (f i (pt x y)).symm⟩
  obtain ⟨A,B,W,s,sz,V⟩ := Reach.thin a cap v ok me ne l (b.trans price)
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

theorem cost {H J : Fin p.1 → Finset Wall} (l : s.card ≤ storeCost p.1 d z m t)
    (h : ∀ i, (H i).card ≤ 4+2*s.card)
    (k : ∀ i, (J i).card ≤ 4+2*s.card) :
    (∑ i, (H i ∪ J i).card) ≤ total p.1 d z m t := by
  have z (i) : (H i ∪ J i).card ≤ 8+4*storeCost p.1 d z m t := by
    have a := h i
    have b := k i
    exact (Finset.card_union_le ..).trans (by omega)
  exact (Finset.sum_le_sum fun i _ => z i).trans (by simp [Reach.total])

theorem open_model (h : Ordinary 2 p) (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : 3^d ≤ 3^t*m) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ Reach.total p.1 d z m t := by
  obtain ⟨U,g,c⟩ := clip h
  choose P desc vi using fun i => open_strip (g.1 i) (c i) (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := Reach.code (p := p) (P := P) (q := true)
    (U := U) g.2.2 desc cap (fun i x l u => vi i x ⟨l,u⟩) me r a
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
    (c i).of_isClosed_subset isClosed_closure (closure_mono (e i)),Reach.cost b ?_ ?_⟩
  · intro i
    simp only [union]
    exact (u i).2.1.inter (v i).2.1
  · intro i
    simp only [union]
    exact (u i).2.2.1.inter (v i).2.2.1
  · exact fun i => (u i).1.trans (by omega)
  exact fun i => (v i).1.trans (by omega)

theorem closed_model (h : ClosedModel p U) (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : 3^d ≤ 3^t*m) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => CompactSweep.region (H i)) ∧
      (∀ i, IsCompact (CompactSweep.region (H i)) ∧ CompactSweep.region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ Reach.total p.1 d z m t := by
  obtain ⟨V,g,c⟩ := clip_closed h
  choose P desc vi using fun i => closed_strip (c i).1 (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := Reach.code (p := p) (P := P) (q := false)
    (U := V) g.2.2 desc cap (fun i x l u => vi i x ⟨l,u⟩) me r a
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
    Reach.cost (H := H) (J := J) b (fun i => CompactSweep.size s (A i))
      (fun i => CompactSweep.size s (B i))⟩

theorem result (cap : profile d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : 3^d ≤ 3^t*m) : both p (Reach.total p.1 d z m t) :=
  ⟨fun h => Reach.open_model h cap me r a,fun _ h => Reach.closed_model h cap me r a⟩
end Reach
end

#print axioms Reach.at_most
#print axioms Reach.code
#print axioms Reach.open_model
#print axioms Reach.closed_model
#print axioms Reach.result
