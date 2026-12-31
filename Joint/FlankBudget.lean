import FlankModel

/-! # Two bounded realizations and their affine inequality counts -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
open Columns
namespace Flank

variable {n m j d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}


theorem code (h : Exact p U)
    (f : ∀ i (z : Pt), z ∈ U i ↔ hit q (P i) (X z) (Y z))
    (cap : size d z E (Occurs p)) (v : viable q (botF P) (topF P))
    (me : meets E (Occurs p)) (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : budget d z m j) :
    ∃ (A B W : Fin p.1 → Strip) (s : Finset ℝ), s.card ≤ storage p.1 m j ∧
      twoSides A B W s ∧
      Exact p (fun i => {z : Pt | hit q (W i) (X z) (Y z)}) ∧
      ∀ i, {z : Pt | hit q (W i) (X z) (Y z)} ⊆ U i := by
  have price : marks p ≤ m := by
    rcases r with g|g
    · exact g
    have c := Columns.at_most h f (d := d) (fun W w => (cap W w).1)
    exact (Nat.mul_le_mul_left 3 (Nat.add_le_add_right c (2*p.1))).trans g
  obtain ⟨z,e⟩ := choose_points h
  obtain ⟨T,ne,l,b,x⟩ := Outlet.marked (p := p) P z
  have ok : safe q P (Occurs p) :=
    fun x y => (h _).mpr ⟨pt x y,fun i => (f i (pt x y)).symm⟩
  obtain ⟨A,B,W,s,sz,V⟩ := Flank.thin a cap v ok me ne l (b.trans price)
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

theorem open_model (h : Ordinary 2 p) (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : budget d z m j) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ Columns.total p.1 m j := by
  obtain ⟨U,g,c⟩ := clip h
  choose P desc vi using fun i => open_strip (g.1 i) (c i) (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := Flank.code (p := p) (P := P) (q := true)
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
    (c i).of_isClosed_subset isClosed_closure (closure_mono (e i)),Columns.cost b ?_ ?_⟩
  · intro i
    simp only [union]
    exact (u i).2.1.inter (v i).2.1
  · intro i
    simp only [union]
    exact (u i).2.2.1.inter (v i).2.2.1
  · exact fun i => (u i).1.trans (by omega)
  exact fun i => (v i).1.trans (by omega)

theorem closed_model (h : ClosedModel p U) (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : budget d z m j) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => CompactSweep.region (H i)) ∧
      (∀ i, IsCompact (CompactSweep.region (H i)) ∧ CompactSweep.region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ Columns.total p.1 m j := by
  obtain ⟨V,g,c⟩ := clip_closed h
  choose P desc vi using fun i => closed_strip (c i).1 (g.2.1 i)
  obtain ⟨A,B,W,s,b,k,l,z⟩ := Flank.code (p := p) (P := P) (q := false)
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
    Columns.cost (H := H) (J := J) b (fun i => CompactSweep.size s (A i))
      (fun i => CompactSweep.size s (B i))⟩

theorem result (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (r : marks p ≤ m ∨ need p.1 d ≤ m) (a : budget d z m j) : both p (Columns.total p.1 m j) :=
  ⟨fun h => Flank.open_model h cap me r a,fun _ h => Flank.closed_model h cap me r a⟩
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
open Columns
namespace Flank

variable {n m j d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}
variable {z : ℕ}


open Real
variable {t M : ℕ}

theorem simplify {a : ℕ} (l : d ≤ n) (h : 1 ≤ M)
    (k : m ≤ 39*n^3*2^a) :
    Columns.total n m (bound d m M) ≤ 282000*n^10*(2^a*M) := by
  by_cases c : n = 0
  · simp [c,Columns.total]
  have o : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr c
  have g : guardCost n ≤ 5*n^2 := by unfold guardCost; nlinarith only [o]
  let Z : ℕ := 2^a*M
  have v : bound d m M ≤ 2340*n^6*Z := by
    have u : 2 * (d*(d+1)) * (3+6*(d+1)) ≤ 60*n^3 := by
      apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul l (show d+1 ≤ 2*n by omega)))
        (show 3+6*(d+1) ≤ 15*n by omega)).trans
      exact le_of_eq (by ring)
    apply (Nat.mul_le_mul u (Nat.mul_le_mul_right M k)).trans
    unfold Z
    exact le_of_eq (by ring)
  have hi (b) : 1 ≤ n^b*Z :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ o)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by decide)) h)
  have q : 1 + bound d m M ≤ 2341*n^6*Z := by linarith only [v,hi 6]
  have r : Columns.charge n (guardCost n) (bound d m M) ≤ 11705*n^9*Z := by
    apply (Nat.mul_le_mul_left n (Nat.mul_le_mul g q)).trans
    exact le_of_eq (by ring)
  have j : m ≤ 39*n^9*Z := by
    apply k.trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 39 (Nat.pow_le_pow_right o (by decide)))
      (Nat.le_mul_of_pos_right _ h)
  have e : 282000*n^10*Z = n*(282000*n^9*Z) := by ring
  unfold Columns.total Columns.storage
  rw [show 282000*n^10*(2^a*M) = n*(282000*n^9*Z) from e]
  apply Nat.mul_le_mul_left
  linarith only [hi 9,r,j]

theorem trade {a : ℕ} (cap : size d z E (Occurs p)) (me : meets E (Occurs p))
    (l : d ≤ p.1) (h : 1 ≤ M)
    (c : 3^d ≤ 3^t*2^a) (names : words p ≤ 2^a ∨ d = a)
    (v : (z = 0 ∧ goldenRatio^t ≤ M) ∨ (5/3:ℝ)^t * (9/5:ℝ)^z ≤ M) :
    both p (282000*p.1^10*(2^a*M)) := by
  let r := 39*p.1^3*2^a
  by_cases u : p.1 = 0
  · apply (Restore.universal p).mono
    simp [u]
  have o := Nat.one_le_iff_ne_zero.mpr u
  have e : 2^a ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have b : marks p ≤ r ∨ need p.1 d ≤ r := by
    rcases names with v|v
    · have f := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) p.1).trans
        (Nat.le_mul_of_pos_right (p.1^3) (by positivity : 0 < 2^a))
      left
      have k : 2^a ≤ p.1^3*2^a := Nat.le_mul_of_pos_left _ (by positivity)
      unfold marks r
      linarith only [v,f,k]
    exact .inr (v.symm ▸ max_marks (a := a) o)
  apply (Flank.result cap me b (j := bound d r M)
    ⟨t,M,c.trans (Nat.mul_le_mul_left _ e),le_rfl,v⟩).mono
  exact Flank.simplify (m := r) (a := a) l h le_rfl

def loss (d : ℕ) := d - Nat.log 3 (2^d)

theorem split_three (d : ℕ) : 3^d ≤ 3^loss d * 2^d := by
  let k := Nat.log 3 (2^d)
  apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show d ≤ d-k+k by omega)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 (by positivity))

theorem rate (cap : size d z E (Occurs p)) (me : meets E (Occurs p)) (l : d ≤ p.1) :
    both p (282000*p.1^10*(2^d * ⌈(5/3:ℝ)^loss d * (9/5:ℝ)^z⌉₊)) := by
  have c := Nat.le_ceil ((5/3:ℝ)^loss d * (9/5:ℝ)^z)
  refine Flank.trade cap me l ?_ (split_three d) (.inr rfl) (.inr c)
  exact Nat.ceil_pos.mpr (by positivity)

theorem local_rate (cap : width d (Occurs p)) (me : localMeet (Occurs p)) (l : d ≤ p.1) :
    both p (282000*p.1^10*(2^d * ⌈goldenRatio^loss d⌉₊)) := by
  have c := Nat.le_ceil (goldenRatio^loss d)
  refine Flank.trade (empty_size cap) (from_local me _) l ?_ (split_three d)
    (.inr rfl) (.inl ⟨rfl,c⟩)
  exact Nat.ceil_pos.mpr (pow_pos goldenRatio_pos _)
end Flank
end

#print axioms Flank.code
#print axioms Flank.open_model
#print axioms Flank.closed_model
#print axioms Flank.result
#print axioms Flank.simplify
#print axioms Flank.trade
#print axioms Flank.split_three
#print axioms Flank.rate
#print axioms Flank.local_rate
