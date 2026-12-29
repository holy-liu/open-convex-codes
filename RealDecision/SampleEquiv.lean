import SampleBalls
import EffectivityGap

/-! # Equivalence of the two effective presentation conventions -/
open QuantCover.Lattice RatTest CEBalls RealDec ConvexRecognition Set Metric
open scoped Classical
noncomputable section
namespace SampleAccess
variable {d l : ℕ} {U : Set (Space d)}

/-- The canonical dense sequence of rational vectors. -/
def points (d j : ℕ) := loc d (parseN j : Loc)

theorem points_computable (d : ℕ) : OrbitRead.computablePoints (points d) :=
  ⟨_,(parseN_pr (A := Loc)).to_comp.comp Computable.fst,fun j n => by
    change dist (points d j) (points d j) ≤ _
    rw [dist_self]
    exact (rad_pos _).le⟩

theorem points_dense (d : ℕ) : DenseRange (points d) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε h
  obtain ⟨n,v,e⟩ := rational_near x h
  refine ⟨point d n v,⟨packN (n,v),?_⟩,by rwa [dist_comm]⟩
  rw [points,parse_pack]
  rfl

theorem of_points (o : IsOpen U) (m : REPred fun n => points d n ∈ U) : Samples U := by
  refine ⟨_,points_computable d,_,m,fun _ h => h,?_⟩
  intro y hy
  rw [_root_.mem_closure_iff]
  intro S op e
  obtain ⟨x,⟨a,b⟩,j,rfl⟩ :=
    (show Dense (range (points d)) from points_dense d).inter_open_nonempty _ (op.inter o) ⟨y,e,hy⟩
  exact ⟨_,a,j,b,rfl⟩

theorem from_ce (c : Nat.Partrec.Code) (d i : ℕ) : Samples (region c d i) :=
  of_points (opened _ _ _) (OrbitRead.membership (points_computable d) _ _)

theorem make_program {U : Fin l → Set (Space d)}
    (op : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i)) (h : ∀ i, Samples (U i)) :
    ∃ c, ∀ i, U i = region c d i.val := by
  choose P r e using fun i => to_balls (h i) (op i) (cv i)
  choose f pr eq using fun i => GridCode.Board.Check.approx (r i)
  let R := fun z : ℕ × B => fun n : ℕ => ∃ i : Fin l, i.val = z.1 ∧ f i z.2 n
  have a := Primrec.fst (α := ℕ × B) (β := ℕ)
  have k (i : Fin l) := (Q.discrete ground ((Primrec.eq.comp (Primrec.const i.val)
     (Primrec.fst.comp a)).and ((pr i).comp (Primrec.snd.comp a) Primrec.snd))).not
  have t : PrimrecRel R := ((Q.all k).not.congr (by
    intro z w
    simp [R])).closed
  obtain ⟨n,v⟩ := machine_index (GridCode.Board.Check.enumerate t)
  refine ⟨mach n,?_⟩
  intro i
  have z (b : B) : ((mach n).eval (Encodable.encode (i.val,b))).Dom ↔ P i b := by
    rw [v,eq]
    constructor
    · rintro ⟨j,u,hu,w⟩
      have := Fin.ext (show u.val = i.val from hu)
      subst u
      exact ⟨j,w⟩
    rintro ⟨j,w⟩
    exact ⟨j,i,rfl,w⟩
  ext x
  rw [e]
  exact exists_congr fun b => and_congr (z b).symm Iff.rfl

theorem samples_iff (op : IsOpen U) (cv : Convex ℝ U) :
    Samples U ↔ REPred (fun j => points d j ∈ U) := by
  refine ⟨fun h => ?_,of_points op⟩
  obtain ⟨c,hc⟩ := make_program (l := 1) (U := fun _ => U)
    (fun _ => op) (fun _ => cv) (fun _ => h)
  rw [hc 0]
  exact OrbitRead.membership (points_computable d) c _

/-- The exact incidence condition uses all points of Euclidean space.
The empty word is included even when omitted from the input list. -/
def Family (p : OpenConvexCodes.Input) (V : Fin p.1 → Set (Space d)) :=
  (∀ i, IsOpen (V i)) ∧ (∀ i, Convex ℝ (V i)) ∧
    ∀ W : Set (Fin p.1), W ∈ RatTest.code p.1 p.2 ↔ ∃ x, ∀ i, i ∈ W ↔ x ∈ V i

theorem family_iff (p : OpenConvexCodes.Input) :
    OpenConvexCodes.realizable d p ↔ ∃ V : Fin p.1 → Set (Space d), Family p V := by
  obtain ⟨l,L⟩ := p
  apply (RatTest.as_sets d l L).trans
  constructor
  · rintro ⟨V,op,cv,w⟩
    refine ⟨V,op,cv,fun W => (w W).trans ?_⟩
    exact exists_congr fun x => ⟨fun h i => by rw [← h]; rfl,fun h => Set.ext (fun i => (h i).symm)⟩
  rintro ⟨V,op,cv,w⟩
  refine ⟨V,op,cv,fun W => (w W).trans ?_⟩
  exact exists_congr fun x => ⟨fun h => Set.ext (fun i => (h i).symm),fun e i => by rw [← e]; rfl⟩

theorem effective_iff (p : OpenConvexCodes.Input) :
    CEBalls.effective d p ↔
      ∃ V : Fin p.1 → Set (Space d), Family p V ∧ ∀ i, Samples (V i) := by
  constructor
  · rintro ⟨c,cv,w⟩
    exact ⟨fun i => region c d i.val,⟨fun _ => opened _ _ _,cv,w⟩,fun i => from_ce c _ _⟩
  rintro ⟨V,⟨op,cv,w⟩,h⟩
  obtain ⟨c,r⟩ := make_program op cv h
  refine ⟨c,fun i => (r i) ▸ cv i,fun W => (w W).trans ?_⟩
  exact exists_congr fun x => forall_congr' fun i => by rw [r i]

theorem lost (p : OpenConvexCodes.Input) :
    (¬AnyEffective p) ↔ ∀ k (V : Fin p.1 → Set (Space k)), Family p V →
      ∃ i, ¬Samples (V i) ∧ ¬ REPred (fun j => points k j ∈ V i) := by
  constructor
  · intro n k V a
    have bad : ¬∀ i, Samples (V i) := fun h => n ⟨k,(effective_iff p).mpr ⟨V,a,h⟩⟩
    obtain ⟨i,h⟩ := not_forall.mp bad
    exact ⟨i,h,fun r => h (of_points (a.1 i) r)⟩
  rintro b ⟨k,v⟩
  obtain ⟨V,a,h⟩ := (effective_iff p).mp v
  obtain ⟨i,r,_⟩ := b k V a
  exact r (h i)

/-- For at least one label in each realization, even an enumerable
selection of uniformly computable interior samples cannot be dense. -/
theorem forced : ∃ p : OpenConvexCodes.Input, OpenConvexCodes.realizable 3 p ∧
    ∀ k (V : Fin p.1 → Set (Space k)), Family p V →
      ∃ i, ¬Samples (V i) ∧ ¬ REPred (fun j => points k j ∈ V i) := by
  obtain ⟨p,h,n⟩ := separation
  exact ⟨p,h,(lost p).mp (fun ⟨k,v⟩ => n k v)⟩

theorem forced_complete : PiThreeComplete (fun p => OpenConvexCodes.realizable 3 p ∧
    ∀ k (V : Fin p.1 → Set (Space k)), Family p V →
      ∃ i, ¬Samples (V i) ∧ ¬ REPred (fun j => points k j ∈ V i)) := by
  simp_rw [← lost]
  exact gap_three

#print axioms samples_iff
#print axioms effective_iff
#print axioms forced
#print axioms forced_complete
end SampleAccess
end
