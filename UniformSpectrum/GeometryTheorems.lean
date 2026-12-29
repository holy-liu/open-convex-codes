import MainTheorems
import AtomicPromise
import BoundaryAccumulation

/-! # Simultaneous geometric and computability promises

Both yes and no instances have ordinary embedding dimension exactly three.
The topological obstructions apply to *every* realization, regardless of
whether it is effective. The two atoms and the two crossing labels are
allowed to depend on the realization. -/
open Filter Topology Set CurveSplit
open scoped Classical
noncomputable section
namespace NeuralCode
variable {n d : ℕ} {p : Instance} {U : Fin n → Set (Point d)}

def Crossings (U : Fin n → Set (Point d)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ g : ℝ → Point d, AnalyticAt ℝ g 0 ∧ Swap g (U i) (U j) ∧
    g 0 ∈ frontier (U i) ∧ g 0 ∈ frontier (U j) ∧
    AccPt (g 0) (𝓟 (frontier (U i) ∩ frontier (U j))) ∧
    ¬SemianalyticAt (g 0) (U i) ∧ ¬SemianalyticAt (g 0) (U j) ∧
    ¬SemianalyticAt (g 0) (frontier (U i)) ∧ ¬SemianalyticAt (g 0) (frontier (U j))

theorem crossings (s : Split U) (o : ∀ i, IsOpen (U i)) (c : ∀ i, Convex ℝ (U i)) :
    Crossings U := by
  obtain ⟨g,r,i,j,ne,h⟩ := s.swap
  obtain ⟨a,b⟩ := h.first.both h.miss r (o i)
  obtain ⟨l,t⟩ := h.symm.first.both h.symm.miss r (o j)
  exact ⟨i,j,ne,g,r,h,h.boundary r,h.symm.boundary r,
    h.accumulate r (c i) (o i) (c j) (o j),a,l,b,t⟩

def Geometry (p : Instance) : Prop :=
  (∀ d, Ordinary d p ↔ 3 ≤ d) ∧ ∀ d (V : Fin p.1 → Set (Point d)), Realizes p V →
    DisconnectedAtoms V ∧ Crossings V

theorem geometry_of_rigid (a : OpenConvexCodes.realizable 3 p) (r : Rigid p) :
    Geometry p := by
  constructor
  · intro d
    rw [ordinary_eq]
    exact ⟨r.lower,fun h => ConvexRecognition.raise_dim h a⟩
  intro d V h
  obtain ⟨_,s,t⟩ := r.in_every_dimension h
  exact ⟨s,crossings t h.1 h.2.1⟩

/-- The same computable single-output reduction works for every dimension.
The second equivalence includes the cases d = 0, 1 and 2. -/
theorem promised {P : ℕ → Prop} (p : Sigma3 P) :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ x,
      Geometry (F x) ∧ ∀ d, Effective d (F x) ↔ 3 ≤ d ∧ P x := by
  obtain ⟨f,c,h⟩ := CurveSplit.promised p
  refine ⟨f,c,fun x => ?_⟩
  obtain ⟨v,r,y,no⟩ := h x
  refine ⟨geometry_of_rigid v r,fun d => ?_⟩
  rw [effective_eq]
  exact ⟨fun a => ⟨r.lower (ConvexRecognition.forget a),by_contra fun z => no z d a⟩,
    fun k => y k.2 d k.1⟩

theorem constant (b : Prop) : Sigma3 (fun _ : ℕ => b) := by
  refine ⟨fun _ => b,?_,by simp⟩
  exact computablePred_iff_computable_decide.mpr (Computable.const (decide b))

theorem geometric_effective : ∃ p : Instance, Geometry p ∧ Effective 3 p := by
  obtain ⟨F,_,h⟩ := promised (constant True)
  exact ⟨F 0,(h 0).1,((h 0).2 3).mpr ⟨le_rfl,trivial⟩⟩

theorem geometric_gap : ∃ p : Instance, Geometry p ∧ ¬SomeDimension Effective p := by
  obtain ⟨F,_,h⟩ := promised (constant False)
  exact ⟨F 0,(h 0).1,fun ⟨d,u⟩ => (((h 0).2 d).mp u).2⟩

theorem neither_samples_nor_trace : ∃ p : Instance, Geometry p ∧
    ∀ d (V : Fin p.1 → Set (Point d)), Realizes p V →
      ∃ i, ¬SampleAccess.Samples (V i) ∧ ¬ REPred (fun j => SampleAccess.points d j ∈ V i) := by
  obtain ⟨p,a,h⟩ := geometric_gap
  rw [effective_eq] at h
  exact ⟨p,a,(SampleAccess.lost p).mp h⟩

#print axioms crossings
#print axioms promised
#print axioms geometric_effective
#print axioms geometric_gap
#print axioms neither_samples_nor_trace
end NeuralCode
end
