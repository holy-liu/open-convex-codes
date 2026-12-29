import ShapeTheory
import SampleEquiv

/-! # Specializing a whole realization, including absent atoms -/
open QuantCover.Lattice RatTest CEBalls SampleAccess
open scoped Classical
noncomputable section
namespace RealDec
variable {I J : Type} {d : ℕ} {p : OpenConvexCodes.Input}

theorem family_pred {T : Fin p.1 → Env I → Set (Space d)} (h : ∀ i, Shape (T i)) :
    Pred (fun z => Family p (fun i => T i z)) := by
  apply (Pred.all fun i => (h i).opened).and
  apply (Pred.all fun i => (h i).convex).and
  apply Pred.all
  intro W
  apply (Pred.const (W ∈ RatTest.code p.1 p.2)).iff
  apply Pred.existsPt
  exact Pred.all (fun i => (Pred.const (i ∈ W)).iff ((h i).test base_ok lastPt_ok))

/-- One set can depend on finitely many arbitrary real parameters, shared
or independent across labels. -/
def Described (U : Set (Space d)) :=
  ∃ (I : Type) (_ : Finite I) (T : Env I → Set (Space d)) (x : Env I), Shape T ∧ T x = U

theorem Shape.trace {T : Env I → Set (Space d)} (h : Shape T)
    {D Ω : Type} [Primcodable D] {M : RingData D Ω} {w : Ω} (s : Signed M w) (z : I → D) :
    PrimrecPred (fun j => points d j ∈ T (fun i => M.ev w (z i))) := by
  let a := fun j : ℕ => fun u : Ω => Sum.elim (fun i => M.ev u (z i)) (fun k => points d j k)
  have t : Q M (fun j u => points d j ∈ T (fun i => M.ev u (z i))) := by
    apply h ℕ M a
    rintro (i|k)
    · exact V.var M (z i)
    exact axis_val M (parseN_pr (A := Loc)) k
  exact t.at_signed s

theorem specialize_family {U : Fin p.1 → Set (Space d)} (a : Family p U)
    (b : ∀ i, Described (U i)) :
    ∃ V : Fin p.1 → Set (Space d), Family p V ∧
      ∀ i, PrimrecPred (fun j => points d j ∈ V i) := by
  choose I fin T x h e using b
  let : ∀ i, Finite (I i) := fin
  let J := (i : Fin p.1) × I i
  let V := fun i (u : Env J) => T i (fun j => u ⟨i,j⟩)
  have v (i) : Shape (V i) := by
    exact (h i).pre (u := fun u : Env J => fun j => u ⟨i,j⟩) (fun _ => Expr.idx _)
  have r := family_pred (p := p) v
  have good : ∃ u, Family p (fun i => V i u) := by
    refine ⟨fun ij => x ij.1 ij.2,?_⟩
    simpa [V,e] using a
  obtain ⟨D,Ω,inst,M,w,z,s,f⟩ := r.choose good
  exact ⟨_,f,fun i => (v i).trace s z⟩

theorem described_effective {U : Fin p.1 → Set (Space d)} (a : Family p U)
    (b : ∀ i, Described (U i)) : CEBalls.effective d p := by
  obtain ⟨V,f,h⟩ := specialize_family a b
  exact (effective_iff p).mpr ⟨V,f,fun i => of_points (f.1 i) (h i).computablePred.to_re⟩

#print axioms family_pred
#print axioms specialize_family
#print axioms described_effective
end RealDec
end
