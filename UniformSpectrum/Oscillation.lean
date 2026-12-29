import StableConic
import ConicLimit
import CurveSplit

/-! # Two distinct labels fail local semialgebraicity at a common point -/
open Filter Topology QuantCover.Lattice GridCode.Board.Drawing OrbitRead RealDec Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n : ℕ} {v x y : Space d × ℝ} {U : Fin n → Set (Space d)}

/-- Agreement with some semialgebraic set on a neighbourhood of the point.
Separate local expressions and arbitrary real coefficients are allowed. -/
def LocalSemi (A : Set (Space d)) (p : Space d) :=
  ∃ B : Set (Space d), Semialgebraic B ∧ ∀ᶠ z in 𝓝 p, z ∈ A ↔ z ∈ B

def Oscillates (v x y : Space d × ℝ) (A : Set (Space d)) :=
  (∃ᶠ n in atTop, down (curve v x y n) ∈ A) ∧
    (∃ᶠ n in atTop, down (curve v x y n) ∉ A)

theorem Oscillates.boundary {A : Set (Space d)} (h : Oscillates v x y A)
    (hy : 0 < y.2) : down y ∈ frontier A ∧ ¬ LocalSemi A (down y) := by
  have t := convergence v x y hy
  constructor
  · rw [frontier_eq_closure_inter_closure]
    exact ⟨mem_closure_iff_frequently.mpr fun e => h.1 (t.eventually e),
      mem_closure_iff_frequently.mpr fun e => h.2 (t.eventually e)⟩
  rintro ⟨B,hB,e⟩
  obtain ⟨b,k⟩ := hB.stable v x y
  have ev : ∀ᶠ n in atTop, down (curve v x y n) ∈ A ↔ b := by
    filter_upwards [t.eventually e,k] with _ a c
    exact a.trans c
  obtain ⟨_,m,p⟩ := (h.1.and_eventually ev).exists
  obtain ⟨_,l,q⟩ := (h.2.and_eventually ev).exists
  exact l (q.mpr (p.mp m))

theorem choose_label {a b q : ℕ} {I : Set (Fin n)}
    (ha : 0 < a) (hb : 0 < b) (hq : 1 < q)
    (h : ∀ᶠ t in atTop, (∃ i ∈ I, path v x y a q t ∈ U i) ∧
      (¬ ∃ i ∈ I, path v x y b q t ∈ U i)) :
    ∃ i ∈ I, Oscillates v x y (U i) := by
  have r : ∃ᶠ t in atTop, ∃ i : Fin n, i ∈ I ∧ path v x y a q t ∈ U i :=
    (h.mono fun _ w => w.1).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp r
  obtain ⟨_,m,_⟩ := hi.exists
  refine ⟨i,m,?_,?_⟩
  · intro e
    obtain ⟨_,⟨_,u⟩,no⟩ := (hi.and_eventually ((progression ha hq).eventually e)).exists
    exact no u
  intro e
  obtain ⟨_,⟨_,no⟩,m'⟩ := (h.and ((progression hb hq).eventually e)).exists
  exact m' (fun t => no ⟨i,m,t⟩)

theorem Split.two (h : Split U) :
    ∃ v x y : Space d × ℝ, 0 < y.2 ∧ ∃ i j, i ≠ j ∧
      Oscillates v x y (U i) ∧ Oscillates v x y (U j) := by
  obtain ⟨v,x,y,_,_,_,I,J,hy,ha,hb,hq,dis,e⟩ := h
  obtain ⟨i,m,l⟩ := choose_label (I := I) ha hb hq
    (e.mono fun _ a => ⟨a.2.1,a.2.2.1⟩)
  obtain ⟨j,k,r⟩ := choose_label (I := J) hb ha hq (e.mono fun _ a => a.2.2.2)
  exact ⟨v,x,y,hy,i,j,fun eq => disjoint_left.mp dis m (eq.symm ▸ k),l,r⟩

theorem Split.common (h : Split U) :
    ∃ p : Space d, ∃ i j, i ≠ j ∧ p ∈ frontier (U i) ∧ p ∈ frontier (U j) ∧
      ¬LocalSemi (U i) p ∧ ¬LocalSemi (U j) p := by
  obtain ⟨v,x,y,hy,i,j,ne,l,r⟩ := h.two
  obtain ⟨m,t⟩ := l.boundary hy
  obtain ⟨a,b⟩ := r.boundary hy
  exact ⟨_,i,j,ne,m,a,t,b⟩

#print axioms Split.two
#print axioms Split.common
end CurveSplit
end
