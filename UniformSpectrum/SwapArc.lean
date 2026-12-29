import ArcSigns
import CurveSplit

/-! # Two mutually crossing labels on one analytic arc -/
open Filter Topology QuantCover.Lattice GridCode.Board.Drawing OrbitRead Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n : ℕ} {v x y : Space d × ℝ} {U : Fin n → Set (Space d)}
  {A B : Set (Space d)} {g : ℝ → Space d}

def Swap (g : ℝ → Space d) (A B : Set (Space d)) :=
  Hits g (A \ B) ∧ Hits g (B \ A)

theorem Swap.symm (h : Swap g A B) : Swap g B A := ⟨h.2,h.1⟩

theorem Swap.first (h : Swap g A B) : Hits g A := h.1.mono sdiff_subset
theorem Swap.miss (h : Swap g A B) : Hits g Aᶜ := h.2.mono fun _ t => t.2

theorem Split.swap (h : Split U) :
    ∃ g : ℝ → Space d, AnalyticAt ℝ g 0 ∧ ∃ i j, i ≠ j ∧ Swap g (U i) (U j) := by
  obtain ⟨v,x,y,a,b,q,I,J,hy,ha,hb,hq,dis,e⟩ := h
  have l : ∃ᶠ t in atTop, ∃ i ∈ I, path v x y a q t ∈ U i :=
    (e.mono fun _ s => s.2.1).frequently
  have r : ∃ᶠ t in atTop, ∃ j ∈ J, path v x y b q t ∈ U j :=
    (e.mono fun _ s => s.2.2.2.1).frequently
  obtain ⟨i,u⟩ := frequently_exists.mp l
  obtain ⟨j,w⟩ := frequently_exists.mp r
  obtain ⟨_,mu,_⟩ := u.exists
  obtain ⟨_,mw,_⟩ := w.exists
  refine ⟨_,analytic_arc (v := v) (x := x) hy,i,j,
    fun eq => disjoint_left.mp dis mu (eq.symm ▸ mw),lift_hits ?_,lift_hits ?_⟩
  · intro m
    obtain ⟨_,⟨_,hit⟩,z,p⟩ := (u.and_eventually (e.and ((progression ha hq).eventually m))).exists
    exact p ⟨hit,fun t => z.2.2.2.2 ⟨j,mw,t⟩⟩
  intro m
  obtain ⟨_,⟨_,hit⟩,z,p⟩ := (w.and_eventually (e.and ((progression hb hq).eventually m))).exists
  exact p ⟨hit,fun t => z.2.2.1 ⟨i,mu,t⟩⟩

theorem Swap.boundary (h : Swap g A B) (c : AnalyticAt ℝ g 0) : g 0 ∈ frontier A := by
  have k : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [frontier_eq_closure_inter_closure]
  exact ⟨mem_closure_iff_frequently.mpr fun e => h.first (k.eventually e),
    mem_closure_iff_frequently.mpr fun e => h.miss (k.eventually e)⟩

/-- A separating functional would have constant sign on a short
positive subarc, so the two convex regions must overlap. -/
theorem Swap.overlap (h : Swap g A B) (c : AnalyticAt ℝ g 0)
    (ca : Convex ℝ A) (oa : IsOpen A) (cb : Convex ℝ B) : (A ∩ B).Nonempty := by
  by_contra emp
  have dis : Disjoint A B := disjoint_left.mpr fun i a b => emp ⟨i,a,b⟩
  obtain ⟨f,r,p,t⟩ := geometric_hahn_banach_open ca oa cb dis
  let V := {z | 0 < r - f z}
  have v : SemianalyticAt (g 0) V := SemianalyticAt.pos (fun z => r - f z)
    ((analyticAt_const (v := r)).sub (f.analyticAt _))
  apply Hits.wild (A := V) (g := g) (h.first.mono (fun i a => sub_pos.mpr (p i a)))
    (h.symm.first.mono ?_) c v
  exact fun i b s => (t i b).not_gt (sub_pos.mp s)

#print axioms Split.swap
#print axioms Swap.overlap
end CurveSplit
end
