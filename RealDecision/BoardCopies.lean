import Fragmentation

/-! # The paired cones are present in every recovered drawing -/
open Filter GridCode GridCode.Board GridCode.Pen QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n e : ℕ} {J T : Type} {k : J → ℕ} {s : Size k} {S : TestSet}
    {r : Rules J T} {i : J} {bad : T → Prop}

theorem on_board (R : Ready s S)
    (u : Drawing (tailSpec s S r i bad) e (QuantCover.Lattice.Space d))
    (w : World s S r u.plain.dev u.plain.pane)
    (U : Fin n → Set (QuantCover.Lattice.Space d)) (f : T → Shift → Fin n)
    (read : ∀ x t j, u.plain.b x (.inr (color t,j)) = (x ∈ U (f t j))) (t : T) :
    Copies w.l.frame (U (f t .base)) (U (f t .sx)) := by
  have eq (j : Shift) : u.plain.pane (color t) j = hom (U (f t j)) := by
    unfold Drawing.pane
    congr 1
    ext x
    exact Iff.of_eq (read _ _ _)
  refine ⟨eq _ ▸ w.v.cone (color t) .base,eq _ ▸ w.v.cone (color t) .sx,?_,?_,?_,?_⟩
  · rw [← eq]
    exact w.v.near w.l _ _
  · rw [← eq]
    exact w.v.near w.l _ _
  · intro q z
    rw [← eq,← eq]
    by_cases p : q ∈ u.plain.dev.D
    · obtain ⟨v,m,b,l⟩ := w.v.matchAt q p
      have h := R.z.zero w.v.pr m z
      rw [l,l]
      simp [shade,Shift.xx,Shift.ww,Shift.yy,h]
    exact iff_of_false (fun h => p (w.v.inside _ _ h)) (fun h => p (w.v.inside _ _ h))
  intro y hy
  have p : (y, (1:ℝ)) ∈ u.plain.pane (color t) .base := by rw [eq,mk_hom]; exact hy
  obtain ⟨v,m,b,l⟩ := w.v.matchAt _ (w.v.inside _ _ p)
  exact R.w.positive w.v.pr m ((l _ _).mp p).1

#print axioms on_board
end CurveSplit
end
