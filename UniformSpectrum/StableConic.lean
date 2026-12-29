import EventualSigns

/-! # Finite-parameter descriptions stabilize on projective conics -/
open Filter QuantCover.Lattice GridCode.Board.Drawing OrbitRead
open scoped Classical
noncomputable section
namespace RealDec
variable {d : ℕ} {U : Set (Space d)}

def packV (v : Space d × ℝ) : Env (Option (Fin d))
  | none => v.2
  | some i => v.1 i

theorem Described.stable (h : Described U) (v x y : Space d × ℝ) :
    Stable (fun n : ℕ => down (curve v x y n) ∈ U) := by
  obtain ⟨I,fi,T,a,h,rfl⟩ := h
  let B := Option (Fin d)
  let J := I ⊕ (B ⊕ (B ⊕ B))
  let u : Env J := Sum.elim a (Sum.elim (packV v) (Sum.elim (packV x) (packV y)))
  let c := fun j : B => fun z : Env (J ⊕ Unit) =>
    base (more (base z)) j + (more z ()-1)*base (more (more (base z))) j +
      (more z ()*more z ()-1)*more (more (more (base z))) j
  have expr (j : B) : Expr (c j) := by
    have t : Expr (fun z : Env (J ⊕ Unit) => more z ()) := Expr.idx _
    have r := t.sub Expr.one
    have s := (t.mul t).sub Expr.one
    exact ((Expr.idx _).add (r.mul (Expr.idx _))).add (s.mul (Expr.idx _))
  let pos := fun z => WithLp.toLp 2 (fun i : Fin d => c (some i) z / c none z)
  have name : Moving (d := d) pos := fun i => (expr (some i)).div (expr none)
  obtain ⟨b,k⟩ := (h.test (base_ok.comp base_ok) name).stable u
  refine ⟨b,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually k] with n e
  have eq : pos (Sum.elim u (fun _ => (n:ℝ))) = down (curve v x y n) := by
    ext i
    simp [pos,c,u,base,more,packV,down,curve,sq,div_eq_mul_inv,mul_comm]
    simp only [mul_add]
  rw [← eq]
  exact e

theorem Semialgebraic.stable (h : Semialgebraic U) (v x y : Space d × ℝ) :
    Stable (fun n : ℕ => down (curve v x y n) ∈ U) :=
  h.described.stable v x y

#print axioms Described.stable
#print axioms Semialgebraic.stable
end RealDec
end
