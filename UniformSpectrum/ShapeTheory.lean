import RealLanguage

/-! # Openness, convexity and exact incidence in the ordered-field language -/
open QuantCover.Lattice Set Metric RealInnerProductSpace
open scoped Classical
noncomputable section
namespace RealDec
variable {I J K : Type} {d : ℕ}

def Moving (x : Env I → Space d) := ∀ i, Expr (fun z => x z i)

def lastPt (z : Env (I ⊕ Fin d)) : Space d := WithLp.toLp 2 (more z)

theorem lastPt_ok : Moving (@lastPt I d) := fun i => Expr.idx (I := I ⊕ Fin d) (.inr i)

theorem Moving.up {x : Env I → Space d} (h : Moving x) :
    Moving (fun z : Env (I ⊕ J) => x (base z)) := fun i => (h i).up

theorem Moving.sum {x y : Env I → Space d} (h : Moving x) (k : Moving y) :
    Moving (fun z => x z + y z) := fun i => (h i).add (k i)

theorem Moving.scale {x : Env I → Space d} (h : Moving x) {t : Env I → ℝ} (k : Expr t) :
    Moving (fun z => t z • x z) := fun i => k.mul (h i)

theorem Moving.distSq {x y : Env I → Space d} (h : Moving x) (k : Moving y) :
    Expr (fun z => dist (x z) (y z)^2) := by
  have t (i : Fin d) := (h i).sub (k i)
  have e := Expr.sum (fun i => (t i).mul (t i))
  convert e using 1
  funext z
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [sq]

theorem Pred.forallPt {P : Env I → Space d → Prop}
    (h : Pred (fun z : Env (I ⊕ Fin d) => P (base z) (lastPt z))) :
    Pred (fun u => ∀ x, P u x) := by
  apply (Pred.block (P := fun u v => P u (WithLp.toLp 2 v)) h).congr
  exact fun _ => ⟨fun a x => a (fun i => x i),fun a v => a _⟩

theorem Pred.existsPt {P : Env I → Space d → Prop}
    (h : Pred (fun z : Env (I ⊕ Fin d) => P (base z) (lastPt z))) :
    Pred (fun u => ∃ x, P u x) :=
  (Pred.forallPt (P := fun u x => ¬P u x) h.not).not.congr (by intro; simp)

def Shape (T : Env I → Set (Space d)) :=
  Pred (fun z : Env (I ⊕ Fin d) => lastPt z ∈ T (base z))

namespace Shape
variable {T : Env I → Set (Space d)}

theorem test (h : Shape T) {u : Env J → Env I} (v : Subst u)
    {x : Env J → Space d} (e : Moving x) :
    Pred (fun z => x z ∈ T (u z)) := by
  let f := fun z : Env J => Sum.elim (u z) (fun i => x z i)
  have hf : Subst f := by
    rintro (i|j)
    · exact v i
    exact e j
  exact Pred.pre h hf

theorem pre (h : Shape T) {u : Env J → Env I} (v : Subst u) :
    Shape (fun z => T (u z)) := h.test (v.comp base_ok) lastPt_ok

theorem opened (h : Shape T) : Pred (fun z => IsOpen (T z)) := by
  let check := fun z : Env I => ∀ x : Space d, x ∈ T z →
    ∃ r : ℝ, 0 < r ∧ ∀ y : Space d, dist y x ^ 2 < r*r → y ∈ T z
  have e : Pred check := by
    unfold check
    apply Pred.forallPt
    apply (h.test base_ok lastPt_ok).imp
    apply Pred.existsR
    have p : Expr (fun z : Env ((I ⊕ Fin d) ⊕ Unit) => more z ()) := Expr.idx _
    apply (Expr.zero.lt p).and
    apply Pred.forallPt
    exact (lastPt_ok.distSq lastPt_ok.up.up).lt (p.up.mul p.up) |>.imp
      (h.test ((base_ok.comp base_ok).comp base_ok) lastPt_ok)
  apply e.congr
  intro z
  rw [Metric.isOpen_iff]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply exists_congr
  intro r
  apply and_congr_right
  intro rpos
  simp only [← sq,sq_lt_sq₀ dist_nonneg rpos.le]
  rfl

theorem convex (h : Shape T) : Pred (fun z => Convex ℝ (T z)) := by
  let check := fun z : Env I => ∀ x : Space d, x ∈ T z → ∀ y : Space d, y ∈ T z →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → a • x + b • y ∈ T z
  have e : Pred check := by
    unfold check
    apply Pred.forallPt
    apply (h.test base_ok lastPt_ok).imp
    apply Pred.forallPt
    apply (h.test (base_ok.comp base_ok) lastPt_ok).imp
    apply Pred.forallR
    apply Pred.forallR
    have a : Expr (fun z : Env (((I ⊕ Fin d) ⊕ Fin d) ⊕ Unit) => more z ()) := Expr.idx _
    have b : Expr (fun z : Env ((((I ⊕ Fin d) ⊕ Fin d) ⊕ Unit) ⊕ Unit) => more z ()) := Expr.idx _
    apply (Expr.zero.le a.up).imp
    apply (Expr.zero.le b).imp
    apply ((a.up.add b).eq Expr.one).imp
    exact h.test (((base_ok.comp base_ok).comp base_ok).comp base_ok)
      ((lastPt_ok.up.up.up.scale a.up).sum (lastPt_ok.up.up.scale b))
  exact e

#print axioms opened
#print axioms convex
end Shape
end RealDec
end
