import Specialize

/-! # An ordered-field language closed under substitution -/
open scoped Classical
noncomputable section
namespace RealDec

abbrev Env (I : Type) := I → ℝ
variable {I J K : Type}

/-- Real-valued terms and truth-valued formulas. Allow arbitrary discrete
inputs to be substituted so that the resulting sign programs remain
uniform over all rational samples. -/
def Expr (f : Env I → ℝ) : Prop :=
  ∀ (α : Type) {D Ω : Type} [Primcodable α] [Primcodable D] (M : RingData D Ω)
    (x : α → Ω → Env I), (∀ i, V M (fun a w => x a w i)) →
    V M (fun a w => f (x a w))

def Pred (P : Env I → Prop) : Prop :=
  ∀ (α : Type) {D Ω : Type} [Primcodable α] [Primcodable D] (M : RingData D Ω)
    (x : α → Ω → Env I), (∀ i, V M (fun a w => x a w i)) →
    Q M (fun a w => P (x a w))

def Subst (u : Env J → Env I) := ∀ i, Expr (fun z => u z i)

namespace Expr
variable {f g : Env I → ℝ}

theorem idx (i : I) : Expr (fun z : Env I => z i) := fun _ => fun _ _ h => h _
theorem zero : Expr (fun _ : Env I => 0) := fun _ => fun M _ _ => V.zero M
theorem one : Expr (fun _ : Env I => 1) := fun _ => fun M _ _ => V.one M

theorem pre (h : Expr f) {u : Env J → Env I} (s : Subst u) :
    Expr (fun z => f (u z)) :=
  fun _ => fun M x v => h _ M (fun a w => u (x a w)) (fun i => s i _ M x v)

theorem add (h : Expr f) (t : Expr g) : Expr (fun z => f z + g z) :=
  fun _ => fun M x v => (h _ M x v).add (t _ M x v)

theorem sub (h : Expr f) (t : Expr g) : Expr (fun z => f z - g z) :=
  fun _ => fun M x v => (h _ M x v).sub (t _ M x v)

theorem mul (h : Expr f) (t : Expr g) : Expr (fun z => f z * g z) :=
  fun _ => fun M x v => (h _ M x v).mul (t _ M x v)

theorem sum [Fintype J] {u : J → Env I → ℝ} (h : ∀ i, Expr (u i)) :
    Expr (fun z => ∑ i, u i z) :=
  fun _ => fun M x v => V.sum (fun i => h i _ M x v)

theorem lt (h : Expr f) (t : Expr g) : Pred (fun z => f z < g z) :=
  fun _ => fun M x v => (h _ M x v).lt (t _ M x v)

theorem le (h : Expr f) (t : Expr g) : Pred (fun z => f z ≤ g z) :=
  fun _ => fun M x v => (h _ M x v).le (t _ M x v)

theorem eq (h : Expr f) (t : Expr g) : Pred (fun z => f z = g z) :=
  fun _ => fun M x v => (h _ M x v).eq (t _ M x v)

end Expr

theorem Subst.comp {u : Env J → Env I} {v : Env K → Env J}
    (h : Subst u) (t : Subst v) : Subst (fun z => u (v z)) :=
  fun i => (h i).pre t

def base (z : Env (I ⊕ J)) : Env I := fun i => z (.inl i)
def more (z : Env (I ⊕ J)) : Env J := fun j => z (.inr j)
theorem base_ok : Subst (@base I J) := fun _ => Expr.idx _
theorem more_ok : Subst (@more I J) := fun _ => Expr.idx _

theorem Expr.up {f : Env I → ℝ} (h : Expr f) :
    Expr (fun z : Env (I ⊕ J) => f (base z)) := h.pre base_ok

namespace Pred
variable {P R : Env I → Prop}

theorem congr (h : Pred P) (e : ∀ z, P z ↔ R z) : Pred R :=
  (show P = R from funext fun z => propext (e z)) ▸ h

theorem const (p : Prop) : Pred (fun _ : Env I => p) := fun _ => fun M _ _ => Q.const M p

theorem pre (h : Pred P) {u : Env J → Env I} (s : Subst u) : Pred (fun z => P (u z)) :=
  fun _ => fun M x v => h _ M (fun a w => u (x a w)) (fun i => s i _ M x v)

theorem and (h : Pred P) (t : Pred R) : Pred (fun z => P z ∧ R z) :=
  fun _ => fun M x v => (h _ M x v).and (t _ M x v)

theorem or (h : Pred P) (t : Pred R) : Pred (fun z => P z ∨ R z) :=
  fun _ => fun M x v => (h _ M x v).or (t _ M x v)

theorem imp (h : Pred P) (t : Pred R) : Pred (fun z => P z → R z) :=
  fun _ => fun M x v => (h _ M x v).imp (t _ M x v)

theorem not (h : Pred P) : Pred (fun z => ¬ P z) := fun _ => fun M x v => (h _ M x v).not

theorem iff (h : Pred P) (t : Pred R) : Pred (fun z => P z ↔ R z) :=
  ((h.imp t).and (t.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem all [Finite J] {u : J → Env I → Prop} (h : ∀ j, Pred (u j)) :
    Pred (fun z => ∀ j, u j z) :=
  fun _ => fun M x v => Q.all (fun j => h j _ M x v)

theorem choose [Finite I] (h : Pred P) (e : ∃ y, P y) : Witness P :=
  specialize (fun M z => h _ M (fun _ w i => M.ev w (z i)) (fun _ => V.var M _)) e

/-- Quantify a finite block of coordinates while leaving all other
parameters and the discrete input free. -/
theorem block [Finite J] {P : Env I → Env J → Prop}
    (h : Pred (fun z : Env (I ⊕ J) => P (base z) (more z))) :
    Pred (fun u => ∀ v, P u v) := by
  let _ := Fintype.ofFinite J
  let F := fun s : Finset J => fun z : Env (I ⊕ J) =>
    ∀ v : Env J, (∀ j ∉ s, v j = more z j) → P (base z) v
  have main (s : Finset J) : Pred (F s) := by
    induction s using Finset.induction_on with
    | empty =>
      apply h.congr
      intro z
      constructor
      · intro t y e
        exact (show y = more z from funext fun i => e i (by simp)) ▸ t
      exact fun t => t _ (by simp)
    | insert j s nj ih =>
      intro α D Ω ac dc M x v
      let u := fun a : α => fun w : Ω × ℝ => fun i : I ⊕ J =>
        if i = Sum.inr j then w.2 else x a w.1 i
      have hu (i : I ⊕ J) : V M.up (fun a w => u a w i) := by
        by_cases e : i = Sum.inr j
        · simpa [u,e] using V.last (α := α) M
        simpa [u,e] using (v i).lift
      apply (ih _ M.up u hu).bindReal.congr
      intro a w
      have keep (r : ℝ) : base (u a (w,r)) = base (x a w) := by
        funext i
        simp [base,u]
      constructor
      · intro t y e
        rw [← keep (y j)]
        apply t (y j) y
        intro i hi
        by_cases g : i = j
        · simp [more,u,g]
        rw [e i (by simp [g,hi])]
        simp [more,u,g]
      intro t r y e
      rw [keep]
      apply t y
      intro i hi
      obtain ⟨g,b⟩ := by simpa using hi
      simpa [more,u,g] using e i b
  let f : Env I → Env (I ⊕ J) := fun u => Sum.elim u (fun _ => 0)
  have v : Subst f := by
    rintro (i|j)
    · exact Expr.idx i
    exact Expr.zero
  apply ((main Finset.univ).pre v).congr
  intro z
  simp [F,show base (f z) = z from rfl]

theorem exBlock [Finite J] {P : Env I → Env J → Prop}
    (h : Pred (fun z : Env (I ⊕ J) => P (base z) (more z))) :
    Pred (fun u => ∃ v, P u v) :=
  (block (P := fun u v => ¬P u v) h.not).not.congr (by intro; simp)

theorem forallR {P : Env I → ℝ → Prop}
    (h : Pred (fun z : Env (I ⊕ Unit) => P (base z) (more z ()))) :
    Pred (fun u => ∀ r, P u r) := by
  apply (block (P := fun u v => P u (v ())) h).congr
  exact fun z => ⟨fun t r => t (fun _ => r),fun t v => t _⟩

theorem existsR {P : Env I → ℝ → Prop}
    (h : Pred (fun z : Env (I ⊕ Unit) => P (base z) (more z ()))) :
    Pred (fun u => ∃ r, P u r) :=
  (forallR (P := fun z a => ¬P z a) h.not).not.congr (by intro; simp)

#print axioms block
#print axioms choose
end Pred
end RealDec
end
