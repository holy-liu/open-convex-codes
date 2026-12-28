import BoardEnumerate
import Mathlib.Data.Finsupp.Basic

/-!
# Positive forcing by finite neighbor rules

The alphabet is finite. The reference labeling determines the origin
and the allowed pairs. A copy may contain more marked sites.
-/
namespace GridCode.Tape
open Filter
open scoped Classical

abbrev Point := ℕ →₀ ℕ
abbrev Event := Point → Prop

noncomputable def bump (i : ℕ) (x : Point) : Point := x + Finsupp.single i 1

@[simp] theorem here (i : ℕ) (x : Point) : bump i x i = x i + 1 := by simp [bump]
theorem away {i j : ℕ} (ne : j ≠ i) (x : Point) : bump i x j = x j := by
  simp [bump,Finsupp.single_eq_of_ne ne]

theorem walk (P : Point → Prop) (o : P 0) (s : ∀ i x, P x → P (bump i x)) (x : Point) :
    P x := by
  induction x using Finsupp.induction₂ with
  | zero => exact o
  | add_single i n x _ _ ih =>
    clear * - i n x ih s
    induction n with
    | zero => simpa using ih
    | succ n hyp =>
      rw [Finsupp.single_add,← add_assoc]
      exact s _ _ hyp

variable {A B : Type} {r a : Point → A} {t b : Point → B}

def Small (r : Point → A) : Prop :=
  ∀ᶠ i in atTop, ∀ x, r (bump i x) = r x

structure Copy (r a : Point → A) : Prop where
  start : a 0 = r 0
  pair : ∀ i x, ∃ y, a x = r y ∧ a (bump i x) = r (bump i y)

def Force (P : Event) : Prop :=
  ∃ (A : Type) (_ : Finite A) (r : Point → A) (o : A → Prop), Small r ∧
    (∀ x, o (r x) ↔ P x) ∧ (∀ a, Copy r a → ∀ x, P x → o (a x))

theorem Small.map (h : Small r) (f : A → B) : Small (fun x => f (r x)) :=
  h.mono fun _ e x => congrArg f (e x)

theorem Small.prod (h : Small r) (g : Small t) : Small (fun x => (r x,t x)) :=
  (h.and g).mono fun _ v x => Prod.ext (v.1 x) (v.2 x)

theorem Copy.map (h : Copy r a) (f : A → B) : Copy (fun x => f (r x)) (fun x => f (a x)) where
  start := congrArg f h.start
  pair i x := by
    obtain ⟨y,p,q⟩ := h.pair i x
    exact ⟨y,congrArg f p,congrArg f q⟩

theorem Copy.at (h : Copy r a) (x : Point) : ∃ y, a x = r y := by
  obtain ⟨y,v,_⟩ := h.pair 0 x
  exact ⟨y,v⟩

theorem Copy.independent (h : Copy r a) {i : ℕ} (f : A → B)
    (eq : ∀ x, f (r (bump i x)) = f (r x)) (x : Point) (n : ℕ) :
    f (a (x.update i n)) = f (a x) := by
  have same (m : ℕ) : f (a (x.update i m)) = f (a (x.update i 0)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e : x.update i (m+1) = bump i (x.update i m) := by
        ext j
        by_cases u : j = i
        · subst j; simp
        · simp [away u,Finsupp.coe_update,u]
      obtain ⟨y,p,q⟩ := h.pair i (x.update i m)
      rw [e,q,eq,← p,ih]
  have u : x.update i (x i) = x := by ext j; simp
  exact (same n).trans ((same (x i)).symm.trans (by rw [u]))

namespace Force
variable {P Q : Event}

theorem of_iff (h : Force P) (eq : ∀ x, P x ↔ Q x) : Force Q :=
  (show P = Q from funext fun x => propext (eq x)) ▸ h

theorem trivial : Force (fun _ => True) :=
  ⟨Unit,inferInstance,fun _ => (),fun _ => True,Eventually.of_forall fun _ _ => rfl,
    fun _ => Iff.rfl,fun _ _ _ _ => True.intro⟩

theorem small (h : Force P) : Small P := by
  obtain ⟨A,_,r,o,s,q,_⟩ := h
  rw [show P = fun x => o (r x) from funext fun x => propext (q x).symm]
  exact s.map o

theorem and (p : Force P) (q : Force Q) : Force (fun x => P x ∧ Q x) := by
  obtain ⟨A,_,r,o,h,e,u⟩ := p
  obtain ⟨B,_,t,l,g,d,v⟩ := q
  exact ⟨A × B,inferInstance,fun x => (r x,t x),fun a => o a.1 ∧ l a.2,
    h.prod g,fun x => and_congr (e x) (d x),fun a c x k =>
    ⟨u _ (c.map Prod.fst) x k.1,v _ (c.map Prod.snd) x k.2⟩⟩

theorem all {I : Type} [Finite I] (P : I → Event) (h : ∀ i, Force (P i)) :
    Force (fun x => ∀ i, P i x) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Force (fun x => ∀ i ∈ s, P i x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using trivial
  | insert a s _ ih => simpa using (h a).and ih

end Force
end GridCode.Tape
