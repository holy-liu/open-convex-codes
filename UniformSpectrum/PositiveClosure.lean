import PositiveInfo

/-! # Closure and a witness formulation of enumeration reducibility -/
open Filter RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {A : ℕ → Prop} {P Q' : α → Prop}

namespace Pos

theorem all {I : Type} [Finite I] {H : I → α → Prop}
    (a : ∀ i, Pos A (H i)) : Pos A (fun x => ∀ i, H i x) := by
  choose r t v using a
  have k := RealDec.Q.all (fun i => RealDec.Q.discrete ground (t i))
  refine ⟨_,k.closed,fun x => ⟨fun s e h i => (v i x).1 s e (h i),?_⟩⟩
  exact fun h => eventually_all.mpr fun i => (v i x).2 (h i)

theorem some {I : Type} [Finite I] {H : I → α → Prop}
    (a : ∀ i, Pos A (H i)) : Pos A (fun x => ∃ i, H i x) := by
  choose r t v using a
  have k := (RealDec.Q.all (fun i => (RealDec.Q.discrete ground (t i)).not)).not
  have g := k.congr (T := fun z _ => ∃ i, r i z) (by intros; simp)
  refine ⟨_,g.closed,fun x => ⟨?_,?_⟩⟩
  · rintro s e ⟨i,h⟩
    exact ⟨_,(v i x).1 s e h⟩
  rintro ⟨i,h⟩
  exact ((v i x).2 h).mono (fun _ t => ⟨_,t⟩)

theorem all_list {L : α → List β} {R : α × β → Prop} (l : Primrec L) (h : Pos A R) :
    Pos A (fun x => ∀ y ∈ L x, R (x,y)) := by
  obtain ⟨r,c,b⟩ := h
  have t := Primrec.fst (α := α × Stage) (β := β)
  have k := c.comp (((Primrec.fst.comp t).pair Primrec.snd).pair (Primrec.snd.comp t))
  have v := RealDec.Q.allList (l.comp Primrec.fst) (RealDec.Q.discrete ground k)
  refine ⟨_,v.closed,fun x => ⟨fun s e h i m => (b _).1 s e (h i m),?_⟩⟩
  intro u
  exact (eventually_all_finite (List.finite_toSet (L x))).mpr fun i m => (b (x,i)).2 (u i m)

theorem every {L : α → List β} {R : β → Prop} (h : Pos A R) (l : Primrec L) :
    Pos A (fun x => ∀ y ∈ L x, R y) :=
  all_list l (h.pre Primrec.snd)

theorem select {I : Type} [Finite I] [Primcodable I] {H : I → α → Prop}
    (a : ∀ i, Pos A (H i)) {f : α → I} (u : Primrec f) :
    Pos A (fun x => H (f x) x) := by
  have v i := (prim (A := A) (Primrec.eq.comp u (Primrec.const i))).and (a i)
  exact (Pos.some v).congr (by intro; simp)

theorem of_computable (p : ComputablePred P) : Pos A P := re p.to_re

theorem comp {f : β → α} (a : Pos A P) (c : Computable f) : Pos A (fun x => P (f x)) := by
  have v : ComputablePred (fun z : β × α => f z.1 = z.2) :=
    cpComp (Primrec.eq.computablePred) ((c.comp Computable.fst).pair Computable.snd)
  exact ((of_computable v).and (a.pre Primrec.snd)).ex.congr (by intro; simp)

/-- A single positive finite certificate is sufficient. No convergence
assumption on the observer occurs on the right. -/
theorem certificates : Pos A P ↔
    ∃ r : α × Stage → Prop, PrimrecPred r ∧ ∀ x, P x ↔ ∃ s, Good A s ∧ r (x,s) := by
  constructor
  · rintro ⟨r,c,t⟩
    exact ⟨r,c,fun x => ⟨fun h => finite_witness ((t x).2 h),
      fun ⟨s,e,v⟩ => (t x).1 s e v⟩⟩
  rintro ⟨r,c,t⟩
  exact ((fact.every (Primrec.snd.comp Primrec.snd)).and (prim c)).ex.congr
    (fun x => (t x).symm)

theorem trans {B : ℕ → Prop} (h : Pos A P) (k : Pos B A) : Pos B P := by
  obtain ⟨r,c,t⟩ := certificates.mp h
  exact ((k.every (Primrec.snd.comp Primrec.snd)).and (prim c)).ex.congr
    (fun x => (t x).symm)

#print axioms certificates
#print axioms trans
end Pos
end PositiveInfo
end
