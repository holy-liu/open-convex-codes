import EveryPresentation

/-! # A simultaneous family of self-referential halting tests -/
open Nat.Partrec NeuralCode RealDec NeuralCode.SizeBound
namespace PathSplice

def selfIndex (c : Nat.Partrec.Code) (n : ℕ) := packN (c.curry n)

theorem self_pr : Primrec₂ selfIndex :=
  Primrec.encode.comp Nat.Partrec.Code.primrec₂_curry

theorem self_trigger {A : Nat.Partrec.Code × ℕ → Prop} (r : REPred A) :
    ∃ c : Nat.Partrec.Code, ∀ n, halt (selfIndex c n) ↔ A (c,n) := by
  have p : Partrec (fun z : Nat.Partrec.Code × ℕ =>
      Part.assert (A (z.1,z.2.unpair.1)) (fun _ => Part.some ())) :=
    (show Partrec _ from r).comp
      (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp .snd))).to_comp
  have u := p.map (g := fun _ _ => (0:ℕ)) (Computable.const _)
  obtain ⟨c,h⟩ := Nat.Partrec.Code.fixed_point₂
    (f := fun c i => Part.map (fun _ => (0:ℕ))
      (Part.assert (A (c,i.unpair.1)) (fun _ => Part.some ()))) u
  refine ⟨c,fun n => ?_⟩
  rw [halt,selfIndex,parse_pack,Nat.Partrec.Code.eval_curry,h]
  simp [Part.assert,Part.map]

end PathSplice
#print axioms PathSplice.self_trigger

/-! # Splitting every live predicate by a primitive recursive sequence

The relation may be any computably enumerable comparison whose positive
answers between live indices preserve existence of a computable path.
The sequence consists entirely of presentations of the same predicate.
-/
open NeuralCode RealDec NeuralCode.SizeBound
namespace PathSplice

abbrev ProgramIndex := Nat.Partrec.Code

theorem plain {α : Type} [Primcodable α] [Inhabited α] {P : α → Prop}
    (h : PositiveInfo.Pos (fun _ => True) P) : REPred P := by
  have b := UniformCodes.plain_re (h.pre parseN_pr)
  have q : REPred (fun x : α => P (parseN (packN x))) :=
    (show Partrec _ from b).comp Computable.encode
  exact q.of_eq fun _ => by rw [parse_pack]

theorem trigger {R : ℕ × ℕ → Prop} (r : REPred R) {f : ℕ → ℕ} (p : Primrec f) :
    ∃ x : ℕ → ℕ, Primrec x ∧
      ∀ n, halt (x n) ↔ ∃ m < n, R (f (x n), f (x m)) := by
  let T := (ProgramIndex × ℕ) × ℕ
  have c : Primrec (fun z : T => z.1.1) := Primrec.fst.comp .fst
  have n : Primrec (fun z : T => z.1.2) := Primrec.snd.comp .fst
  have m : Primrec (fun z : T => z.2) := Primrec.snd
  have a := (PositiveInfo.Pos.re (A := fun _ => True)
    (Primrec.nat_lt.comp m n).computablePred.to_re).and
    ((PositiveInfo.Pos.re r).pre ((p.comp (self_pr.comp c n)).pair
      (p.comp (self_pr.comp c m))))
  obtain ⟨d,h⟩ := self_trigger (plain a.ex)
  exact ⟨selfIndex d,self_pr.comp (.const _) .id,h⟩

theorem separate {R : ℕ × ℕ → Prop} (r : REPred R)
    (safe : ∀ j k, Live j → Live k → R (j,k) → (Solvable j ↔ Solvable k))
    {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ (∀ n, allowedAt (z n) = allowedAt i) ∧
      ∀ n m, m < n → ¬R (z n,z m) := by
  obtain ⟨f,p,h⟩ := flip a
  obtain ⟨x,w,t⟩ := trigger r p
  have e (n : ℕ) : ¬halt (x n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u
      obtain ⟨m,l,v⟩ := (t n).mp u
      have b := safe _ _ (h (x n)).1 (h (x m)).1 v
      have y : Solvable (f (x m)) ↔ Solvable i := by
        unfold Solvable
        rw [(h (x m)).2.1 (ih m l)]
      exact (iff_not_self (a := Solvable i)) ((b.trans y).symm.trans ((h (x n)).2.2 u))
  exact ⟨f ∘ x,p.comp w,fun n => (h _).2.1 (e n),
    fun n m l v => e n ((t n).mpr ⟨m,l,v⟩)⟩

end PathSplice
#print axioms PathSplice.trigger
#print axioms PathSplice.separate

/-! # Separation for partial procedures

Only live inputs have to produce a result. Even there, determinism
can be dropped for the relational formulation below.
-/
open NeuralCode RealDec
namespace PathSplice
variable {α : Type} [Primcodable α]

def Certified (G : ℕ × α → Prop) (V : α → Prop) :=
  ∀ j, Live j → (∃ p, G (j,p)) ∧ ∀ p, G (j,p) → (V p ↔ Solvable j)

def collision (G : ℕ × α → Prop) (H : α × α → Prop) (u : ℕ × ℕ) :=
  ∃ w : α × α, G (u.1,w.1) ∧ G (u.2,w.2) ∧ H w

theorem collision_re {G : ℕ × α → Prop} {H : α × α → Prop}
    (g : REPred G) (h : REPred H) : REPred (collision G H) := by
  have x : Primrec (fun z : (ℕ × ℕ) × (α × α) => (z.1.1,z.2.1)) :=
    (Primrec.fst.comp .fst).pair (Primrec.fst.comp .snd)
  have y : Primrec (fun z : (ℕ × ℕ) × (α × α) => (z.1.2,z.2.2)) :=
    (Primrec.snd.comp .fst).pair (Primrec.snd.comp .snd)
  have a := PositiveInfo.Pos.re (A := fun _ => True) g
  exact plain ((a.pre x).and ((a.pre y).and ((PositiveInfo.Pos.re h).pre .snd))).ex

theorem split_certified {G : ℕ × α → Prop} {H : α × α → Prop} {V : α → Prop}
    (g : REPred G) (h : REPred H) (t : Certified G V)
    (safe : ∀ p q, H (p,q) → (V p ↔ V q)) {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ (∀ n, allowedAt (z n) = allowedAt i) ∧
      ∀ n m, m < n → ∀ p q, G (z n,p) → G (z m,q) → ¬H (p,q) := by
  have b : ∀ j k, Live j → Live k → collision G H (j,k) → (Solvable j ↔ Solvable k) := by
    rintro j k u v ⟨⟨p,q⟩,x,y,w⟩
    exact ((t j u).2 p x).symm.trans ((safe p q w).trans ((t k v).2 q y))
  obtain ⟨z,r,e,l⟩ := separate (collision_re g h) b a
  exact ⟨z,r,e,fun n m lt p q x y d => l n m lt ⟨(p,q),x,y,d⟩⟩

theorem graph_re {F : ℕ →. α} (c : Partrec F) :
    REPred (fun z : ℕ × α => z.2 ∈ F z.1) := by
  have q : Partrec (fun z : ℕ × α => F z.1) := c.comp Computable.fst
  have r := (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst (α := ℕ × α)))
    (Primrec.snd (β := α))).computablePred.to_re
  have p := q.bind
    (g := fun (x : ℕ × α) y => Part.assert (x.2 = y) (fun _ => Part.some ())) (show Partrec _ from r)
  apply p.dom_re.of_eq
  intro z
  simp only [Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff,Part.mem_some_iff]
  constructor
  · rintro ⟨_,y,v,e,_⟩
    exact e.symm ▸ v
  intro v
  exact ⟨(),_,v,rfl,by trivial⟩

end PathSplice
#print axioms PathSplice.split_certified
#print axioms PathSplice.graph_re

