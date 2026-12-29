import RuntimeProof

/-! # Primitive recursiveness of the optimized bounded search

To analyze the depth-first runtime we use an equivalent breadth-first
iteration on finite lists. This iteration occurs only in the proof.
-/
open NeuralCode
namespace PathCheck
abbrev Query := ℕ × ℕ
abbrev Word := List Bool

def advance (x : Query) (L : Word) : List Word :=
  bif Generator.passes x.1 x.2 L then [L ++ [false], L ++ [true]] else []

def next (x : Query) (A : List Word) : List Word := A.flatMap (advance x)

theorem next_append (x : Query) (n : ℕ) (A B : List Word) :
    (next x)^[n] (A ++ B) = (next x)^[n] A ++ (next x)^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih]
    exact List.flatMap_append

theorem next_nil (x : Query) (n : ℕ) :
    (next x)^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem spread (x : Query) (n : ℕ) (L : Word) :
    (next x)^[n+1] [L] ≠ [] ↔ Generator.search x.1 x.2 n L = true := by
  induction n generalizing L with
  | zero =>
    cases h : Generator.passes x.1 x.2 L <;> simp [next,advance,Generator.search,h]
  | succ n ih =>
    rw [Function.iterate_succ_apply,Generator.search]
    have v : next x [L] = advance x L := by simp [next]
    rw [v,advance]
    cases h : Generator.passes x.1 x.2 L
    · simp [next_nil]
    change (next x)^[n+1] ([L ++ [false]] ++ [L ++ [true]]) ≠ [] ↔ _
    rw [next_append]
    have a (p q : List Word) : p ++ q ≠ [] ↔ p ≠ [] ∨ q ≠ [] := by
      cases p <;> simp
    rw [a,ih,ih,Bool.true_and,Bool.or_eq_true]

theorem stage (x : Query) :
    (next x)^[x.2+1] [[]] ≠ [] ↔ NC.survivesAt x.1 x.2 = true := by
  rw [NC.survivesAt,NC.search_eq]
  exact spread x _ _

end PathCheck
#print axioms PathCheck.stage

/-! # Uniformity in both the program number and the search budget -/
open NeuralCode
namespace PathCheck

theorem passes_pr : Primrec₂ (fun x : Query => Generator.passes x.1 x.2) := by
  have h : Primrec (fun z : Query × Word => Nat.Partrec.Code.evaln z.1.2
      (RealDec.parseN z.1.1) (RealDec.packN z.2)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.fst).pair
        (RealDec.parseN_pr.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.encode.comp Primrec.snd))
  exact (Primrec.not.comp (Primrec.option_isSome.comp h)).of_eq fun z => by
    simp only [Generator.passes]
    cases Nat.Partrec.Code.evaln z.1.2 (RealDec.parseN z.1.1) (RealDec.packN z.2) <;> rfl

theorem advance_pr : Primrec₂ advance :=
  Primrec.cond passes_pr
    (Primrec.list_cons.comp (Primrec.list_append.comp .snd (.const [false]))
      (Primrec.list_cons.comp (Primrec.list_append.comp .snd (.const [true])) (.const [])))
    (.const [])

theorem next_pr : Primrec₂ next :=
  Primrec.list_flatMap Primrec.snd
    (advance_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem survives_pr : Primrec₂ NC.survivesAt := by
  have v := Primrec.nat_iterate (Primrec.succ.comp Primrec.snd)
    (Primrec.const [[]]) next_pr
  refine (Primrec.nat_lt.decide.comp (.const 0) (Primrec.list_length.comp v)).of_eq ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.length_pos_iff]
  exact stage x

end PathCheck
#print axioms PathCheck.survives_pr

