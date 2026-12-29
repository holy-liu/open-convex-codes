import OracleModels

/-! # The binary diagonally nonrecursive degree condition

We work directly with Mathlib's partial recursive programs and Turing
reducibility. Both the diagonal test and the coding of pairs are fixed.
-/
open OracleLevel RealDec Nat.Partrec OrbitRead
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {Y : ℕ → ℕ}

/-- The oracle computes a {0,1}-valued function disagreeing with every
program at that program's own code, whenever the latter halts. -/
def BinaryDNR (Y : ℕ → ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i, f i ≤ 1) ∧ TuringReducible (answer f) (answer Y) ∧
    ∀ c : Code, f (packN c) ∉ c.eval (packN c)

theorem dnr_of_extension (h : ChoicePower (supply Y)) : BinaryDNR Y := by
  obtain ⟨S,s,u,v⟩ := h
  let r := fun j => Nat.pair j j
  have p : Primrec r := pair_pr.comp Primrec.id Primrec.id
  let f := fun n => if S (r n) then 1 else 0
  have co := character_iff.mpr (And.intro (u.pre p) (v.pre p))
  refine ⟨f,fun i => by unfold f; split <;> omega,co,?_⟩
  intro c m
  have k := s c (packN c) _ m
  change S (r (packN c)) ↔ f (packN c) = 0 at k
  by_cases z : S (r (packN c)) <;> simp [f,z] at k

theorem dispatch :
    ∃ g : ℕ → Code, Primrec g ∧ ∀ (c : Code) n v, v ∈ c.eval n →
      let z := g (Nat.pair (packN c) n)
      (if v = 0 then 0 else 1) ∈ z.eval (packN z) := by
  have x := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have a := Code.eval_part.comp
    ((parseN_pr (A := Code)).comp (Primrec.fst.comp x)).to_comp (Primrec.snd.comp x).to_comp
  let bit := fun _ : ℕ => fun v : ℕ => if v = 0 then 0 else 1
  have b : Computable₂ bit :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (0:ℕ)) (Primrec.const 1)).to_comp.to₂
  obtain ⟨c,e⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (a.map b))
  refine ⟨_,Code.primrec₂_curry.comp (Primrec.const c) Primrec.id,?_⟩
  intro d n v h
  dsimp only [id_eq]
  rw [Code.eval_curry,e]
  simp only [Nat.unpair_pair,parse_pack]
  exact Part.mem_map _ h

theorem extension_of_dnr (h : BinaryDNR Y) : ChoicePower (supply Y) := by
  obtain ⟨f,small,t,avoid⟩ := h
  obtain ⟨g,p,w⟩ := dispatch
  let r := fun n => packN (g n)
  have a : Primrec r := Primrec.encode.comp p
  have e (v : ℕ) := ((positive_graph t).at_inputs a (Primrec.const v)).congr
    (Q' := fun n => f (r n) = v) (by intro; simp [answer,eq_comm])
  refine ⟨fun n => f (r n) = 1,?_,e 1,(e 0).congr (fun n => by have := small (r n); omega)⟩
  intro c n v m
  let z := g (Nat.pair (packN c) n)
  have ne : f (packN z) ≠ (if v = 0 then 0 else 1) := by
    intro eq
    exact avoid z (eq.symm ▸ w c n v m)
  change f (packN z) = 1 ↔ v = 0
  have := small (packN z)
  split at ne <;> omega

theorem binary_iff : ChoicePower (supply Y) ↔ BinaryDNR Y :=
  ⟨dnr_of_extension,extension_of_dnr⟩

#print axioms binary_iff
end PositiveInfo
end
