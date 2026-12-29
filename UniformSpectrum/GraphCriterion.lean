import OraclePrefixes

/-! # Positive finite evidence is exactly oracle enumerability

Here the oracle gives total natural-number answers. The reverse
implication searches over pairs of outputs and finite initial segments.
Single-valuedness makes the order of search immaterial.
-/
open OracleLevel RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {α : Type} [Primcodable α] {f h : ℕ →. ℕ} {Y : ℕ → ℕ}

open Filter

theorem search_graph {test : ℕ → ℕ} (w : Total Y test)
    (spec : ∀ x b, b ∈ f x ↔ ∃ n, test (Nat.pair x (Nat.pair b n)) = 0) :
    TuringReducible f (answer Y) := by
  have a : Nat.RecursiveIn {answer Y} (answer test) := w
  let u := fun x i => Part.some (decide (test (Nat.pair x i) = 0))
  have t : Nat.RecursiveIn {answer Y} (fun x => Nat.rfind (u x)) := by
    apply a.rfind.of_eq
    intro x
    simp [answer,u]
  have k : Nat.RecursiveIn {answer Y} (answer (fun i => i.unpair.1)) := .left
  apply RecursiveIn.iff_nat.mpr
  apply (k.comp t).of_eq
  intro x
  apply Part.ext
  intro y
  refine (Part.mem_bind_iff (f := Nat.rfind (u x))
    (g := answer (fun i => i.unpair.1)) (b := y)).trans ?_
  have sound (j) (hj : j ∈ Nat.rfind (u x)) : j.unpair.1 ∈ f x := by
    apply (spec _ _).mpr
    refine ⟨j.unpair.2,?_⟩
    rw [Nat.pair_unpair]
    exact of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
  constructor
  · rintro ⟨j,hj,g⟩
    exact (Part.mem_some_iff.mp g).symm ▸ sound _ hj
  intro b
  obtain ⟨n,r⟩ := (spec x y).mp b
  have e : (Nat.rfind (u x)).Dom := Nat.rfind_dom.mpr
    ⟨Nat.pair y n,Part.mem_some_iff.mpr (decide_eq_true r).symm,fun _ => trivial⟩
  obtain ⟨j,hj⟩ := Part.dom_iff_mem.mp e
  exact ⟨_,hj,Part.mem_some_iff.mpr (Part.mem_unique b (sound _ hj))⟩

theorem from_graph (h : PositiveGraph (supply Y) f) :
    TuringReducible f (answer Y) := by
  obtain ⟨r,c,t⟩ := h
  have a := Primrec.fst.comp Primrec.unpair
  have u := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have b := Primrec.fst.comp u
  have n := Primrec.snd.comp u
  let test := fun z : ℕ × ℕ => if r ((z.1.unpair.1,z.1.unpair.2.unpair.1),
    z.1.unpair.2.unpair.2,parseN z.2) then 0 else 1
  have v : Primrec₂ (fun i j => test (i,j)) := Primrec₂.mk
    (Primrec.ite (c.comp (((a.pair b).comp Primrec.fst).pair
      ((n.comp Primrec.fst).pair (parseN_pr.comp Primrec.snd)))) (Primrec.const 0) (Primrec.const 1))
  apply search_graph (Total.binary v (Total.prim Primrec.id) (initial_total.comp (Total.prim n)))
  intro x z
  simp only [test,id_eq,Nat.unpair_pair,parse_pack,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  constructor
  · exact fun m => ((fed Y).eventually ((t (x,z)).2 m)).exists
  exact fun ⟨k,a⟩ => (t (x,z)).1 _ (initial_valid k) a

theorem graph_iff : PositiveGraph (supply Y) f ↔ TuringReducible f (answer Y) :=
  ⟨from_graph,positive_graph⟩

#print axioms graph_iff
end PositiveInfo
end
