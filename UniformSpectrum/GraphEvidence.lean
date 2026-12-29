import PositiveClosure
import OracleGraph

/-! # Graphs of oracle computations admit finite positive evidence

The information set of a total oracle is its graph under natural pairing.
General closure facts are stated before that specialization. -/
open OracleLevel RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {α : Type} [Primcodable α] {f h : ℕ →. ℕ} {Y : ℕ → ℕ}

theorem Pos.bounded {P : α × ℕ → Prop} (h : Pos A P)
    {n : α → ℕ} (p : Primrec n) : Pos A (fun x => ∀ i < n x, P (x,i)) :=
  (Pos.all_list (Primrec.list_range.comp p) h).congr (by intro; simp)

def PositiveGraph (A : ℕ → Prop) (f : ℕ →. ℕ) := Pos A (fun p : ℕ × ℕ => p.2 ∈ f p.1)

theorem PositiveGraph.at_inputs (g : PositiveGraph A f) {u v : α → ℕ} (p : Primrec u) (q : Primrec v) :
    Pos A (fun x => v x ∈ f (u x)) := Pos.pre g (p.pair q)

theorem PositiveGraph.total {g : ℕ → ℕ} (p : Primrec g) :
    PositiveGraph A (fun n => Part.some (g n)) := by
  unfold PositiveGraph
  simp only [Part.mem_some_iff]
  exact Pos.of_computable ((Primrec.eq.comp Primrec.snd (p.comp Primrec.fst)).computablePred)

theorem PositiveGraph.pair (g : PositiveGraph A f) (k : PositiveGraph A h) :
    PositiveGraph A (fun n => Nat.pair <$> f n <*> h n) := by
  let z := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact ((g.at_inputs Primrec.fst (Primrec.fst.comp z)).and
    (k.at_inputs Primrec.fst (Primrec.snd.comp z))).congr fun _ => combined.symm

theorem PositiveGraph.comp (g : PositiveGraph A f) (k : PositiveGraph A h) : PositiveGraph A (fun n => h n >>= f) := by
  have u := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  exact ((k.at_inputs (Primrec.fst.comp u) Primrec.snd).and
    (g.at_inputs Primrec.snd (Primrec.snd.comp u))).ex.congr fun z => by
      exact (Part.mem_bind_iff (f := h z.1) (g := f) (b := z.2)).symm

theorem PositiveGraph.search (g : PositiveGraph A f) :
    PositiveGraph A (fun a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) := by
  let x := Primrec.fst (α := ℕ) (β := ℕ)
  let y := Primrec.snd (α := ℕ) (β := ℕ)
  let s := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  let j := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
  let v := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have test := g.at_inputs (pair_pr.comp x y) (Primrec.const 0)
  have r := g.at_inputs (pair_pr.comp (x.comp (s.comp v)) (j.comp v)) Primrec.snd
  have nz : Pos A (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.2 ≠ 0) :=
    Pos.of_computable (Primrec.eq.comp Primrec.snd (Primrec.const 0)).not.computablePred
  apply (test.and ((r.and nz).ex.bounded y)).congr
  intro z
  let p : ℕ →. Bool := fun n => Part.map (fun m => decide (m = 0)) (f (Nat.pair z.1 n))
  apply Iff.trans _ (Nat.mem_rfind (p := p) (n := z.2)).symm
  simp [p,Part.mem_map_iff]

theorem PositiveGraph.recursion (g : PositiveGraph A f) (k : PositiveGraph A h) :
    PositiveGraph A (fun v => step f h v.unpair.1 v.unpair.2) := by
  let p := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  let z := Primrec.unpair.comp (Primrec.fst.comp p)
  let a := Primrec.fst.comp z
  let n := Primrec.snd.comp z
  let s := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
  let m := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  let i := Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have e := Pos.of_computable (A := A) (Primrec.eq.comp (atS_pr.comp s n) (Primrec.snd.comp p)).computablePred
  have init := g.at_inputs a (atS_pr.comp s (Primrec.const 0))
  have recs := k.at_inputs (pair_pr.comp (a.comp m) (pair_pr.comp i
    (atS_pr.comp (s.comp m) i))) (atS_pr.comp (s.comp m) (Primrec.succ.comp i))
  exact (e.and (init.and (recs.bounded n))).ex.congr fun v =>
    (trace_iff (f := f) (h := h) v.1.unpair.1 v.1.unpair.2 v.2).symm

theorem inductive_graph {O : Set (ℕ →. ℕ)} (a : ∀ g ∈ O, PositiveGraph A g)
    {f : ℕ →. ℕ} (h : Nat.RecursiveIn O f) : PositiveGraph A f := by
  induction h with
  | zero => exact PositiveGraph.total (Primrec.const 0)
  | succ => exact PositiveGraph.total Primrec.succ
  | left => exact PositiveGraph.total (Primrec.fst.comp Primrec.unpair)
  | right => exact PositiveGraph.total (Primrec.snd.comp Primrec.unpair)
  | oracle g m => exact a g m
  | pair _ _ g k => exact g.pair k
  | comp _ _ g k => exact g.comp k
  | prec _ _ g k => exact g.recursion k
  | rfind _ g => exact g.search

def supply (Y : ℕ → ℕ) (i : ℕ) := i.unpair.2 = Y i.unpair.1

def answer (Y : ℕ → ℕ) : ℕ →. ℕ := fun i => Part.some (Y i)

theorem positive_graph (h : TuringReducible f (answer Y)) :
    PositiveGraph (supply Y) f := by
  apply inductive_graph _ (RecursiveIn.iff_nat.mp h)
  rintro g (rfl : g = _)
  apply (Pos.fact.pre (pair_pr.comp Primrec.fst Primrec.snd)).congr
  intro i
  simp [supply,answer]

#print axioms positive_graph
end PositiveInfo
end
