import LevelClosure
import Mathlib.Computability.TuringDegree

/-! # A graph calculus for partial computations -/
open RealDec ConvexRecognition
open scoped Classical
noncomputable section
namespace OracleLevel
variable {α : Type} [Primcodable α] {f h : ℕ →. ℕ}

def Graph (f : ℕ →. ℕ) := Three (fun p : ℕ × ℕ => p.2 ∈ f p.1)

theorem Graph.at_inputs (g : Graph f) {u v : α → ℕ} (p : Primrec u) (q : Primrec v) :
    Three (fun x => v x ∈ f (u x)) := Three.pre g (p.pair q).to_comp

theorem Graph.total {g : ℕ → ℕ} (p : Primrec g) :
    Graph (fun n => Part.some (g n)) := by
  unfold Graph
  simp only [Part.mem_some_iff]
  exact Three.test ((Primrec.eq.comp Primrec.snd (p.comp Primrec.fst)).computablePred)

theorem pair_pr : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode

theorem combined {a b : Part ℕ} {n : ℕ} :
    n ∈ (Nat.pair <$> a <*> b) ↔ n.unpair.1 ∈ a ∧ n.unpair.2 ∈ b := by
  change n ∈ (a.bind fun i => b.map (Nat.pair i)) ↔ _
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨i,u,h⟩
    obtain ⟨j,v,rfl⟩ := (Part.mem_map_iff _).mp h
    simpa using And.intro u v
  rintro ⟨u,v⟩
  exact ⟨_,u,(Part.mem_map_iff _).mpr ⟨_,v,Nat.pair_unpair n⟩⟩

theorem Graph.pair (g : Graph f) (k : Graph h) :
    Graph (fun n => Nat.pair <$> f n <*> h n) := by
  let z := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact ((g.at_inputs Primrec.fst (Primrec.fst.comp z)).and
    (k.at_inputs Primrec.fst (Primrec.snd.comp z))).congr fun _ => combined.symm

theorem Graph.comp (g : Graph f) (k : Graph h) : Graph (fun n => h n >>= f) := by
  have u := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  exact ((k.at_inputs (Primrec.fst.comp u) Primrec.snd).and
    (g.at_inputs Primrec.snd (Primrec.snd.comp u))).ex.congr fun z => by
      exact (Part.mem_bind_iff (f := h z.1) (g := f) (b := z.2)).symm

theorem Graph.search (g : Graph f) :
    Graph (fun a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) := by
  let x := Primrec.fst (α := ℕ) (β := ℕ)
  let y := Primrec.snd (α := ℕ) (β := ℕ)
  let s := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  let j := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
  let v := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have test := g.at_inputs (pair_pr.comp x y) (Primrec.const 0)
  have r := g.at_inputs (pair_pr.comp (x.comp (s.comp v)) (j.comp v)) Primrec.snd
  have nz : Three (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.2 ≠ 0) :=
    Three.test (Primrec.eq.comp Primrec.snd (Primrec.const 0)).not.computablePred
  apply (test.and ((r.and nz).ex.bounded y)).congr
  intro z
  let p : ℕ →. Bool := fun n => Part.map (fun m => decide (m = 0)) (f (Nat.pair z.1 n))
  apply Iff.trans _ (Nat.mem_rfind (p := p) (n := z.2)).symm
  simp [p,Part.mem_map_iff]

#print axioms Graph.search
end OracleLevel
end
