import GraphCriterion
import RelativeOpen

/-! # Standard Turing-oracle descriptions of the information predicates -/
open OracleLevel RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {α : Type} [Primcodable α] {f h : ℕ →. ℕ} {Y : ℕ → ℕ}

open NeuralCode

theorem pos_dom (h : TuringReducible f (answer Y)) : Pos (supply Y) (fun n => (f n).Dom) :=
  (Pos.ex (positive_graph h)).congr (fun n => (Part.dom_iff_mem (o := f n)).symm)

theorem positive_iff [Inhabited α] {P : α → Prop} :
    Pos (supply Y) P ↔ ∃ f, TuringReducible f (answer Y) ∧
      ∀ x, (f (Encodable.encode x)).Dom ↔ P x := by
  constructor
  · intro p
    let u := fun n => Part.assert (P (parseN n)) (fun _ => Part.some (0:ℕ))
    have r : PositiveGraph (supply Y) u := by
      have a := p.pre (parseN_pr.comp (Primrec.fst (β := ℕ) (α := ℕ)))
      apply (a.and (Pos.prim (Primrec.eq.comp Primrec.snd (Primrec.const 0)))).congr
      intro z
      simp [u,Part.mem_assert_iff]
    refine ⟨u,from_graph r,fun x => ?_⟩
    change (u (packN x)).Dom ↔ _
    rw [Part.dom_iff_mem]
    simp [u,Part.mem_assert_iff,parse_pack]
  rintro ⟨f,h,v⟩
  exact ((pos_dom h).pre Primrec.encode).congr v

theorem character_iff {S : ℕ → Prop} :
    TuringReducible (characteristic S) (answer Y) ↔
      Pos (supply Y) S ∧ Pos (supply Y) (fun i => ¬S i) := by
  constructor
  · intro h
    have v := positive_graph h
    refine ⟨(v.at_inputs Primrec.id (Primrec.const 1)).congr ?_,
      (v.at_inputs Primrec.id (Primrec.const 0)).congr ?_⟩ <;>
      intro n <;> by_cases k : S n <;> simp [characteristic,k]
  rintro ⟨a,b⟩
  have e (v : ℕ) : Pos (supply Y) (fun z : ℕ × ℕ => z.2 = v) :=
    Pos.prim (Primrec.eq.comp Primrec.snd (Primrec.const _))
  apply from_graph
  apply (((a.pre Primrec.fst).and (e 1)).or ((b.pre Primrec.fst).and (e 0))).congr
  intro z
  by_cases k : S z.1 <;> simp [characteristic,k]

def relativeRegion (f : ℕ →. ℕ) (d i : ℕ) : Set (Point d) :=
  {x | ∃ b : Ball, (f (Encodable.encode (i,b))).Dom ∧
    dist x (NeuralCode.center d b) < CEBalls.rad b.2.2}

/-- One partial program with a total oracle, for the entire finite family. -/
def WithOracle (Y : ℕ → ℕ) (d : ℕ) (p : Instance) :=
  ∃ f, TuringReducible f (answer Y) ∧ Realizes p (fun i => relativeRegion f d i.val)

theorem oracle_iff {d : ℕ} {p : Instance} : WithOracle Y d p ↔ ModelIn (supply Y) d p := by
  constructor
  · rintro ⟨f,h,v⟩
    refine ⟨_,v,fun i => ⟨_,?_,fun _ => Iff.rfl⟩⟩
    exact (pos_dom h).pre (Primrec.encode.comp ((Primrec.const i.val).pair Primrec.id))
  rintro ⟨V,a,h⟩
  choose P t k using h
  let B := fun z : ℕ × Ball => ∃ i : Fin p.1, i.val = z.1 ∧ P i z.2
  have v : Pos (supply Y) B := Pos.some (fun i =>
    (Pos.prim (Primrec.eq.comp (Primrec.const i.val) Primrec.fst)).and ((t i).pre Primrec.snd))
  obtain ⟨f,c,r⟩ := positive_iff.mp v
  have g : (fun i : Fin p.1 => relativeRegion f d i.val) = V := by
    funext i
    ext x
    rw [k]
    apply exists_congr
    intro b
    refine and_congr ((r (i.val,b)).trans ?_) Iff.rfl
    exact ⟨fun ⟨j,e,t⟩ => (show j = i from Fin.ext e) ▸ t, fun t => ⟨i,rfl,t⟩⟩
  exact ⟨_,c,g.symm ▸ a⟩

#print axioms positive_iff
#print axioms character_iff
#print axioms oracle_iff
end PositiveInfo
end
