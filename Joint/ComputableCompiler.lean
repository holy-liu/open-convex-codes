import CheckedScan
import ExactGeneration

/-! # Unquotiented ordered output for an arbitrary fixed board -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice FullImage
open Stencil FieldProgram ExteriorGeometry FaceProgram FiniteBoard RelayBoard
namespace TraceComp
variable {J T X : Type} [DecidableEq J] [DecidableEq T] [Primcodable X]
variable {k : J → ℕ} {q : ℕ} {s : Size (axis q k)} {w : ℚ}

theorem printed (l : List Six) (js : List J) (v : Candidate) (i : Option J)
    (edge : J → T → T → Bool) (axes : Catalogue J) (c : Catalogue T)
    (C K : ℕ) (a : (w:ℝ) = s.d.e) {e n : X → ℕ} {z : X → ℕ → Shade T}
    (he : Computable e) (hn : Computable n) (hz : Colours z) :
    Computable (fun x => (numbering l (e x) axes c).pack
      (blend l js q k w v i (e x) C (n x) K edge c (z x))) := by
  unfold Catalogue.pack
  refine Computable.pair (label_count l axes.option (alphabet c) he) ?_
  simp only [Sweep.list_collect,Sweep.collect_map,blend,FiniteBoard.outside,Sweep.collect_union,
    Sweep.collect_bind]
  refine Computable.list_append.comp
    (inner l (options js) v i axes.option (alphabet c) a
      (c := fun x n u => decide (z x n = u)) he hn (fun u => (hz u).decide)) ?_
  refine Computable.list_append.comp (inactive l (options js) v i axes.option
    (alphabet c) a he hn) ?_
  apply fixed
  intro seed
  exact active_rows l (options js) v i axes.option (alphabet c) (axis q k) w C
    seed.use seed.initial seed.step (palette seed) he

end TraceComp
#print axioms TraceComp.printed

/-! # The literal executable is a computable function of the index

The chart and common stopping horizon are determined once for the fixed
stencil. The proof below treats them as constants in the input, and
uses no invariance of the output under reordering.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open RealizationDegrees PositiveInfo RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest Stencil FiniteBoard PrefixMachine
namespace ExactCompiler

theorem background : Colours ink := by
  have z : Palette (fun _ => True) (fun n => mock n.unpair.1 n.unpair.2) :=
    fun t => Pos.of_computable (cpPre (Visible.fast t) Computable.unpair)
  have y := RelayReduction.before (Primrec.snd.comp Primrec.unpair) z q
  intro t
  apply (cpPre (plain_comp y t.read) (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp).of_eq
  intro a
  simp only [Nat.unpair_pair,←ink_ok,Shade.injective.eq_iff]

theorem radius_comp : Computable PrefixMachine.radius :=
  Primrec.nat_mul.to_comp.comp (.const 64)
    (Tape.Effective.power.to_comp.comp (.const 4) .id)

theorem output_comp (l : List Six) (v : Candidate) (C : ℕ) :
    Computable (output l v C) :=
  TraceComp.printed l axes v (some row) Tile.neighbor (Catalogue.fromList axes all_axes)
    tiles C (q^2) (s := size) (w := width) rfl Computable.id radius_comp background

theorem row_comp (B : ℕ) : Computable (rowAt B) :=
  Primrec₂.natPair.to_comp.comp .id (.const (extra B))

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem assemble_comp (l : List Six) : Computable (assemble l) :=
  let v := calibrated l
  let C := certificate l v
  (output_comp l v C).comp (row_comp (boxSize C))

theorem generate_comp : Computable generate :=
  assemble_comp vectors

theorem verified : Computable generate ∧ ∀ j, ExactBoard.Correct j (generate j) :=
  ⟨generate_comp,correct⟩

end ExactCompiler
#print axioms ExactCompiler.background
#print axioms ExactCompiler.output_comp
#print axioms ExactCompiler.generate_comp
#print axioms ExactCompiler.verified

