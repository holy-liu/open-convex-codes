import UnionCompiler
import PrimitiveMotion
import PrimitiveCompiler

/-! # Interior, inactive and template rows -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open Stencil FaceProgram FieldProgram RealEngine ExteriorGeometry FullImage
open RoofObservation
namespace TracePR
variable {J V X : Type} [DecidableEq J] [Primcodable X] {k : J → ℕ} {s : Size k} {w : ℚ}
variable (l : List Six) (js : List J) (v : Candidate) (i : J)
  (axes : Catalogue J) (ink : Catalogue V) {e n : X → ℕ}

theorem moving_middle (a : (w:ℝ) = s.d.e) {c : X → ℕ → V → Bool}
    (he : Primrec e) (hn : Primrec n)
    (hc : ∀ u, Primrec₂ (fun x t => c x t u)) :
    Primrec (fun x => (middle l js k w v i (e x) (n x) (c x)).collect
      (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [RoofObservation.middle,Sweep.collect_bind,FaceProgram.arrays]
  apply tables _ _ (limit hn)
  intro Y inst z m hz hm
  exact motion l js v i axes ink (localOK js)
    (m := fun y => FaceProgram.constant (m y))
    (c := fun y j => c (z y) (m y j)) (f := fun y t j => flag k i t (m y j))
    (constant_signals a v hm) (in_box v (hn.comp hz)) (he.comp hz)
    (fun j u => (hc u).comp hz (hm j)) (fun j => mark k i (hm j))

theorem idle_rows (a : (w:ℝ) = s.d.e) (he : Primrec e) (hn : Primrec n) :
    Primrec (fun x => (RoofObservation.inactive l js k w v i (e x) (n x)).collect
      (fun r => [(labels l (e x) axes ink).row r])) :=
  motion l js v i axes ink (selects js (fun _ => false))
    (m := fun _ _ => 0) (c := fun _ _ _ => false) (f := fun _ _ _ => false)
    (zero_signals a v) (in_box v hn).neg he (fun _ _ => .const _) (fun _ => Primrec.const _)

theorem template_rows (k : J → ℕ) (w : ℚ) (late : Bool) (u : Probe J → Bool)
    (m d : Probe J → ℕ) (c : Probe J → V → Bool) (he : Primrec e) :
    Primrec (fun x => (activeRows l js k w v i (e x) late u m d c).collect
      (fun r => [(labels l (e x) axes ink).row r])) := by
  simp only [activeRows,Sweep.collect_map]
  apply fixed
  rintro ⟨ans,h⟩
  exact one (changed l axes ink ans i h (c := fun _ => c)
    (f := fun _ _ _ => false) he (fun _ _ => .const _) (fun _ => Primrec.const _))

end TracePR
#print axioms TracePR.moving_middle
#print axioms TracePR.idle_rows
#print axioms TracePR.template_rows

/-! # The ordered list for an arbitrary fixed moving board -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice FullImage
open scoped Classical
open Stencil FieldProgram ExteriorGeometry FaceProgram FiniteBoard RelayBoard
open RoofObservation
namespace TracePR
variable {J T X : Type} [DecidableEq J] [DecidableEq T] [Primcodable X]
variable {k : J → ℕ} {q : ℕ} {s : Size (axis q k)} {w : ℚ}

theorem moving (l : List Six) (js : List J) (v : Candidate) (i : Option J)
    (edge : J → T → T → Bool) (axes : Catalogue J) (c : Catalogue T)
    (bad : T → Bool) (K : ℕ) (a : (w:ℝ) = s.d.e) {e n : X → ℕ} {z : X → ℕ → Shade T}
    (he : Primrec e) (hn : Primrec n) (hz : ∀ u, PrimrecPred (fun a : X × ℕ => z a.1 a.2 = u)) :
    Primrec (fun x => (numbering l (e x) axes c).pack
      (canvas l js q k w v i (e x) (n x) K edge c bad (z x))) := by
  unfold Catalogue.pack
  refine Primrec.pair (label_count l axes.option (alphabet c) he) ?_
  simp only [Sweep.list_collect,Sweep.collect_map,canvas,printedOutside,stageOne,stageTwo,Sweep.collect_union,
    Sweep.collect_bind]
  refine Primrec.list_append.comp
    (moving_middle l (options js) v i axes.option (alphabet c) a
      (c := fun x n u => decide (z x n = u)) he hn (fun u => (hz u).decide)) ?_
  refine Primrec.list_append.comp (idle_rows l (options js) v i axes.option
    (alphabet c) a he hn) ?_
  apply Primrec.list_append.comp
  · apply fixed
    intro seed
    exact template_rows l (options js) v i axes.option (alphabet c) (axis q k) w false
      seed.use (padded seed.use seed.initial) (padded seed.use seed.step)
      (maskB seed.use (palette seed)) he
  apply fixed
  intro seed
  exact template_rows l (options js) v i axes.option (alphabet c) (axis q k) w true
    seed.use (padded seed.use seed.initial) (padded seed.use seed.step)
    (maskB seed.use (palette seed)) he

end TracePR
#print axioms TracePR.moving

/-! # Primitive recursive production of both literal tables -/
open Stencil FiniteBoard PrefixMachine
namespace EvenCompiler

theorem output_pr (l : List Six) (v : Candidate) : Primrec (output l v) :=
  TracePR.moving l axes v (some row) Tile.neighbor (Catalogue.fromList axes all_axes)
    tiles EvenTail.flag (q^2) (s := size) (w := width) rfl Primrec.id
    ExactCompiler.radius_pr ExactCompiler.background_pr

attribute [local irreducible] Stencil.vectors ExactCompiler.calibrated bound

theorem assemble_pr (l : List Six) : Primrec (assemble l) :=
  let v := ExactCompiler.calibrated l
  (output_pr l v).comp (ExactCompiler.row_pr (bound l v))

theorem generate_pr : Primrec generate := assemble_pr vectors

end EvenCompiler

namespace UnionCompiler

theorem generate_pr : Primrec generate := EvenCompiler.generate_pr.comp ColumnPath.program_pr

end UnionCompiler
#print axioms EvenCompiler.generate_pr
#print axioms UnionCompiler.generate_pr

