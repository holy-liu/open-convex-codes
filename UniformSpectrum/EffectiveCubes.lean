import OpenCubes
import CurveNames

/-! # The cube operation preserves effective presentations -/
open Filter Set SampleAccess RealDec
open scoped Classical
noncomputable section
namespace NeuralCode.Cube
variable {d : ℕ} {p : Instance} {U : Fin p.1 → Set (Point d)} {W : Set (Point d)}

theorem rational_coordinate (d : ℕ) (i : Fin d) :
    V ground (fun j : ℕ => fun _ => points d j i) := by
  have h := parseN_pr (A := Loc)
  have t := V.rad ground (Primrec.fst.comp h)
  have r := (Primrec.list_getD (0,0)).comp (Primrec.snd.comp h) (Primrec.const i.val)
  exact ((V.nat ground (Primrec.fst.comp r)).mul t).sub
    ((V.nat ground (Primrec.snd.comp r)).mul t)

theorem zone_test (d b : ℕ) : PrimrecPred (fun j => points d j ∈ zone d b) := by
  have t := V.nat ground (Primrec.const (α := ℕ) b)
  have m := t.add ((V.one ground).add (V.one ground))
  have h := Q.all (fun i => (t.lt (rational_coordinate d i)).and
    ((rational_coordinate d i).lt m))
  apply (Q.closed h).of_eq
  intro j
  apply forall_congr'
  intro i
  norm_num

theorem fast_point (d : ℕ) (i : Fin d) : Fast (fun j => points d j i) := by
  have h := parseN_pr (A := Loc)
  have t := Fast.nat (Primrec.fst.comp h).to_comp
  have r := (Primrec.list_getD (0,0)).comp (Primrec.snd.comp h) (Primrec.const i.val)
  have k := Fast.one.div (t.add Fast.one) (fun _ => by positivity)
  exact ((Fast.nat (Primrec.fst.comp r).to_comp).mul k).sub
    ((Fast.nat (Primrec.snd.comp r).to_comp).mul k)

theorem pull_points (d b n : ℕ) : OrbitRead.computablePoints (fun j => pull b n (points d j)) := by
  apply vector_names
  intro i
  have t (k : ℕ) := (Fast.nat (Computable.const (α := ℕ) k)).add Fast.one
  exact (t n).mul ((fast_point d i).sub (t b))

theorem fit_samples (b n : ℕ) (o : IsOpen W) (c : Convex ℝ W) (e : Samples W) :
    Samples (fit b n W) := by
  apply of_points (open_fit _ _ o)
  obtain ⟨u,r⟩ := make_program (l := 1) (U := fun _ => W)
    (fun _ => o) (fun _ => c) (fun _ => e)
  rw [r 0]
  obtain ⟨g,h,t⟩ := GridCode.Board.Check.approx (OrbitRead.membership (pull_points d b n) u (0 : Fin 1).val)
  have a : PrimrecRel (fun j l => points d j ∈ zone d b ∧ g j l) :=
    ((zone_test d b).comp Primrec.fst).and h
  apply (GridCode.Board.Check.enumerate a).of_eq
  intro j
  exact (exists_and_left).trans (and_congr_right fun _ => (t j).symm)

#print axioms fit_samples
end NeuralCode.Cube
end
