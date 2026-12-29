import FastNames
import OrbitRead

/-! # From coordinate names to the prescribed common-denominator vector names -/
open RatTest QuantCover.Lattice CEBalls
open scoped Classical
noncomputable section
namespace RealDec
variable {m : ℕ}

theorem axis_pr (i : ℕ) : PrimrecPred (fun z : (ℕ × Vertex) × RQ × ℕ =>
    dist (axisQ z.1.1 z.1.2 i) (valQ z.2.1) < rad z.2.2) := by
  have p := Primrec.fst (α := ℕ × Vertex) (β := RQ × ℕ)
  have q := Primrec.snd (α := ℕ × Vertex) (β := RQ × ℕ)
  have d := (getD_pr (0,0)).comp (Primrec.snd.comp p) (Primrec.const i)
  have t := V.rad ground (Primrec.fst.comp p)
  have x := ((V.nat ground (Primrec.fst.comp d)).mul t).sub
    ((V.nat ground (Primrec.snd.comp d)).mul t)
  exact (x.ball (V.rat ground (Primrec.fst.comp q)) (V.rad ground (Primrec.snd.comp q))).closed

theorem sum_error (x y : Space m) (δ : ℝ) (e : ∀ i, dist (x i) (y i) ≤ δ) :
    dist x y ≤ (m:ℝ)*δ := by
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  rw [dist_eq_norm,← B.sum_repr (x-y)]
  apply (norm_sum_le _ _).trans
  have h (i : Fin m) : ‖B.repr (x-y) i • B i‖ ≤ δ := by
    rw [norm_smul,B.orthonormal.norm_eq_one,mul_one]
    simpa [B,dist_eq_norm] using e i
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (by simp)

def signs (a : ℤ) := (a.toNat,(-a).toNat)

theorem signs_diff (a : ℤ) : ((signs a).1:ℝ) - (signs a).2 = a := by
  have e : (a.toNat:ℤ)-(-a).toNat = a := by omega
  unfold signs
  exact_mod_cast e

theorem approximate (u : Fin m → ℝ) (k : ℕ) :
    ∃ v : Vertex, ∀ i : Fin m, dist (axisQ k v i.val) (u i) < rad k := by
  let a := fun i => ⌊u i * ((k:ℝ)+1)⌋
  let v := List.ofFn (fun i => signs (a i))
  refine ⟨v,fun i => ?_⟩
  have hi : i.val < v.length := by simp [v]
  have h : v.getD i.val (0,0) = signs (a i) := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [v]
  have eq : axisQ k v i.val = (a i:ℝ) / ((k:ℝ)+1) := by
    rw [axisQ,h,scaleQ,scaleQ,← sub_mul,signs_diff,mul_one_div]
  have b : 0 < (k:ℝ)+1 := by positivity
  have l : (a i:ℝ) ≤ u i * ((k:ℝ)+1) := Int.floor_le _
  have r : u i * ((k:ℝ)+1) < (a i:ℝ) + 1 := Int.lt_floor_add_one _
  rw [eq,Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg,rad,sub_div' b.ne',
      div_lt_div_iff_of_pos_right b]
    linarith
  exact lt_of_le_of_lt (sub_nonpos.mpr ((div_le_iff₀ b).mpr l)) (rad_pos _)

def precision (m n : ℕ) := 2*m*(n+1)

theorem precision_pr (m : ℕ) : Primrec (precision m) :=
  Primrec.nat_mul.comp (Primrec.const (2*m)) (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

theorem precision_bound (m n : ℕ) : (m:ℝ)*(rad (precision m n) + rad (precision m n)) ≤ rad n := by
  unfold rad precision
  push_cast
  field_simp
  linarith

theorem vector_names (x : ℕ → Space m) (h : ∀ i, Fast (fun j => x j i)) :
    OrbitRead.computablePoints x := by
  choose t c e using h
  let k := fun z : ℕ × ℕ => precision m z.2
  have ck : Computable k := (precision_pr m).to_comp.comp Computable.snd
  let ok := fun z : ℕ × ℕ => fun v : Vertex =>
    ∀ i : Fin m, dist (axisQ (k z) v i.val) (valQ (t i (z.1,k z))) < rad (k z)
  have decideOK : ComputablePred (fun p : (ℕ × ℕ) × Vertex => ok p.1 p.2) := by
    have a := Computable.fst (α := ℕ × ℕ) (β := Vertex)
    have n := ck.comp a
    have test (i : Fin m) := cpComp (axis_pr i.val).computablePred
      ((n.pair Computable.snd).pair (((c i).comp ((Computable.fst.comp a).pair n)).pair n))
    exact cpAll test
  have existsOK (z : ℕ × ℕ) : ∃ v, ok z v :=
    approximate (fun i => valQ (t i (z.1,k z))) _
  obtain ⟨v,hv,b⟩ := search ok decideOK existsOK
  refine ⟨_,ck.pair hv,?_⟩
  intro j n
  change dist (RatTest.point m (k (j,n)) (v (j,n))) (x j) ≤ rad n
  refine (sum_error _ _ _ ?_).trans (precision_bound m n)
  intro i
  apply (dist_triangle _ (valQ (t i (j,k (j,n)))) _).trans
  exact add_le_add (b (j,n) i).le (e i j (k (j,n))).le

#print axioms vector_names
end RealDec
end
