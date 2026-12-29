import Observations
import FiniteElim

/-! # Testing all systems of four real linear forms in a fixed dimension -/
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns
open scoped Classical
noncomputable section
namespace RealDec
variable {m : ℕ}

abbrev Coeff (m : ℕ) := Option (Fin m)
abbrev Idx (m : ℕ) := Fin 4 × Coeff m

/-- The extra coordinate is the homogeneous coordinate. -/
def form (c : Coeff m → ℝ) : Dual (Vect m) where
  toFun x := x.2 * c none + ∑ i, x.1 i * c (some i)
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]; abel
  map_smul' t x := by simp [mul_assoc,mul_add,Finset.mul_sum]

def make (c : Idx m → ℝ) : Forms (Vect m) :=
  ((form (fun j => c (0,j))).toContinuousLinearMap,
   (form (fun j => c (1,j))).toContinuousLinearMap,
   (form (fun j => c (2,j))).toContinuousLinearMap,
   (form (fun j => c (3,j))).toContinuousLinearMap)

def readForm (f : Vect m →L[ℝ] ℝ) : Coeff m → ℝ
  | none => f (0,1)
  | some i => f (EuclideanSpace.single i 1,0)

theorem rebuild (f : Vect m →L[ℝ] ℝ) :
    (form (readForm f)).toContinuousLinearMap = f := by
  apply ContinuousLinearMap.ext
  intro p
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  have h : f (p.1,0) = ∑ i, p.1 i * f (EuclideanSpace.single i 1,0) := by
    let t : QuantCover.Lattice.Space m →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ _ _)
    change t p.1 = _
    conv_lhs => rw [← B.sum_repr p.1,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    simp [B,t,EuclideanSpace.basisFun_apply]
  have g : p = p.2 • ((0,1) : Vect m) + (p.1,0) := by ext <;> simp
  conv_rhs => rw [g,map_add,map_smul,smul_eq_mul,h]
  rfl

theorem make_onto : Function.Surjective (make (m := m)) := by
  rintro ⟨a,b,c,d⟩
  refine ⟨fun t => ![readForm a,readForm b,readForm c,readForm d] t.1 t.2,?_⟩
  exact Prod.ext (rebuild a) (Prod.ext (rebuild b) (Prod.ext (rebuild c) (rebuild d)))

variable {D Ω α : Type} [Primcodable D] [Primcodable α] (M : RingData D Ω)

theorem form_val (z : Coeff m → D) {f : α → VecQ m} (h : Primrec f) :
    V M (fun a w => form (fun i => M.ev w (z i)) (realize (f a))) := by
  have t (i : Fin m) := (V.rat M (vec_pr h i)).mul (V.var M (z (some i)))
  exact ((V.rat M (Primrec.snd.comp h)).mul (V.var M (z none))).add (V.sum t)

theorem row_val (k : Key) (z : Idx m → D) {f : α → VecQ m} (h : Primrec f) :
    V M (fun a w => row k (make (fun i => M.ev w (z i))) (realize (f a))) := by
  have t (i : Fin 4) := form_val M (fun j => z (i,j)) h
  cases k
  · exact t 3
  · exact t 0
  · exact t 1
  · exact t 2
  · exact (t 0).add (t 3)
  · exact (t 1).add (t 3)
  exact (t 2).add (t 3)

/-- The last natural number records the stage certifying the sample.
It has no role in the inequality itself. -/
def condition (o : Evidence) (q : Forms (Vect m)) : Prop :=
  RigidRead.pass o.1.2 (row (key o.1.1) q (sampleVec m o.2.1))

theorem condition_test (z : Idx m → D) :
    Q M (fun o w => condition o (make (fun i => M.ev w (z i)))) := by
  have t := Primrec.snd (α := Tag) (β := ℕ × ℕ)
  have v (i : Fin 7) := row_val M (key i) z
    ((parseN_pr (A := VecQ m)).comp (Primrec.fst.comp t))
  have aux (b : Tag) : Q M (fun o : Evidence => fun w =>
      RigidRead.pass b.2 (row (key b.1) (make (fun i => M.ev w (z i))) (sampleVec m o.2.1))) := by
    obtain ⟨k,_|_⟩ := b
    · exact (v k).le (V.zero M)
    exact (V.zero M).le (v k)
  exact Q.select Primrec.fst aux

abbrev Bound := List Evidence × ℕ × RQ

def tight (p x : Vect m) (k : Key) (v : Bound) : Prop := ∀ q : Forms (Vect m),
  row .w q p = 1 → (∀ o ∈ v.1, condition o q) →
    dist (valQ v.2.2) (row k q x) < CEBalls.rad v.2.1

theorem tight_pr (p x : VecQ m) (k : Key) : PrimrecPred (tight (realize p) (realize x) k) := by
  let P := fun v : Bound => fun q : Forms (Vect m) =>
    row .w q (realize p) = 1 → (∀ o ∈ v.1, condition o q) →
      dist (valQ v.2.2) (row k q (realize x)) < CEBalls.rad v.2.1
  have pr : PrimrecPred (fun v => ∀ y, P v (make y)) := by
    apply finite_test
    intro D Ω inst N z
    have a := row_val N .w z (Primrec.const (α := Bound) p)
    have b := row_val N k z (Primrec.const (α := Bound) x)
    have c := (condition_test N z).pre (Primrec.snd (α := Bound))
    have u := Q.allList (Primrec.fst (α := List Evidence) (β := ℕ × RQ)) c
    have t := Primrec.snd (α := List Evidence) (β := ℕ × RQ)
    have d := (V.rat N (Primrec.snd.comp t)).ball b (V.rad N (Primrec.fst.comp t))
    exact (a.eq (V.one N)).imp (u.imp d)
  apply pr.of_eq
  intro v
  constructor
  · intro h q
    obtain ⟨y,rfl⟩ := make_onto q
    exact h y
  exact fun h y => h (make y)

#print axioms tight_pr
end RealDec
end
