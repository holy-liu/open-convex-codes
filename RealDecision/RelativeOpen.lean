import PositiveField
import RecognitionTypes

/-! # Open sets and universal binary extensions -/
open RealDec CEBalls NeuralCode GridCode.Board
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {α : Type} [Primcodable α] {d : ℕ} {U : Set (Point d)}

def OpenIn (A : ℕ → Prop) (U : Set (Point d)) :=
  ∃ P : Ball → Prop, Pos A P ∧ ∀ x, x ∈ U ↔
    ∃ b, P b ∧ dist x (NeuralCode.center d b) < rad b.2.2

def ModelIn (A : ℕ → Prop) (d : ℕ) (p : Instance) :=
  ∃ V : Fin p.1 → Set (Point d), Realizes p V ∧ ∀ i, OpenIn A (V i)

/-- The ability, from positive information, to supply a total binary
extension on all program-input pairs, in both polarities. -/
def ChoicePower (A : ℕ → Prop) :=
  ∃ P, OrbitRead.Universal P ∧ Pos A P ∧ Pos A (fun i => ¬P i)

def Coordinates (A : ℕ → Prop) (x : α → Point d) :=
  ∀ i, Named A (fun j => x j i)

theorem Named.radial {n : α → ℕ} (h : Primrec n) : Named A (fun j => rad (n j)) :=
  Named.one.div ((Named.nat h).add Named.one) (fun _ => by positivity)

theorem center_names (A : ℕ → Prop) (d : ℕ) :
    Coordinates A (NeuralCode.center d) := by
  intro i
  have a := Primrec.fst (α := ℕ) (β := RatTest.Vertex × ℕ)
  have b := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := RatTest.Vertex × ℕ))
  have t := (Primrec.list_getD (0,0)).comp b (Primrec.const i.val)
  have z := Named.radial (A := A) a
  exact ((Named.nat (Primrec.fst.comp t)).mul z).sub ((Named.nat (Primrec.snd.comp t)).mul z)

theorem sample_names (A : ℕ → Prop) (d : ℕ) :
    Coordinates A (fun n => Drawing.down (sampleVec d n)) := by
  intro i
  have h := parseN_pr (A := VecQ d)
  have a := ground.fdiv_pr.comp (vec_pr h i) (Primrec.snd.comp h)
  apply Named.fast
  apply (Fast.exactQ a.to_comp).congr
  intro n
  change ground.value () (ground.fdiv _ _) =
    (ground.value () ((parseN n : VecQ d).2))⁻¹ * ground.value () ((parseN n : VecQ d).1 i)
  rw [RingData.value_fdiv,div_eq_mul_inv,mul_comm]

theorem Coordinates.dist_square {x y : α → Point d} (h : Coordinates A x) (k : Coordinates A y) :
    Named A (fun j => dist (x j) (y j) ^ 2) := by
  apply (Named.sum fun i => ((h i).sub (k i)).mul ((h i).sub (k i))).congr
  intro j
  simp [EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,← sq]

theorem Coordinates.pre {x : α → Point d} (h : Coordinates A x)
    {β : Type} [Primcodable β] {g : β → α} (c : Primrec g) :
    Coordinates A (fun b => x (g b)) := fun i => (h i).pre c

theorem OpenIn.trace {x : α → Point d} (s : OpenIn A U) (h : Coordinates A x) :
    Pos A (fun j => x j ∈ U) := by
  obtain ⟨P,t,e⟩ := s
  have v := (h.pre (Primrec.fst (β := Ball))).dist_square ((center_names A d).pre Primrec.snd)
  have r := Named.radial (A := A) (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd (α := α) (β := Ball))))
  apply ((t.pre Primrec.snd).and (v.lt (r.mul r))).ex.congr
  intro j
  rw [e]
  apply exists_congr
  intro b
  exact and_congr_right fun _ => by rw [←sq,sq_lt_sq₀ dist_nonneg (rad_pos _).le]

#print axioms OpenIn.trace
end PositiveInfo
end
