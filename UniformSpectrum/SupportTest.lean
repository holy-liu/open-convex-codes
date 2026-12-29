import DenseSamples
import FiniteElim

/-! # Deciding a support certificate over rational approximations -/
open RealInnerProductSpace QuantCover.Lattice RatTest CEBalls RealDec
open scoped Classical
noncomputable section
namespace SampleAccess

abbrev Loc := ℕ × Vertex
abbrev Token := ℕ × Loc × ℕ
abbrev Trial := B × ℕ × List Token

def loc (d : ℕ) (a : Loc) := point d a.1 a.2
def center (d : ℕ) (b : B) := point d b.1 b.2.1
def radius (b : B) := rad b.2.2

def tests (d : ℕ) (v : Trial) : Prop :=
  ∀ u : Space d, ‖u‖ = 1 → ∃ t ∈ v.2.2,
    radius v.1 + rad v.2.1 < ⟪u,loc d t.2.1 - center d v.1⟫

variable {D Ω α : Type} [Primcodable D] [Primcodable α] (M : RingData D Ω) {d : ℕ}

theorem axis_val {v : α → Loc} (p : Primrec v) (i : Fin d) :
    V M (fun a _ => loc d (v a) i) := by
  have e := (getD_pr (0,0)).comp (Primrec.snd.comp p) (Primrec.const i.val)
  have t := V.rad M (Primrec.fst.comp p)
  exact ((V.nat M (Primrec.fst.comp e)).mul t).sub ((V.nat M (Primrec.snd.comp e)).mul t)

def vec (y : Fin d → ℝ) : Space d := WithLp.toLp 2 y

theorem unit_test (z : Fin d → D) :
    Q M (fun _ : α => fun w => ‖vec (fun i => M.ev w (z i))‖ = 1) := by
  have t (i : Fin d) := V.var (α := α) M (z i)
  apply ((V.sum (fun i => (t i).mul (t i))).eq (V.one M)).congr
  intro _ w
  let u := vec (fun i => M.ev w (z i))
  have e : (∑ i, M.ev w (z i)*M.ev w (z i)) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [u,vec,sq]
  change _ ↔ ‖u‖ = 1
  rw [e]
  constructor
  · intro h
    nlinarith [norm_nonneg u]
  intro h
  rw [h,one_pow]

theorem support_val (z : Fin d → D) {x y : α → Loc} (h : Primrec x) (p : Primrec y) :
    V M (fun a w => ⟪vec (fun i => M.ev w (z i)), loc d (x a) - loc d (y a)⟫) := by
  have t (i : Fin d) := (V.var M (z i)).mul ((axis_val M h i).sub (axis_val M p i))
  apply (V.sum t).congr
  intro a w
  simp [PiLp.inner_apply,vec,mul_comm]

theorem tests_pr (d : ℕ) : PrimrecPred (tests d) := by
  let P := fun v : Trial => fun u : Space d => ‖u‖ = 1 → ∃ t ∈ v.2.2,
    radius v.1 + rad v.2.1 < ⟪u,loc d t.2.1 - center d v.1⟫
  have r : PrimrecPred (fun a => ∀ u, P a (vec u)) := by
    apply finite_test
    intro D Ω inst N z
    have a := Primrec.fst (α := Trial) (β := Token)
    have b := Primrec.snd (α := Trial) (β := Token)
    have l := Primrec.fst.comp a
    have k := Primrec.snd.comp a
    have s := Primrec.snd.comp l
    have left := (V.rad N (Primrec.snd.comp s)).add (V.rad N (Primrec.fst.comp k))
    have right := support_val N z (Primrec.fst.comp (Primrec.snd.comp b))
      ((Primrec.fst.comp l).pair (Primrec.fst.comp s))
    have sub := Q.allList (Primrec.snd.comp (Primrec.snd (α := B) (β := ℕ × List Token)))
      (left.lt right).not
    apply ((unit_test N z).imp sub.not).congr
    intro x w
    simp [P,loc,center,radius]
  apply r.of_eq
  intro v
  exact ⟨fun h u => h (fun i => u i),fun h u => h (vec u)⟩

#print axioms tests_pr
end SampleAccess
end
