import BinaryPaths
import SquareBalance

/-! # Paths as consistent 0–1 values on the binary tree -/
open PositiveInfo RealDec RealizationDegrees
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
variable {A : ℕ → Prop} {P : Node → Prop} {x : Vector}

def idOf (L : Node) := packN L + 1
theorem id_pr : Primrec idOf := Primrec.succ.comp Primrec.encode

def mark (g : ℕ → Bool) (n : ℕ) : F :=
  if n ≠ 0 ∧ Follows g (parseN (n-1)) then 1 else 0

def chain (P : Node → Prop) (x : Vector) :=
  x 0 = 0 ∧ x (idOf []) = 1 ∧
  ∀ L : Node, x (idOf (L++[false])) * x (idOf (L++[true])) = 0 ∧
    x (idOf (L++[false])) + x (idOf (L++[true])) = x (idOf L) ∧
    (¬P L → x (idOf L) = 0)

@[simp] theorem mark_id (g : ℕ → Bool) (L : Node) :
    mark g (idOf L) = if Follows g L then 1 else 0 := by
  simp [mark,idOf,parse_pack]

theorem mark_valid {g : ℕ → Bool} (h : Path P g) : chain P (mark g) := by
  refine ⟨by simp [mark],by simp [Follows,initial,history],fun L => ?_⟩
  by_cases t : Follows g L
  · have u : P L := (show L = initial g L.length from t).symm ▸ h L.length
    cases e : g L.length <;> simp [follows_child,t,e,u]
  simp [follows_child,t]

theorem mark_palette {g : ℕ → Bool} (h : Palette A g) : Palette A (mark g) := by
  obtain ⟨p,q⟩ := follows_pos h
  have a := Primrec.eq.comp Primrec.id (Primrec.const (0:ℕ))
  have b := parseN_pr (A := Node) |>.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have e := (Pos.prim a.not).and (p.pre b)
  have v := ((Pos.prim a).or (q.pre b)).congr
    (Q' := fun i => ¬(i ≠ 0 ∧ Follows g (parseN (i-1)))) (by intro; tauto)
  apply ((Palette.event e v).map (fun z => if z then (1:F) else 0)).congr
  intro i
  by_cases t : Follows g (parseN (i-1)) <;> by_cases z : i = 0 <;> simp [mark,id_eq,t,z]

def chooseChild (x : Vector) (L : Node) := decide (x (idOf (L++[true])) = 1)
def decode (x : Vector) (i : ℕ) := chooseChild x (history (chooseChild x) i)

theorem decode_path (h : chain P x) : Path P (decode x) := by
  have one (n) : x (idOf (history (chooseChild x) n)) = 1 := by
    induction n with
    | zero => exact h.2.1
    | succ n ih =>
      let L := history (chooseChild x) n
      have v := (h.2.2 L).2.1
      change x (idOf L) = 1 at ih
      rw [ih] at v
      change x (idOf (L ++ [chooseChild x L])) = 1
      by_cases t : x (idOf (L ++ [true])) = 1
      · simp [chooseChild,t]
      have z : x (idOf (L++[true])) = 0 := by
        have b : ∀ z : F, z ≠ 1 → z = 0 := by decide
        exact b _ t
      simp [chooseChild,t]
      simpa [z] using v
  intro n
  unfold decode
  rw [history_initial]
  by_contra u
  exact one_ne_zero ((one n).symm.trans ((h.2.2 _).2.2 u))

theorem decode_palette (h : Palette A x) : Palette A (decode x) := by
  have a := id_pr.comp (Primrec.list_append.comp Primrec.id (Primrec.const [true]))
  have v : Pos A (fun z : Node × Bool => chooseChild x z.1 = z.2) := by
    have q i := ((h i).pre (a.comp (Primrec.fst (β := Bool)))).and (Pos.prim
      (Primrec.eq.comp (Primrec.const (decide (i = 1))) Primrec.snd))
    exact (Pos.some q).congr (by intro; simp [chooseChild,idOf])
  intro b
  exact (history_graph v).pre (Primrec.id.pair (Primrec.const b))

#print axioms mark_valid
#print axioms mark_palette
#print axioms decode_path
#print axioms decode_palette
end PathCodes
end
