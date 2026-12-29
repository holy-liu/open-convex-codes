import PaletteOps
import BinaryBranch

/-! # Binary paths and decidable membership in their finite prefixes -/
open PositiveInfo RealDec RealizationDegrees
open scoped Classical
noncomputable section
namespace PathCodes
open Finset

abbrev Node := List Bool

def initial (g : ℕ → Bool) (n : ℕ) := history (fun L => g L.length) n
def Path (P : Node → Prop) (g : ℕ → Bool) := ∀ n, P (initial g n)
def HasPath (A : ℕ → Prop) (P : Node → Prop) := ∃ g, Path P g ∧ Palette A g

@[simp] theorem initial_length (g : ℕ → Bool) (n : ℕ) :
    (initial g n).length = n := history_length _ _

theorem initial_succ (g : ℕ → Bool) (n : ℕ) :
    initial g (n+1) = initial g n ++ [g n] := by
  simp [initial,history]

theorem history_initial (f : Node → Bool) (n : ℕ) :
    initial (fun i => f (history f i)) n = history f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initial_succ,ih]; rfl

def Follows (g : ℕ → Bool) (L : Node) := L = initial g L.length

theorem follows_iff (g : ℕ → Bool) (L : Node) : Follows g L ↔
    ∀ i ∈ List.range L.length, g i = L.getD i false := by
  have h : Follows g L ↔ Legal (fun L => g L.length) L :=
    ⟨fun v => by
        have z : Legal (fun L => g L.length) (initial g L.length) := history_valid _ _
        rwa [← show L = initial g L.length from v] at z,
      fun v => history_eq v rfl⟩
  rw [h]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp only [List.length_take,min_eq_left (List.mem_range.mp hi).le]

theorem follows_child (g : ℕ → Bool) (L : Node) (b : Bool) :
    Follows g (L++[b]) ↔ Follows g L ∧ b = g L.length := by
  unfold Follows
  simp only [List.length_append,List.length_cons,List.length_nil,initial_succ]
  exact ⟨fun h => ⟨List.append_inj_left h (by simp),by
      simpa using List.append_inj_right h (by simp)⟩,
    fun ⟨h,v⟩ => congrArg₂ List.append h (congrArg (fun t => [t]) v)⟩

theorem graph {A : ℕ → Prop} {g : ℕ → Bool} (h : Palette A g) :
    Pos A (fun z : ℕ × Bool => g z.1 = z.2) :=
  Pos.select (fun b => (h b).pre (Primrec.fst (β := Bool))) Primrec.snd

theorem follows_pos {A : ℕ → Prop} {g : ℕ → Bool} (h : Palette A g) :
    Pos A (Follows g) ∧ Pos A (fun L => ¬Follows g L) := by
  have v := Primrec.snd (α := Node) (β := ℕ)
  have q := Primrec.list_length.comp (Primrec.fst (α := Node) (β := ℕ))
  have e := (Primrec.list_getD false).comp (Primrec.fst (α := Node) (β := ℕ)) Primrec.snd
  have a := (graph h).pre (v.pair e)
  have b := (graph h).pre (v.pair (Primrec.not.comp e))
  constructor
  · exact (Pos.all_list (Primrec.list_range.comp Primrec.list_length) a).congr
      fun _ => (follows_iff _ _).symm
  apply ((Pos.prim (Primrec.nat_lt.comp v q)).and b).ex.congr
  intro L
  simp [follows_iff,Bool.eq_not_iff]

#print axioms follows_pos
end PathCodes
end
