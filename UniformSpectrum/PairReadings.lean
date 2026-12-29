import PairDecode
import PaletteOps

/-! # Information cost of the pair checks and the two marker rows -/
open GridCode GridCode.Board GridCode.Tape GridCode.Tape.Effective
open Filter EffectiveBoard.Kit
open scoped Classical
noncomputable section
namespace PairBoard.Device
variable {L : Type} {C : Checks L} (u : Device C)
open RealizationDegrees PositiveInfo GridCode.Pen

def spec (s : Size u.k) (S : TestSet) := tailSpec s S u.law 0 u.bad

theorem markers (a : PartialRun u.k u.law) :
    ∀ᶠ t in atTop, u.mark (u.atCell a 0 0 t) ∧ ¬ u.mark (u.atCell a 1 0 t) := by
  apply Eventually.of_forall
  intro t
  induction t with
  | zero =>
    have b := (a.next 0 _ (addr_reach u.k 0)).2.2.1 rfl
    rw [addr_zero,mul_one] at b
    simp only [atCell,index,rootAt,pow_zero,pow_one,one_mul]
    exact ⟨a.init.2.2,b⟩
  | succ t ih =>
    have m e := (u.up a e 0 t).2.2.2.1 rfl
    exact ⟨(m 0).mp ih.1,fun h => ih.2 ((m 1).mpr h)⟩

theorem visible [Finite L] {A : ℕ → Prop} (e : ℕ) {v : ℕ → L} (h : Palette A v) :
    Palette A (u.cells e v) := by
  have probe : Palette A (fun m z => (u.p z).scan (point m)) := by
    intro t
    have z (w : L × L) : Pos A (fun m => (u.p w).scan (point m) = t w) :=
      Pos.prim ((u.p w).fast _ valuation (t w))
    exact (Pos.all z).congr fun _ => funext_iff.symm
  have w := Primrec.eq.comp Primrec.id (power.comp (Primrec.const (factor 0)) (valuation 0))
  have a := w.and (Primrec.nat_le.comp (valuation 0) (Primrec.const e))
  have b := Primrec.eq.comp (valuation 0) (Primrec.const e)
  have c := Primrec.eq.comp (valuation 0) (Primrec.const 0)
  exact probe.prod ((Palette.decides a.computablePred).prod
    ((Palette.decides b.computablePred).prod ((Palette.decides c.computablePred).prod
    ((h.pre (valuation 1)).prod (h.pre (valuation 2))))))

def samples (V : Finset ℕ) :=
  V.image (fun n => point n 1) ∪ V.image (fun n => point n 2)

theorem samples_card (V : Finset ℕ) : (samples V).card ≤ 2*V.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem at_samples (e : ℕ) {V : Finset ℕ} {v w : ℕ → L}
    (h : ∀ i ∈ samples V, w i = v i) :
    ∀ n ∈ V, u.cells e v n = u.cells e w n := by
  intro n t
  have a := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ t))
  have b := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ t))
  simp only [cells,a,b]

#print axioms visible
#print axioms markers
end PairBoard.Device
end
