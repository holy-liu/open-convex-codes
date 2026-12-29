import RelayInsert
import PaletteOps

/-! # Oracle information is preserved by all finite insertions -/
open GridCode.Board RealizationDegrees PositiveInfo
open scoped Classical
noncomputable section
namespace RelayBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {A : ℕ → Prop}

theorem divides (c : ℕ) : PrimrecPred (fun n : ℕ => c ∣ n) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const c)) (Primrec.const 0)

theorem band_prim (q d : ℕ) : PrimrecPred (band q d) :=
  (divides (q^d)).and (divides (q^(d+1))).not

theorem hit_prim (c : ℕ) : PrimrecPred (hit c) :=
  (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).and (divides c)

theorem detect {P : ℕ → Prop} (a : PrimrecPred P) : Palette A P :=
  Palette.event (Pos.prim a) (Pos.prim a.not)

theorem Sheet.finite_paint (s : Sheet k r) {M : ℕ} (b : s.bounded M) :
    Palette A s.paint := by
  apply (Palette.const A none).finite_change (Finset.range (M+1))
  intro n hn
  exact (b n (by simp at hn; omega)).symm

theorem Sheet.visible [Finite T] (s : Sheet k r) (p : Palette A s.paint) (q : ℕ) :
    Palette A (s.draw q) := by
  have eq (a : ℕ) : Palette A (fun n => n = a) :=
    detect (Primrec.eq.comp Primrec.id (Primrec.const a))
  have z (d : ℕ) : Palette A (band q d) := detect (band_prim q d)
  have g (d : ℕ) : Palette A (fun n => s.signal (n/d)) :=
    (p.pre (Primrec.nat_div.comp Primrec.id (Primrec.const d))).map
      (fun v => s.roof ∨ ∃ a, v = some a)
  have u := (eq 1).prod ((eq q).prod (eq (q*q)))
  have w := (z 0).prod ((z 1).prod ((z 2).prod (z 3)))
  have v := (g q).prod ((g (q*q)).prod p)
  exact ((u.prod w).prod v).map
    (fun ⟨⟨⟨a,b,c⟩,d,e,f,i⟩,x,y,t⟩ =>
      Cell.mk a b c (d ∧ s.bottom) (e ∧ x) (f ∧ y) (i ∧ s.roof) (if d then t else none))

theorem Extension.visible [Finite T] {h : Separate q k} {L V : Layout q k r}
    (a : Extension h L V) (p : Palette A (L.run h).val) : Palette A (V.run h).val := by
  induction a with
  | refl => exact p
  | @put W s c M _ e b hc co ih =>
    have pa : Palette A (s.expand e c).paint :=
      (s.expand e c).finite_paint (s.expanded e b c)
    apply (Palette.select (hit_prim c) ((s.expand e c).visible pa q) ih).congr
    intro n
    by_cases y : hit c n <;> simp only [Layout.run, Layout.put, y, if_true, if_false]

theorem main_visible [Finite T] (h : Separate q k) {a : Run k r}
    (p : Palette A a.val) : Palette A ((main q a).run h).val :=
  (live a).visible (p.map some) q

theorem project_visible [Finite T] {v : PartialRun (axis q k) (rules r)} (t : T)
    (p : Palette A v.val) : Palette A (project v t).val := p.map (decode t)

end RelayBoard
end

#print axioms RelayBoard.Extension.visible
#print axioms RelayBoard.main_visible
#print axioms RelayBoard.project_visible

