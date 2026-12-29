import SquareTests
import SquareRepair
import SquareDecode
import PaletteOps

/-! # Computing repaired records from the selected solution

Indices of the protected columns and the finite old tables can depend
on a realization. No infinite old table is needed by the new one.
-/
open RealizationDegrees
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace System
variable (Q : System) {m : ℕ}

variable {A : ℕ → Prop} {X : Shares} {H : Edges}

def Visible (A : ℕ → Prop) (X : Shares) := ∀ i, Palette A (fun n => X n i)
def Accessible (A : ℕ → Prop) (H : Edges) := ∀ i j, Palette A (fun n => H n i j)

theorem read_visible {C : ℕ → Record} (h : Palette A C) : Visible A (readX C) := by
  intro i
  exact (h.pre (addr_pr Primrec.id (Primrec.const i) (Primrec.const 0))).map Record.raw

theorem Visible.total (h : Visible A X) (m : ℕ) : Palette A (System.total m X) := by
  induction m with
  | zero => exact (Palette.const A (0:F)).congr (fun n => by simp [System.total])
  | succ m ih =>
    exact (ih.map₂ (h m) (· + ·)).congr (fun n => by simp only [System.total,sum_range_succ])

theorem Accessible.accum (h : Accessible A H) (t l : ℕ) :
    Palette A (fun e => System.accum H e t l) := by
  induction l with
  | zero => simpa [System.accum] using Palette.const A (0:F)
  | succ l ih =>
    exact (ih.map₂ ((h t l).map₂ (h l t) (· - ·)) (· + ·)).congr
      (fun e => by simp only [System.accum,sum_range_succ,flow])

theorem bit_palette (A : ℕ → Prop) : Palette A Q.bit :=
  Palette.select (Primrec.eq.comp Q.pc (Primrec.const 0))
    (Palette.const A (0:F)) (Palette.const A (1:F))

theorem weight_palette (h : Visible A X) (m t : ℕ) : Palette A (fun e => Q.weight m X e t) :=
  ((((h (t%m)).pre Q.pa).prod ((h (t/m)).pre Q.pb)).prod
    ((((h (t%m)).pre Q.pu).prod ((h (t%m)).pre Q.pv)).prod (Q.bit_palette A))).map
    (fun a => piece (t%m) (t/m) a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2)

theorem visible_trim (A : ℕ → Prop) (S : Finset ℕ) (X : Shares) : Visible A (trim S X) := by
  intro i
  exact (Palette.const A (0:F)).finite_change S fun n h => by simp [trim,h]

theorem accessible_trim (A : ℕ → Prop) (S : Finset ℕ) (H : Edges) : Accessible A (trim S H) := by
  intro i j
  exact (Palette.const A (0:F)).finite_change S fun n h => by simp [trim,h]

theorem adjusted_visible {x : Vector} (p : Palette A x) (m r : ℕ) (E : Finset ℕ) (X : Shares) :
    Visible A (Q.adjusted m r E x X) := by
  have v := visible_trim A (Q.retained E) X
  intro i
  exact (v i).map₂ (p.map₂ (v.total m) (· - ·)) (fun y z => y + if i = r then z else 0)

theorem corrected_access (h : Visible A X) (t : Accessible A H) (m r : ℕ) :
    Accessible A (Q.correct m r X H) := by
  intro i j
  exact (t i j).map₂ ((Q.weight_palette h m i).map₂ (t.accum i (m*m)) (· - ·))
    (fun y z => y + if j = r then z else 0)

theorem record_palette (h : Visible A X) (k : Accessible A H) (m t l : ℕ) :
    Palette A (fun e => Q.record m X H e t l) := by
  have a := ((h (t%m)).pre Q.pa).prod ((h (t/m)).pre Q.pb)
  have b := ((h (t%m)).pre Q.pu).prod ((h (t%m)).pre Q.pv)
  have c := (k t l).prod (k l t)
  have d := (k.accum t l).prod (k.accum t (l+1))
  exact ((h t).prod ((a.prod b).prod (c.prod d))).map
    (fun w => if t < m*m ∧ l ≤ m*m then
      (⟨w.1,w.2.1.1.1,w.2.1.1.2,w.2.1.2.1,w.2.1.2.2,
        if l < m*m then w.2.2.1.1 else 0,if l < m*m then w.2.2.1.2 else 0,
        w.2.2.2.1,if l < m*m then w.2.2.2.2 else 0⟩ : Record)
      else ⟨0,0,0,0,0,0,0,0,0⟩)

theorem render_palette (h : Visible A X) (k : Accessible A H) (m : ℕ) :
    Palette A (Q.render m X H) := by
  let z : Record := ⟨0,0,0,0,0,0,0,0,0⟩
  have u (t l : ℕ) := (Q.record_palette h k m t l).pre (Primrec.fst.comp index_pr)
  have t := Primrec.fst.comp (Primrec.snd.comp index_pr)
  have l := Primrec.snd.comp (Primrec.snd.comp index_pr)
  have g (i : ℕ) := Palette.confined (m := m*m+1)
    (V := fun j n => Q.record m X H (index n).1 i j) (u i) l z
  apply (Palette.confined (m := m*m) (V := fun i n => if (index n).2.2 < m*m+1 then
    Q.record m X H (index n).1 i (index n).2.2 else z) g t z).congr
  intro n
  by_cases a : (index n).2.1 < m*m
  · by_cases b : (index n).2.2 ≤ m*m
    · rw [if_pos a,if_pos (show (index n).2.2 < m*m+1 from Nat.lt_succ_of_le b)]
      rfl
    simp [a,b,render,record,z]
  simp [a,render,record,z]

def Ideal (m : ℕ) (C : ℕ → Record) :=
  ∃ X H, Q.Balanced m X H ∧ C = Q.render m X H

theorem ideal_valid (p : 0 < m) {C : ℕ → Record} (v : Q.Ideal m C) : Q.Valid m C := by
  obtain ⟨X,H,h,rfl⟩ := v
  exact Q.valid p h

theorem ideal_exists (p : 0 < m) {x : Vector} (h : Q.Solves x) :
    ∃ C, Q.Ideal m C := by
  exact ⟨_,_,_,Q.repair p ∅ 0 0 h,rfl⟩

theorem flexible {C : ℕ → Record} (v : Q.Ideal m C) (S : Finset ℕ) (b : 3*S.card < m)
    {x : Vector} (h : Q.Solves x) (a : Palette A x) :
    ∃ D, Q.Ideal m D ∧ Palette A D ∧ ∀ n ∈ S, D n = C n := by
  obtain ⟨X,H,u,rfl⟩ := v
  obtain ⟨r,p,t⟩ := spare S b
  let E := S.image (fun n => (index n).1)
  have c := Q.adjusted_visible a m r E X
  have d := Q.corrected_access c (accessible_trim A E H) m (hub m r)
  refine ⟨_,⟨_,_,Q.repair p E X H h,rfl⟩,Q.render_palette c d _,?_⟩
  intro n hn
  obtain ⟨i,j,l⟩ := t n hn
  exact Q.record_eq p u (mem_image_of_mem _ hn) j l i _

#print axioms render_palette
#print axioms flexible
end System
end PathCodes
end
