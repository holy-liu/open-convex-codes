import BaireTree
import BarrierLimit

/-! # Splitting at every level while refuting a prescribed test

The next free digit codes a choice of child. The following digit
diagonalizes against a computable function. A finite extension
then blocks one candidate program for the target.
-/
open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

abbrev Step := ℕ → Seq → ℕ → Seq
abbrev State := ℕ × Seq

def acc (t : Step) (u : Seq) :=
  u.foldl (fun (a : State) i => (a.1+1,t a.1 a.2 i)) (0,[])

def stem (t : Step) (u : Seq) := (acc t u).2

theorem level (t : Step) (u : Seq) : (acc t u).1 = u.length := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u i h =>
    unfold acc at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,h]

@[simp] theorem empty (t : Step) : stem t [] = [] := rfl

theorem stem_snoc (t : Step) (u : Seq) (i : ℕ) :
    stem t (u ++ [i]) = t u.length (stem t u) i := by
  have k := level t u
  unfold stem acc at *
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,k]

def add (u : Seq) (i b : ℕ) := u ++ [i,b]

def safeAt (R : Query X → Prop) (x : X) (s : ℕ) : Step := fun e u i =>
  attempt R x e (add u i (diagonalAt e (u.length+1) s)) s

def Avoids (R : Query X → Prop) (x : X) (t : Step) :=
  ∀ e u i, ∃ n, Blocks R x e (add u i (diagonal e (u.length+1))) (t e u i) n

def Approaches (ts : ℕ → Step) (t : Step) :=
  ∀ e u i, ∀ᶠ s in atTop, ts s e u i = t e u i

theorem exists_map [Primcodable X] (a : PrimrecPred R) (p : ExcludesZero R x) :
    ∃ t, Avoids R x t ∧ Approaches (safeAt R x) t := by
  choose t l r using fun e u i => converges a p e (add u i (diagonal e (u.length+1)))
  refine ⟨t,l,fun e u i => ?_⟩
  filter_upwards [diagonal_limit e (u.length+1),r e u i] with s h k
  rwa [safeAt,h]

theorem Approaches.finite {ts : ℕ → Step} {t : Step} (a : Approaches ts t) (u : Seq) :
    ∀ᶠ s in atTop, stem (ts s) u = stem t u := by
  induction u using List.reverseRecOn with
  | nil => exact Eventually.of_forall fun _ => rfl
  | append_singleton u i h =>
    filter_upwards [h,a u.length (stem t u) i] with s b c
    rwa [stem_snoc,stem_snoc,b]

end SplittingMap
end
#print axioms SplittingMap.exists_map
#print axioms SplittingMap.Approaches.finite

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

variable [Primcodable D] [Primcodable X]

theorem step_pr {F : D → X} {S E I : D → ℕ} {U : D → Seq}
    (a : PrimrecPred R) (f : Primrec F) (s : Primrec S) (e : Primrec E)
    (u : Primrec U) (i : Primrec I) :
    Primrec fun z => safeAt R (F z) (S z) (E z) (U z) (I z) := by
  have b := diagonal_pr e (Primrec.succ.comp (Primrec.list_length.comp u)) s
  have v := Primrec.list_append.comp u (Primrec.list_cons.comp i (Primrec.list_cons.comp b (.const [])))
  exact attempt_pr a f e v s

theorem stem_pr {F : D → X} {S : D → ℕ} {U : D → Seq}
    (a : PrimrecPred R) (f : Primrec F) (s : Primrec S) (u : Primrec U) :
    Primrec fun z => stem (safeAt R (F z) (S z)) (U z) := by
  have p := Primrec.fst (α := D) (β := State × ℕ)
  have q := Primrec.snd (α := D) (β := State × ℕ)
  have h := Primrec.fst.comp q
  have e := Primrec.fst.comp h
  have k := step_pr a (f.comp p) (s.comp p) e (Primrec.snd.comp h) (Primrec.snd.comp q)
  have v : Primrec₂ (fun z (w : State × ℕ) =>
      (w.1.1+1,safeAt R (F z) (S z) w.1.1 w.1.2 w.2)) :=
    (Primrec.succ.comp e).pair k
  exact Primrec.snd.comp (Primrec.list_foldl u (Primrec.const ((0,[]) : State)) v)

end SplittingMap
end
#print axioms SplittingMap.stem_pr

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

variable {t : Step} {f Y : Oracle}

def Splits (t : Step) := ∀ u i, stem t u ++ [i] <+: stem t (u ++ [i])

def Tracks (t : Step) (f Y : Oracle) := ∀ n, Along Y (stem t (cut f n))

theorem Avoids.splits (a : Avoids R x t) : Splits t := by
  intro u i
  rw [stem_snoc]
  obtain ⟨n,h⟩ := a u.length (stem t u) i
  exact List.IsPrefix.trans ⟨[diagonal u.length ((stem t u).length+1)],by simp [add]⟩ h.1

theorem Tracks.separation (a : Avoids R x t) (h : Tracks t f Y) :
    ¬Satisfies R x Y ∧ ¬PositiveInfo.Total zero Y := by
  have j (e : ℕ) : Along Y (t e (stem t (cut f e)) (f e)) := by
    simpa only [cut_succ,stem_snoc,length_cut] using h (e+1)
  constructor
  · rintro ⟨e,b⟩
    obtain ⟨n,v⟩ := a e (stem t (cut f e)) (f e)
    exact v.refutes (j e) (b n)
  apply diagonal_escapes
  intro e
  let w := stem t (cut f e)
  obtain ⟨n,v⟩ := a e w (f e)
  have d := (j e).prefix v.1
  refine ⟨w.length+1,?_⟩
  have k := d (w.length+1) (by simp [add])
  simpa [add,List.getD_eq_getElem?_getD,List.getElem?_append_right] using k

theorem Splits.grow (a : Splits t) (u : Seq) (i : ℕ) :
    (stem t u).length < (stem t (u ++ [i])).length := by
  have h := (a u i).length_le
  simpa using h

theorem Splits.length (a : Splits t) (u : Seq) : u.length ≤ (stem t u).length := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u i k => simpa using Nat.succ_le_of_lt (k.trans_lt (a.grow u i))

def imageOf (t : Step) (f : Oracle) := unionOf (fun n => stem t (cut f n))

theorem Splits.tracks (a : Splits t) (f : Oracle) : Tracks t f (imageOf t f) := by
  apply along_union (w := fun n => stem t (cut f n))
  · intro n
    rw [cut_succ]
    exact (List.prefix_append _ _).trans (a _ _)
  intro i
  have v := a.length (cut f (i+1))
  simpa using v

end SplittingMap
end
#print axioms SplittingMap.Tracks.separation
#print axioms SplittingMap.Splits.tracks

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

variable {t : Step} {f Y : Oracle} {u : Seq} {i : ℕ}

theorem along_snoc : Along Y (u ++ [i]) ↔ Along Y u ∧ Y u.length = i := by
  constructor
  · intro a
    refine ⟨a.prefix (List.prefix_append _ _),?_⟩
    simpa [List.getD_eq_getElem?_getD] using a u.length (by simp)
  rintro ⟨a,rfl⟩
  have e : u ++ [Y u.length] = cut Y (u.length+1) := by rw [cut_succ,← a.eq]
  rw [e]
  exact cut_along _ _

theorem Tracks.digit (a : Splits t) (h : Tracks t f Y) (n : ℕ) :
    Y (stem t (cut f n)).length = f n := by
  have k := h (n+1)
  rw [cut_succ] at k
  exact (along_snoc.mp (k.prefix (a _ _))).2

theorem Tracks.address (a : Splits t) (h : Tracks t f Y) {u : Seq}
    (v : Along Y (stem t u)) : Along f u := by
  induction u using List.reverseRecOn with
  | nil => simp [Along]
  | append_singleton u i ih =>
    obtain ⟨b,c⟩ := along_snoc.mp (v.prefix (a u i))
    have d := ih b
    have j := h.digit a u.length
    rw [← d.eq] at j
    exact along_snoc.mpr ⟨d,j.symm.trans c⟩

theorem Tracks.unique (a : Splits t) (h : Tracks t f Y) {g : Oracle}
    (b : Tracks t g Y) : f = g := by
  funext i
  have d := h.address a (b (i+1))
  exact (d i (by simp)).trans (cut_get g 0 (lt_add_one i))

end SplittingMap
end
#print axioms SplittingMap.Tracks.unique

