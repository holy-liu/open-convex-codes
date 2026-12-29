import FaceRenderer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Random access to finite alphabets

An alphabet carries its size and a surjective decoder. In particular
the set of functions is indexed by digits of a number, not by materializing
a list of all possible truth tables.
-/
structure Catalogue (A : Type) where
  count : ℕ
  read : Fin count → A
  onto : Function.Surjective read

namespace Catalogue
variable {A B : Type}

def finite (n : ℕ) : Catalogue (Fin n) := ⟨n,id,Function.surjective_id⟩
def bool : Catalogue Bool := ⟨2,finTwoEquiv,finTwoEquiv.surjective⟩

def fromList (l : List A) (c : ∀ a, a ∈ l) : Catalogue A :=
  ⟨l.length,l.get,fun a => List.mem_iff_get.mp (c a)⟩

def image (g : A → B) (h : Function.Surjective g) (c : Catalogue A) : Catalogue B :=
  ⟨c.count,g ∘ c.read,h.comp c.onto⟩

def times (p : Catalogue A) (q : Catalogue B) : Catalogue (A × B) where
  count := p.count*q.count
  read n :=
    let u := finProdFinEquiv.symm n
    (p.read u.1,q.read u.2)
  onto := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl⟩ := p.onto a
    obtain ⟨j,rfl⟩ := q.onto b
    exact ⟨finProdFinEquiv (i,j),by simp⟩

def plus (p : Catalogue A) (q : Catalogue B) : Catalogue (A ⊕ B) where
  count := p.count+q.count
  read n := Sum.map p.read q.read (finSumFinEquiv.symm n)
  onto := by
    rintro (a|b)
    · obtain ⟨i,rfl⟩ := p.onto a
      exact ⟨finSumFinEquiv (.inl i),by simp⟩
    obtain ⟨j,rfl⟩ := q.onto b
    exact ⟨finSumFinEquiv (.inr j),by simp⟩

def option (p : Catalogue A) : Catalogue (Option A) where
  count := p.count + 1
  read := Fin.cases none (fun i => some (p.read i))
  onto := by
    rintro (_|a)
    · exact ⟨0,rfl⟩
    obtain ⟨i,rfl⟩ := p.onto a
    exact ⟨i.succ,by simp⟩

def index [DecidableEq A] (l : List A) (c : ∀ i, i ∈ l) (i : A) : Fin l.length :=
  ⟨l.idxOf i,List.idxOf_lt_length_iff.mpr (c _)⟩

theorem index_ok [DecidableEq A] (l : List A) (c : ∀ i, i ∈ l) (i : A) :
    l.get (index l c i) = i := List.getElem_idxOf _

def table [DecidableEq A] (l : List A) (c : ∀ i, i ∈ l) (p : Catalogue B) : Catalogue (A → B) where
  count := p.count^l.length
  read n i := p.read (finFunctionFinEquiv.symm n (index l c i))
  onto := by
    intro f
    choose g h using fun i => p.onto (f (l.get i))
    refine ⟨finFunctionFinEquiv g,?_⟩
    funext i
    simp only [Equiv.symm_apply_apply,h,index_ok]

def range (n : ℕ) : Sweep (Fin n) :=
  (Sweep.span 0 n).bind fun i => if h : i < n then .give ⟨i,h⟩ else .nil

theorem mem_range {n : ℕ} (x : Fin n) : x ∈ range n := by
  refine Sweep.mem_bind.mpr ⟨x.val,Sweep.mem_span.mpr (by simp),?_⟩
  rw [dif_pos x.isLt]
  rfl

def enum (p : Catalogue A) := (range p.count).map p.read

theorem full (p : Catalogue A) (x : A) : x ∈ p.enum := by
  obtain ⟨i,rfl⟩ := p.onto x
  exact Sweep.mem_map.mpr ⟨i,mem_range i,rfl⟩

def row (p : Catalogue A) (f : A → Bool) :=
  (((range p.count).keep (fun i => f (p.read i))).map Fin.val).list
def pack (p : Catalogue A) (r : Sweep (A → Bool)) : ℕ × List (List ℕ) :=
  (p.count,(r.map p.row).list)

theorem row_ok (p : Catalogue A) (f : A → Bool) (i : Fin p.count) :
    i.val ∈ p.row f ↔ f (p.read i) = true := by
  simp only [row,Sweep.mem_list,Sweep.mem_map,Sweep.mem_keep,mem_range,true_and,Fin.val_eq_val]
  simp

theorem bounded (p : Catalogue A) (r : Sweep (A → Bool)) {l : List ℕ} (h : l ∈ (p.pack r).2) :
    ∀ i ∈ l, i < (p.pack r).1 := by
  obtain ⟨f,_,rfl⟩ := Sweep.mem_map.mp (Sweep.mem_list.mp h)
  intro i b
  obtain ⟨j,_,rfl⟩ := Sweep.mem_map.mp (Sweep.mem_list.mp b)
  exact j.isLt

end Catalogue
#print axioms Catalogue.table
#print axioms Catalogue.row_ok
#print axioms Catalogue.bounded

/-! # Turning rendered faces into an explicit incidence list -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage
namespace FaceProgram
variable {J T V : Type} {l : List Six} {e : ℕ}

open Catalogue in
def labels (l : List Six) (e : ℕ) (axes : Catalogue J) (ink : Catalogue V) :
    Catalogue (Tag J V l e) :=
  let tests := fromList l.attach (List.mem_attach l)
  let shift := fromList shifts shifts_all
  let names := (bool.plus axes.option).plus (ink.times (axes.times bool).option)
  let main := ((tests.times bool).plus (names.times shift)).option
  main.plus ((finite (e+1)).times (bool.option.times shift))

namespace Renders
variable {f : V → T} {r : Sweep (Pixel J V l e)} {W : Set (Joint J T (tests l) e)}
    (h : Renders f r W) (p : Catalogue (Tag J V l e))

include h in
theorem rows (empty : ∃ w ∈ W, ∀ a, ¬lit w a) :
    ∀ L ∈ [] :: (p.pack r).2, ∃ w ∈ W, ∀ i : Fin p.count,
      i.val ∈ L ↔ lit w (decode f (p.read i)) := by
  intro L g
  rcases List.mem_cons.mp g with rfl|b
  · obtain ⟨w,y,t⟩ := empty
    exact ⟨w,y,fun i => iff_of_false (List.not_mem_nil) (t _)⟩
  obtain ⟨z,d,rfl⟩ := Sweep.mem_map.mp (Sweep.mem_list.mp b)
  obtain ⟨w,y,t⟩ := h.sound z d
  exact ⟨w,y,fun i => (p.row_ok z i).trans (t _)⟩

include h in
theorem covers :
    ∀ w ∈ W, ∃ L ∈ [] :: (p.pack r).2, ∀ i : Fin p.count,
      i.val ∈ L ↔ lit w (decode f (p.read i)) := by
  intro w g
  obtain ⟨z,d,t⟩ := h.full w g
  exact ⟨p.row z,List.mem_cons.mpr (.inr (Sweep.mem_list.mpr
    (Sweep.mem_map.mpr ⟨z,d,rfl⟩))),fun i => (p.row_ok z i).trans (t _)⟩
end Renders
end FaceProgram
#print axioms FaceProgram.labels
#print axioms FaceProgram.Renders.rows
#print axioms FaceProgram.Renders.covers

