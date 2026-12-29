import RayDecision
import RelayObservation
import WordCompiler
import ComputedTable

/-! # Finite families of projected tests

One integer suffices for a finite list of four-variable programs. The
predicate checked at a proposed stopping time is primitive recursive,
uniformly in the whole list. The least stopping time is computable.
-/
open FieldProgram RealDec Set
open scoped Classical
noncomputable section
namespace RayDecision

def settled (l : List Code) (C : ℕ) := ∀ c ∈ l, Stops c C

theorem settled_primitive : PrimrecPred (fun z : List Code × ℕ => settled z.1 z.2) := by
  apply Q.closed
  apply Q.allList (P := fun z : (List Code × ℕ) × Code => fun _ => Stops z.2 z.1.2) Primrec.fst
  exact Q.discrete ground (stops_primitive.comp
    (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))

theorem settled_exists (l : List Code) : ∃ C, settled l C := by
  obtain ⟨F,_,h⟩ := cutoff_primitive
  obtain ⟨C,a⟩ := RelayBoard.uniform_bound (fun i : ↥l.toFinset => F i)
  exact ⟨C,fun c e => (h c).mono (a ⟨c,List.mem_toFinset.mpr e⟩)⟩

def stop (l : List Code) := Nat.find (settled_exists l)

theorem stop_ok (l : List Code) : settled l (stop l) := Nat.find_spec (settled_exists l)

theorem stop_min (l : List Code) (C : ℕ) (a : settled l C) : stop l ≤ C := Nat.find_min' _ a

theorem stop_computable : Computable stop :=
  Computable.find (P := settled) settled_primitive.computablePred settled_exists

abbrev Batch := Code × List Code × ℕ

def accepts (b : Batch) : Prop := slice b.1 0 ∨ ∃ c ∈ b.2.1, slice c b.2.2

theorem accepts_primitive : PrimrecPred accepts := by
  have a : Q ground (fun b : Batch => fun _ => slice b.1 (↑(0:ℕ))) :=
    Q.discrete _ (at_primitive.comp (Primrec.fst.pair (Primrec.const 0)))
  have v : Q ground (fun d : Batch × Code => fun _ => slice d.2 d.1.2.2) :=
    Q.discrete _ (at_primitive.comp (Primrec.snd.pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have j := a.or (Q.allList (Primrec.fst.comp Primrec.snd) v.not).not
  apply Q.closed
  apply j.congr
  intro b _
  simp [accepts]

end RayDecision

open RayDecision GridCode.Board
namespace RelayBoard
variable {J P T W : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}

def Observation.atFrame (a : Observation P W q k r H) (y : Frames P W T q H) (t : ℕ) :=
  a.accepts y.1 (along (fun i => (y.2.1 i).val) (fun i => (y.2.2.1 i).val) t)
    y.2.2.2.1 y.2.2.2.2

structure Programs (a : Observation P W q k r H) where
  ray : Frames P W T q H → Code
  exactRay : ∀ y (t : ℕ), slice (ray y) t ↔ a.atFrame y t
  ice : W → ℕ → Code
  fast : ∀ w, Computable (ice w)
  exactIce : ∀ w N, slice (ice w N) 0 ↔ w ∈ a.cold N

namespace Programs
variable {a : Observation P W q k r H} (p : Programs a)

theorem stable_of_check {l : List Code} {C : ℕ} (g : ∀ y, p.ray y ∈ l)
    (h : settled l C) : a.Stable C := by
  intro U m d x w e t ct
  let y : Frames P W T q H := ⟨U,fun i => ⟨m i,Nat.lt_succ_of_le (e.small i)⟩,
    fun i => ⟨d i,Nat.lt_succ_of_le (e.step i)⟩,x,w⟩
  exact (p.exactRay y t).symm.trans (((h _ (g y)).at_nat ct).trans (p.exactRay y C))

include p in
theorem cold_decidable (w : W) : ComputablePred (fun N => w ∈ a.cold N) := by
  have u := cpPre at_primitive.computablePred ((p.fast w).pair (Computable.const 0))
  exact u.of_eq fun N => by simpa using p.exactIce w N

variable [Finite P] [Finite W] [Finite T]

/-- This filter uses only bounded vectors, a finite alphabet and
finite tables. No occurrence in an infinite run is queried. -/
def eligible (w : W) (y : Frames P W T q H) : Prop :=
  let m := fun i => (y.2.1 i).val
  let d := fun i => (y.2.2.1 i).val
  Nonempty y.1 ∧ y.2.2.2.2 = w ∧ Regular q k H m d ∧
    ∀ i, ∃ t : Table k r (startBound q H),
      ∀ j, Parallel m d i j → t.sheet.draw q (m j) = y.2.2.2.1 j

def choices (w : W) : List Code :=
  ((Set.toFinite (p.ray '' {y | eligible (k := k) (r := r) w y})).toFinset).toList

theorem table_check (w : W) (C N : ℕ) :
    w ∈ a.table C N ↔ slice (p.ice w N) 0 ∨ ∃ c ∈ p.choices w, slice c C := by
  rw [p.exactIce,a.finite_formula]
  simp only [choices,Finset.mem_toList,Set.Finite.mem_toFinset]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨U,u,m,d,x,e,b,g⟩
    let y : Frames P W T q H := ⟨U,m,d,x,w⟩
    exact ⟨p.ray y,⟨y,⟨u,rfl,e,b⟩,rfl⟩,(p.exactRay y C).mpr g⟩
  rintro ⟨_,⟨y,h,rfl⟩,f⟩
  obtain ⟨u,e,b,g⟩ := h
  subst w
  exact ⟨y.1,u,y.2.1,y.2.2.1,y.2.2.2.1,b,g,(p.exactRay y C).mp f⟩

include p in
theorem table_decidable (w : W) :
    ComputablePred (fun z : ℕ × ℕ => w ∈ a.table z.1 z.2) := by
  have j : Computable (fun z : ℕ × ℕ => (p.ice w z.2,p.choices w,z.1)) :=
    ((p.fast w).comp Computable.snd).pair ((Computable.const _).pair Computable.fst)
  exact (cpPre accepts_primitive.computablePred j).of_eq (fun z => (p.table_check w _ _).symm)

def list : List Code := (Set.finite_range p.ray).toFinset.toList

theorem contains (y) : p.ray y ∈ p.list := by
  rw [list,Finset.mem_toList,Set.Finite.mem_toFinset]
  exact mem_range_self _

def cutoff := stop p.list

theorem stable : a.Stable p.cutoff := p.stable_of_check p.contains (stop_ok _)

theorem saturate [Finite J] (h : Separate q k) {N : ℕ}
    (l : a.capture (farBound q H p.cutoff) ≤ N) (L : Layout q k r) (B : ℕ) :
    ∃ V, Extension h L V ∧ Keeps L V B ∧ a.seen N V = a.table p.cutoff N :=
  a.exact_table h p.stable l L B

end Programs
end RelayBoard
end

#print axioms RayDecision.stop_computable
#print axioms RelayBoard.Programs.saturate
#print axioms RelayBoard.Programs.table_decidable

