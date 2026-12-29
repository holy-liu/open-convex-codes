import WatchedBoard
import ExteriorRead

/-! # A lower bound for every successful exterior search

The index family below has a constant path set. The only variation
is whether the enumerator forbids an already excluded extension.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace
open GridCode.Board.Slice FullImage ExteriorRead

def tree (i : ℕ) (L : List Bool) := ¬(L = [true] ∨ (L = [true,true] ∧ SizeBound.halt i))

theorem path (i : ℕ) (g : ℕ → Bool) :
    PathCodes.Path (tree i) g ↔ g 0 = false := by
  constructor
  · intro a
    have h := a 1
    cases v : g 0
    · rfl
    exact (h (Or.inl (by simp [PathCodes.initial,history,v]))).elim
  intro v n a
  rcases a with a|⟨a,_⟩
  · have z := congrArg List.length a
    simp only [initial_length,List.length_cons,List.length_nil] at z
    subst n
    simp [PathCodes.initial,history,v] at a
  have z := congrArg List.length a
  simp only [initial_length,List.length_cons,List.length_nil] at z
  subst n
  simp [PathCodes.initial,history,v] at a

theorem indices : ∃ j : ℕ → ℕ, Primrec j ∧ ∀ i, allowedAt (j i) = tree i := by
  apply indices_of_family
  have l := Primrec.snd.comp (Primrec.fst (α := ℕ × List Bool) (β := ℕ))
  have a := RowBarrier.fast_first.comp ((Primrec.fst.comp (Primrec.fst (α := ℕ × List Bool) (β := ℕ))).pair Primrec.snd)
  have b := (Primrec.eq.comp l (Primrec.const [true])).or
    ((Primrec.eq.comp l (Primrec.const [true,true])).and a)
  apply (ConvexRecognition.semi b.computablePred).of_eq
  intro z
  simp [tree,RowBarrier.iff_first,exists_or,exists_and_left]
  tauto

variable (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet) (f : Tri → Large)

def reports (W : Set (Outer (watch u).J (watch u).T S)) := ∃ w ∈ W, sees (alarm u) w

theorem outside_iff (v : Visits f) (p : 0 < e) (C : LitRow U e) :
    reports u S (outside (watch u) s S f p C) ↔ ¬allowedAt e.unpair.1 [true,true] := by
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,h⟩
    obtain ⟨m,_,_,r⟩ := detect s S 0 f _ _ h
    exact (forbidden _).mp ⟨_,((reads_alarm u p C m).mp r).2.2⟩
  intro h
  obtain ⟨m,l,a⟩ := frequent u p C h (Indexed.radius e)
  have other : ∃ z, ¬alarm u z := by
    refine ⟨(zeroRun (watch u) p C).val 1,?_⟩
    rw [reads_alarm]
    simp [p.ne]
  obtain ⟨x,b,t⟩ := witness s S 0 f _ _ v _ _ l a other
  exact ⟨_,⟨x,b,rfl⟩,t⟩

theorem bounded {N : ℕ} {W : Set (Outer (watch u).J (watch u).T S)}
    (a : BoundedTest (watch u) s S f e N W) (h : reports u S W) :
    test e.unpair.1 N := by
  obtain ⟨X,q,_,b⟩ := a
  obtain ⟨w,mem,d⟩ := h
  obtain ⟨_,eq,k⟩ := b w mem
  rw [← eq] at d
  obtain ⟨m,y,_,r⟩ := detect s S 0 f _ _ d
  change (if point m 0 = e then blankExtend q (point m 1)
    else rows (rest U).val (point m 0) (point m 1)).2.1 ∧ bitAt (point m) at r
  obtain ⟨b1,h1,h2⟩ := r
  have g : point m 0 = e := by
    by_contra ne
    simp [ne,h1,rows,rest,line,want,blankR] at b1
  rw [g] at h2
  exact persist h2 ((low_val m 2).trans (k _ y))

def Universal (U : Family) :=
  ∀ e (x : PathCodes.Vector), x (idOf []) = 1 → ((U.Q e).Solves x ↔ chain (allowedAt e.unpair.1) x)

def row (i : ℕ) := layer (count (watch u) S) (capacity (watch u) S) i

theorem selected (H : Universal U) (v : Visits f) {i b : ℕ} (q : allowedAt b = tree i)
    {W : Set (Outer (watch u).J (watch u).T S)}
    (m : Maximal (Attain (watch u) s S f (row u S b)) W) :
    reports u S W ↔ SizeBound.halt i := by
  let e := row u S b
  have eq : e.unpair.1 = b := by simp [e,row,layer]
  have pos : 6*capacity (watch u) S*count (watch u) S + 1 ≤ e := Nat.right_le_pair _ _
  have z := PathCodes.mark_valid ((path i (fun _ => false)).mpr rfl)
  have t : Solved U e (fun _ => True) := by
    refine ⟨_,z.2.1,(H e _ z.2.1).mpr ?_,mark_palette (Palette.const _ _)⟩
    rwa [eq,q]
  obtain ⟨C,rfl⟩ := (relaxed_best (watch u) s S f (e := e) (by omega) (by omega) m t).1
  rw [outside_iff u s S f v]
  simp [eq,q,tree]

theorem successful (H : Universal U) (v : Visits f) {i b N : ℕ} (q : allowedAt b = tree i)
    {W : Set (Outer (watch u).J (watch u).T S)}
    (m : Maximal (Attain (watch u) s S f (row u S b)) W)
    (a : BoundedTest (watch u) s S f (row u S b) N W) :
    test b N ↔ SizeBound.halt i := by
  constructor
  · intro h
    have c := (forbidden b).mp ⟨N,h⟩
    simpa [q,tree] using c
  intro h
  have c := bounded u s S f a ((selected u s S f H v q m).mpr h)
  simpa [row,layer] using c

#print axioms indices
#print axioms outside_iff
#print axioms successful
end Trace
end UniformCodes
end
