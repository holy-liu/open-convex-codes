import FixedObstruction
import StageSearch

/-! # A delayed decidable tree with exactly the original paths

The executable predicate is a finite test of one node. It needs no
background, path, universal board or choice of simulation bounds.
-/
open NeuralCode Nat.Partrec RealDec PositiveInfo PathCodes

namespace DelayedTree

def node (i K : ℕ) (L : List Bool) : Bool :=
  decide (L.length ≤ K) ||
    (List.range (L.length+1)).all (fun n => Generator.passes i L.length (L.take n))

def accepts (b : ℕ) (L : List Bool) := node b.unpair.1 b.unpair.2 L = true

theorem criterion (i K : ℕ) (L : List Bool) :
    node i K L = true ↔ L.length ≤ K ∨ ∀ n ≤ L.length,
      Code.evaln L.length (parseN i) (packN (L.take n)) = Option.none := by
  simp [node,List.all_eq_true,Generator.passes]

theorem hereditary (i K : ℕ) (L : List Bool) (h : node i K L = true) (n : ℕ) :
    node i K (L.take n) = true := by
  rw [criterion] at h ⊢
  have l : (L.take n).length ≤ L.length := by simp
  rcases h with h|h
  · exact Or.inl (l.trans h)
  right
  intro m hm
  by_contra bad
  obtain ⟨x,y⟩ := Option.ne_none_iff_exists'.mp bad
  have t := Code.evaln_mono (x := x) l y
  rw [List.take_take,min_eq_left (hm.trans (by simp)),h m (hm.trans l)] at t
  exact Option.not_mem_none _ t

theorem same_paths (i K : ℕ) (g : ℕ → Bool) :
    PathCodes.Path (fun L => node i K L = true) g ↔ PathCodes.Path (allowedAt i) g := by
  constructor
  · intro h n bad
    obtain ⟨x,r⟩ := Part.dom_iff_mem.mp bad
    obtain ⟨t,v⟩ := Code.evaln_complete.mp r
    let m := max (max n t) (K+1)
    have a := (criterion _ _ _).mp (h m)
    rw [initial_length] at a
    have nm : n ≤ m := (le_max_left n t).trans (le_max_left _ _)
    have tm : t ≤ m := (le_max_right n t).trans (le_max_left _ _)
    have no := a.resolve_left (Nat.not_le.mpr (Nat.lt_of_succ_le (le_max_right _ _)))
    have eq := no n nm
    rw [show (initial g m).take n = initial g n from take_history nm] at eq
    have y := Code.evaln_mono (x := x) tm v
    rw [eq] at y
    exact Option.not_mem_none _ y
  intro h m
  apply (criterion _ _ _).mpr
  rw [initial_length]
  right
  intro n nm
  rw [show (initial g m).take n = initial g n from take_history nm]
  by_contra bad
  obtain ⟨x,y⟩ := Option.ne_none_iff_exists'.mp bad
  exact h n (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound y⟩)

theorem prim : PrimrecPred (fun z : ℕ × List Bool => accepts z.1 z.2) := by
  have b := Primrec.unpair.comp (Primrec.fst (β := List Bool))
  have d := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List Bool))
  have c := (parseN_pr (A := Code)).comp (Primrec.fst.comp b)
  have u := Primrec.encode.comp (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp
    (Primrec.fst (α := ℕ × List Bool) (β := ℕ))))
  have a := Code.primrec_evaln.comp (((d.pair c).comp Primrec.fst).pair u)
  have f := RatTest.ball (p := fun z n =>
    Code.evaln z.2.length (parseN z.1.unpair.1) (packN (z.2.take n)) = Option.none)
    (RatTest.rangeP (Primrec.succ.comp d)) (Primrec.eq.comp a (Primrec.const Option.none))
  apply ((Primrec.nat_le.comp d (Primrec.snd.comp b)).or f).of_eq
  intro z
  simp [accepts,criterion]

theorem compiler : ∃ j : ℕ → ℕ, Primrec j ∧ ∀ b, allowedAt (j b) = accepts b :=
  indices_of_family prim.not.computablePred.to_re

theorem preserved {j : ℕ → ℕ} (spec : ∀ b, allowedAt (j b) = accepts b) (i K : ℕ)
    (g : ℕ → Bool) :
    PathCodes.Path (allowedAt (j (Nat.pair i K))) g ↔ PathCodes.Path (allowedAt i) g := by
  rw [spec]
  simpa only [PathCodes.Path,accepts,Nat.unpair_pair] using same_paths i K g

theorem short {j : ℕ → ℕ} (spec : ∀ b, allowedAt (j b) = accepts b) (i K : ℕ)
    (L : List Bool) (l : L.length ≤ K) : allowedAt (j (Nat.pair i K)) L := by
  rw [spec]
  simp [accepts,node,l]

#print axioms hereditary
#print axioms same_paths
#print axioms prim
#print axioms compiler
end DelayedTree

open scoped Classical
noncomputable section
namespace DelayedTree

/-- Each job carries the packed pair of the old index and delay,
together with any finite list of strings to monitor. -/
abbrev Job := ℕ × List (List Bool)

def ready (j : ℕ → ℕ) (x : Job) (t : ℕ) :=
  ∀ L ∈ x.2, accepts x.1 L ∨ Code.evaln t (parseN (j x.1)) (packN L) ≠ Option.none

theorem ready_pr {j : ℕ → ℕ} (p : Primrec j) :
    PrimrecPred (fun x : Job × ℕ => ready j x.1 x.2) := by
  have b := Primrec.fst.comp (Primrec.fst (α := Job) (β := ℕ))
  have c := (parseN_pr (A := Code)).comp (p.comp b)
  have r := Code.primrec_evaln.comp (((Primrec.snd.pair c).comp Primrec.fst).pair
    (Primrec.encode.comp (Primrec.snd (β := List Bool))))
  exact RatTest.ball (p := fun x L => accepts x.1.1 L ∨
    Code.evaln x.2 (parseN (j x.1.1)) (packN L) ≠ Option.none) (Primrec.snd.comp Primrec.fst)
      ((prim.comp ((b.comp Primrec.fst).pair Primrec.snd)).or (Primrec.eq.comp r (Primrec.const Option.none)).not)

theorem later {j : ℕ → ℕ} {x : Job} {t r} (a : ready j x t) (l : t ≤ r) : ready j x r := by
  intro L h
  rcases a _ h with b|b
  · exact Or.inl b
  obtain ⟨z,v⟩ := Option.ne_none_iff_exists'.mp b
  exact Or.inr (Option.ne_none_iff_exists'.mpr ⟨z,Code.evaln_mono (x := z) l v⟩)

theorem exists_ready {j : ℕ → ℕ} (spec : ∀ b, allowedAt (j b) = accepts b) (x : Job) :
    ∃ t, ready j x t := by
  rcases x with ⟨b,M⟩
  induction M with
  | nil => exact ⟨0,by simp [ready]⟩
  | cons L M ih =>
    obtain ⟨n,v⟩ := ih
    have a : ∃ t, ready j (b,[L]) t := by
      by_cases h : accepts b L
      · exact ⟨0,by simp [ready,h]⟩
      rw [← spec,allowedAt,not_not] at h
      obtain ⟨y,z⟩ := Part.dom_iff_mem.mp h
      obtain ⟨t,w⟩ := Code.evaln_complete.mp z
      refine ⟨t,fun K hk => Or.inr ?_⟩
      have : K = L := List.mem_singleton.mp hk
      subst K
      exact Option.ne_none_iff_exists'.mpr ⟨y,w⟩
    obtain ⟨m,w⟩ := a
    refine ⟨max m n,fun K hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl|t
    · exact later w (le_max_left _ n) _ (by simp)
    exact later v (le_max_right m _) _ t

theorem finite_cutoff {j : ℕ → ℕ} (p : Primrec j) (spec : ∀ b, allowedAt (j b) = accepts b) :
    ∃ N : Job → ℕ, Computable N ∧ ∀ x t, N x ≤ t → ∀ L ∈ x.2,
      (Code.evaln t (parseN (j x.1)) (packN L) = Option.none ↔ accepts x.1 L) := by
  have h := exists_ready spec
  refine ⟨_,Computable.find (P := ready j) (ready_pr p).computablePred h,fun x t l L m => ?_⟩
  constructor
  · exact fun a => (later (Nat.find_spec (h x)) l L m).resolve_right (not_not.mpr a)
  intro a
  rw [← spec] at a
  by_contra bad
  obtain ⟨z,v⟩ := Option.ne_none_iff_exists'.mp bad
  exact a (Part.dom_iff_mem.mpr ⟨z,Code.evaln_sound v⟩)

#print axioms finite_cutoff
end DelayedTree
end

open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace

open GridCode.Board.Slice FullImage DelayedTree

/-- After the delay, not even a relaxed table on the watched board
can give a positive reading for the fixed short prefix. -/
theorem silent (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet)
    (f : Tri → Large) {j : ℕ → ℕ} (spec : ∀ b, allowedAt (j b) = accepts b)
    (i K : ℕ) (k : 2 ≤ K) (eq : e.unpair.1 = j (Nat.pair i K))
    {W : Set (Outer (watch u).J (watch u).T S)} (a : Attain (watch u) s S f e W) :
    ¬ reports u S W := by
  intro h
  obtain ⟨N,r⟩ := (limit_test (watch u) s S f e).exists
  have b := bounded u s S f (e := e) (N := N) (W := W) (by rw [r]; exact a) h
  rw [eq] at b
  exact (forbidden _).mp ⟨N,b⟩ (short spec i K _ k)

#print axioms silent
end Trace
end UniformCodes
end
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace PointTest
open GridCode.Board.Slice FullImage ExteriorRead

def high : ℕ → Bool := fun _ => true
def low : ℕ → Bool := fun _ => false

def hit (i t : ℕ) :=
  ∃ n ≤ t, Code.evaln t (parseN i) (packN (initial high n)) ≠ Option.none

theorem pr : PrimrecPred (fun z : ℕ × ℕ => hit z.1 z.2) := by
  have g : Primrec₂ (fun (_ : ℕ) (z : ℕ × List Bool) => z.2 ++ [true]) :=
    Primrec₂.mk (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.const _))
  have a : Primrec (initial high) := by
    apply (Primrec.nat_rec' Primrec.id (Primrec.const []) g).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n h => rw [initial_succ,← h]; rfl
  have b := Primrec.snd (α := ℕ) (β := ℕ)
  have c := Code.primrec_evaln.comp (((b.pair (parseN_pr.comp Primrec.fst)).comp Primrec.fst).pair
    (Primrec.encode.comp (a.comp Primrec.snd)))
  have d := RatTest.bex (p := fun z n => Code.evaln z.2 (parseN z.1)
    (packN (initial high n)) ≠ Option.none) (RatTest.rangeP (Primrec.succ.comp b))
    (Primrec.eq.comp c (Primrec.const Option.none)).not
  exact d.of_eq (by simp [hit])

theorem persist {i t r} (v : hit i t) (l : t ≤ r) : hit i r := by
  obtain ⟨n,a,b⟩ := v
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp b
  exact ⟨n,a.trans l,Option.ne_none_iff_exists'.mpr ⟨x,Code.evaln_mono (x := x) l h⟩⟩

theorem semantic (i) : (∃ t, hit i t) ↔ ¬PathCodes.Path (allowedAt i) high := by
  constructor
  · rintro ⟨_,n,_,b⟩ h
    obtain ⟨x,r⟩ := Option.ne_none_iff_exists'.mp b
    exact h n (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound r⟩)
  intro h
  unfold PathCodes.Path allowedAt at h
  push Not at h
  obtain ⟨n,k⟩ := h
  obtain ⟨x,g⟩ := Part.dom_iff_mem.mp k
  obtain ⟨t,a⟩ := Code.evaln_complete.mp g
  exact ⟨max n t,n,le_max_left _ _,Option.ne_none_iff_exists'.mpr
    ⟨x,Code.evaln_mono (x := x) (le_max_right n t) a⟩⟩

def trees (i : ℕ) (L : List Bool) := ¬(L = [true] ∧ SizeBound.halt i)

theorem examples : ∃ j : ℕ → ℕ, Primrec j ∧ ∀ i,
    PathCodes.Path (allowedAt (j i)) low ∧
    (¬PathCodes.Path (allowedAt (j i)) high ↔ SizeBound.halt i) := by
  have neg : REPred (fun x : ℕ × List Bool => ¬trees x.1 x.2) := by
    have l := Primrec.snd.comp (Primrec.fst (α := ℕ × List Bool) (β := ℕ))
    have a := RowBarrier.fast_first.comp ((Primrec.fst.comp (Primrec.fst
      (α := ℕ × List Bool) (β := ℕ))).pair Primrec.snd)
    apply (ConvexRecognition.semi ((Primrec.eq.comp l (Primrec.const [true])).and a).computablePred).of_eq
    intro x
    simp only [trees,RowBarrier.iff_first,exists_and_left,not_not]
  obtain ⟨j,p,h⟩ := indices_of_family (P := trees) neg
  refine ⟨j,p,fun i => ?_⟩
  rw [h]
  constructor
  · rintro n ⟨a,_⟩
    have z := congrArg List.length a
    simp only [initial_length,List.length_cons,List.length_nil] at z
    subst n
    simp [PathCodes.initial,history,low] at a
  exact ⟨fun x => of_not_not fun no => x fun _ b => no b.2,fun k a => a 1 ⟨rfl,k⟩⟩

def bitAt (x : Tape.Point) := x 1 = 0 ∧ hit (x 0).unpair.1 (x 2)

theorem finite_axes : Tape.Small bitAt := by
  filter_upwards [eventually_ge_atTop 3] with i h
  intro x
  simp only [bitAt,away (show 0 ≠ i by omega),away (show 1 ≠ i by omega),
    away (show 2 ≠ i by omega)]

theorem bit_fast : Effective.Fast bitAt :=
  fastProp fun _ h => (Primrec.eq.comp (h 1) (Primrec.const 0)).and
    (pr.comp ((Primrec.fst.comp (Primrec.unpair.comp (h 0))).pair (h 2)))

variable (u : Device (Indexed.tests U))

def refineProbe (v : Letter × Letter) : Probe (Indexed.tests U) v where
  A := (u.p v).A × Prop
  fin := inferInstance
  scan x := ((u.p v).scan x,bitAt x)
  on z := (u.p v).on z.1
  small := (u.p v).small.prod finite_axes
  fast := (u.p v).fast.prod bit_fast
  exactBit := (u.p v).exactBit
  force _ h := (u.p v).force _ (h.map Prod.fst)

def watch : Device (Indexed.tests U) where
  p := refineProbe u
  d := max u.d 3
  sm i hi v x := by
    apply Prod.ext
    · exact u.sm i (by omega) v x
    change bitAt (bump i x) = bitAt x
    simp only [bitAt,away (show 0 ≠ i by omega),away (show 1 ≠ i by omega),
      away (show 2 ≠ i by omega)]

def alarm (z : (watch u).T) :=
  ((watch u).left z).2.1 ∧ (z.1 ((False,False,blankR),(False,False,blankR))).2

theorem reads_alarm (p : 0 < e) (C : LitRow U e) (m : ℕ) :
    alarm u ((zeroRun (watch u) p C).val m) ↔
      point m 0 = e ∧ point m 1 = 0 ∧ hit e.unpair.1 (point m 2) := by
  change (rows (patch (rest U).val e C.val) (point m 0) (point m 1)).2.1 ∧ bitAt (point m) ↔ _
  by_cases a : point m 1 = 0
  · by_cases b : point m 0 = e
    · simp only [bitAt,a,b,row_on C 0 (Nat.zero_le _),true_and]
    · simp [bitAt,a,b,rows,patch,rest,line,want,blankR]
  simp [bitAt,a]

theorem frequent (p : 0 < e) (C : LitRow U e)
    (h : ¬PathCodes.Path (allowedAt e.unpair.1) high) (n : ℕ) :
    ∃ m > n, alarm u ((zeroRun (watch u) p C).val m) := by
  obtain ⟨t,r⟩ := (semantic _).mpr h
  let b := max t (n+1)
  obtain ⟨i,j,k⟩ := Trace.root_coordinates e b
  refine ⟨Kit.rootAt e b,?_,(reads_alarm u p C _).mpr ⟨i,j,k.symm ▸ persist r (le_max_left _ (n+1))⟩⟩
  exact (show n < b from Nat.lt_of_succ_le (le_max_right _ _)).trans_le
    (k.ge.trans (low_val (Kit.rootAt e b) 2))

variable (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet) (f : Tri → Large)

def reports (W : Set (Outer (watch u).J (watch u).T S)) := ∃ w ∈ W, sees (alarm u) w

theorem outside_iff (v : Visits f) (p : 0 < e) (C : LitRow U e) :
    reports u S (outside (watch u) s S f p C) ↔ ¬PathCodes.Path (allowedAt e.unpair.1) high := by
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,h⟩
    obtain ⟨m,_,_,r⟩ := detect s S 0 f _ _ h
    exact (semantic _).mp ⟨_,((reads_alarm u p C m).mp r).2.2⟩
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
    hit e.unpair.1 N := by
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



/-- An input translation is only required to preserve the two named
path questions. It need not be computable. -/
def keeps (r : ℕ → ℕ) :=
  ∀ i, PathCodes.Path (allowedAt i) low →
    PathCodes.Path (allowedAt (r i)) low ∧
    (PathCodes.Path (allowedAt (r i)) high ↔ PathCodes.Path (allowedAt i) high)

theorem normal_keeps {j : ℕ → ℕ} (spec : ∀ b, allowedAt (j b) = DelayedTree.accepts b)
    (K : ℕ → ℕ) : keeps (fun i => j (Nat.pair i (K i))) :=
  fun _ h => ⟨(DelayedTree.preserved spec _ _ _).mpr h,DelayedTree.preserved spec _ _ _⟩

theorem live {b : ℕ} (H : Trace.Universal U) (eq : e.unpair.1 = b)
    (a : PathCodes.Path (allowedAt b) low) : Solved U e (fun _ => True) := by
  have z := PathCodes.mark_valid a
  refine ⟨_,z.2.1,(H e _ z.2.1).mpr ?_,mark_palette (Palette.const _ _)⟩
  rwa [eq]

abbrev Table := Set (Outer (watch u).J (watch u).T S)
def final (e : ℕ) (W : Table u S) :=
  6*capacity (watch u) S*count (watch u) S + 1 ≤ e ∧ Maximal (Attain (watch u) s S f e) W

theorem result (H : Trace.Universal U) (v : Visits f)
    (a : PathCodes.Path (allowedAt e.unpair.1) low) {W} (m : final u s S f e W) :
    reports u S W ↔ ¬PathCodes.Path (allowedAt e.unpair.1) high := by
  obtain ⟨h,k⟩ := m
  obtain ⟨C,rfl⟩ := (relaxed_best (watch u) s S f (e := e) (by omega) (by omega) k (live H rfl a)).1
  exact outside_iff u s S f v _ C

theorem no_cutoff (H : Trace.Universal U) (v : Visits f)
    {r : ℕ → ℕ} (c : Computable r) (a : keeps r) :
    ¬∃ N : ℕ → ℕ, Computable N ∧ ∀ i, PathCodes.Path (allowedAt i) low →
      ∃ e W, e.unpair.1 = r i ∧ final u s S f e W ∧ BoundedTest (watch u) s S f e (N i) W := by
  rintro ⟨N,h,t⟩
  obtain ⟨j,p,q⟩ := examples
  apply SizeBound.impossible
  apply (FieldProgram.cpPre pr.computablePred ((c.pair h).comp p.to_comp)).of_eq
  intro i
  obtain ⟨b,k⟩ := a _ (q i).1
  obtain ⟨e,W,z,g,d⟩ := t _ (q i).1
  rw [← (q i).2,← k,← semantic]
  change hit (r (j i)) _ ↔ _
  rw [← z] at b ⊢
  exact ⟨fun x => ⟨_,x⟩,fun x => bounded u s S f d ((result u s S f H v b g).mpr ((semantic _).mp x))⟩

#print axioms semantic
#print axioms normal_keeps
#print axioms result
#print axioms no_cutoff

open TransferCE ExactRequest
variable [alpha : Fintype (watch u).T] (D : Dirs) (R : ℝ)

theorem exact_scan (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (p : 0 < e) (C : LitRow U e) :
    let f := clip D R
    let W := outside (watch u) s S f p C
    @Trace.scanCode U u S alpha (optionCode (watch u) s S D R W e) ↔
      ∃ x, sees (alarm u) (small s S 0 f (zeroRun (watch u) p C) 0 x) := by
  intro f W
  let run := zeroRun (watch u) p C
  have eq : Set.range (whole s S 0 f e run 0) = menuTable (watch u) s S f W e :=
    menu_exact (watch u) s S _ W run
      (matches_mock (p := zeros U) (q := zeros U) _ (fun _ _ => rfl) C.property.2)
      rfl (radius_bound _ p)
  obtain ⟨B,t,m⟩ := chart e run 0 (goal (watch u) _ p (row_on C)) (fun _ _ j => j.2 trivial)
  have qx : (fun x => (B.b x,B.g x)) = whole s S 0 f e run 0 := by rw [t,m]; rfl
  have valid := (ExactRequest.positive B (C := menuTable (watch u) s S f W e)
    (by rw [qx,eq])).1
  unfold optionCode emit
  change ((watch u).board s S).Valid e (serial (menuTable (watch u) s S (clip D R) W e)) at valid
  rw [if_pos valid]
  unfold Trace.scanCode
  change (∃ l ∈ serial (menuTable (watch u) s S f W e), Trace.notice u S (baseList (FullImage.B (watch u).J (watch u).T S) l)) ↔ _
  rw [← eq]
  constructor
  · rintro ⟨l,hl,z⟩
    obtain ⟨x,hx⟩ := of_decide_eq_true (List.mem_filter.mp hl).2
    refine ⟨x,?_⟩
    change Trace.notice u S (whole s S 0 f e run 0 x).1
    rw [hx]
    exact z
  rintro ⟨x,h⟩
  obtain ⟨l,mem,hl⟩ := rep (whole s S 0 f e run 0 x)
  refine ⟨l,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨x,hl.symm⟩⟩,?_⟩
  change Trace.notice u S (ExactRequest.parse (FullImage.B (watch u).J (watch u).T S) Slot e l).1
  rw [hl]
  exact h


theorem scan_iff (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) (p : 0 < e) (C : LitRow U e) :
    @Trace.scanCode U u S alpha (optionCode (watch u) s S D R
      (outside (watch u) s S (clip D R) p C) e) ↔ ¬PathCodes.Path (allowedAt e.unpair.1) high := by
  refine (exact_scan u s S D R chart p C).trans ?_
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨m,_,_,r⟩ := detect s S 0 _ _ _ h
    exact (semantic _).mp ⟨_,((reads_alarm u p C m).mp r).2.2⟩
  intro h
  obtain ⟨_,⟨x,_,rfl⟩,r⟩ := (outside_iff u s S _ v p C).mpr h
  exact ⟨x,r⟩

/-- Every exact image coming from an active row, with any legal padding.
No maximality, optimization, address bound or chain is assumed. -/
def Generated (b : ℕ) (c : Instance) :=
  ∃ e : ℕ, ∃ p : 0 < e, ∃ C : LitRow U e, e.unpair.1 = b ∧
    c = optionCode (watch u) s S D R (outside (watch u) s S (clip D R) p C) e

theorem generated_iff (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) {b : ℕ} {c : Instance} (h : Generated u s S D R b c) :
    @Trace.scanCode U u S alpha c ↔ ¬PathCodes.Path (allowedAt b) high := by
  obtain ⟨e,p,C,rfl,rfl⟩ := h
  exact scan_iff u s S D R chart v p C


/-- No computable output even with a possibly noncomputable reindexing
which preserves the two named path questions. -/
theorem no_output (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) {r : ℕ → ℕ} (a : keeps r) :
    ¬∃ F : ℕ → Instance, Computable F ∧
      ∀ i, PathCodes.Path (allowedAt i) low → Generated u s S D R (r i) (F i) := by
  rintro ⟨F,c,h⟩
  obtain ⟨j,p,q⟩ := examples
  apply SizeBound.impossible
  apply (FieldProgram.cpPre (@Trace.scan_pr U u S alpha).computablePred (c.comp p.to_comp)).of_eq
  intro i
  exact (generated_iff u s S D R chart v (h _ (q i).1)).trans
    ((not_congr (a _ (q i).1).2).trans (q i).2)

theorem available (H : Trace.Universal U) (b : ℕ) (a : PathCodes.Path (allowedAt b) low) :
    ∃ c : Instance, Generated u s S D R b c := by
  let e := layer (count (watch u) S) (capacity (watch u) S) b
  have eq : e.unpair.1 = b := by simp [e,layer]
  have pos : 6*capacity (watch u) S*count (watch u) S + 1 ≤ e := Nat.right_le_pair _ _
  obtain ⟨W,m⟩ := maximal_test (watch u) s S (clip D R) e
  obtain ⟨C,_⟩ := (relaxed_best (watch u) s S _ (e := e) (by omega) (by omega) m (live H eq a)).1
  exact ⟨_,e,by omega,C,eq,rfl⟩

#print axioms generated_iff
#print axioms no_output
#print axioms available
end PointTest
end UniformCodes
end
