import LocalCertificate
import ZeroMenu

/-! # Reading an exterior word with explicit integer addresses

A single chord at the floor suffices for the carrier. The only integer
which can affect a colour is the nearest integer. This gives a specific
finite set of addresses for every proposed family of witness points.
-/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice FullImage
open scoped Classical
noncomputable section
namespace LocalSamples
variable {J T : Type} {k : J → ℕ} {r r' : Rules J T}

theorem carrier_floor (x y : ℝ) :
    Carrier x y ↔ 1/2 < x ∧ chord ⌊x⌋₊ x < y := by
  refine ⟨fun h => ⟨h.1,h.2 _⟩,fun h => ⟨h.1,fun n => ?_⟩⟩
  have a := Nat.floor_le (show 0 ≤ x by linarith [h.1])
  have b := Nat.lt_floor_add_one x
  refine lt_of_le_of_lt ?_ h.2
  unfold chord
  rcases lt_trichotomy n ⌊x⌋₊ with l|l|l
  · have c : (n:ℝ)+1 ≤ ⌊x⌋₊ := by exact_mod_cast l
    nlinarith
  · rw [l]
  have c : (⌊x⌋₊:ℝ)+1 ≤ n := by exact_mod_cast l
  nlinarith

def nearest (x : ℝ) := ⌊x + 1/2⌋₊

theorem determined {x y : ℝ} (h : Carrier x y) {n : ℕ}
    (p : 1 ≤ n) (a : y ≤ tangent n x) : nearest x = n := by
  have l := h.2 n
  obtain _|n := n
  · omega
  have v := h.2 n
  simp only [tangent,chord,Nat.cast_succ] at v a l
  apply (Nat.floor_eq_iff' (Nat.succ_ne_zero _)).mpr
  rw [Nat.cast_succ]
  constructor <;> linarith

theorem colour_floor (a : ℕ → T) (t : T) (x y : ℝ) :
    Color a t x y ↔ (1/2 < x ∧ chord ⌊x⌋₊ x < y) ∧
      (1 ≤ nearest x → a (nearest x) ≠ t → tangent (nearest x) x < y) := by
  rw [← carrier_floor]
  refine ⟨fun h => ⟨h.1,h.2 _⟩,fun h => ⟨h.1,fun n p g => ?_⟩⟩
  by_contra! z
  have w := h.2
  rw [determined h.1 p z] at w
  exact z.not_gt (w p g)

theorem picked (t : T) (x y : ℝ) (a b : ℕ → T)
    (h : a (nearest x) = b (nearest x)) : Color a t x y ↔ Color b t x y := by
  rw [colour_floor,colour_floor,h]

def lookup (k : J → ℕ) (S : TestSet) (p : Large) : B J T S → ℕ
  | some (.inr (.inr (_,some (i,true)),j)) =>
      nearest (j.xx p.1.1 / j.ww p.1.1 / k i)
  | some (.inr (.inr _,j)) => nearest (j.xx p.1.1 / j.ww p.1.1)
  | _ => 0

def reads [Finite J] [Finite T] (k : J → ℕ) (S : TestSet) (p : Large) : Finset ℕ :=
  let _ := Fintype.ofFinite (B J T S)
  Finset.univ.image (lookup (T := T) k S p)

theorem reads_card [Finite J] [Finite T] (k : J → ℕ) (S : TestSet) (p : Large) :
    (reads (T := T) k S p).card ≤ Nat.card (B J T S) := by
  let _ := Fintype.ofFinite (B J T S)
  exact Finset.card_image_le.trans (by rw [Finset.card_univ,Nat.card_eq_fintype_card])

theorem reads_eq [Finite J] [Finite T] (s : Size k) (S : TestSet) (p : Large)
    (a : Run k r) (b : Run k r') (h : ∀ n ∈ reads (T := T) k S p, a.val n = b.val n) :
    raised s S a 0 p = raised s S b 0 p := by
  let _ := Fintype.ofFinite (B J T S)
  funext l
  have v := h _ (Finset.mem_image_of_mem (lookup k S p) (Finset.mem_univ l))
  rcases l with _|⟨_,_⟩|⟨(_|⟨t,_|⟨i,_|_⟩⟩),j⟩
  · rfl
  · rfl
  · rename_i w
    rcases w with (_|_)|(_|_) <;> rfl
  · exact propext (and_congr_right (fun _ => picked _ _ _ _ _ v))
  · exact propext (and_congr_right (fun _ => picked _ _ _ _ _ v))
  exact propext (and_congr_right (fun _ => picked _ _ _ _ _ v))

#print axioms colour_floor
#print axioms reads_eq
end LocalSamples
end

/-! # Selecting an exterior by finite observations without a path

The relaxed search ranges over a finite family of real points and a
finite table of letters. Its local checks do not require a global run.
Integer addresses are explicit but are not uniformly bounded here.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}

open GridCode.Board.Slice FullImage LocalSamples Finset

def freeRules (J T : Type) : Rules J T := ⟨fun _ => True,fun _ _ _ => True,fun _ => True⟩

variable (u : Device (Indexed.tests U)) (s : Size u.k) (S : TestSet) (f : Tri → Large)

def sampleAt (x : Tri) := Device.samples (reads (T := u.T) u.k S (f x))

def touched (W : Set (Outer u.J u.T S)) (X : Outer u.J u.T S → Tri) :=
  (Set.toFinite W).toFinset.biUnion fun w => sampleAt u S f (X w)

theorem touched_bound (W : Set (Outer u.J u.T S)) (X : Outer u.J u.T S → Tri) :
    (touched u S f W X).card ≤ capacity u S * (2*count u S) := by
  let I := (Set.toFinite W).toFinset
  have h : I.card ≤ capacity u S := by
    rw [← Set.ncard_eq_toFinset_card]
    exact Set.ncard_le_card _
  refine card_biUnion_le.trans ((sum_le_card_nsmul I _ (2*count u S) ?_).trans ?_)
  · exact fun w _ => (Device.samples_card _).trans (Nat.mul_le_mul_left _ (reads_card _ _ _))
  simpa only [smul_eq_mul] using Nat.mul_le_mul_right (2*count u S) h

def blankExtend {V : Finset ℕ} (a : ↥V → Letter) (n : ℕ) : Letter :=
  if h : n ∈ V then a ⟨n,h⟩ else (False,False,blankR)

def trialRun (e : ℕ) (L : ℕ → Letter) : Run u.k (freeRules u.J u.T) where
  val m :=
    let x := point m
    let v := fun j => if x 0 = e then L (x j) else rows (rest U).val (x 0) (x j)
    (fun z => (u.p z).scan x,m = 1 ∨ lit e m,True,x 0 = 0,v 1,v 2)
  init := trivial
  next _ _ _ := trivial

theorem trial_agrees (p : 0 < e) (C : LitRow U e) (L : ℕ → Letter) (x : Tri)
    (h : ∀ n ∈ sampleAt u S f x, line e C.val n = L n) :
    small s S 0 f (zeroRun u p C) 0 x = small s S 0 f (trialRun u e L) 0 x := by
  refine Prod.ext (reads_eq s S _ _ _ ?_) rfl
  intro n hn
  have i := h _ (mem_union_left _ (mem_image_of_mem (fun n => point n 1) hn))
  have j := h _ (mem_union_right _ (mem_image_of_mem (fun n => point n 2) hn))
  by_cases m : point n 0 = e
  · simp only [zeroRun,make,cells,trialRun,rows,patch,m,if_true,i,j]
  simp only [zeroRun,make,cells,trialRun,rows,patch,m,if_false]

def Attain (e : ℕ) (W : Set (Outer u.J u.T S)) :=
  ∃ X : Outer u.J u.T S → Tri, ∃ a : ↥(touched u S f W X) → Letter,
    Cert U e (touched u S f W X) (blankExtend a) ∧
    ∀ w ∈ W, X w ∉ box f (Indexed.radius e) ∧
      small s S 0 f (trialRun u e (blankExtend a)) 0 (X w) = w

theorem include_sample {W : Set (Outer u.J u.T S)} {X : Outer u.J u.T S → Tri}
    {w} (h : w ∈ W) {n} (hn : n ∈ sampleAt u S f (X w)) :
    n ∈ touched u S f W X :=
  mem_biUnion.mpr ⟨w,(Set.Finite.mem_toFinset _).mpr h,hn⟩

theorem relax (p : 0 < e) (C : LitRow U e) {W : Set (Outer u.J u.T S)}
    (sub : W ⊆ outside u s S f p C) : Attain u s S f e W := by
  have ex (w) (h : w ∈ W) : ∃ x, x ∉ box f (Indexed.radius e) ∧
      small s S 0 f (zeroRun u p C) 0 x = w := sub h
  choose! X b v using ex
  let V := touched u S f W X
  let a := fun j : ↥V => line e C.val j.val
  have eq (n) (h : n ∈ V) : line e C.val n = blankExtend a n := by simp [blankExtend,h,a]
  refine ⟨X,a,?_,fun w h => ⟨b w h,?_⟩⟩
  · obtain ⟨Y,K,l,t,z⟩ := from_live C V
    exact ⟨Y,K,l,t,fun n hn => (z n hn).trans (eq n hn)⟩
  exact (trial_agrees u s S f p C _ (X w)
    (fun n hn => eq n (include_sample u S f h hn))).symm.trans (v w h)

theorem recover {W : Set (Outer u.J u.T S)} (p : 0 < e) (budget : 6*capacity u S*count u S ≤ e)
    (a : Attain u s S f e W) (t : Solved U e A) :
    ∃ D : LitRow U e, Palette A D.val ∧ W ⊆ outside u s S f p D := by
  obtain ⟨X,v,c,h⟩ := a
  have k : 3*(touched u S f W X).card ≤ e := by
    refine (Nat.mul_le_mul_left 3 (touched_bound u S f W X)).trans ?_
    rw [show 3*(capacity u S*(2*count u S)) = 6*capacity u S*count u S by ring]
    exact budget
  obtain ⟨D,z,j⟩ := complete_cert c k t
  exact ⟨D,z,fun w m => ⟨X w,(h w m).1,(trial_agrees u s S f p D _ _
    (fun n hn => j n (include_sample u S f m hn))).trans (h w m).2⟩⟩

/-- Maximality now refers only to the relaxed test. Empty classes do not
require an exception or an emptiness oracle. -/
theorem relaxed_best (p : 0 < e) (budget : 6*capacity u S*count u S ≤ e)
    {W : Set (Outer u.J u.T S)} (m : Maximal (Attain u s S f e) W)
    (t : Solved U e A) : Best u s S f p W := by
  obtain ⟨D,_,q⟩ := recover u s S f p budget m.1 t
  have a (C : LitRow U e) := relax u s S f p C (Set.Subset.refl _)
  exact ⟨⟨D,Set.Subset.antisymm (m.2 (a D) q) q⟩,fun C l => m.2 (a C) l⟩


theorem empty_test (e : ℕ) : Attain u s S f e ∅ := by
  refine ⟨fun _ => 0,fun _ => (False,False,blankR),?_,by simp⟩
  have eq : touched u S f ∅ (fun _ => 0) = ∅ := by simp [touched]
  generalize blankExtend _ = L
  rw [eq]
  refine ⟨fun _ j => want j.val,fun _ _ _ => 0,?_,?_,?_⟩
  · intro j h
    have t : j < (e+1)*(e+1) := (Nat.lt_succ_of_le h).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    simp [readXBox,retained,blocks,t]
  · simp [sites]
  simp

theorem maximal_test (e : ℕ) : ∃ W, Maximal (Attain u s S f e) W :=
  (Set.toFinite {W | Attain u s S f e W}).exists_maximal ⟨_,empty_test u s S f e⟩

/-- A stage only admits a witness if all its sampled cell addresses are
bounded. This is a mathematical cutoff, not a modulus of convergence. -/
def BoundedTest (e N : ℕ) (W : Set (Outer u.J u.T S)) :=
  ∃ X : Outer u.J u.T S → Tri, ∃ a : ↥(touched u S f W X) → Letter,
    Cert U e (touched u S f W X) (blankExtend a) ∧
    ∀ w ∈ W, X w ∉ box f (Indexed.radius e) ∧
      small s S 0 f (trialRun u e (blankExtend a)) 0 (X w) = w ∧
      ∀ n ∈ reads (T := u.T) u.k S (f (X w)), n ≤ N

open Filter
theorem limit_test (e : ℕ) :
    ∀ᶠ N in atTop, BoundedTest u s S f e N = Attain u s S f e := by
  have a (W : Set (Outer u.J u.T S)) :
      ∀ᶠ N in atTop, BoundedTest u s S f e N W ↔ Attain u s S f e W := by
    have l (N) (h : BoundedTest u s S f e N W) : Attain u s S f e W := by
      obtain ⟨X,b,t,v⟩ := h
      exact ⟨X,b,t,fun w m => ⟨(v w m).1,(v w m).2.1⟩⟩
    by_cases h : Attain u s S f e W
    · obtain ⟨X,b,t,v⟩ := h
      let I := (Set.toFinite W).toFinset.biUnion fun w => reads (T := u.T) u.k S (f (X w))
      filter_upwards [eventually_ge_atTop (I.sup id)] with N z
      refine ⟨l N,fun _ => ⟨X,b,t,fun w hw => ⟨(v w hw).1,(v w hw).2,fun n hn => ?_⟩⟩⟩
      exact (show n ≤ I.sup id from Finset.le_sup (f := id)
        (mem_biUnion.mpr ⟨w,(Set.Finite.mem_toFinset _).mpr hw,hn⟩)).trans z
    exact Eventually.of_forall fun N => ⟨l N,fun q => (h q).elim⟩
  exact (eventually_all.mpr a).mono fun _ h => funext fun W => propext (h W)

#print axioms maximal_test
#print axioms limit_test

#print axioms relax
#print axioms recover
#print axioms relaxed_best
end UniformCodes
end

