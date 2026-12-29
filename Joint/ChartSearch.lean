import SuccessivePivots
import RationalWitness
import ExteriorCertificate

/-! # Evaluating the affine section in the arithmetic language -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open RealEngine

def normal : Triple :=
  ((((1,0,0,-2),0),0),(((0,1,0,-2),0),0),(((0,0,1,-2),0),0))

def start0 : Six := (((0,0,0,1),0),0)

def see (v : Triple) (p : Six) : E :=
  E.rat (dot p start0) + E.z * E.rat (dot p v.2.2) + E.y * E.rat (dot p v.2.1) +
    E.x * E.rat (dot p v.1)

def px (v : Triple) := see v (lift a)
def py (v : Triple) := see v (lift b)
def pw (v : Triple) := see v (lift c)
def pz (v : Triple) := see v (lift d)

def sees (v : Triple) (p : Six) (b : Bool) :=
  if b then RealEngine.lt 0 (see v p) else RealEngine.lt (see v p) 0

noncomputable section
def pt (v : Triple) (x : XYZ) := Slice.plane (dirs v) x

theorem normal_dirs : dirs normal = std := by
  simp [std,dirs,normal,real]
theorem first0 : real start0 = origin := by simp [real,start0,origin]

variable (t : ℝ) (x : XYZ) (v : Triple)

@[simp] theorem see_ok (p : Six) : atE t x (see v p) = hi p (pt v x) := by
  simp only [atE,see,E.val_add,E.val_rat,E.val_x,E.val_y,E.val_z,E.val_mul,pt,Slice.plane,
    map_add,map_smul,dirs,smul_eq_mul,hi_real,← first0]

@[simp] theorem px_ok : atE t x (px v) = (pt v x).1.1.1 := by
  rw [px,see_ok,hi_lift,lo_a]
  rfl
@[simp] theorem py_ok : atE t x (py v) = (pt v x).1.1.2.1 := by
  rw [py,see_ok,hi_lift,lo_b]
  rfl
@[simp] theorem pw_ok : atE t x (pw v) = (pt v x).1.1.2.2.1 := by
  rw [pw,see_ok,hi_lift,lo_c]
  rfl
@[simp] theorem pz_ok : atE t x (pz v) = (pt v x).1.1.2.2.2 := by
  rw [pz,see_ok,hi_lift,lo_d]
  rfl

@[simp] theorem sees_ok (p : Six) (b : Bool) :
    atP t x (sees v p b) ↔ Sign b (hi p (pt v x)) := by
  have z : atE t x 0 = 0 := by
    change (((0:ℕ):ℚ):ℝ) = 0
    simp
  cases b <;> simp [sees,Sign,z]

end
end Stencil
#print axioms Stencil.sees_ok

/-! # A single natural parameter selects the relevant carrier chord -/
namespace RealEngine

noncomputable section
variable (t : ℝ) (x : XYZ)

@[simp] theorem at_const (q : ℚ) : atE t x (E.rat q) = q := rfl
@[simp] theorem at_nat (n : ℕ) : atE t x (E.nat n) = n := E.val_nat .. 
@[simp] theorem at_num (n : ℕ) : atE t x (OfNat.ofNat n) = (n:ℝ) := E.val_num .. 
@[simp] theorem at_zero : atE t x 0 = 0 := by exact (at_num t x 0).trans Nat.cast_zero
@[simp] theorem at_one : atE t x 1 = 1 := by exact (at_num t x 1).trans Nat.cast_one
@[simp] theorem at_two : atE t x 2 = 2 := by exact (at_num t x 2).trans (by norm_num)
@[simp] theorem at_t : atE t x E.t = t := rfl
@[simp] theorem at_x : atE t x E.x = x.1 := rfl
@[simp] theorem at_y : atE t x E.y = x.2.1 := rfl
@[simp] theorem at_z : atE t x E.z = x.2.2 := rfl
@[simp] theorem at_add (a b : E) : atE t x (a+b) = atE t x a + atE t x b := rfl
@[simp] theorem at_neg (a : E) : atE t x (-a) = -atE t x a := rfl
@[simp] theorem at_sub (a b : E) : atE t x (a-b) = atE t x a - atE t x b := E.val_sub ..
@[simp] theorem at_mul (a b : E) : atE t x (a*b) = atE t x a * atE t x b := rfl
@[simp] theorem at_div (a b : E) : atE t x (a/b) = atE t x a / atE t x b := rfl

end
end RealEngine

open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open RealEngine GridCode.Model

def xx (v : Triple) := px v / pw v
def yy (v : Triple) := py v / pw v
def half := E.rat (1/2)
def oneCent := E.rat (1/100)

def chordAt (m arg : E) := (2*m+1)*arg - m*(m+1) - oneCent
def floorTest (arg : E) :=
  disj (RealEngine.le arg half) (conj (RealEngine.le E.t arg) (RealEngine.lt arg (E.t+1)))

def carrierTest (q : ℚ) (v : Triple) :=
  conj (RealEngine.lt 0 (pw v))
    (conj (RealEngine.lt half (xx v)) (RealEngine.lt (chordAt E.t (xx v)) (yy v-oneCent+E.rat q)))

noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k} {q : ℚ} (x : XYZ) (v : Triple)

theorem floor_ok (e : E) (n : ℕ) :
    atP n x (floorTest e) ↔ (1/2 < atE n x e → ⌊atE n x e⌋₊ = n) := by
  simp only [floorTest,at_disj,at_conj,at_le,at_lt,at_t,at_add,at_one,half,at_const,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  by_cases h : 1/2 < atE n x e
  · rw [imp_iff_right h,Nat.floor_eq_iff (by linarith),or_iff_right (not_le_of_gt h)]
  exact iff_of_true (Or.inl (le_of_not_gt h)) (fun a => (h a).elim)

def rx (p : Large) := p.1.1.1 / p.1.1.2.2.1
def ry (p : Large) := p.1.1.2.1 / p.1.1.2.2.1
@[simp] theorem xx_ok (t : ℝ) : atE t x (xx v) = rx (pt v x) := by simp [xx,rx]
@[simp] theorem yy_ok (t : ℝ) : atE t x (yy v) = ry (pt v x) := by simp [yy,ry]

theorem floor_exists : ∃ n : ℕ, atP n x (floorTest (xx v)) := by
  refine ⟨⌊rx (pt v x)⌋₊,(floor_ok ..).mpr ?_⟩
  rw [xx_ok]
  exact fun _ => rfl

theorem chord_ok (n : ℕ) (e : E) : atE n x (chordAt E.t e) = chord n (atE n x e) := by
  simp [chordAt,oneCent,chord]

theorem carrier_ok (w : (q:ℝ) = s.d.e) {n : ℕ} (u : atP n x (floorTest (xx v))) :
    atP n x (carrierTest q v) ↔ shade (Thin s.d) .base (pt v x).1.1 := by
  rw [floor_ok,xx_ok] at u
  change _ ↔ 0 < (pt v x).1.1.2.2.1 ∧ Carrier (rx (pt v x)) (ry (pt v x)-1/100+s.d.e)
  simp only [LocalSamples.carrier_floor,carrierTest,at_conj,at_lt,at_zero,pw_ok,chord_ok,at_add,
    at_sub,half,oneCent,at_const,w,xx_ok,yy_ok,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact and_congr_right fun _ => and_congr_right fun h => by rw [u h]
end
end Stencil
#print axioms Stencil.carrier_ok

/-! # Finite choices without an allocated powerset -/
namespace FiniteWalk
variable {α β : Type}

def every : List α → (List α → Bool) → Bool
  | [], f => f []
  | a :: l, f => every l f && every l (fun m => f (a :: m))

theorem every_ok (l : List α) (f : List α → Bool) :
    every l f = true ↔ ∀ w, w.Sublist l → f w = true := by
  induction l generalizing f with
  | nil => simp [every]
  | cons a l ih =>
    rw [every,Bool.and_eq_true,ih,ih]
    constructor
    · rintro ⟨p,q⟩ w hw
      rcases List.sublist_cons_iff.mp hw with h|⟨u,rfl,h⟩
      · exact p w h
      exact q u h
    exact fun t => ⟨fun w h => t w (h.cons a),fun w h => t _ (h.cons_cons a)⟩

def someOf : List α → (List α → Bool) → Bool
  | [], f => f []
  | a :: l, f => someOf l f || someOf l (fun m => f (a :: m))

theorem someOf_ok (l : List α) (f : List α → Bool) :
    someOf l f = true ↔ ∃ w, w.Sublist l ∧ f w = true := by
  induction l generalizing f with
  | nil => simp [someOf]
  | cons a l ih =>
    rw [someOf,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨w,h,u⟩|⟨w,h,u⟩)
      · exact ⟨w,h.cons a,u⟩
      exact ⟨_,h.cons_cons a,u⟩
    rintro ⟨w,hw,u⟩
    rcases List.sublist_cons_iff.mp hw with h|⟨v,rfl,h⟩
    · exact Or.inl ⟨w,h,u⟩
    exact Or.inr ⟨v,h,u⟩

theorem select (l : List α) (p : α → Prop) :
    ∃ w : List α, w.Sublist l ∧ ∀ i ∈ l, (i ∈ w ↔ p i) := by
  classical
  refine ⟨l.filter (fun a => decide (p a)),List.filter_sublist,?_⟩
  intro i h
  simp [h]

def enumerate : List α → (List α → List β) → List β
  | [], emit => emit []
  | a :: l, emit => enumerate l emit ++ enumerate l (fun m => emit (a :: m))

theorem enumerate_ok (l : List α) (emit : List α → List β) (b : β) :
    b ∈ enumerate l emit ↔ ∃ w, w.Sublist l ∧ b ∈ emit w := by
  induction l generalizing emit with
  | nil => simp [enumerate]
  | cons a l ih =>
    rw [enumerate,List.mem_append,ih,ih]
    constructor
    · rintro (⟨w,h,u⟩|⟨w,h,u⟩)
      · exact ⟨w,h.cons a,u⟩
      exact ⟨_,h.cons_cons a,u⟩
    rintro ⟨w,hw,u⟩
    rcases List.sublist_cons_iff.mp hw with h|⟨v,rfl,h⟩
    · exact Or.inl ⟨w,h,u⟩
    exact Or.inr ⟨v,h,u⟩

end FiniteWalk
#print axioms FiniteWalk.enumerate_ok

/-! # Testing an exact or a positive face of the calibration arrangement -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open RealEngine
abbrev Mark := Option (Six × Bool)
def marks (l : List Six) : List Mark :=
  none :: (l ×ˢ [false,true]).map some

def inspect (q : ℚ) (v : Triple) : Mark → Program
  | none => carrierTest q v
  | some (p,b) => sees v p b

def view (q : ℚ) (v : Triple) (l w : List Mark) (strict : Bool) :=
  Tree.all (fun i => if i ∈ w then inspect q v i else
    if strict then inv (inspect q v i) else yes true) l

def cropTest : Option ℕ → Program
  | none => yes true
  | some n => RealEngine.lt E.x (E.nat n)

def seen (q : ℚ) (v : Triple) (l : List Six) (w : List Mark) (strict : Bool) (r : Option ℕ) :=
  quickSome (conj (floorTest (xx v)) (conj (cropTest r) (view q v (marks l) w strict)))

noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k} {q : ℚ}
variable {l : List Six} {w : List Mark}
def bit (s : Size k) (p : Large) : Mark → Prop
  | none => shade (GridCode.Model.Thin s.d) .base p.1.1
  | some (h,b) => Sign b (hi h p)

def Fits (s : Size k) (p : Large) (l : List Six) (w : List Mark) (strict : Bool) :=
  ∀ i ∈ marks l, (i ∈ w → bit s p i) ∧ (strict = true → bit s p i → i ∈ w)

def below (r : Option ℕ) (x : XYZ) := ∀ n : ℕ, r = some n → x.1 < n

@[simp] theorem below_none (x : XYZ) : below none x := by simp [below]
@[simp] theorem below_some (n : ℕ) (x : XYZ) : below (some n) x ↔ x.1 < n := by simp [below]

theorem inspect_ok (a : (q:ℝ) = s.d.e) {n : ℕ} {x : XYZ} {v : Triple}
    (u : atP n x (floorTest (xx v))) (i : Mark) :
    atP n x (inspect q v i) ↔ bit s (pt v x) i := by
  rcases i with _|⟨p,b⟩
  · exact carrier_ok x v a u
  exact sees_ok ..

theorem view_ok (a : (q:ℝ) = s.d.e) {n : ℕ} {x : XYZ} {v : Triple}
    (u : atP n x (floorTest (xx v))) (strict : Bool) :
    atP n x (view q v (marks l) w strict) ↔ Fits s (pt v x) l w strict := by
  rw [view,at_all]
  unfold Fits
  refine forall_congr' (fun i => forall_congr' (fun _ => ?_))
  by_cases b : i ∈ w <;> cases strict <;> simp [b,inspect_ok a u]

theorem seen_ok (a : (q:ℝ) = s.d.e) {v : Triple} {strict : Bool} {r : Option ℕ} :
    seen q v l w strict r = true ↔
      ∃ x : XYZ, below r x ∧ Fits s (pt v x) l w strict := by
  have c (x : XYZ) (n : ℕ) : atP n x (cropTest r) ↔ below r x := by
    cases r <;> simp [cropTest]
  simp only [seen,quickSome_eq,someNat_ok,at_conj,c]
  constructor
  · rintro ⟨n,x,u,b,h⟩
    exact ⟨x,b,(view_ok a u strict).mp h⟩
  rintro ⟨x,b,h⟩
  obtain ⟨n,u⟩ := floor_exists x v
  exact ⟨n,x,u,b,(view_ok a u strict).mpr h⟩

@[simp] theorem has_none : (none : Mark) ∈ marks l := List.mem_cons_self

@[simp] theorem has_some (v : Six) (b : Bool) :
    (some (v,b):Mark) ∈ marks l ↔ v ∈ l := by
  cases b <;> simp [marks,List.mem_product]

theorem relay (p r : Large) :
    (∀ i ∈ marks l, bit s p i → bit s r i) ↔
    ∀ i, Active s (tests l) p i → Active s (tests l) r i := by
  constructor
  · rintro h (_|⟨⟨f,m⟩,b⟩)
    · exact h _ has_none
    obtain ⟨v,u,rfl⟩ := member.mp m
    exact h _ ((has_some _ _).mpr u)
  rintro h (_|⟨v,b⟩) g
  · exact h none
  exact h (some (⟨_,has_tests l v ((has_some _ _).mp g)⟩,b))

theorem relay_eq (p r : Large) :
    (∀ i ∈ marks l, bit s p i ↔ bit s r i) ↔
    Active s (tests l) p = Active s (tests l) r := by
  have t := relay (s := s) (l := l) p r
  have u := relay (s := s) (l := l) r p
  constructor
  · intro h
    exact funext fun i => propext
      ⟨t.mp (fun j a => (h j a).mp) i,u.mp (fun j a => (h j a).mpr) i⟩
  intro e i a
  exact ⟨t.mpr (by rw [e]; exact fun _ => id) i a,u.mpr (by rw [e]; exact fun _ => id) i a⟩

end
end Stencil
#print axioms Stencil.seen_ok
#print axioms Stencil.relay_eq

/-! # Decidable calibration of a rational chart -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open FiniteWalk RealEngine

def passes (l : List Six) (q : ℚ) (v : Triple) :=
  every (marks l) fun w =>
    !seen q normal l w true none || seen q v l w false none

def coversAll (l : List Six) (q : ℚ) (v : Triple) (n : ℕ) :=
  every (marks l) fun w =>
    !seen q v l w true none || seen q v l w true (some n)

def accept (l : List Six) (q : ℚ) (v : Triple) (n : ℕ) :=
  pivots l v && passes l q v && coversAll l q v n

noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k} {q : ℚ}
variable {l : List Six} {v : Triple} {n : ℕ}

theorem bool_imp (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
  cases b <;> simp

theorem strict_at {p : Large} {w : List Mark} :
    Fits s p l w true ↔ ∀ i ∈ marks l, i ∈ w ↔ bit s p i := by
  simp only [Fits,forall_const]
  exact ⟨fun g i h => ⟨(g i h).1,(g i h).2⟩,fun g i h => ⟨(g i h).mp,(g i h).mpr⟩⟩

theorem passes_ok (a : (q:ℝ) = s.d.e) :
    passes l q v = true ↔ Trace s (tests l) (dirs v) := by
  simp only [passes,every_ok,bool_imp,seen_ok a,below_none,true_and,strict_at]
  unfold Trace
  simp only [pt,normal_dirs]
  constructor
  · intro g x
    obtain ⟨w,h,e⟩ := select (marks l) (bit s (Slice.plane std x))
    obtain ⟨y,u⟩ := g w h ⟨x,e⟩
    refine ⟨y,(relay ..).mp ?_⟩
    exact fun i hi t => (u i hi).1 ((e i hi).mpr t)
  rintro g w _ ⟨x,e⟩
  obtain ⟨y,u⟩ := g x
  refine ⟨y,fun i hi => ⟨fun h => (relay ..).mpr u i hi ((e i hi).mp h),?_⟩⟩
  simp

theorem coversAll_ok (a : (q:ℝ) = s.d.e) :
    coversAll l q v n = true ↔ Crop s (tests l) (dirs v) n := by
  simp only [coversAll,every_ok,bool_imp,seen_ok a,below_none,true_and,strict_at,below_some]
  unfold Crop
  constructor
  · intro g x
    obtain ⟨w,h,e⟩ := select (marks l) (bit s (pt v x))
    obtain ⟨y,b,u⟩ := g w h ⟨x,e⟩
    exact ⟨y,b,(relay_eq ..).mp (fun i hi => (u i hi).symm.trans (e i hi))⟩
  rintro g w _ ⟨x,e⟩
  obtain ⟨y,b,u⟩ := g x
  exact ⟨y,b,fun i hi => (e i hi).trans ((relay_eq ..).mpr u i hi).symm⟩

theorem accept_ok (a : (q:ℝ) = s.d.e) :
    accept l q v n = true ↔ Chain (tests l) (dirs v) ∧ Trace s (tests l) (dirs v) ∧
      Crop s (tests l) (dirs v) n := by
  rw [accept,Bool.and_eq_true,Bool.and_eq_true,pivots_ok,passes_ok a,coversAll_ok a,and_assoc]

theorem accept_exists (l : List Six) (a : (q:ℝ) = s.d.e) :
    ∃ v n, accept l q v n = true := by
  obtain ⟨v,n,h⟩ := found s (tests l)
  exact ⟨v,n,(accept_ok a).mpr h⟩

end
end Stencil
#print axioms Stencil.accept_ok
#print axioms Stencil.accept_exists

/-! # Selection of a rational chart using only natural-number search

First select the directions. Then select a cutoff for just that chart.
The witness of existence is used only in the proof of termination.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

abbrev Candidate := Triple × ℕ

section
variable {α : Type} [Encodable α] {p : α → Bool}

def probeChoice (p : α → Bool) (n : ℕ) :=
  match (Encodable.decode n : Option α) with
  | none => false
  | some v => p v

theorem attainable (h : ∃ x, p x = true) : ∃ n, probeChoice p n = true := by
  obtain ⟨v,t⟩ := h
  refine ⟨Encodable.encode v,?_⟩
  rw [probeChoice,Encodable.encodek]
  exact t

def choose (d : α) (p : α → Bool) (h : ∃ x, p x = true) :=
  (Encodable.decode (Nat.find (attainable h))).getD d

theorem choose_ok (d : α) (h : ∃ x, p x = true) : p (choose d p h) = true := by
  have b := Nat.find_spec (attainable h)
  rw [probeChoice] at b
  unfold choose
  cases e : (Encodable.decode (Nat.find (attainable h)) : Option α) <;> simp [e] at b ⊢
  exact b
end

def suitable (l : List Six) (q : ℚ) (v : Triple) := pivots l v && passes l q v
def Searchable (l : List Six) (q : ℚ) := ∃ v r, accept l q v r = true
variable {l : List Six} {q : ℚ}

theorem has_direction (h : Searchable l q) : ∃ v, suitable l q v = true := by
  obtain ⟨v,n,h⟩ := h
  exact ⟨v,(Bool.and_eq_true _ _ |>.mp h).1⟩

def pickDirs (l : List Six) (q : ℚ) (h : Searchable l q) : Triple :=
  choose normal (suitable l q) (has_direction h)

theorem pickDirs_ok (h : Searchable l q) :
    pivots l (pickDirs l q h) = true ∧ passes l q (pickDirs l q h) = true :=
  (Bool.and_eq_true _ _).mp (choose_ok normal (has_direction h))

def Croppable (l : List Six) (q : ℚ) :=
  ∀ v : Triple, ∃ n : ℕ, coversAll l q v n = true

def search (l : List Six) (q : ℚ) (h : Searchable l q) (c : Croppable l q) : Candidate :=
  let d := pickDirs l q h
  (d,Nat.find (c d))

theorem search_ok (h : Searchable l q) (c : Croppable l q) :
    accept l q (search l q h c).1 (search l q h c).2 = true := by
  simp only [search,accept,Bool.and_eq_true]
  exact ⟨pickDirs_ok h,Nat.find_spec (c _)⟩

noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k}

theorem croppable (l : List Six) (a : (q:ℝ) = s.d.e) : Croppable l q := by
  intro v
  obtain ⟨R,j⟩ := cutoff (fun x => Active s (tests l) (Slice.plane (dirs v) x))
  obtain ⟨n,g⟩ := exists_nat_gt R
  refine ⟨n,(coversAll_ok a).mpr (fun x => ?_)⟩
  obtain ⟨y,b,t⟩ := j x
  exact ⟨y,b.trans g,t⟩

theorem dirs_rat (v : Triple) : dirs v ∈ pts :=
  ⟨rational_real v.1,rational_real v.2.1,rational_real v.2.2⟩

theorem chart_ok {T : Type} [Finite J] {r : Rules J T} (i : J) (bad : T → Prop)
    (a : (q:ℝ) = s.d.e) {v : Candidate} (h : accept l q v.1 v.2 = true) :
    TransferCE.Chart r s (tests l) i bad (dirs v.1) v.2 := by
  obtain ⟨ch,p,c⟩ := (accept_ok a).mp h
  exact accepted i bad ch p c

end
end Stencil
#print axioms Stencil.search_ok
#print axioms Stencil.chart_ok

