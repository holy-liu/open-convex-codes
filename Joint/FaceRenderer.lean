import FaceTransport
import JointExterior

/-! # A compositional specification of a finite renderer

Completeness and soundness are stated with respect to physical labels.
Duplicate encodings of the same label or the same word are harmless.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

variable {V H : Type} {l : List Six} {s : Size k} {e : ℕ} {f : V → T}

structure Renders (f : V → T) (r : Sweep (Pixel J V l e)) (W : Set (Joint J T (tests l) e)) :
    Prop where
  sound : ∀ z ∈ r, ∃ w ∈ W, Matches f z w
  full : ∀ w ∈ W, ∃ z ∈ r, Matches f z w

namespace Renders
variable {r t : Sweep (Pixel J V l e)} {W Y : Set (Joint J T (tests l) e)}

theorem union (p : Renders f r W) (q : Renders f t Y) : Renders f (r.union t) (W ∪ Y) := by
  constructor
  · intro z h
    rcases (Sweep.mem_union ..).mp h with a|a
    · obtain ⟨w,g,b⟩ := p.sound z a
      exact ⟨w,Or.inl g,b⟩
    obtain ⟨w,g,b⟩ := q.sound z a
    exact ⟨w,Or.inr g,b⟩
  rintro w (h|h)
  · obtain ⟨z,g,b⟩ := p.full w h
    exact ⟨z,(Sweep.mem_union ..).mpr (Or.inl g),b⟩
  obtain ⟨z,g,b⟩ := q.full w h
  exact ⟨z,(Sweep.mem_union ..).mpr (Or.inr g),b⟩

theorem bind {p : Sweep H} {g : H → Sweep (Pixel J V l e)}
    {A : H → Set (Joint J T (tests l) e)} (t : ∀ i ∈ p, Renders f (g i) (A i))
    (u : ∀ w, w ∈ W ↔ ∃ i ∈ p, w ∈ A i) : Renders f (p.bind g) W := by
  constructor
  · intro z h
    obtain ⟨i,j,b⟩ := Sweep.mem_bind.mp h
    obtain ⟨w,c,v⟩ := (t i j).sound z b
    exact ⟨w,(u w).mpr ⟨i,j,c⟩,v⟩
  intro w h
  obtain ⟨i,j,b⟩ := (u w).mp h
  obtain ⟨z,c,v⟩ := (t i j).full w b
  exact ⟨z,Sweep.mem_bind.mpr ⟨i,j,c⟩,v⟩

end Renders

def exterior [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e : ℕ) (m : Probe J → E) (n : ℕ) (p : Program)
    (u : Probe J → Bool) (color : Probe J → V → Bool) : Sweep (Pixel J V l e) :=
  ((snapshot l js k q v m n p).keep (selects js u)).map fun a =>
    emit a i color (fun _ _ => false)

noncomputable section
variable {js : List J} {q : ℚ} {v : Candidate} {U : Set (Probe J)}
variable {m : U → ℝ} {x : U → T} {i : J} {u : Probe J → Bool}

def Images (s : Size k) (l : List Six) (v : Candidate) (i : J) (e : ℕ)
    (U : Set (Probe J)) (m : U → ℝ) (x : U → T) (P : XYZ → Prop) :=
  FullImage.lift (tests l) e '' {w | ∃ y, P y ∧ witness s (tests l) i U m x w (sectionAt v y)}

theorem exterior_ok [DecidableEq J] (c : Listed js) (a : (q:ℝ) = s.d.e)
    {r : Probe J → E} {n : ℕ} {p : Program} {P : XYZ → Prop} {color : Probe J → V → Bool}
    (domain : ∀ y, atP n y p ↔ P y)
    (shift : ∀ y, values n r y = extendNum U m)
    (mask : ∀ j, u j = true ↔ j ∈ U)
    (paint : ∀ j z, color j z = true ↔ extendCell U x j (f z)) :
    Renders f (exterior l js k q v i e r n p u color) (Images s l v i e U m x P) := by
  constructor
  · intro z h
    obtain ⟨b,d,rfl⟩ := Sweep.mem_map.mp h
    obtain ⟨g,t⟩ := Sweep.mem_keep.mp d
    obtain ⟨y,p0,w⟩ := snap_sound c a g
    rw [shift] at w
    have h0 := w.request.mp ((selects_ok c mask).mp t)
    exact ⟨_,⟨_,⟨y,(domain y).mp p0,h0.1,h0.2,rfl⟩,rfl⟩,w.lift i f color _ paint⟩
  rintro _ ⟨w,⟨y,g,h,j,m0⟩,rfl⟩
  obtain ⟨b,hb,z⟩ := snap_full c a l v r ((domain y).mpr g)
  rw [shift] at z
  have k0 := (selects_ok c mask).mpr (z.request.mpr ⟨h,j⟩)
  subst w
  exact ⟨_,Sweep.mem_map.mpr ⟨b,Sweep.mem_keep.mpr ⟨hb,k0⟩,rfl⟩,z.lift i f color _ paint⟩
end
end FaceProgram
#print axioms FaceProgram.exterior_ok

/-! # The empty mask and a specified progression of nonempty requests -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

variable {V : Type} {s : Size k} {q : ℚ} {l : List Six} {js : List J}
variable {v : Candidate} {i : J} {e N : ℕ} {f : V → T}

def cold [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e N : ℕ) : Sweep (Pixel J V l e) :=
  exterior l js k q v i e (fun _ => 0) 0 (inv (inBox v N)) (fun _ => false) (fun _ _ => false)

def maskE (u : Probe J → Bool) (r : Probe J → E) := fun j => if u j then r j else 0
def maskB (u : Probe J → Bool) (y : Probe J → V → Bool) := fun j z => u j && y j z

def hot [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (i : J) (e C : ℕ) (u : Probe J → Bool) (m d : Probe J → ℕ)
    (y : Probe J → V → Bool) : Sweep (Pixel J V l e) :=
  exterior l js k q v i e (maskE u (affine m d)) C (yes true) u (maskB u y)

noncomputable section
variable [DecidableEq J]

theorem cold_ok (c : Listed js) (a : (q:ℝ) = s.d.e) :
    Renders f (cold l js k q v i e N)
      (FullImage.lift (tests l) e '' coldWords s (tests l) i (sectionAt v) N) := by
  change Renders f _ (Images s l v i e ∅ (fun _ => 0) (emptyCells J T)
    (fun y => y ∉ box (sectionAt v) N))
  unfold cold
  refine exterior_ok c a ?_ ?_ ?_ ?_
  · intro x
    rw [at_inv,inBox_ok]
  · intro x
    funext j
    simp [values,extendNum]
  · simp
  simp [extendCell]

def support (u : Probe J → Bool) := {i | u i = true}
def alongAt (u : Probe J → Bool) (m d : Probe J → ℕ) (C : ℕ) :=
  fun j : support u => ((m j.val + C*d j.val:ℕ):ℝ)

theorem hot_ok (c : Listed js) (a : (q:ℝ) = s.d.e)
    {u : Probe J → Bool} {m d : Probe J → ℕ} {C : ℕ}
    {y : Probe J → V → Bool} {z : support u → T}
    (paint : ∀ j : support u, ∀ t, y j.val t = true ↔ z j = f t) :
    Renders f (hot l js k q v i e C u m d y)
      (Images s l v i e (support u) (alongAt u m d C) z (fun _ => True)) := by
  refine exterior_ok c a ?_ ?_ (fun _ => Iff.rfl) ?_
  · simp
  · intro x
    funext j
    by_cases h : u j = true
    · have g : j ∈ support u := h
      simp [values,maskE,h,affine,extendNum,g,alongAt]
    have g : j ∉ support u := h
    simp [values,maskE,h,extendNum,g]
  intro j t
  by_cases h : u j = true
  · have g : j ∈ support u := h
    simpa only [maskB,h,Bool.true_and,extendCell,dif_pos g] using paint ⟨j,g⟩ t
  have g : j ∉ support u := h
  simp [maskB,h,extendCell,g]
end
end FaceProgram
#print axioms FaceProgram.cold_ok
#print axioms FaceProgram.hot_ok

/-! # The finite interior, including all input slots -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

variable {V : Type} {l : List Six} {js : List J} {s : Size k} {q : ℚ}
variable {v : Candidate} {i : J} {e N K : ℕ} {f : V → T} {r : Rules J T}

def interior [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (i : J) (e N : ℕ) (color : ℕ → V → Bool) : Sweep (Pixel J V l e) :=
  (arrays js (ExteriorGeometry.lim N)).bind fun m =>
    ((snapshot l js k q v (constant m) 0 (inBox v N)).keep (localOK js)).map fun a =>
      emit a i (fun j => color (m j)) (fun n j => flag k i n (m j))

noncomputable section
variable {a : Answer J} {p : Large} {m : Probe J → ℕ}
def Indexed (k : J → ℕ) (p : Large) (m : Probe J → ℕ) :=
  ∀ j, active k p.1.1 j → m j = addr k p.1.1 j

theorem Accurate.indexed (c : Listed js) (h : Accurate l s p (fun j => (m j:ℝ)) a) :
    localOK js a = true ↔ Indexed k p m := by
  rw [h.localRequest c]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro b
  exact (center_iff b.2.1 _).trans eq_comm

theorem Accurate.slot (h : Accurate l s p (fun j => (m j:ℝ)) a) (d : Indexed k p m)
    (i : J) (n : ℕ) (t : Slot) :
    slotBit a i (fun j => flag k i n (m j)) t = true ↔ slotWord s i n p t := by
  rw [slotBit,h.panel _ _ _ Iff.rfl]
  have u := test_eq s p.1.1 (fun j => (m j:ℝ)) (slotProbe i t) (flag k i n) true
    (v := flag k i n (m (slotProbe i t)) = true) (fun b => by rw [d _ b]; simp)
  refine u.trans ?_
  rcases t with ⟨_|(_|_),j⟩
  · simp only [slotProbe,Option.map_none,slotWord,shade,slotField,ExteriorGeometry.xx,
      ExteriorGeometry.yy,ax,dy,rawX,rawY,Nat.cast_one,one_pow,div_one]
  · simp only [slotProbe,Option.map_some,slotWord,shade,slotField,ExteriorGeometry.xx,
      ExteriorGeometry.yy,ax,dy,rawX,rawY,Nat.cast_one,div_one,rise]
  rfl

theorem Accurate.inside {x : XYZ} {color : ℕ → V → Bool}
    (h : Accurate l s (sectionAt v x) (fun j => (m j:ℝ)) a)
    (d : Indexed k (sectionAt v x) m) (u : Run k r)
    (t : ∀ n z, color n z = true ↔ u.val n = f z) :
    Matches f (emit a i (fun j => color (m j)) (fun n j => flag k i n (m j)))
      (whole s (tests l) i (sectionAt v) e u 0 x) := by
  rintro (b|⟨n,j⟩)
  · have p0 := h.main i f (fun j => color (m j)) (fun j z => u.val (m j) = z)
      (fun j z => t (m j) z) b
    rw [viewed_eq _ _ _ _ _ _ u (fun j b => by rw [d j b]; simp)] at p0
    exact p0
  exact h.slot d i n.val j

attribute [local irreducible] snapshot arrays
theorem interior_ok [DecidableEq J] (c : Listed js) (b : Bounds k K) (a : (q:ℝ) = s.d.e)
    (u : Run k r) {color : ℕ → V → Bool} (t : ∀ n z, color n z = true ↔ u.val n = f z) :
    Renders f (interior l js k q v i e N color)
      (whole s (tests l) i (sectionAt v) e u 0 '' box (sectionAt v) N) := by
  constructor
  · intro z h
    obtain ⟨w,_,g⟩ := Sweep.mem_bind.mp h
    obtain ⟨r,j,rfl⟩ := Sweep.mem_map.mp g
    obtain ⟨p,d⟩ := Sweep.mem_keep.mp j
    obtain ⟨x,hx,y⟩ := snap_sound c a p
    rw [show values 0 (constant w) x = fun j => (w j:ℝ) from funext (value_constant x)] at y
    exact ⟨_,⟨x,(inBox_ok ..).mp hx,rfl⟩,y.inside ((y.indexed c).mp d) u t⟩
  rintro _ ⟨x,hx,rfl⟩
  classical
  let p := sectionAt v x
  let w (j : Probe J) := if active k p.1.1 j then addr k p.1.1 j else 0
  have e0 : Indexed k p w := fun j jh => if_pos jh
  have g : w ∈ arrays js (ExteriorGeometry.lim N) := by
    apply (arrays_ok c).mpr
    intro j
    unfold w
    split
    next h => exact h.limit b hx
    exact Nat.zero_le _
  obtain ⟨z,hz,y⟩ := snap_full c a l v (constant w) ((inBox_ok (↑(0:ℕ)) x v N).mpr hx)
  rw [show values 0 (constant w) x = fun j => (w j:ℝ) from funext (value_constant x)] at y
  refine ⟨_,?_,y.inside e0 u t⟩
  exact Sweep.mem_bind.mpr ⟨w,g,Sweep.mem_map.mpr
    ⟨z,Sweep.mem_keep.mpr ⟨hz,(y.indexed c).mpr e0⟩,rfl⟩⟩

end
end FaceProgram
#print axioms FaceProgram.interior_ok

