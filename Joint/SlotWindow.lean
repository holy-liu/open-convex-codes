import ExactGeneration
import SemanticGrowth

/-! # Only dyadic addresses can change a slot

The position-dependent part of the emitted code uses a single
distinguished axis. We compare only those probes. The resulting
constants do not involve any other prime or the chart.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Model ExteriorGeometry FullImage
open GridCode.Board.Slice
open scoped Classical
noncomputable section
namespace SlotCount
variable {J : Type} {k : J → ℕ} {i : J} {p : Large} {j : ℕ}

def doubles := RelayBoard.axis 2 (fun _ : Unit => 2)
def probe (u : Slot) : Probe (Option Unit) :=
  (u.1.map (fun b => (none,b)),u.2)

theorem bounds : Bounds doubles 4 := by
  refine ⟨by decide,?_,?_⟩ <;> intro l <;> cases l <;> decide +revert

def response (d : Width) (p : Large) (u : Slot) (c : ℕ → Bool) :=
  0 < u.2.ww p.1.1 ∧
  Hue d c true (ExteriorGeometry.xx doubles (probe u) p.1.1) (ExteriorGeometry.yy doubles (probe u) p.1.1)

theorem flag_eq (s : Size k) (e : k i = 2) (p : Large) (u : Slot) (j : ℕ) :
    slotWord s i j p u ↔ response s.d p u (flag k i j) := by
  rcases u with ⟨_|(_|_),l⟩ <;>
    simp only [slotWord,slotField,response,shade,probe,Option.map_none,Option.map_some,
      ExteriorGeometry.xx,ExteriorGeometry.yy,ExteriorGeometry.ax,ExteriorGeometry.dy,rawX,rawY,Nat.cast_one,one_pow,div_one,rise,arrive,doubles,
      RelayBoard.axis,e]

theorem neutral_eq (s : Size k) (e : k i = 2) (p : Large) (u : Slot) :
    CrossReadout.dark s i p u ↔ response s.d p u (fun _ => false) := by
  rcases u with ⟨_|(_|_),l⟩ <;>
    simp only [CrossReadout.dark,CrossReadout.off,response,shade,probe,Option.map_none,
      Option.map_some,ExteriorGeometry.xx,ExteriorGeometry.yy,ExteriorGeometry.ax,ExteriorGeometry.dy,rawX,rawY,Nat.cast_one,one_pow,div_one,rise,arrive,
      doubles,RelayBoard.axis,e]

theorem same_response (d : Width) (p : Large) (u : Slot) (c : ℕ → Bool)
    (a : active doubles p.1.1 (probe u) → c (addr doubles p.1.1 (probe u)) ≠ true) :
    response d p u c ↔ response d p u (fun _ => false) := by
  apply and_congr_right
  intro w
  let m : ℝ := addr doubles p.1.1 (probe u)
  let x := ExteriorGeometry.xx doubles (probe u) p.1.1
  let y := ExteriorGeometry.yy doubles (probe u) p.1.1
  have h (f : ℕ → Bool) (v : active doubles p.1.1 (probe u) →
      f (addr doubles p.1.1 (probe u)) ≠ true) :
      check d false x y m False ↔ Hue d f true x y :=
    check_hue f true false (fun b => ⟨rfl,iff_of_false id (v ⟨w,b⟩)⟩)
  exact (h c a).symm.trans (h (fun _ => false) (by simp))

theorem address (s : Size k) (e : k i = 2)
    (a : slotWord s i j p ≠ CrossReadout.dark s i p) :
    ∃ u, active doubles p.1.1 (probe u) ∧ addr doubles p.1.1 (probe u) = 2^j := by
  by_contra! h
  apply a
  funext u
  apply propext
  rw [flag_eq s e,neutral_eq s e]
  exact same_response _ _ _ _ (fun v => by simp [flag,e,h u v])

end SlotCount
end
#print axioms SlotCount.address

/-! # Seven consecutive positions suffice globally, three in the tail -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model ExteriorGeometry FullImage
noncomputable section
namespace SlotCount

theorem multiplier {a : ℕ} (h : RelayBoard.scale 2 (fun _ : Unit => 2) a) :
    1 ≤ a ∧ a ≤ 4 := by
  rcases h with rfl|⟨i,h|h⟩
  · decide
  · rw [h]
    cases i <;> norm_num [RelayBoard.axis]
  rw [h]
  cases i <;> norm_num [RelayBoard.axis]

theorem comparison {m n : ℕ} (h : RelayBoard.ComparableAt 2
    (fun _ : Unit => 2) (20*4) (2^m) (2^n)) :
    2^m ≤ 4 * 2^n + 80 := by
  obtain ⟨u,v,a,b,_,_,d⟩ := h
  have x := Nat.mul_le_mul_right (2^m) (multiplier a).1
  have y := Nat.mul_le_mul_right (2^n) (multiplier b).2
  unfold Nat.dist at d
  omega

theorem small_gap {m n : ℕ} (h : 2^m ≤ 4 * 2^n + 80) :
    m < n + 7 ∧ (5 ≤ n → m < n + 3) := by
  constructor
  · by_contra! a
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) a
    rw [pow_add] at g
    have d : 0 < (2:ℕ)^n := by positivity
    norm_num at g
    omega
  intro p
  by_contra! a
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) a
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) p
  rw [pow_add] at g
  norm_num at g d
  omega

theorem window {J : Type} {k : J → ℕ} {i : J} {p : Large} {m n : ℕ}
    (s : Size k) (e : k i = 2)
    (a : slotWord s i m p ≠ CrossReadout.dark s i p)
    (b : slotWord s i n p ≠ CrossReadout.dark s i p) :
    m < n + 7 ∧ (5 ≤ n → m < n + 3) := by
  obtain ⟨u,g,x⟩ := address s e a
  obtain ⟨v,h,y⟩ := address s e b
  have d := compare_active bounds g h
  unfold doubles at x y
  rw [x,y] at d
  exact small_gap (comparison d)

end SlotCount
end
#print axioms SlotCount.window

/-! # A fixed-size description plus a single position -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model ExteriorGeometry FullImage Set
open scoped Classical
noncomputable section
namespace SlotCount
variable {A : Type} {e : ℕ}

abbrev Strip (A : Type) := A × (Fin 7 → A)

def read (c : Fin (e+1)) (s : Strip A) (j : Fin (e+1)) :=
  if h : c.val ≤ j.val ∧ j.val < c.val + 7 then
    s.2 ⟨j.val-c.val,by omega⟩
  else s.1

theorem compress (f : Fin (e+1) → A) (a : A)
    (h : ∀ i j, f i ≠ a → f j ≠ a → i.val < j.val + 7) :
    ∃ c s, read c s = f := by
  let S := Finset.univ.filter (fun i => f i ≠ a)
  by_cases u : S.Nonempty
  · let c := S.min' u
    have t : f c ≠ a := (Finset.mem_filter.mp (S.min'_mem u)).2
    let w := fun j : Fin 7 => if h : c.val + j.val < e+1 then
      f ⟨c.val+j.val,h⟩ else a
    refine ⟨c,(a,w),funext fun i => ?_⟩
    simp only [read]
    split
    next y =>
      have d : c.val + (i.val - c.val) = i.val := Nat.add_sub_of_le y.1
      dsimp only [w]
      rw [dif_pos (show c.val + (i.val-c.val) < e+1 by rw [d]; exact i.isLt)]
      exact congrArg f (Fin.ext d)
    next y =>
      by_contra v
      have r : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm v⟩
      exact y ⟨S.min'_le i r,h _ _ (Ne.symm v) t⟩
  refine ⟨0,(a,fun _ => a),funext fun i => ?_⟩
  have v : f i = a := by
    by_contra w
    exact u ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,w⟩⟩
  simp [read,v]

abbrev Data (S : TestSet) :=
  Board.Word (ExactBoard.Main S) × Strip (Board.Word Slot)

def unpack {S : TestSet} (x : Fin (e+1) × Data S) : ExactBoard.Pattern S e :=
  (x.2.1,read x.1 x.2.2)

theorem short {S : TestSet} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k} {C : ℕ} :
    ExactBoard.words s S D R C e ⊆ Set.range unpack := by
  rintro w (⟨p,_,rfl⟩|⟨v,_,rfl⟩)
  · have x : ExactBoard.k ExactBoard.i = 2 := rfl
    let q := clip D R p
    let f := FullImage.slots s ExactBoard.i (clip D R) e p
    obtain ⟨c,b,r⟩ := compress f (CrossReadout.dark s ExactBoard.i q)
      (fun _ _ h k => (window s x h k).1)
    refine ⟨(c,_,b),Prod.ext rfl r⟩
  obtain ⟨c,b,r⟩ := compress (fun _ : Fin (e+1) => v.2) v.2
    (fun _ _ u _ => (u rfl).elim)
  exact ⟨(c,v.1,b),Prod.ext rfl r⟩

end SlotCount
end
#print axioms SlotCount.compress
#print axioms SlotCount.short

/-! # Linear growth of the distinct nonempty codewords -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem count {p : Instance}
    (h : ExactBoard.Print (ExactBoard.words s S D R C e) p) :
    rows p ≤ (e+1) * Nat.card (Data S) := by
  let f (u : Fin (e+1) × Data S) := {i : Fin p.1 | ExactBoard.has (unpack u) (h.label i)}
  have v : support p ⊆ f '' Set.univ := by
    rintro _ ⟨⟨L,u,rfl⟩,_⟩
    obtain ⟨w,g,t⟩ := h.sound _ u
    obtain ⟨d,rfl⟩ := short g
    exact ⟨d,Set.mem_univ _,Set.ext fun i => (t i).symm⟩
  have z := (Set.ncard_le_ncard v).trans (Set.ncard_image_le (f := f))
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin] at z
  exact z

end SlotCount

open SlotCount
namespace ExactCompiler
attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem assemble_rows (l : List Six) (j : ℕ) :
    let C := certificate l (calibrated l)
    rows (assemble l j) ≤ (rowAt (boxSize C) j + 1) * Nat.card (Data (tests l)) := by
  let C := certificate l (calibrated l)
  obtain ⟨b,h,_⟩ := row_ok (boxSize C) j
  exact SlotCount.count (faithful (compatible l (calibrated l)) b
    (show ExactBoard.padding C ≤ PrefixMachine.radius (rowAt (boxSize C) j) by
      rw [← box_eq]; exact h))

theorem linear_rows :
    ∃ b c : ℕ, ∀ j, rows (generate j) ≤ (Nat.pair j b + 1) * c :=
  ⟨extra (boxSize (certificate vectors (calibrated vectors))),
    Nat.card (Data (tests vectors)),assemble_rows vectors⟩

end ExactCompiler
end
#print axioms SlotCount.count
#print axioms ExactCompiler.linear_rows

