import ActiveStrip

/-! # A real-coordinate test for every panel

The only nonpolynomial operation in the model is integer sampling.
When a sample is active, two adjacent chords and one tangent suffice.
Outside the strip the field has the same value for every palette.
-/
open GridCode GridCode.Board GridCode.Model GridCode.Pen LocalSamples
noncomputable section
namespace ExteriorGeometry
variable {T : Type} {x y z m : ℝ} {d : Width}

def line (m x : ℝ) := (2*m+1)*x-m*(m+1)-1/100
def touch (m x : ℝ) := 2*m*x-m^2+1/10

def center (x m : ℝ) := m ≤ x+1/2 ∧ x+1/2 < m+1

theorem center_iff (hx : 1/2 < x) (n : ℕ) : center x n ↔ nearest x = n :=
  (Nat.floor_eq_iff (by linarith : 0 ≤ x+1/2)).symm

theorem two_chords (hx : 1/2 < x) :
    Carrier x z ↔ line (nearest x) x < z ∧ line (nearest x - 1) x < z := by
  have p := (rounding hx).1
  have prev : line (nearest x - 1) x = chord (nearest x - 1) x := by
    unfold line chord
    rw [Nat.cast_sub p,Nat.cast_one]
  rw [prev]
  constructor
  · intro h
    exact ⟨h.2 _,h.2 _⟩
  rintro ⟨l,u⟩
  rw [carrier_floor]
  refine ⟨hx,?_⟩
  have h1 := (rounding hx).2
  have f := Nat.floor_le (by linarith : 0 ≤ x)
  have g := Nat.lt_floor_add_one x
  have a : ⌊x⌋₊ < nearest x + 1 := by
    have w : (⌊x⌋₊:ℝ) < (nearest x:ℝ)+1 := by linarith
    exact_mod_cast w
  have b : nearest x < ⌊x⌋₊ + 2 := by
    have w : (nearest x:ℝ) < (⌊x⌋₊:ℝ)+2 := by linarith
    exact_mod_cast w
  rcases (show ⌊x⌋₊ = nearest x ∨ ⌊x⌋₊ = nearest x - 1 by omega) with e|e
  · rw [e]; exact l
  rw [e]; exact u

def adjust (b : Bool) (x y : ℝ) := if b then y-2*x-1 else y

def check (d : Width) (b : Bool) (x y m : ℝ) (pass : Prop) : Prop :=
  (1/2 < x ∧ x^2 + 2*x + 2 < y) ∨
    (strip x y ∧ line m x < adjust b x y-1/100+d.e ∧
      line (m-1) x < adjust b x y-1/100+d.e ∧
      (pass ∨ touch m x < adjust b x y-1/100+d.e))

theorem high_iff {b : Bool} (a : ℕ → T) (t : T) (e : ¬ strip x y) :
    Hue d a t x (adjust b x y) ↔ 1/2 < x ∧ x^2+2*x+2 < y := by
  constructor
  · intro h
    have v := thin_low (d := d) h.1
    have hx := h.1.1
    refine ⟨hx,lt_of_not_ge (fun f => e ⟨hx,?_,f⟩)⟩
    cases b <;> simp only [adjust, Bool.false_eq_true, if_false, if_true] at v <;> linarith
  rintro ⟨hx,c⟩
  apply hue_above _ a t hx
  cases b <;> simp only [adjust, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem check_hue (a : ℕ → T) (t : T) (b : Bool) {pass : Prop}
    (z : strip x y → m = (nearest x:ℝ) ∧ (pass ↔ a (nearest x) = t)) :
    check d b x y m pass ↔ Hue d a t x (adjust b x y) := by
  by_cases h : strip x y
  · obtain ⟨f,g⟩ := z h
    have no := not_lt.mpr h.2.2
    have p := (rounding h.1).1
    unfold check Hue
    rw [f,g,colour_floor,← carrier_floor,two_chords h.1]
    change _ ↔ _ ∧ (1 ≤ nearest x → a (nearest x) ≠ t →
      touch (nearest x) x < adjust b x y-1/100+d.e)
    tauto
  rw [high_iff a t h]
  simp only [check,h,false_and,or_false]

theorem check_thin (b : Bool) (z : strip x y → m = (nearest x:ℝ)) :
    check d b x y m True ↔ Thin d x (adjust b x y) := by
  rw [check_hue (fun _ => true) true b (fun h => ⟨z h,by simp⟩)]
  simp [Hue,Thin,Color]

end ExteriorGeometry
end

#print axioms ExteriorGeometry.check_hue
#print axioms ExteriorGeometry.check_thin

