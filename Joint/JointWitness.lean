import PanelTest

/-! # Joint word as a finite system of real inequalities -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen LocalSamples FullImage
open scoped Classical
noncomputable section
namespace ExteriorGeometry
variable {J T : Type} {k : J → ℕ} {r : Rules J T}

def test (s : Size k) (p : Space) (m : Probe J → ℝ) (i : Probe J) (b : Bool) (v : Prop) :=
  0 < i.2.ww p ∧ check s.d b (xx k i p) (yy k i p) (m i) v

def panelWord (s : Size k) (p : Space) (m : Probe J → ℝ)
    (v : Probe J → T → Prop) (j : Shift) : Board.Name J T → Prop
  | .inl (.inl b) => test s p m (none,j) b True
  | .inl (.inr none) => shade Exceptional j p
  | .inl (.inr (some i)) => shade (Emid (k i)) j p
  | .inr (t,a) => test s p m (a,j) false (v (a,j) t)

def viewed (s : Size k) (S : TestSet) (i : J) (m : Probe J → ℝ)
    (v : Probe J → T → Prop) (p : Large) : Outer J T S :=
  (fun
    | none => 0 < roof 0 p.1.1
    | some (.inl (h,b)) => Sign b (h.val p)
    | some (.inr (a,j)) => panelWord s p.1.1 m v j a,
   fun l => test s p.1.1 m (l.1.map (fun b => (i,b)),l.2) false False)

theorem test_eq (s : Size k) (p : Space) (m : Probe J → ℝ) (i : Probe J)
    (a : ℕ → T) (t : T) {v : Prop}
    (h : active k p i → m i = (addr k p i:ℝ) ∧ (v ↔ a (addr k p i) = t)) :
    test s p m i false v ↔ 0 < i.2.ww p ∧ Hue s.d a t (xx k i p) (yy k i p) :=
  and_congr_right (fun w => check_hue a t false (fun b => h ⟨w,b⟩))

theorem viewed_eq (s : Size k) (S : TestSet) (i : J) (m : Probe J → ℝ)
    (v : Probe J → T → Prop) (p : Large) (a : Run k r)
    (h : ∀ l, active k p.1.1 l → m l = (addr k p.1.1 l:ℝ) ∧
      ∀ t, v l t ↔ a.val (addr k p.1.1 l) = t) :
    viewed s S i m v p = (raised s S a 0 p, CrossReadout.dark s i p) := by
  have col (l : Probe J) (t : T) := test_eq s p.1.1 m l a.val t (v := v l t)
    (fun u => ⟨(h l u).1,(h l u).2 t⟩)
  have neutral (l : Probe J) := test_eq s p.1.1 m l (fun _ => false) true (v := False)
    (fun u => ⟨(h l u).1,by simp⟩)
  have base (j : Shift) (b : Bool) : test s p.1.1 m (none,j) b True ↔
      0 < j.ww p.1.1 ∧ Thin s.d (xx k (none,j) p.1.1)
        (adjust b (xx k (none,j) p.1.1) (yy k (none,j) p.1.1)) :=
    and_congr_right (fun w => check_thin b (fun u => (h (none,j) ⟨w,u⟩).1))
  apply Prod.ext
  · funext l
    rcases l with _|⟨_,_⟩|⟨((_ | _)|⟨t,a0⟩),j⟩
    · rfl
    · rfl
    · rename_i b
      cases b <;> apply propext
      · simpa only [viewed,panelWord,raised,mainWord,shade,mainField,xx,yy,ax,dy,rawX,
          rawY,Nat.cast_one,one_pow,div_one,Tmid,adjust,Bool.false_eq_true,if_false]
          using base j false
      · simpa only [viewed,panelWord,raised,mainWord,shade,mainField,xx,yy,ax,dy,rawX,
          rawY,Nat.cast_one,one_pow,div_one,Tmid,adjust,if_true]
          using base j true
    · rename_i b
      cases b <;> rfl
    · apply propext
      rcases a0 with _|⟨z,_|_⟩
      · simpa only [viewed,panelWord,raised,mainWord,shade,mainField,xx,yy,ax,dy,rawX,
          rawY,Nat.cast_one,one_pow,div_one] using col (none,j) t
      · simpa only [viewed,panelWord,raised,mainWord,shade,mainField,xx,yy,ax,dy,rawX,
          rawY,Nat.cast_one,div_one,rise] using col (some (z,false),j) t
      exact col (some (z,true),j) t
  funext l
  apply propext
  rcases l with ⟨_|(_|_),j⟩
  · simpa only [viewed,CrossReadout.dark,CrossReadout.off,shade,xx,yy,ax,dy,rawX,rawY,
      Option.map_none,Nat.cast_one,one_pow,div_one] using neutral (none,j)
  · simpa only [viewed,CrossReadout.dark,CrossReadout.off,shade,xx,yy,ax,dy,rawX,rawY,
      Option.map_some,Nat.cast_one,div_one,rise] using neutral (some (i,false),j)
  exact neutral (some (i,true),j)

def extendNum (U : Set (Probe J)) (m : U → ℝ) (l : Probe J) :=
  if b : l ∈ U then m ⟨l,b⟩ else 0

def extendCell (U : Set (Probe J)) (x : U → T) (l : Probe J) (t : T) :=
  if b : l ∈ U then x ⟨l,b⟩ = t else False

def witness (s : Size k) (S : TestSet) (i : J) (U : Set (Probe J))
    (m : U → ℝ) (x : U → T) (w : Outer J T S) (p : Large) :=
  (∀ l, active k p.1.1 l ↔ l ∈ U) ∧
  (∀ l : U, center (xx k l.val p.1.1) (m l)) ∧
  viewed s S i (extendNum U m) (extendCell U x) p = w

theorem witness_iff (s : Size k) (S : TestSet) (i : J) (U : Set (Probe J))
    (m : U → ℕ) (x : U → T) (w : Outer J T S) (p : Large) (a : Run k r)
    (g : ∀ l, a.val (m l) = x l) :
    witness s S i U (fun l => m l) x w p ↔
      (∀ l, active k p.1.1 l ↔ l ∈ U) ∧ (∀ l : U, addr k p.1.1 l.val = m l) ∧
        (raised s S a 0 p, CrossReadout.dark s i p) = w := by
  apply and_congr_right
  intro h
  have z : (∀ l : U, center (xx k l.val p.1.1) (m l)) ↔
      ∀ l : U, addr k p.1.1 l.val = m l :=
    forall_congr' fun l => center_iff ((h _).mpr l.property).2.1 _
  rw [z]
  apply and_congr_right
  intro f
  rw [viewed_eq s S i _ _ p a]
  intro l b
  have e := (h _).mp b
  have t : addr k p.1.1 l = m ⟨l,e⟩ := f ⟨l,e⟩
  simp only [extendNum,extendCell,dif_pos e,t,g,eq_self,implies_true,and_self]

end ExteriorGeometry
end

#print axioms ExteriorGeometry.witness_iff

