import OutletPins

/-! # Allowed horizontal cuts are constant away from a short list of positions -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {R L : Finset ℝ}

omit [Fintype I] in
theorem orig (F : Family I) (T D : Finset ℝ) : Allowed F T D F.f :=
  ⟨F.cv,F.ct,fun _ _ _ => le_rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ e => e⟩

theorem room.restrict (r : room R x y) (h : D ⊆ R) : room D x y := fun t k => r t (h k)

theorem room_gap (g : Gap s a b) (h : D ⊆ s) (hx : x ∈ Ioo a b)
    (hy : y ∈ Icc a b) (n : y ∉ D) : room D x y := by
  intro z p
  rcases le_or_gt z a with v|v
  · have i := v.trans_lt hx.1
    have j := (v.trans hy.1).lt_of_ne (by intro e; exact n (e ▸ p))
    exact ⟨iff_of_true i j,iff_of_false i.not_gt j.not_gt⟩
  have m := g.2.2.2 z (h p) v
  have i := hx.2.trans_le m
  have j := (hy.2.trans m).lt_of_ne (by intro e; exact n (e.symm ▸ p))
  exact ⟨iff_of_false i.not_gt j.not_gt,iff_of_true i j⟩

theorem room_near (n : x ∉ R) : ∀ᶠ y in 𝓝 x, room R x y := by
  unfold room
  apply (eventually_all_finset R).mpr
  intro z h
  rcases lt_or_gt_of_ne (show z ≠ x by intro e; exact n (e ▸ h)) with l|r
  · filter_upwards [lt_mem_nhds l] with y k using ⟨iff_of_true l k,iff_of_false l.not_gt k.not_gt⟩
  filter_upwards [gt_mem_nhds r] with y k using ⟨iff_of_false r.not_gt k.not_gt,iff_of_true r k⟩

omit [Fintype I] in
theorem room.same_dom (r : room D x y) (e : endsIn F D) (i) :
    x ∈ F.dom i ↔ y ∈ F.dom i := by
  simp only [Family.dom,mem_Icc,←not_lt,(r _ (e i).1).2,(r _ (e i).2).1]

omit [Fintype I] in
theorem pins.row_keep (p : pins F G D) (a : Same F G) (e : endsIn F D)
    (r : room D x y) (h : x ∈ F.dom i) : row q F G x i = row q F G y i := by
  ext j
  have jx := r.same_dom e j
  have c {x y} (r : room D x y) (l : x ∈ F.dom i) (m : x ∈ G.dom j) :=
    p.move (q := q) (orig F ∅ D) (orig G ∅ D) r l m
  refine ⟨fun z => ⟨jx.mp z.1,c r h (by rw [← a]; exact z.1) z.2⟩,fun z =>
    ⟨jx.mpr z.1,c r.symm ((r.same_dom e _).mp h) (by rw [← a]; exact z.1) z.2⟩⟩


omit [Fintype I] in
theorem move_license (p : pins F G D) (same : Same F G) (e : endsIn F D)
    (r : room D x y) (h : licensed q F G C x A) : licensed q F G C y A := by
  intro i j m n v w eq
  rw [p.row_keep same e r.symm m,p.row_keep same e r.symm n] at eq
  rw [p.row_keep same e r.symm m]
  exact h i j ((r.same_dom e _).mpr m) ((r.same_dom e _).mpr n) v w eq

def corridor (R T : Finset ℝ) (x : ℝ) :=
  ∃ a b, Gap R a b ∧ (a ∈ T ∨ b ∈ T) ∧ x ∈ Ioo a b

def consistent (F : Family I) (R T : Finset ℝ) :=
  ∀ a b, Gap R a b → (a ∈ T ∨ b ∈ T) → ∀ i j x, x ∈ Ioo a b →
    x ∈ F.dom i → x ∈ F.dom j → F.f i x ≤ F.f j x →
    F.f i a ≤ F.f j a ∧ F.f i b ≤ F.f j b ∧
    ∀ y ∈ Ioo a b, F.f i y ≤ F.f j y

def permit (q : Bool) (F G : Family I) (C : Set I → Prop) (D R T : Finset ℝ)
    (x : ℝ) (A : Set I) :=
  x ∉ D → licensed q F G C x A ∧ (corridor R T x → cut F F.f x A)

def inRooms (R : Finset ℝ) (Q : ℝ → Set I → Prop) :=
  ∀ {x y}, room R x y → ∀ A, Q x A → Q y A

omit [Fintype I] in
theorem permit_rooms (p : pins F G D) (same : Same F G) (e : endsIn F D)
    (c : consistent F R T) :
    inRooms (D ∪ R) (permit q F G C D R T) := by
  intro x y s A u n
  have d : room D x y := s.restrict Finset.subset_union_left
  have r : room R x y := s.restrict Finset.subset_union_right
  obtain ⟨h,b⟩ := u (fun z => n ((d.eq z).symm ▸ z))
  refine ⟨move_license p same e d h,?_⟩
  rintro ⟨l,t,g,m,k⟩
  have ix : x ∈ Ioo l t := ⟨(r _ g.1).1.mpr k.1,(r _ g.2.1).2.mpr k.2⟩
  intro i a j v hi hj
  by_contra! z
  exact (b ⟨l,t,g,m,ix⟩ _ a _ v ((d.same_dom e _).mpr hi)
    ((d.same_dom e _).mpr hj)).not_ge ((c _ _ g m _ _ _ k hj hi z).2.2 x ix)

omit [Fintype I] in
theorem inRooms.local (a : inRooms R Q) (n : x ∉ R) : locally Q x := by
  filter_upwards [room_near n] with y m using fun A => ⟨a m A,a m.symm A⟩

theorem initial_permit (same : Same F G) (e : endsIn F D)
    (h : ∀ x, clean F x → reads q F G C x) :
    agrees F (permit q F G C D R T) F.f := by
  intro x A a k
  have l : clean F x := by
    intro i m
    exact ⟨m.1.lt_of_ne (fun d => k (d ▸ (e i).1)),m.2.lt_of_ne
      (fun d => k (d.symm ▸ (e i).2))⟩
  exact ⟨natural same (h x l) a,fun _ => a⟩
end Outlet
end

#print axioms Outlet.room_gap
#print axioms Outlet.pins.row_keep
#print axioms Outlet.permit_rooms
#print axioms Outlet.initial_permit
