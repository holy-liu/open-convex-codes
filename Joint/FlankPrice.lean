import FlankMail

/-! # Multiplicative weights and the fourth destination -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}

/-- The first two destinations cost at least α times the origin, the third
at least α² and the last at least β. A selected label pays for both sides. -/
structure Price (E : Finset I) (α β : ℝ) (w : I → ℝ) : Prop where
  half : 1 ≤ 2 * α
  small : α ≤ 1
  reserve : β ≤ α^2
  swap : ∀ i, β * w i ≤ α^2
  total : 2 ≤ α + α + α^2 + β
  low : ∀ i, α ≤ w i
  free : ∀ i ∉ E, w i = α
  paid : ∀ i ∈ E, w i = 2

def mass (w : I → ℝ) (A : Finset I) := ∏ i ∈ A, w i

def amount (w : I → ℝ) (a : Point I) := mass w a.1

def fee (w : I → ℝ) (a : Box I) := amount w a.1

omit [Fintype I] in
theorem Price.pos (g : Price E α β w) : 0 < α := by linarith only [g.half]

omit [Fintype I] in
theorem Price.nn (g : Price E α β w) (A : Finset I) : 0 ≤ mass w A :=
  Finset.prod_nonneg fun i _ => g.pos.le.trans (g.low i)

omit [Fintype I] in
theorem Price.add (g : Price E α β w) (n : j ∉ A) :
    α * mass w A ≤ mass w (insert j A) := by
  rw [mass, mass, Finset.prod_insert n]
  exact mul_le_mul_of_nonneg_right (g.low _) (g.nn _)

omit [Fintype I] in
theorem Price.two_add (g : Price E α β w) (m : j ∉ A) (n : k ∉ A) (h : j ≠ k) :
    α^2 * mass w A ≤ mass w (insert j (insert k A)) := by
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (g.add n) g.pos.le).trans
    (g.add (by simp [h,m]))

omit [Fintype I] in
theorem Price.swap_add (g : Price E α β w) (m : j ∉ A) (n : k ∉ A) (h : j ≠ k) (v : i ∈ A) :
    β * mass w A ≤ mass w (insert j (insert k (A.erase i))) := by
  have e : mass w A = w i * mass w (A.erase i) := by
    unfold mass
    exact (Finset.mul_prod_erase _ _ v).symm
  rw [e,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (g.swap i) (g.nn _)).trans
    (g.two_add (fun a => m (Finset.mem_of_mem_erase a))
      (fun a => n (Finset.mem_of_mem_erase a)) h)

omit [Fintype I] in
theorem Price.weak (g : Price E α β w) (m : j ∉ A) :
    β * mass w A ≤ mass w (insert j A) := by
  have e : α^2 ≤ α := by
    rw [pow_two]
    exact mul_le_of_le_one_right g.pos.le g.small
  exact (mul_le_mul_of_nonneg_right (g.reserve.trans e) (g.nn _)).trans (g.add m)

omit [Fintype I] in
theorem Price.selected (g : Price E α β w) (m : j ∉ A) (p : j ∈ E) :
    mass w (insert j A) = 2 * mass w A := by rw [mass,mass, Finset.prod_insert m,g.paid _ p]
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}

def extra (F : Family I) (s : Finset ℝ) (E : Finset I) (A : Finset I)
    (x : ℝ) (j k : I) (β : ℝ) (w : I → ℝ) :=
  ∃ b : Box I, mails F s E (A,x) b ∧ β * mass w A ≤ fee w b ∧
    b.1.1 ≠ insert j A ∧ b.1.1 ≠ insert k A ∧ b.1.1 ≠ insert j (insert k A)

theorem extra.fresh {b : Box I} (n : l ∉ A) (e : l ≠ j) (d : l ≠ k)
    (m : l ∈ b.1.1) (h : mails F s E (A,x) b) (u : β * mass w A ≤ fee w b) :
    extra F s E A x j k β w := by
  refine ⟨b,h,u,?_,?_,?_⟩ <;> intro q <;> simp [q,e,d,n] at m

theorem Source.helper (a : Source F s A x p i) (e : calm F s E x p i)
    (g : Price E α β w) (m : Landing F s x p i j y r)
    (b : Landing F s x p i k z (!r))
    (f : ¬eligible F s E x (F.f i x) j) (h : ¬eligible F s E x (F.f i x) k)
    (u : eligible F s E x (F.f i x) l) (n : l ≠ i) :
    extra F s E A x j k β w := by
  have lj : l ≠ j := fun q => f (q ▸ u)
  have lk : l ≠ k := fun q => h (q ▸ u)
  have la : l ∉ A := fun q => n (a.only q u.contact)
  by_cases d : escape F s x p i l
  · obtain ⟨r',v⟩ : ∃ r', dip F s x p i l r' := by
      rcases Flank.split d with q|q
      · exact ⟨false,q⟩
      exact ⟨true,q⟩
    obtain ⟨y',t⟩ := v.land
    exact extra.fresh la lj lk (Finset.mem_insert_self _ _) (a.send (.inl e) t) (g.weak la)
  obtain ⟨r',order⟩ := earlier.compare i l
  rcases eq_or_ne r' r with eq|eq
  · subst r'
    have send := a.carry e m u.contact (m.stays u.contact d) (fun _ => order)
    exact extra.fresh la lj lk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) send
      ((mul_le_mul_of_nonneg_right g.reserve (g.nn _)).trans
        (g.two_add (omitted a.win m.falls.to_escape) la lj.symm))
  have o : r' = !r := by cases r' <;> cases r <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_false,Bool.not_true]
  subst r'
  have send := a.carry e b u.contact (b.stays u.contact d) (fun _ => order)
  exact extra.fresh la lj lk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) send
    ((mul_le_mul_of_nonneg_right g.reserve (g.nn _)).trans
      (g.two_add (omitted a.win b.falls.to_escape) la lk.symm))

theorem Source.fourth (a : Source F s A x p i) (e : calm F s E x p i)
    (g : Price E α β w) (m : Landing F s x p i j y r)
    (b : Landing F s x p i k z (!r))
    (f : ¬eligible F s E x (F.f i x) j) (h : ¬eligible F s E x (F.f i x) k)
    (d : value F p j y < value F p k z) :
    extra F s E A x j k β w := by
  by_cases u : ∀ l, eligible F s E x (F.f i x) l → l = i
  · have nj := omitted a.win m.falls.to_escape
    have nk := omitted a.win b.falls.to_escape
    have v := (m.distinct b).1
    have o := a.swap e m v.symm ⟨b.falls.1,b.falls.2.1⟩ (m.opposite b d) u
    have j' : i ≠ j := fun q => nj (q ▸ (show i ∈ A from a.win.1))
    have k' : i ≠ k := fun q => nk (q ▸ (show i ∈ A from a.win.1))
    have g' : i ∈ A := a.win.1
    refine ⟨_,o,g.swap_add nj nk v g',?_,?_,?_⟩ <;> intro q <;>
      have eq := Finset.ext_iff.mp q i <;> simp [j',k',g'] at eq
  push Not at u
  obtain ⟨l,t,n⟩ := u
  exact a.helper e g m b f h t n
end Flank
end

#print axioms Flank.Price.pos
#print axioms Flank.Price.nn
#print axioms Flank.Price.add
#print axioms Flank.Price.two_add
#print axioms Flank.Price.swap_add
#print axioms Flank.Price.weak
#print axioms Flank.Price.selected
#print axioms Flank.extra.fresh
#print axioms Flank.Source.helper
#print axioms Flank.Source.fourth
