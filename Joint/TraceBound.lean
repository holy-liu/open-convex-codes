import TraceBudget

/-! # Sublinear overhead for a small set detecting failed intersections -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {u v w : I → ℝ → ℝ} {Q : ℝ → Set I → Prop} {A B : Set I}
variable {C : Set I → Prop} {q : Bool}

def missing (C : Set I → Prop) (A B : Set I) :=
  C A ∧ C B ∧ ¬C (A ∩ B) ∧ ∃ R, C R ∧ A ⊆ R ∧ B ⊆ R

def defects (C : Set I → Prop) :=
  Finset.univ.filter (fun z : Set I × Set I => missing C z.1 z.2)

omit [Fintype I] in
theorem hits : meets E C ↔ ∀ A B, missing C A B →
    ∃ i ∈ E, i ∈ A ∧ i ∉ B := by
  constructor
  · rintro h A B ⟨a,b,n,R,r,e,v⟩
    by_contra! y
    exact n (h A B R a b r e v (.inl (fun i w => y i w.2 w.1)))
  intro h A B R a b r e f w
  by_contra n
  rcases w with u|u
  · obtain ⟨i,m,k,l⟩ := h A B ⟨a,b,n,R,r,e,f⟩
    exact l (u ⟨k,m⟩)
  obtain ⟨i,m,k,l⟩ := h B A ⟨b,a,by rwa [inter_comm],R,r,f,e⟩
  exact l (u ⟨k,m⟩)

theorem choose_E (C : Set I → Prop) :
    ∃ E, meets E C ∧ E.card ≤ (defects C).card := by
  have a := hits.mp (all_labels C)
  have w (z : ↥(defects C)) : ∃ i, i ∈ z.val.1 ∧ i ∉ z.val.2 := by
    obtain ⟨i,_,t⟩ := a _ _ (Finset.mem_filter.mp z.property).2
    exact ⟨i,t⟩
  choose f b using w
  refine ⟨Finset.univ.image f,hits.mpr ?_,Finset.card_image_le.trans (by simp)⟩
  intro A B h
  let z : ↥(defects C) := ⟨(A,B),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact ⟨f z,Finset.mem_image_of_mem _ (Finset.mem_univ _),b z⟩
end TraceCut
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode CompactSweep Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {n m t d : ℕ} {p : Instance} {P A B W : Fin p.1 → Strip} {s T : Finset ℝ}
variable {U : Fin p.1 → Set Pt} {q : Bool} {x y : ℝ}
variable {E : Finset (Fin p.1)}

theorem trade {a : ℕ} (me : meets E (Occurs p)) (b : words p ≤ 2^a)
    (n : p.1 ≤ 2^a) (l : p.1 ≤ a+t) (c : 3^p.1 ≤ 3^t * 2^a) :
    both p (13628*p.1^6*2^(a+t) * 2^E.card) := by
  have x : marks p ≤ 9*2^a := by unfold marks; omega
  have y : 3^p.1 ≤ 3^t*(9*2^a) := c.trans (Nat.mul_le_mul_left _ (by omega))
  apply (result me x y).mono
  apply Nat.mul_le_mul_right
  apply simplify (Nat.pow_le_pow_right (by decide) l)
  rw [pow_add]
  exact le_of_eq (by ring)

theorem discount (me : meets E (Occurs p)) (k : ℕ) (h : 3^k ≤ 2^p.1) :
    both p (13628*p.1^6*2^(p.1+(p.1-k)) * 2^E.card) := by
  apply trade me (Restore.word_bound p) (Nat.lt_two_pow_self).le (Nat.le_add_right _ _)
  apply (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show p.1 ≤ p.1-k+k by omega)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ h

theorem general_rate (me : meets E (Occurs p)) :
    both p (13628*p.1^6*2^(p.1+(p.1-Nat.log 3 (2^p.1))) * 2^E.card) :=
  discount me _ (Nat.pow_log_le_self 3 (by positivity))


theorem few (me : meets E (Occurs p)) (v : words p ≤ 2^d) :
    both p (2^(p.1+(d+extra p.1+extra p.1+extra p.1+E.card))) := by
  let a := d+extra p.1
  have h : 2^d ≤ 2^a := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have j : p.1 ≤ 2^a := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by unfold a; omega : extra p.1 ≤ a))
    apply le_trans _ (Restore.bit_estimate p.1)
    have k : p.1 ≤ p.1^3 := Nat.le_self_pow (by decide) _
    omega
  have o := trade (t := p.1) me (v.trans h) j (Nat.le_add_left _ _)
    (Nat.le_mul_of_pos_right _ (by positivity))
  apply o.mono
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bit_cost p.1))).trans
  rw [←pow_add,←pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by unfold a; omega))

theorem sparse {r e : ℕ → ℕ} (h : sublinear r) (l : sublinear e) :
    ∃ f : ℕ → ℕ, sublinear f ∧ ∀ p : Instance, words p ≤ 2^(r p.1) →
      (∃ E, meets E (Occurs p) ∧ E.card ≤ e p.1) → both p (2^(p.1+f p.1)) := by
  refine ⟨fun n => r n+extra n+extra n+extra n+e n,
    (((h.add extra_small).add extra_small).add extra_small).add l,?_⟩
  rintro p m ⟨E,a,b⟩
  apply (few a m).mono
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.add_le_add_left b _) _)

theorem sparse_defects {r e : ℕ → ℕ} (h : sublinear r) (l : sublinear e) :
    ∃ f : ℕ → ℕ, sublinear f ∧ ∀ p : Instance, words p ≤ 2^(r p.1) →
      (defects (Occurs p)).card ≤ e p.1 → both p (2^(p.1+f p.1)) := by
  obtain ⟨f,t,z⟩ := sparse h l
  refine ⟨f,t,?_⟩
  intro p a b
  obtain ⟨E,c,k⟩ := choose_E (Occurs p)
  exact z p a ⟨E,c,k.trans b⟩
end TraceCut
end

#print axioms TraceCut.hits
#print axioms TraceCut.choose_E
#print axioms TraceCut.trade
#print axioms TraceCut.general_rate
#print axioms TraceCut.few
#print axioms TraceCut.sparse
#print axioms TraceCut.sparse_defects
