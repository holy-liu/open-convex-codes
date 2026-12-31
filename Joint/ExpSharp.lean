import ExpTotal
import ExpSandwich

/-! # Two-sided bounds for the minimum universal *total* size -/
open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}
open ExpSweep

abbrev From (A : Finset Wall) := Option (A × Bool)

def look {A : Finset Wall} (w : Wall) (m : From A) (x : ℝ) : Prop :=
  match m with
  | none => 0 < w.b ∨ (w.b = 0 ∧ w.ok x 0)
  | some (u,a) => test w x (level u.val x) a

theorem view (A : Finset Wall) (x y : ℝ) :
    ∃ m : From A, ∀ w ∈ A, w.ok x y ↔ look w m x := by
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let W : Walls (Fintype.card A) 1 := fun i _ => (e i).val
  obtain ⟨m,g⟩ := coverage W x y
  refine ⟨m.map (fun t => (e t.1.1,t.2)),fun w a => ?_⟩
  obtain ⟨i,u⟩ := e.surjective ⟨w,a⟩
  have v : w = (e i).val := (congrArg Subtype.val u).symm
  rw [v]
  have d : (W i 0).ok x y ↔ scan W m i x :=
    Iff.trans ⟨fun h _ => h,fun h => h 0⟩ (g i)
  cases m with
  | none => exact d.trans ⟨fun h => h 0,fun h _ => h⟩
  | some t =>
    obtain ⟨⟨j,z⟩,c⟩ := t
    exact d.trans ⟨fun h => h 0,fun h _ => h⟩

theorem look_between {A : Finset Wall} (w : Wall) (m : From A)
    (a b x : ℝ) (l : a ≤ x) (r : x ≤ b) (h : look w m a) (g : look w m b) :
    look w m x := by
  cases m with
  | none =>
    let W : Walls 1 1 := fun _ _ => w
    exact along W none 0 a b x l r (fun _ => h) (fun _ => g) 0
  | some t =>
    obtain ⟨u,c⟩ := t
    let W : Walls 2 1 := fun i _ => if i = 0 then w else u.val
    exact along W (some ((1,0),c)) 0 a b x l r (fun _ => h) (fun _ => g) 0
end ExpLower
end


open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}
open ExpSweep

theorem linear {p : Instance} (H : Fin p.1 → Finset Wall)
    (h : Realizes p (fun i => facets (H i))) :
    words p ≤ (2 * (∑ i, (H i).card) + 1) * (2*p.1+1) := by
  let A := Finset.univ.biUnion H
  let V := fun (m : From A) i x => ∀ w ∈ H i, look w m x
  let S := fun m => lineWords (V m)
  have sub : Finset.univ.filter (Occurs p) ⊆ Finset.univ.biUnion S := by
    intro B b
    obtain ⟨z,t⟩ := (h.2.2 B).mp (Finset.mem_filter.mp b).2
    obtain ⟨m,g⟩ := view A (X z) (Y z)
    refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,X z,fun i => (t i).trans ?_⟩⟩
    have e (w) (a : w ∈ H i) := g w (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,a⟩)
    exact ⟨fun o w a => (e w a).mp (o w a),fun o w a => (e w a).mpr (o w a)⟩
  have k (m) : (S m).card ≤ 2*p.1+1 := line_count (V m)
    fun _ a b x l r u v w t => look_between w m a b x l r (u w t) (v w t)
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun m _ => k m)).trans ?_))
  have c : A.card ≤ ∑ i, (H i).card := Finset.card_biUnion_le
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_right
  simp only [From,Fintype.card_option,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  omega

def budget (n k : ℕ) :=
  ∀ p : Instance, p.1 = n → Ordinary 2 p →
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧ (∑ i, (H i).card) ≤ k

theorem upper_budget (n : ℕ) : budget n (20*6^n) := by
  intro p a h
  subst n
  obtain ⟨H,t,g,_,b⟩ := total p h
  exact ⟨H,t,g,b⟩

def leastTotal (n : ℕ) := Nat.find (show ∃ k, budget n k from ⟨_,upper_budget n⟩)

theorem sharp_order (n : ℕ) :
    2^n ≤ (2*leastTotal n+1)*(2*n+1) ∧ leastTotal n ≤ 20*6^n := by
  have ex : ∃ k, budget n k := ⟨_,upper_budget n⟩
  have u : budget n (leastTotal n) := Nat.find_spec ex
  obtain ⟨H,h,_,b⟩ := u (full n) rfl (exists_full n)
  have m : words (full n) = 2^n := by
    have a : ∀ i, Occurs (full n) i := all_words n
    simp only [words,a,Finset.filter_true,Finset.card_univ,Fintype.card_set,
      Fintype.card_fin]
    rfl
  exact ⟨m.symm.le.trans ((linear H h).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b) _))),Nat.find_min' ex (upper_budget n)⟩
end ExpLower
end
#print axioms ExpLower.linear
#print axioms ExpLower.sharp_order
