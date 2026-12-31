import ReachBound

/-! # Membership columns within one word of the code -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

/-- The membership column restricted to words contained in M. -/
def sig (C : Set I → Prop) (M : Set I) (i : I) : Set (Set I) :=
  {W | C W ∧ W ⊆ M ∧ i ∈ W}

def size (d h : ℕ) (E : Finset I) (C : Set I → Prop) :=
  ∀ M, C M → Fintype.card (sig C M '' M) ≤ d ∧
    Fintype.card (sig C M '' (M ∩ ↑E)) ≤ h

def width (d : ℕ) (C : Set I → Prop) :=
  ∀ M, C M → Fintype.card (sig C M '' M) ≤ d

omit [Fintype I] in
theorem same_bit (s : sig C M i = sig C M j) {W : Set I} (w : C W) (t : W ⊆ M) :
    i ∈ W ↔ j ∈ W := by
  have e : W ∈ sig C M i ↔ W ∈ sig C M j := by rw [s]
  exact ⟨fun m => (e.mp ⟨w,t,m⟩).2.2,fun m => (e.mpr ⟨w,t,m⟩).2.2⟩

omit [Fintype I] in
structure Picks {X : Type} (g : I → X) (A S : Set I) : Prop where
  sub : S ⊆ A
  unique : InjOn g S
  covers : ∀ j ∈ A, ∃ k ∈ S, g k = g j

variable {X : Type} {g : I → X}

omit [Fintype I] in
theorem pick_set (g : I → X) (k : i ∈ A) :
    ∃ S, i ∈ S ∧ Picks g A S := by
  have rep (x : ↥(g '' A)) : ∃ j ∈ A, g j = x.val ∧ (x.val = g i → j = i) := by
    by_cases e : x.val = g i
    · exact ⟨i,k,e.symm,fun _ => rfl⟩
    obtain ⟨j,a,h⟩ := x.property
    exact ⟨j,a,h,fun q => (e q).elim⟩
  choose f u p using rep
  refine ⟨Set.range f,⟨⟨g i,mem_image_of_mem g k⟩,(p _).2 rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact u x
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact congrArg f (Subtype.ext ((p x).1.symm.trans (h.trans (p y).1)))
  intro j a
  let x : ↥(g '' A) := ⟨g j,mem_image_of_mem g a⟩
  exact ⟨f x,mem_range_self x,(p x).1⟩

def tags (g : I → X) (E : Finset I) (M S : Set I) : Finset S :=
  Finset.univ.filter fun k => g k ∈ g '' (M ∩ ↑E)

theorem sizes (cap : size d h E C) (v : C M) (sub : A ⊆ M) (p : Picks (sig C M) A S) :
    Fintype.card S ≤ d ∧ (tags (sig C M) E M S).card ≤ h := by
  let g := sig C M
  let f := fun k : S => (⟨g k,mem_image_of_mem g (sub (p.sub k.property))⟩ : ↥(g '' M))
  constructor
  · apply le_trans _ (cap M v).1
    exact Fintype.card_le_of_injective f fun k l e =>
      Subtype.ext (p.unique k.property l.property (congrArg Subtype.val e))
  let D := tags g E M S
  let f' := fun k : ↥D => (⟨g k.val,(Finset.mem_filter.mp k.property).2⟩ : ↥(g '' (M ∩ ↑E)))
  rw [←Fintype.card_coe]
  apply le_trans _ (cap M v).2
  exact Fintype.card_le_of_injective f' fun k l e =>
    Subtype.ext (Subtype.ext (p.unique k.val.property l.val.property (congrArg Subtype.val e)))

def inSet (C : Set I → Prop) (A : Set I) : Finset (Set I) :=
  Finset.univ.filter fun W => C W ∧ W ⊆ A

theorem words_in (w : width d C) (e : C M) (s : A ⊆ M) :
    (inSet C A).card ≤ 2^d := by
  let g := sig C M
  let f := fun W : Set I => g '' W
  have t : (inSet C A).card ≤ (wordsIn (g '' M)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro W m
      exact packet_in (Set.image_mono (((Finset.mem_filter.mp m).2.2).trans s))
    intro U m V n eq
    have l {W Z : Set I} (a : W ∈ inSet C A) (b : f W = f Z) : Z ⊆ W := by
      intro i t
      obtain ⟨c,u⟩ := (Finset.mem_filter.mp a).2
      obtain ⟨j,jw,h⟩ := (show g i ∈ f W from b.symm ▸ (mem_image_of_mem g t : g i ∈ f Z))
      exact (same_bit h c (u.trans s)).mp jw
    exact Subset.antisymm (l n eq.symm) (l m eq)
  apply t.trans ((packet_size _).trans (Nat.pow_le_pow_right (by decide) ?_))
  convert w M e using 2

variable {n : ℕ}
theorem name_bound (q : Bool) (P : Fin n → Strip)
    (C : Set (Fin n) → Prop) (ok : safe q P C)
    (rep : ∀ W, C W → ∃ x y, ∀ i ∈ W, hit q (P i) x y)
    (d : ℕ) (w : width d C) :
    (Finset.univ.filter C).card ≤ nameCost n (guardCost n) d := by
  obtain ⟨D,e,z,b⟩ := anchors P
  let J := probes D ×ˢ (Finset.univ : Finset (Fin n))
  let L := fun v : ℝ × Fin n => inSet C (packetAt q P v.1 v.2)
  have inc : Finset.univ.filter C ⊆ insert ∅ (J.biUnion L) := by
    intro W m
    obtain ⟨_,a⟩ := Finset.mem_filter.mp m
    rcases W.eq_empty_or_nonempty with p|p
    · exact Finset.mem_insert.mpr (.inl p)
    obtain ⟨x,y,t⟩ := rep W a
    obtain ⟨r,l,i,k⟩ := pack e z p t
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr ⟨(r,i),
      Finset.mem_product.mpr ⟨l,Finset.mem_univ _⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,k⟩⟩))
  have price (v : ℝ × Fin n) (_ : v ∈ J) : (L v).card ≤ 2^d := by
    obtain ⟨y,u⟩ := packet_word q P v.1 v.2
    exact words_in w (ok v.1 y) u
  apply (Finset.card_le_card inc).trans
  apply (Finset.card_insert_le ..).trans
  unfold nameCost
  rw [add_comm _ 1]
  apply Nat.add_le_add_left
  apply le_trans Finset.card_biUnion_le
  apply (Finset.sum_le_sum price).trans
  simp only [J,Finset.sum_const,smul_eq_mul,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (n_probes D).trans (Nat.mul_le_mul_left _ b)
end Columns
end

#print axioms Columns.same_bit
#print axioms Columns.pick_set
#print axioms Columns.sizes
#print axioms Columns.words_in
#print axioms Columns.name_bound
