import SlotWindow
import NormalCompiler
import UniformEscape

/-! # A calibrated clipped chart still sees every normalized pair of coordinates -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem matches_zero {p q : Large} (same : Active s S p = Active s S q)
    {h : Dual Large} (m : h ∈ S) (v : h q = 0) : h p = 0 := by
  have test_sign (b : Bool) : Sign b (h p) ↔ Sign b (h q) :=
    Iff.of_eq (congrFun same (some (⟨h,m⟩,b)))
  have a := test_sign true
  have b := test_sign false
  simp [Sign,v] at a b
  exact le_antisymm a b

theorem near_left {x : Tri} (b : x.1 < R) (y : Tri) :
    ∃ t : ℝ, 0 < t ∧ (x + t • (y-x)).1 < R := by
  let z := |y.1 - x.1| + 1
  have hz : 0 < z := by unfold z; positivity
  let t := (R-x.1)/z
  have ht : 0 < t := div_pos (sub_pos.mpr b) hz
  refine ⟨t,ht,?_⟩
  change x.1 + t * (y.1-x.1) < R
  have lt : y.1 - x.1 < z := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have v : t*z = R-x.1 := div_mul_cancel₀ _ hz.ne'
  linarith only [mul_lt_mul_of_pos_left lt ht,v]

theorem in_plane (D : Dirs) (h : Dual Large) (x y : Tri) (t : ℝ)
    (z : h (Slice.plane D x) = 0) :
    h (Slice.plane D (x + t • (y-x))) = t * h (Slice.plane D y) := by
  have k : h (Slice.plane D (x + t • (y-x))) =
      h (Slice.plane D x) + t * (h (Slice.plane D y) - h (Slice.plane D x)) := by
    have eq : x + t • (y-x) = (x.1 + t*(y.1-x.1),
        x.2.1 + t*(y.2.1-x.2.1),x.2.2 + t*(y.2.2-x.2.2)) := rfl
    rw [eq]
    simp only [Slice.plane,map_add,map_smul,smul_eq_mul]
    ring
  rw [k,z,zero_add,sub_zero]

end SlotCount
end

/-! # Three independent tests on the clipped chart -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem see (h : Ready s S) (g : Rich S D) (v : Crop s S D R) (a b : ℝ) :
    ∃ x : Tri, let p := (clip D R x).1.1
               0 < W p ∧ X p / W p = a ∧ Y p / W p = b := by
  obtain ⟨x,c,d,f⟩ := g _ h.xw.1 _ h.yw.1 _ h.w.1 0
  obtain ⟨u,hu,hu'⟩ := v x
  have c₀ := matches_zero hu' h.xw.1 (c.trans (map_zero _))
  have d₀ := matches_zero hu' h.yw.1 (d.trans (map_zero _))
  have f₀ := matches_zero hu' h.w.1 (f.trans (map_zero _))
  obtain ⟨y,m,n,o⟩ := g _ h.xw.1 _ h.yw.1 _ h.w.1 (((a,b,1,0),0),0)
  obtain ⟨t,ht,lt⟩ := near_left hu y
  have c₁ := (in_plane _ _ _ y t c₀).trans (congrArg (t * ·) m)
  have d₁ := (in_plane _ _ _ y t d₀).trans (congrArg (t * ·) n)
  have f₁ := (in_plane _ _ _ y t f₀).trans (congrArg (t * ·) o)
  refine ⟨u + t • (y-u),?_⟩
  simp only [clip,if_pos lt]
  let p := (Slice.plane D (u + t • (y-u))).1.1
  change X p - W p = t*(a-1) at c₁
  change Y p - W p = t*(b-1) at d₁
  change W p = t*1 at f₁
  have hw : 0 < W p := by linarith only [f₁,ht]
  refine ⟨hw,(div_eq_iff hw.ne').mpr ?_,(div_eq_iff hw.ne').mpr ?_⟩
  · change X p = a * W p
    rw [f₁] at c₁ ⊢
    linarith only [c₁]
  · change Y p = b * W p
    rw [f₁] at d₁ ⊢
    linarith only [d₁]

end SlotCount
end

/-! # Exact colours at the integer points of the parabola -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem at_node (d : Width) (n : ℕ) (hn : 1 ≤ n) : Thin d n ((n:ℝ)^2) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by linarith only [h],fun m => ?_⟩
  have t : 0 ≤ ((n:ℝ)-m)*(n-(m+1:ℝ)) := by
    rcases le_or_gt n m with l|l
    · have v : (n:ℝ) ≤ m := by exact_mod_cast l
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [v]) (by linarith only [v])
    · have v : (m:ℝ)+1 ≤ n := by exact_mod_cast l
      exact mul_nonneg (by linarith only [v]) (by linarith only [v])
  unfold Model.chord
  linarith only [t,d.pos]

theorem true_at (d : Width) (a : ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    Hue d a true n ((n:ℝ)^2) ↔ a n = true := by
  obtain ⟨m,_,h,k⟩ := thin_color d a (at_node d n hn) (fun z => (lt_irrefl _ z.2))
  have e : n = m := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    rcases lt_trichotomy n m with t|t|t
    · have z : (n:ℝ)+1 ≤ m := by exact_mod_cast t
      linarith only [d.small,z,h₁]
    · exact t
    · have z : (m:ℝ)+1 ≤ n := by exact_mod_cast t
      linarith only [d.small,z,h₂]
  subst m
  exact (k true).trans eq_comm

theorem one_slot (s : Size ExactBoard.k) (x : Large) (n j : ℕ)
    (p : 0 < W x.1.1) (a : X x.1.1 / W x.1.1 = ((2^n:ℕ):ℝ))
    (b : Y x.1.1 / W x.1.1 = ((2^n:ℕ):ℝ)^2) :
    slotWord s ExactBoard.i j x (none,.base) ↔ j = n := by
  change (0 < W x.1.1 ∧ Hue s.d (flag ExactBoard.k ExactBoard.i j) true
    (X x.1.1 / W x.1.1) (Y x.1.1 / W x.1.1)) ↔ _
  rw [and_iff_right p,a,b,true_at _ _ _ (Nat.succ_le_of_lt (by positivity))]
  change decide (2^n = (2:ℕ)^j) = true ↔ _
  rw [decide_eq_true_eq,(pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide)).eq_iff,eq_comm]

end SlotCount
end

/-! # Identity submatrices survive semantic row and column deduplication -/
open Set NeuralCode
noncomputable section
namespace Incidence

def IdentityBlock (p : Instance) (N : ℕ) : Prop :=
  ∃ a : Fin N → Fin p.1, ∃ w : Fin N → support p, ∀ i j, a i ∈ (w j).val ↔ i = j

variable {p q : Instance} {N : ℕ}

theorem IdentityBlock.bounds (h : IdentityBlock p N) : N ≤ rows p ∧ N ≤ columns p := by
  obtain ⟨a,w,k⟩ := h
  have inj : Function.Injective w := by
    intro i j e
    apply (k i j).mp
    rw [← e]
    exact (k i i).mpr rfl
  have inj' : Function.Injective (incidence p ∘ a) := by
    intro i j e
    change incidence p (a i) = incidence p (a j) at e
    apply (k i j).mp
    change w j ∈ incidence p (a i)
    rw [e]
    exact (k j j).mpr rfl
  have v := Nat.card_le_card_of_injective w inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at v
  have u := Set.ncard_le_ncard (show Set.range (incidence p ∘ a) ⊆ Set.range (incidence p)
    from Set.range_subset_iff.mpr fun i => ⟨a i,rfl⟩)
  rw [Set.ncard_range_of_injective inj',Nat.card_fin] at u
  exact ⟨v,u⟩

theorem IdentityBlock.descend {f : Fin p.1 → Fin q.1} (z : QuotientMap p q f)
    (h : IdentityBlock p N) : IdentityBlock q N := by
  obtain ⟨a,w,k⟩ := h
  have embed (j : Fin N) : ∃ v : support q, ∀ i, f (a i) ∈ v.val ↔ i = j := by
    obtain ⟨W,hW,eq⟩ := (show (w j).val ∈ preimage f '' Codebook q by
      rw [← z.2]; exact (w j).property.1)
    have mem (i : Fin N) : f (a i) ∈ W ↔ i = j := by
      change a i ∈ f ⁻¹' W ↔ _
      rw [eq]
      exact k i j
    exact ⟨⟨W,hW,⟨_,(mem j).mpr rfl⟩⟩,mem⟩
  choose v mem using embed
  exact ⟨f ∘ a,v,fun i j => mem j i⟩

end Incidence
end

/-! # Every atlas displays a full set of mutually separated base probes -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem block {p : Instance} (h : Ready s S) (g : Rich S D) (v : Crop s S D R)
    (w : ExactBoard.Print (ExactBoard.words s S D R C e) p)
    (a : LocalGuard.Atlas s ExactBoard.i (clip D R) ExactBoard.r
        (ExactBoard.words s S D R C e)) :
    IdentityBlock p (e+1) := by
  let k (j : Fin (e+1)) : ExactBoard.Label S e := .inr (j,none,.base)
  have get (n : Fin (e+1)) :
      ∃ u : support p, ∀ j, w.pick (k j) ∈ u.val ↔ j = n := by
    obtain ⟨x,t,r,c⟩ := see h g v ((2^n.val:ℕ):ℝ) (((2^n.val:ℕ):ℝ)^2)
    obtain ⟨run,ok⟩ := a.cover x
    obtain ⟨L,m,eq⟩ := w.full _ ok
    have f (j : Fin (e+1)) : (w.pick (k j)).val ∈ L ↔ j = n := by
      rw [eq,w.pick_ok]
      exact (one_slot s _ _ j.val t r c).trans Fin.val_inj
    exact ⟨⟨{i | i.val ∈ L},⟨L,m,rfl⟩,w.pick (k n),(f n).mpr rfl⟩,f⟩
  choose u hu using get
  exact ⟨w.pick ∘ k,u,fun j n => hu n j⟩

end SlotCount
end
#print axioms SlotCount.block

/-! # The full compiler displays an identity block, even for empty path classes -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
noncomputable section
namespace ExactCompiler

theorem label_count (l : List Six) (v : Candidate) (C e : ℕ) :
    (output l v C e).1 = ((keys l 0).count - 12) + (e+1) * 12 := by
  simp only [output,Catalogue.pack,keys,FiniteBoard.numbering,FaceProgram.labels,
    Catalogue.plus,Catalogue.times,Catalogue.finite,Catalogue.option,
    Catalogue.bool,Catalogue.fromList,shifts,List.length_cons,List.length_nil]
  omega

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem assemble_block (l : List Six) (h : RationalSetup.Prepared size (tests l)) (j : ℕ) :
    let C := certificate l (calibrated l)
    IdentityBlock (assemble l j) (rowAt (boxSize C) j + 1) := by
  let v := calibrated l
  let C := certificate l v
  have a : accept l width v.1 v.2 = true :=
    Stencil.built (s := size) (Stencil.termination (s := size) l rfl) rfl
  obtain ⟨d,_,u⟩ := (accept_ok (s := size) (q := width) rfl).mp a
  have z := compatible l v
  obtain ⟨b,m,_⟩ := row_ok (boxSize C) j
  have pad : ExactBoard.padding C ≤ PrefixMachine.radius (rowAt (boxSize C) j) :=
    le_trans (box_eq C).symm.le m
  exact SlotCount.block h.ready d.rich u (faithful z b pad) (ExactBoard.atlas z b pad)

end ExactCompiler
end
#print axioms ExactCompiler.label_count
#print axioms ExactCompiler.assemble_block

/-! # Uniform two-sided output bounds and a one-to-one reduction -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
noncomputable section
namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem generate_size :
    ∃ A b : ℕ, ∀ j, (generate j).1 = A + (Nat.pair j b+1)*12 :=
  ⟨(keys vectors 0).count - 12,extra (boxSize (certificate vectors (calibrated vectors))),
    fun _ => label_count _ _ _ _⟩

theorem generate_injective : Function.Injective generate := by
  obtain ⟨A,b,h⟩ := generate_size
  intro i j e
  have v := congrArg Prod.fst e
  rw [h,h] at v
  have f : Nat.pair i b = Nat.pair j b := by omega
  exact (Nat.pair_eq_pair.mp f).1

theorem tidy_size :
    ∃ A b c : ℕ, ∀ j, let n := Nat.pair j b + 1
      IdentityBlock (tidy j) n ∧
      n ≤ Incidence.rows (tidy j) ∧ Incidence.rows (tidy j) ≤ n*c ∧
      n ≤ columns (tidy j) ∧ columns (tidy j) ≤ A + n*12 := by
  let v := calibrated vectors
  let C := certificate vectors v
  let b := extra (boxSize C)
  refine ⟨(keys vectors 0).count - 12,b,Nat.card (SlotCount.Data (tests vectors)),fun j => ?_⟩
  let n := Nat.pair j b + 1
  have h : IdentityBlock (generate j) n := assemble_block _ Stencil.ready j
  have z : IdentityBlock (tidy j) n := h.descend (quotient _)
  refine ⟨z,z.bounds.1,?_,z.bounds.2,?_⟩
  · rw [show tidy j = Incidence.reduce (generate j) from rfl,← (quotient _).row_count]
    exact assemble_rows vectors j
  · have s := Nat.card_le_card_of_surjective _ (Incidence.onto (generate j))
    rw [Nat.card_fin,Nat.card_fin] at s
    have l : columns (tidy j) = (tidy j).1 := by
      rw [tidy,columns,Set.ncard_range_of_injective (unique_columns (generate j)),Nat.card_fin]
    rw [l]
    exact le_trans s (label_count vectors v C (rowAt (boxSize C) j)).le

end ExactCompiler
end
#print axioms ExactCompiler.generate_size
#print axioms ExactCompiler.generate_injective
#print axioms ExactCompiler.tidy_size

