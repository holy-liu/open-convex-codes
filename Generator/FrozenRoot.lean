import SpectrumOrder

/-! # Repair with a frozen root and an explicit observation budget

Only the delayed records need protection. The sum of the root shares is
already one, so the correction in the spare column is zero at the root.
The entire header is kept, without charging for its length.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}

open Finset

def Live (U : Family) (e : ℕ) (C : ℕ → Record) :=
  (U.Q e).Ideal (e+1) C ∧ ∀ j ≤ e, (line e C j).2.1

theorem move_live {C : ℕ → Record} (h : Live U e C) (V : Finset ℕ)
    (b : 3*V.card ≤ e) (t : Solved U e A) :
    ∃ D, Live U e D ∧ Palette A D ∧ ∀ j ∈ V, line e D j = line e C j := by
  obtain ⟨x,o,z,k⟩ := t
  obtain ⟨⟨X,H,h,rfl⟩,g⟩ := h
  let Q := U.Q e
  let m := e+1
  let I := V.image (fun j => j-delay e)
  have c : I.card ≤ V.card := card_image_le
  obtain ⟨r,p,v⟩ := spare I (show 3*I.card < m by unfold m; omega)
  let a := idOf []
  let E := insert a (I.image (fun n => (index n).1))
  let Y := Q.adjusted m r E x X
  let K := Q.repaired m r E x X H
  let D := Q.render m Y K
  have l : a ∈ Q.retained E := by simp [retained,E]
  have w (j) (hj : j ≤ e) : j < m*m :=
    (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have orig (j) (hj : j ≤ e) : X a j = want j := by
    have z := (g j hj).2
    have rj : j < (e+1)*(e+1) := w _ hj
    simpa [loc,System.record,rj,a] using z
  have sm : total m (trim (Q.retained E) X) a = 1 := by
    have s (j) (hj : j ∈ range m) : trim (Q.retained E) X a j = want j :=
      (congrFun (show trim (Q.retained E) X a = X a from if_pos l) j).trans
        (orig j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [System.total,sum_congr rfl s]
    unfold want
    simp [m]
  have equal (j) : Y a j = X a j := by
    have oa : x a = 1 := o
    simp [Y,adjusted,carriers,oa,sm]
    exact congrFun (show System.trim (Q.retained E) X a = X a from if_pos l) j
  have ready (j) (hj : j ≤ e) : (line e D j).2.1 := by
    refine ⟨hj,?_⟩
    change (Q.render m Y K (addr a j 0)).raw = want j
    simp [System.record,w j hj,equal,orig j hj]
  have f := Q.adjusted_visible k m r E X
  have y := Q.corrected_access f (accessible_trim A E H) m (hub m r)
  refine ⟨D,⟨⟨_,_,Q.repair p E X H z,rfl⟩,ready⟩,Q.render_palette f y _,?_⟩
  intro j hj
  have s : j-delay e ∈ I := mem_image_of_mem _ hj
  obtain ⟨a₁,a₂,a₃⟩ := v _ s
  have obs : D (j-delay e) = Q.render m X H (j-delay e) :=
    Q.record_eq p h (mem_insert_of_mem (mem_image_of_mem _ s)) a₂ a₃ a₁ _
  refine Prod.ext rfl (Prod.ext (propext ?_) ?_)
  · exact ⟨fun u => g j u.1,fun u => ready j u.1⟩
  change (if delay e ≤ j then D (j-delay e) else blankR) =
    (if delay e ≤ j then Q.render m X H (j-delay e) else blankR)
  rw [obs]

open FullImage GridCode.Board.Slice
variable (u : Device (Indexed.tests U)) (s : Size u.k) (S : TestSet) (f : Tri → Large)

abbrev LitRow (U : Family) (e : ℕ) := {C // Live U e C}

def zeros (U : Family) : Hist U := ⟨rest U,0,0⟩

theorem row_on (C : LitRow U e) : Enabled (patch (rest U).val e C.val) e := by
  simpa only [Enabled,rows,patch,if_pos] using C.property.2

def zeroRun (p : 0 < e) (C : LitRow U e) : Run u.k u.indexed :=
  make u (patched (rest U).property.1 C.property.1) p (row_on C)

def outside (p : 0 < e) (C : LitRow U e) : Set (Outer u.J u.T S) :=
  small s S 0 f (zeroRun u p C) 0 '' (box f (Indexed.radius e))ᶜ

def capacity := Nat.card (Outer u.J u.T S)

theorem save_one (p : 0 < e) (C : LitRow U e) {w} (h : w ∈ outside u s S f p C) :
    ∃ V : Finset ℕ, V.card ≤ 2*count u S ∧ ∀ D : LitRow U e,
      (∀ j ∈ V, line e D.val j = line e C.val j) → w ∈ outside u s S f p D := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨V,b,t⟩ := LocalSamples.point (r := u.indexed) s S 0 (f x)
  refine ⟨Device.samples V,(Device.samples_card V).trans (Nat.mul_le_mul_left _ b),?_⟩
  intro D g
  refine ⟨x,hx,Prod.ext (t _ _ ?_) rfl⟩
  intro n hn
  change cells u e (patch (rest U).val e D.val) n = cells u e (patch (rest U).val e C.val) n
  have i := g _ (mem_union_left _ (mem_image_of_mem (fun n => point n 1) hn))
  have j := g _ (mem_union_right _ (mem_image_of_mem (fun n => point n 2) hn))
  by_cases m : point n 0 = e
  · simp only [cells,rows,patch,m,if_true,i,j]
  simp only [cells,rows,patch,m,if_false]

theorem save_all (p : 0 < e) (C : LitRow U e) (budget : 6*capacity u S*count u S ≤ e)
    (t : Solved U e A) :
    ∃ D : LitRow U e, Palette A D.val ∧ outside u s S f p C ⊆ outside u s S f p D := by
  let W := outside u s S f p C
  have step (w) (hw : w ∈ W) := save_one u s S f p C hw
  choose! V b g using step
  let I := (Set.toFinite W).toFinset
  have h : I.card ≤ capacity u S := by
    rw [← Set.ncard_eq_toFinset_card]
    exact Set.ncard_le_card _
  have l : (I.biUnion V).card ≤ capacity u S * (2*count u S) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul I _ (2*count u S) ?_).trans ?_)
    · exact fun w hw => b w ((Set.Finite.mem_toFinset _).mp hw)
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right (2*count u S) h
  have k : 3*(I.biUnion V).card ≤ e := by
    refine (Nat.mul_le_mul_left 3 l).trans ?_
    rw [show 3*(capacity u S*(2*count u S)) = 6*capacity u S*count u S by ring]
    exact budget
  obtain ⟨D,r,a,z⟩ := move_live C.property _ k t
  refine ⟨⟨D,r⟩,a,fun w hw => g w hw _ ?_⟩
  exact fun j hj => z j (mem_biUnion.mpr ⟨w,(Set.Finite.mem_toFinset _).mpr hw,hj⟩)

def Best (p : 0 < e) (W : Set (Outer u.J u.T S)) :=
  W ∈ Set.range (outside u s S f p) ∧
    ∀ D : LitRow U e, W ⊆ outside u s S f p D → outside u s S f p D ⊆ W

theorem best_exists (p : 0 < e) (h : Nonempty (LitRow U e)) :
    ∃ W, Best u s S f p W := by
  let r := outside u s S f p
  obtain ⟨W,g,k⟩ := (Set.toFinite (Set.range r)).exists_maximalFor id _ (Set.range_nonempty r)
  exact ⟨W,g,fun D v => k (Set.mem_range_self D) v⟩

theorem transfer_best {W : Set (Outer u.J u.T S)} {p : 0 < e} (h : Best u s S f p W)
    (budget : 6*capacity u S*count u S ≤ e) (t : Solved U e A) :
    ∃ D : LitRow U e, Palette A D.val ∧ outside u s S f p D = W := by
  obtain ⟨⟨C,rfl⟩,g⟩ := h
  obtain ⟨D,a,z⟩ := save_all u s S f p C budget t
  exact ⟨D,a,Set.Subset.antisymm (g D z) z⟩

#print axioms move_live
#print axioms transfer_best
end UniformCodes
end

