import SpectrumOrder

/-! # Two executable exact codes with verified realization spectra

All proper subsets of four labels give a Helly obstruction in dimensions
zero through two. The second code forces a disconnected convex set.
-/

namespace NeuralCode.Generator

def yesCode : Instance := (4, ([0,1,2,3] : List ℕ).sublists'.filter (fun l => l.length < 4))
def noCode : Instance := (3, [[0,1],[0,2]])

def generate (b : Bool) : Instance := if b then yesCode else noCode

open Set PositiveInfo FieldProgram RealizationDegrees GridCode.Board.Slice
open scoped Classical
noncomputable section
variable {d : ℕ} {A : ℕ → Prop}

theorem rejected : ¬Ordinary d noCode := by
  unfold noCode
  rintro ⟨U,a,b,c⟩
  dsimp only at a b
  change Fin 3 → Set (NeuralCode.Point d) at U
  have hit (l) (h : l ∈ [[0,1],[0,2]]) :
      ∃ x, ∀ i : Fin 3, i.val ∈ l ↔ x ∈ U i := (c _).mp ⟨l,List.mem_cons_of_mem _ h,rfl⟩
  have split (x) (hx : x ∈ U 0) : (x ∈ U 1 ∨ x ∈ U 2) ∧ ¬(x ∈ U 1 ∧ x ∈ U 2) := by
    obtain ⟨l,hl,q⟩ := (c {i | x ∈ U i}).mpr ⟨x,fun _ => Iff.rfl⟩
    have z (i : Fin 3) : i.val ∈ l ↔ x ∈ U i := Set.ext_iff.mp q i
    rw [← z 0] at hx
    rw [← z 1,← z 2]
    change l ∈ [[],[0,1],[0,2]] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact (List.not_mem_nil hx).elim
    · decide
    decide
  obtain ⟨x,v⟩ := hit [0,1] (by simp)
  obtain ⟨y,w⟩ := hit [0,2] (by simp)
  obtain ⟨z,hz,q⟩ := (b 0).isPreconnected (U 1) (U 2) (a 1) (a 2)
    (fun p hp => (split p hp).1) ⟨x,(v 0).mp (by decide),(v 1).mp (by decide)⟩
    ⟨y,(w 0).mp (by decide),(w 2).mp (by decide)⟩
  exact (split z hz).2 q

theorem words (W : Set (Fin 4)) :
    (∃ l ∈ [] :: yesCode.2, {i : Fin 4 | i.val ∈ l} = W) ↔ W ≠ univ := by
  let L : List ℕ := [0,1,2,3]
  have full (l : List ℕ) (h : {i : Fin 4 | i.val ∈ l} = univ) : 4 ≤ l.length := by
    have a : L ⊆ l := by
      intro n hn
      have lt : n < 4 := by
        have : n ∈ List.range 4 := hn
        exact List.mem_range.mp this
      exact (Set.ext_iff.mp h ⟨n,lt⟩).mpr trivial
    exact (show L.Nodup by decide).length_le_of_subset a
  constructor
  · rintro ⟨l,t,rfl⟩ h
    have q := full l h
    rcases List.mem_cons.mp t with rfl|hl
    · exact (show ¬4 ≤ [].length (α := ℕ) by decide) q
    exact (Nat.not_lt_of_ge q) (of_decide_eq_true (List.mem_filter.mp hl).2)
  intro h
  let p := fun n => decide (∃ i : Fin 4, i ∈ W ∧ i.val = n)
  have a : {i : Fin 4 | i.val ∈ L.filter p} = W := by
    ext i
    have b : i.val ∈ L := List.mem_range.mpr i.isLt
    simp [p,b,Fin.val_inj]
  have sub := List.filter_sublist (p := p) (l := L)
  have lt : (L.filter p).length < 4 := by
    refine lt_of_le_of_ne sub.length_le ?_
    intro e
    have y := sub.eq_of_length e
    apply h
    rw [← a,y]
    exact Set.eq_univ_of_forall (fun i => List.mem_range.mpr i.isLt)
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_filter.mpr
    ⟨List.mem_sublists'.mpr sub,decide_eq_true lt⟩),a⟩

theorem lower (o : Ordinary d yesCode) : 3 ≤ d := by
  by_contra! h
  unfold yesCode at o
  obtain ⟨U,_,q,r⟩ := o
  dsimp only at U q
  have a (W : Set (Fin 4)) := (words W).symm.trans (r W)
  have hel := Convex.helly_theorem' (s := Finset.univ) (fun i _ => q i)
  obtain ⟨x,hx⟩ := hel (by
    intro I _ hi
    rw [finrank_euclideanSpace_fin] at hi
    have t : I.card < Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
    obtain ⟨x,g⟩ := (a I).mp (by
      intro he
      apply (Finset.card_lt_iff_ne_univ I).mp t
      exact Finset.ext fun i => iff_of_true ((Set.ext_iff.mp he i).mpr trivial) (Finset.mem_univ _))
    exact ⟨x,Set.mem_iInter₂.mpr fun i hi => (g i).mp hi⟩)
  exact (a univ).mpr ⟨x,fun i => iff_of_true trivial
    (Set.mem_iInter₂.mp hx i (Finset.mem_univ i))⟩ rfl

def X : Tri →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def Y : Tri →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def Z : Tri →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)
def face : Fin 4 → Tri →ₗ[ℝ] ℝ := ![X,Y,Z,-(X+Y+Z)]

theorem face_open (i) : IsOpen {x | 0 < face i x} :=
  isOpen_lt continuous_const (face i).continuous_of_finiteDimensional

theorem face_patch (i) : Patch (fun x => 0 < face i x) := by
  refine ⟨fun _ x => 0 < face i x,?_,fun _ _ h => h,?_⟩
  · fin_cases i
    · exact Term.zero.lt (Term.var 1)
    · exact Term.zero.lt (Term.var 2)
    · exact Term.zero.lt (Term.var 3)
    change Test (fun (_ : ℕ) p => 0 < -(p.2.1+p.2.2.1+p.2.2.2))
    simp only [neg_pos]
    exact (((Term.var 1).add (Term.var 2)).add (Term.var 3)).lt Term.zero
  intro x h
  exact ⟨0,Filter.Eventually.mono ((face_open i).mem_nhds h) (fun _ hy _ _ => hy)⟩

theorem pattern (W : Set (Fin 4)) :
    W ≠ univ ↔ ∃ x : Tri, ∀ i, i ∈ W ↔ 0 < face i x := by
  constructor
  · intro h
    let a (i : Fin 4) : ℝ := if i ∈ W then 1 else if 3 ∈ W then -4 else 0
    have pos (i) : i ∈ W ↔ 0 < a i := by
      unfold a
      split_ifs <;> simp_all
    refine ⟨(a 0,a 1,a 2),?_⟩
    intro i
    fin_cases i
    · exact pos 0
    · exact pos 1
    · exact pos 2
    change 3 ∈ W ↔ 0 < -(a 0 + a 1 + a 2)
    have nh : ¬ (0 ∈ W ∧ 1 ∈ W ∧ 2 ∈ W ∧ 3 ∈ W) := by
      rintro ⟨b,c,d,e⟩
      exact h (eq_univ_of_forall (by intro j; fin_cases j <;> assumption))
    unfold a
    split_ifs <;> norm_num <;> tauto
  rintro ⟨x,h⟩ rfl
  have a : 0 < x.1 := (h 0).mp trivial
  have b : 0 < x.2.1 := (h 1).mp trivial
  have c : 0 < x.2.2 := (h 2).mp trivial
  have q : 0 < -(x.1+x.2.1+x.2.2) := (h 3).mp trivial
  linarith

theorem accepted (h : 3 ≤ d) : ModelIn A d yesCode := by
  let U := fun i : Fin 4 => {x | 0 < face i (project3 h x)}
  refine ⟨U,⟨fun i => (face_open i).preimage (project3 h).continuous_of_finiteDimensional,
    fun i => (convex_halfSpace_gt (face i).isLinear 0).linear_preimage (project3 h),?_⟩,
    fun i => open_in (of_patch (face_patch i)) h⟩
  intro W
  refine ((words W).trans (pattern W)).trans ?_
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨y,rfl⟩ := FieldProgram.onto h x
    exact ⟨y,t⟩
  exact fun ⟨y,t⟩ => ⟨project3 h y,t⟩

theorem ordinary_generate (b : Bool) :
    Ordinary d (generate b) ↔ 3 ≤ d ∧ b = true := by
  cases b
  · exact iff_of_false rejected (by simp)
  exact ⟨fun a => ⟨lower a,rfl⟩, fun a => (accepted (A := fun _ => True) a.1).ordinary⟩

theorem oracle_generate (b : Bool) (Y : ℕ → ℕ) :
    WithOracle Y d (generate b) ↔ 3 ≤ d ∧ b = true := by
  refine ⟨fun a => (ordinary_generate b).mp (oracle_iff.mp a).ordinary,?_⟩
  rintro ⟨h,rfl⟩
  exact oracle_iff.mpr (accepted h)

#print axioms ordinary_generate
#print axioms oracle_generate
end
end NeuralCode.Generator

