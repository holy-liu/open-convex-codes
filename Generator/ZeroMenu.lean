import FrozenRoot

/-! # A finite menu of exact codes with no stabilized history

The number of options depends on the fixed alphabet only. Every option
is sound and, for each input, one option is complete simultaneously for
every dimension and oracle. This does not decide which option to take.
-/

namespace UniformCodes

def padding (baseWords outerWords : ℕ) : ℕ := 6 * outerWords * baseWords + 1
def layer (baseWords outerWords x : ℕ) : ℕ := Nat.pair x (padding baseWords outerWords)

end UniformCodes

open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}

open GridCode.Board.Slice FullImage LastTest LocalReadout FieldProgram Set
open RationalSetup ExactRequest TransferCE NeuralCode

variable (u : Device (Indexed.tests U)) (s : Size u.k) (S : TestSet) (f : Tri → Large)

theorem radius_bound (h : 0 < e) : CrossReadout.span (u.k 0) e ≤ Indexed.radius e := by
  have v : u.k 0 ^ e ≤ Indexed.size e :=
    (Nat.le_mul_of_pos_right _ (pow_pos (Tape.prime 1).pos _)).trans (Nat.le_add_left _ _)
  have t : u.k 0 ≤ Indexed.size e := (Nat.le_self_pow h.ne' _).trans v
  unfold Indexed.radius CrossReadout.span
  rw [pow_one]
  gcongr

def menuTable (W : Set (Outer u.J u.T S)) (e : ℕ) : Set (Joint u.J u.T S e) :=
  finiteWord s S 0 f e (Indexed.radius e) (mock u (rest U) e) 0 '' box f (Indexed.radius e) ∪
    FullImage.lift S e '' W

theorem menu_exact (W : Set (Outer u.J u.T S)) (b : Run u.k u.indexed)
    (h : ∀ m ≤ budget (Indexed.radius e), b.val m = mock u (rest U) e m)
    (out : small s S 0 f b 0 '' (box f (Indexed.radius e))ᶜ = W)
    (l : CrossReadout.span (u.k 0) e ≤ Indexed.radius e) :
    range (whole s S 0 f e b 0) = menuTable u s S f W e := by
  have same (x : Tri) (hx : x ∈ box f (Indexed.radius e)) :
      whole s S 0 f e b 0 x = finiteWord s S 0 f e (Indexed.radius e) (mock u (rest U) e) 0 x :=
    (LastTest.agrees s S 0 f e b 0 0 x (by simp)).symm.trans
      (finite_eq s S 0 f e _ b _ h 0 hx)
  unfold menuTable
  rw [← out]
  have k : 1 ≤ u.k 0 := (prime _).one_le
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    by_cases a : x ∈ box f (Indexed.radius e)
    · exact Or.inl ⟨x,a,(same x a).symm⟩
    exact Or.inr ⟨_,⟨x,a,rfl⟩,(lift_eq s S 0 f k l b 0 a).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,same x hx⟩
  exact ⟨x,lift_eq s S 0 f k l b 0 hx⟩

variable {s S} {D : Dirs} {R : ℝ} [Fintype u.T]
def optionCode (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ) (W : Set (Outer u.J u.T S)) (e : ℕ) :=
  emit (u.board s S) e (menuTable u s S (clip D R) W e)

theorem option_comp (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (W : Set (Outer u.J u.T S)) :
    Computable (optionCode u s S D R W) := by
  apply machine (j := id) Computable.id
  have a : Computable (fun z : Job => z.1) := Computable.fst
  obtain ⟨c,k,t⟩ := (((inside hd hr (Indexed.radius_pr.to_comp.comp a)).and
    (fixed_test u q hd hr (zeros U))).or (exterior a Primrec.snd W)).reduce
  apply pull unbounded_computable
  refine ⟨c,k,fun z => ?_⟩
  rw [← t]
  constructor
  · rintro (⟨x,hx,b⟩|h) M
    · exact ⟨(M,x),le_rfl,Or.inl ⟨hx,b⟩⟩
    exact ⟨(M,0),le_rfl,Or.inr h⟩
  intro h
  obtain ⟨y,_,b|b⟩ := h 0
  · exact Or.inl ⟨_,b.1,b.2⟩
  exact Or.inr b

variable {u} {d : ℕ} {W : Set (Outer u.J u.T S)}

theorem best_build (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.indexed s S 0 u.bad D R)
    (pos : 0 < e) (budget : 6*capacity u S*count u S ≤ e)
    (a : Best u s S (clip D R) pos W)
    (big : 3 ≤ d) (t : Solved U e A) :
    ModelIn A d (optionCode u s S D R W e) := by
  obtain ⟨C,z,h⟩ := transfer_best u s S _ a budget t
  let run := zeroRun u pos C
  have eq : Set.range (whole s S 0 (clip D R) e run 0) = menuTable u s S (clip D R) W e :=
    menu_exact u s S _ W run
      (matches_mock (p := zeros U) (q := zeros U) u (fun _ _ => rfl) C.property.2)
      h (radius_bound u pos)
  obtain ⟨B,t,m⟩ := g e run 0 (goal u _ pos (row_on C)) (fun _ _ j => j.2 trivial)
  have qx : (fun x => (B.b x,B.g x)) = whole s S 0 (clip D R) e run 0 := by rw [t,m]; rfl
  unfold optionCode
  apply serialize B (by rw [qx,eq]) big
  intro i
  rw [t,m]
  exact relative_chart pr hd hr run (visible_patch u (rest U) z e) 0 e 0 i

/-- A common padding formula. All entries are sound. One entry is
complete for all positive-information sources, even when no solution exists. -/
theorem menu_at (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.indexed s S 0 u.bad D R) (x : ℕ) :
    let j := layer (count u S) (capacity u S) x
    let F := fun W => optionCode u s S D R W j
    (∀ W A d, ModelIn A d (F W) → 3 ≤ d ∧ Solved U j A) ∧
    ∃ W, ∀ A d, 3 ≤ d → Solved U j A → ModelIn A d (F W) := by
  intro j F
  have h : 6 * capacity u S * count u S + 1 ≤ j := Nat.right_le_pair _ _
  have pos : 0 < j := by omega
  refine ⟨fun W A d m => ⟨?_,read_model pr _ m⟩,?_⟩
  · have r := m.ordinary
    rw [ordinary_eq] at r
    exact (u.indexrigid pr _).lower r
  by_cases a : Nonempty (LitRow U j)
  · obtain ⟨W,b⟩ := best_exists u s S (clip D R) pos a
    exact ⟨W,fun _ _ => best_build pr hd hr g pos (by omega) b⟩
  refine ⟨∅,fun _ _ _ t => ?_⟩
  obtain ⟨y,o,k,z⟩ := t
  obtain ⟨C,c,_,v⟩ := active (U := U) k o z
  exact (a ⟨⟨C,c,v⟩⟩).elim

theorem layer_pr (b w : ℕ) : Primrec (layer b w) :=
  pair_pr.comp Primrec.id (Primrec.const _)

#print axioms menu_at
#print axioms option_comp
end UniformCodes

namespace NeuralCode
open FullImage UniformCodes RationalSetup ExactRequest TransferCE PositiveInfo

/-- The zero-background finite list reduction. The good entry may depend
on the index but need not depend on the dimension or the oracle. -/
theorem finite_menu :
    ∃ (w : ℕ) (F : Fin (2^w) → ℕ → Instance), (∀ t, Computable (F t)) ∧
    ∀ i, (∀ t Y d, WithOracle Y d (F t i) → 3 ≤ d ∧ ComputesBranch Y (allowedAt i)) ∧
      ∃ t, (∀ d, Ordinary d (F t i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
        ∀ Y d, WithOracle Y d (F t i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  obtain ⟨U,H⟩ := PathCodes.Indexed.family forbidden_re
  obtain ⟨u⟩ := device (PathCodes.Indexed.tests U)
  let _ := Fintype.ofFinite u.T
  obtain ⟨s,S,pr⟩ := prepare u.k (fun i => (Tape.prime i.val).one_le)
  obtain ⟨D,R,hd,hr,g⟩ := chart (r := u.indexed) s S 0 u.bad
  let L := Outer u.J u.T S
  let _ := Fintype.ofFinite L
  let k : Set L ≃ Fin (2^capacity u S) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_set,capacity,Nat.card_eq_fintype_card])
  let j := layer (count u S) (capacity u S)
  let F := fun t i => optionCode u s S D R (k.symm t) (j i)
  refine ⟨_,F,fun _ => (option_comp u pr hd hr _).comp (layer_pr _ _).to_comp,fun i => ?_⟩
  have eq (Y : ℕ → ℕ) : Solved U (j i) (supply Y) ↔ ComputesBranch Y (allowedAt i) := by
    rw [← branch_oracle]
    have h := H (j i)
    simp only [j,layer,Nat.unpair_pair] at h
    constructor
    · rintro ⟨v,o,l,a⟩
      exact ⟨_,PathCodes.decode_path ((h v o).mp l),PathCodes.decode_palette a⟩
    rintro ⟨f,b,z⟩
    let t := PathCodes.mark_valid b
    exact ⟨_,t.2.1,(h _ t.2.1).mpr t,PathCodes.mark_palette z⟩
  obtain ⟨l,W,r⟩ := menu_at pr hd hr g i
  have sound (t Y d) (m : WithOracle Y d (F t i)) : 3 ≤ d ∧ ComputesBranch Y (allowedAt i) :=
    (l _ _ d (oracle_iff.mp m)).imp_right (eq Y).mp
  have iffY (Y d) : WithOracle Y d (F (k W) i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
    refine ⟨sound _ _ _,fun m => oracle_iff.mpr ?_⟩
    simp only [F,Equiv.symm_apply_apply]
    exact r _ _ m.1 ((eq Y).mpr m.2)
  refine ⟨sound,k W,fun d => ?_,iffY⟩
  constructor
  · intro a
    obtain ⟨Y,w⟩ := some_oracle
    obtain ⟨m,f,t,_⟩ := (iffY Y d).mp (oracle_threshold.mpr w d _ a)
    exact ⟨m,f,t⟩
  rintro ⟨m,f,t⟩
  let Y := fun n => (f n).toNat
  exact (oracle_iff.mp ((iffY Y d).mpr ⟨m,f,t,TuringReducible.refl _⟩)).ordinary

#print axioms finite_menu
end NeuralCode
end

