import ConstantClass
import VisitingChart

/-! # No last-change algorithm for a fixed instance of the exterior construction

Even one reachable final table per input would suffice to decide halting.
The lower bound applies also to a modulus tailored to an arbitrarily
chosen chain. The input may be promised to have exactly the paths
starting in false.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace
open GridCode.Board.Slice FullImage ExteriorRead

theorem finite_pre {B : Type} [Finite B] [Primcodable B] (P : B → Prop) :
    PrimrecPred P := by
  suffices ∀ (s : Set B), s.Finite → PrimrecPred (fun x => x ∈ s) from
    this {x | P x} (Set.toFinite _)
  intro s h
  induction s, h using Set.Finite.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const (1:ℕ))).of_eq (by simp)
  | @insert a s _ _ ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const a)).or ih).of_eq (fun _ => Set.mem_insert_iff.symm)

def Same (b : ℕ) := ∀ g, PathCodes.Path (allowedAt b) g ↔ g 0 = false

theorem same {b i : ℕ} (a : allowedAt b = tree i) : Same b := by
  unfold Same
  rw [a]
  exact path i

variable (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet) (f : Tri → Large)

abbrev Table := Set (Outer (watch u).J (watch u).T S)
abbrev finalAt (b : ℕ) := Maximal (Attain (watch u) s S f (row u S b))
abbrev stages (b : ℕ) := BoundedTest (watch u) s S f (row u S b)

def Enough (b N : ℕ) := ∃ W, finalAt u s S f b W ∧ stages u s S f b N W

theorem eventual (b : ℕ) : ∀ᶠ N in atTop, Enough u s S f b N := by
  obtain ⟨W,h⟩ := maximal_test (watch u) s S f (row u S b)
  filter_upwards [limit_test (watch u) s S f (row u S b)] with N t
  exact ⟨W,h,by unfold stages; rw [t]; exact h.1⟩

theorem no_cutoff (H : Universal U) (v : Visits f) :
    ¬∃ N : ℕ → ℕ, Computable N ∧ ∀ b, Same b → Enough u s S f b (N b) := by
  rintro ⟨N,h,a⟩
  obtain ⟨j,p,q⟩ := indices
  apply SizeBound.impossible
  apply (FieldProgram.cpPre test_pr.computablePred (p.to_comp.pair (h.comp p.to_comp))).of_eq
  intro i
  obtain ⟨W,m,w⟩ := a _ (same (q i))
  exact successful u s S f H v (q i) m w

theorem no_selector (H : Universal U) (v : Visits f)
    {B : Type} [Finite B] [Primcodable B] (decode : B → Table u S) :
    ¬∃ F : ℕ → B, Computable F ∧ ∀ b, Same b → finalAt u s S f b (decode (F b)) := by
  rintro ⟨F,h,a⟩
  obtain ⟨j,p,q⟩ := indices
  apply SizeBound.impossible
  have d := finite_pre (fun x => reports u S (decode x))
  exact (FieldProgram.cpPre d.computablePred (h.comp p.to_comp)).of_eq fun i =>
    selected u s S f H v (q i) (a _ (same (q i)))

theorem no_modulus (H : Universal U) (v : Visits f) :
    ¬∃ N : ℕ → ℕ, Computable N ∧ ∀ b, Same b →
      ∃ w, Growth (stages u s S f b) w ∧ ∀ n ≥ N b, w n = w (N b) := by
  rintro ⟨N,h,a⟩
  apply no_cutoff u s S f H v
  refine ⟨N,h,fun b hb => ?_⟩
  obtain ⟨w,g,t⟩ := a b hb
  obtain ⟨n,l,r⟩ := ((eventually_ge_atTop (N b)).and
    (limit_test (watch u) s S f (row u S b))).exists
  refine ⟨w (N b),?_,(g.1 _).1⟩
  unfold finalAt
  rw [← t _ l,← r]
  exact g.1 n

theorem late (H : Universal U) (v : Visits f) (N : ℕ → ℕ) (h : Computable N) :
    ∃ b, Same b ∧ (∃ w, Growth (stages u s S f b) w) ∧
      ∀ w, Growth (stages u s S f b) w → ∃ n ≥ N b, w n ≠ w (N b) := by
  by_contra! c
  apply no_modulus u s S f H v
  exact ⟨N,h,fun b hb => c b hb (grow _ _ _ _ _)⟩

#print axioms no_cutoff
#print axioms no_selector
#print axioms no_modulus
#print axioms late
end Trace
end UniformCodes
end

/-! # Reading the obstruction from the serialized list of neurons

An output-only algorithm cannot avoid the lower bound by hiding its
choice of a maximal table. The test only examines two fixed labels at
a time. No geometry has to be reconstructed from the serialized code.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace
open GridCode.Board.Slice FullImage ExteriorRead ExactRequest TransferCE

theorem fixed_ex {B D : Type} [Finite B] [Primcodable D] {P : B → D → Prop}
    (p : ∀ b, PrimrecPred (P b)) : PrimrecPred (fun x => ∃ b, P b x) := by
  suffices ∀ s : Set B, s.Finite → PrimrecPred (fun x => ∃ b ∈ s, P b x) by
    simpa using this Set.univ (Set.toFinite _)
  intro s h
  induction s, h using Set.Finite.induction_on with
  | empty => exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const (1:ℕ))).of_eq (by simp)
  | @insert a s _ _ ih =>
    exact ((p a).or ih).of_eq (by simp)

variable (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet)
  [Fintype (watch u).T] (D : Dirs) (R : ℝ)

def notice (b : Word (B (watch u).J (watch u).T S)) :=
  ∃ t z, alarm u t ∧ b (some (.inr (color t,.base))) ∧ ¬b (some (.inr (color z,.base)))

def scanCode (c : Instance) :=
  ∃ l ∈ c.2, notice u S (baseList (B (watch u).J (watch u).T S) l)

theorem scan_pr : PrimrecPred (scanCode u S) := by
  apply RatTest.bex (p := fun _ l => notice u S (baseList _ l)) Primrec.snd
  unfold notice
  apply fixed_ex
  intro t
  apply fixed_ex
  intro z
  by_cases h : alarm u t
  · simp only [h,true_and]
    exact (RatTest.memNat (Primrec.const _) Primrec.snd).and
      (RatTest.memNat (Primrec.const _) Primrec.snd).not
  exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const (1:ℕ))).of_eq (by simp [h])

theorem exact_scan (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (p : 0 < e) (C : LitRow U e) :
    let f := clip D R
    let W := outside (watch u) s S f p C
    scanCode u S (optionCode (watch u) s S D R W e) ↔
      ∃ x, sees (alarm u) (small s S 0 f (zeroRun (watch u) p C) 0 x) := by
  intro f W
  let run := zeroRun (watch u) p C
  have eq : Set.range (whole s S 0 f e run 0) = menuTable (watch u) s S f W e :=
    menu_exact (watch u) s S _ W run
      (matches_mock (p := zeros U) (q := zeros U) _ (fun _ _ => rfl) C.property.2)
      rfl (radius_bound _ p)
  obtain ⟨B,t,m⟩ := chart e run 0 (goal (watch u) _ p (row_on C)) (fun _ _ j => j.2 trivial)
  have qx : (fun x => (B.b x,B.g x)) = whole s S 0 f e run 0 := by rw [t,m]; rfl
  have valid := (ExactRequest.positive B (C := menuTable (watch u) s S f W e)
    (by rw [qx,eq])).1
  unfold optionCode emit
  change ((watch u).board s S).Valid e (serial (menuTable (watch u) s S (clip D R) W e)) at valid
  rw [if_pos valid]
  unfold scanCode
  change (∃ l ∈ serial (menuTable (watch u) s S f W e), notice u S (baseList _ l)) ↔ _
  rw [← eq]
  constructor
  · rintro ⟨l,hl,z⟩
    obtain ⟨x,hx⟩ := of_decide_eq_true (List.mem_filter.mp hl).2
    refine ⟨x,?_⟩
    change notice u S (whole s S 0 f e run 0 x).1
    rw [hx]
    exact z
  rintro ⟨x,h⟩
  obtain ⟨l,mem,hl⟩ := rep (whole s S 0 f e run 0 x)
  refine ⟨l,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨x,hl.symm⟩⟩,?_⟩
  change notice u S (ExactRequest.parse _ Slot e l).1
  rw [hl]
  exact h


theorem scan_iff (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) (p : 0 < e) (C : LitRow U e) :
    scanCode u S (optionCode (watch u) s S D R
      (outside (watch u) s S (clip D R) p C) e) ↔ ¬allowedAt e.unpair.1 [true,true] := by
  refine (exact_scan u s S D R chart p C).trans ?_
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨m,_,_,r⟩ := detect s S 0 _ _ _ h
    exact (forbidden _).mp ⟨_,((reads_alarm u p C m).mp r).2.2⟩
  intro h
  obtain ⟨_,⟨x,_,rfl⟩,r⟩ := (outside_iff u s S _ v p C).mpr h
  exact ⟨x,r⟩

/-- Every exact image coming from an active row, with any legal padding.
No maximality, optimization, address bound or chain is assumed. -/
def Generated (b : ℕ) (c : Instance) :=
  ∃ e : ℕ, ∃ p : 0 < e, ∃ C : LitRow U e, e.unpair.1 = b ∧
    c = optionCode (watch u) s S D R (outside (watch u) s S (clip D R) p C) e

theorem generated_iff (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) {b : ℕ} {c : Instance} (h : Generated u s S D R b c) :
    scanCode u S c ↔ ¬allowedAt b [true,true] := by
  obtain ⟨e,p,C,rfl,rfl⟩ := h
  exact scan_iff u s S D R chart v p C

#print axioms scan_pr
#print axioms exact_scan
#print axioms generated_iff
end Trace
end UniformCodes
end

/-! # A nonvacuous fixed universal example -/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
open NeuralCode Nat.Partrec RealDec Filter
namespace Trace
open GridCode.Board.Slice FullImage ExteriorRead ExactRequest TransferCE RationalSetup

variable (u : Device (Indexed.tests U)) (s : Size (watch u).k) (S : TestSet)
  [Fintype (watch u).T] (D : Dirs) (R : ℝ)

theorem no_output (chart : Chart (watch u).indexed s S 0 (watch u).bad D R)
    (v : Visits (clip D R)) :
    ¬∃ F : ℕ → Instance, Computable F ∧ ∀ b, Same b → Generated u s S D R b (F b) := by
  rintro ⟨F,c,h⟩
  obtain ⟨j,p,q⟩ := indices
  apply SizeBound.impossible
  apply (FieldProgram.cpPre (scan_pr u S).computablePred (c.comp p.to_comp)).of_eq
  intro i
  exact (generated_iff u s S D R chart v (h _ (same (q i)))).trans (by simp [q,tree])

theorem available (H : Universal U) (b : ℕ) (h : Same b) :
    ∃ c : Instance, Generated u s S D R b c := by
  let e := row u S b
  have eq : e.unpair.1 = b := by simp [e,row,layer]
  have pos : 6*capacity (watch u) S*count (watch u) S + 1 ≤ e := Nat.right_le_pair _ _
  have z := PathCodes.mark_valid ((h (fun _ => false)).mpr rfl)
  have t : Solved U e (fun _ => True) := by
    refine ⟨_,z.2.1,(H e _ z.2.1).mpr ?_,mark_palette (Palette.const _ _)⟩
    rwa [eq]
  obtain ⟨W,m⟩ := maximal_test (watch u) s S (clip D R) e
  obtain ⟨C,_⟩ := (relaxed_best (watch u) s S _ (e := e) (by omega) (by omega) m t).1
  exact ⟨_,e,by omega,C,eq,rfl⟩

/-- One fixed system for all input programs. All promised inputs have
legal outputs. No computable function returns even one such output per
input, even allowing the padding to vary. -/
theorem fixed_example :
    ∃ (U : Family) (u : Device (Indexed.tests U)) (s : Size (watch u).k)
      (S : TestSet) (D : Dirs) (R : ℝ),
      letI := Fintype.ofFinite (watch u).T
      Universal U ∧ Prepared s S ∧ D ∈ pts ∧ R ∈ pts ∧
      Chart (watch u).indexed s S 0 (watch u).bad D R ∧ Visits (clip D R) ∧
      (∀ b, Same b → ∃ c, Generated u s S D R b c) ∧
      (¬∃ F : ℕ → Instance, Computable F ∧ ∀ b, Same b → Generated u s S D R b (F b)) ∧
      ∀ N : ℕ → ℕ, Computable N →
        ∃ b, Same b ∧ (∃ w, Growth (stages u s S (clip D R) b) w) ∧
          ∀ w, Growth (stages u s S (clip D R) b) w → ∃ n ≥ N b, w n ≠ w (N b) := by
  obtain ⟨V,h⟩ := Indexed.family forbidden_re
  obtain ⟨a⟩ := PairBoard.device (Indexed.tests V)
  let _ := Fintype.ofFinite (watch a).T
  obtain ⟨r,L,k⟩ := RationalSetup.prepare (watch a).k (fun j => (Tape.prime j.val).pos)
  obtain ⟨E,B,g,t,z,m⟩ := visiting_chart (r := (watch a).indexed) r L 0 (watch a).bad
  exact ⟨V,a,r,L,E,B,h,k,g,t,m,z,available a r L E B h,no_output a r L E B m z,
    late a r L _ h z⟩

#print axioms no_output
#print axioms available
#print axioms fixed_example
end Trace
end UniformCodes
end
