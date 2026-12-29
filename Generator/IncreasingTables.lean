import ExteriorCertificate

/-! # Monotone assembly of the exterior table

At each stage extend the previous table to an inclusion-maximal
table that passes the bounded test. No word is ever removed. The
number of strict updates is bounded independently of the index.
The choices here are classical. A last-change bound is not supplied.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open PositiveInfo NeuralCode RealizationDegrees RationalSetup ExactRequest
open PathCodes.Indexed PairBoard TransferCE Filter
open scoped Classical
noncomputable section
namespace UniformCodes

section Chains
variable {T : Type} [Finite T] (P : ℕ → Set T → Prop)

def Growth (w : ℕ → Set T) :=
  (∀ i, Maximal (P i) (w i)) ∧ Monotone w

theorem form_chain (emp : ∀ n, P n ∅) (inc : ∀ n B, P n B → P (n+1) B) :
    ∃ w, Growth P w := by
  have ext (n) (B : Set T) (p : P n B) : ∃ C, B ⊆ C ∧ Maximal (P n) C := by
    obtain ⟨C,⟨a,b⟩,h⟩ := (Set.toFinite {C | B ⊆ C ∧ P n C}).exists_maximal ⟨B,Set.Subset.rfl,p⟩
    exact ⟨C,a,b,fun _ c d => h ⟨a.trans d,c⟩ d⟩
  let st := fun n => {C | Maximal (P n) C}
  have step (n) (a : ↥(st n)) : ∃ b : ↥(st (n+1)), a.val ⊆ b.val := by
    obtain ⟨C,g,q⟩ := ext (n+1) a.val (inc n _ a.property.1)
    exact ⟨⟨C,q⟩,g⟩
  choose f h using step
  obtain ⟨w,_,t⟩ := ext 0 ∅ (emp 0)
  let a : (n : ℕ) → ↥(st n) := Nat.rec (motive := fun n => ↥(st n)) ⟨w,t⟩ f
  exact ⟨fun n => (a n).val,fun n => (a n).property,monotone_nat_of_le_succ (fun n => h n (a n))⟩

theorem changes {w : ℕ → Set T} (h : Growth P w) (n : ℕ) :
    ((Finset.range n).filter (fun j => w j ≠ w (j+1))).card ≤ Nat.card T := by
  suffices ((Finset.range n).filter (fun j => w j ≠ w (j+1))).card ≤ (w n).ncard from
    this.trans (Set.ncard_le_card _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    have s : w n ⊆ w (n+1) := h.2 (Nat.le_succ _)
    split
    · next z =>
        rw [Finset.card_insert_of_notMem (by simp)]
        exact Nat.succ_le_of_lt (ih.trans_lt (Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨s,z⟩)))
    exact ih.trans (Set.ncard_le_ncard s)

end Chains

variable {U : Family} {e : ℕ} {u : Device (PathCodes.Indexed.tests U)}
  {s : Size u.k} {S : TestSet} {D : Dirs} {R : ℝ}

theorem grow (u : Device (PathCodes.Indexed.tests U)) (s : Size u.k) (S : TestSet)
    (f : Tri → Large) (e : ℕ) : ∃ w, Growth (BoundedTest u s S f e) w := by
  apply form_chain
  · intro n
    obtain ⟨X,v,c,_⟩ := empty_test u s S f e
    exact ⟨X,v,c,by simp⟩
  rintro n B ⟨X,v,c,h⟩
  exact ⟨X,v,c,fun w hw => ⟨(h w hw).1,(h w hw).2.1,fun j hj =>
    Nat.le_succ_of_le ((h w hw).2.2 j hj)⟩⟩

variable [Fintype u.T]

theorem stabilized_code (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.indexed s S 0 u.bad D R) (pos : 0 < e) (budget : 6*capacity u S*count u S ≤ e)
    {w} (h : Growth (BoundedTest u s S (clip D R) e) w) :
    (∀ n, ((Finset.range n).filter (fun j => w j ≠ w (j+1))).card ≤ capacity u S) ∧
    (∀ n A d, ModelIn A d (optionCode u s S D R (w n) e) → 3 ≤ d ∧ Solved U e A) ∧
    ∃ N, (∀ n ≥ N, w n = w N) ∧
      ∀ A d, ModelIn A d (optionCode u s S D R (w N) e) ↔ 3 ≤ d ∧ Solved U e A := by
  have sound (n A d) (m : ModelIn A d (optionCode u s S D R (w n) e)) :
      3 ≤ d ∧ Solved U e A := by
    have r := m.ordinary
    rw [ordinary_eq] at r
    exact ⟨(u.indexrigid pr _).lower r,read_model pr _ m⟩
  obtain ⟨N,v⟩ := eventually_atTop.mp (limit_test u s S (clip D R) e)
  have a (n) (hn : N ≤ n) : Maximal (Attain u s S (clip D R) e) (w n) := by
    rw [← v n hn]
    exact h.1 _
  have t := a N le_rfl
  exact ⟨changes _ h,sound,N,fun n hn =>
    Set.Subset.antisymm (t.2 (a n hn).1 (h.2 hn)) (h.2 hn),
    fun A d => ⟨sound N A d,fun b => best_build pr hd hr g pos budget
      (relaxed_best u s S _ pos budget t b.2) b.1 b.2⟩⟩

#print axioms form_chain
#print axioms changes
#print axioms grow
#print axioms stabilized_code
end UniformCodes

open UniformCodes PathCodes PathCodes.System RealDec
namespace NeuralCode

/-- Specialization to arbitrary indices and all oracles. This applies to
every increasing sequence of maximal stage tables. -/
theorem chain_spectrum {U : Family} {u : Device (PathCodes.Indexed.tests U)}
    [Fintype u.T] {s : Size u.k} {S : TestSet} {D : Dirs} {R : ℝ}
    (H : ∀ e x, x (idOf []) = 1 → ((U.Q e).Solves x ↔ chain (allowedAt e.unpair.1) x))
    (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.indexed s S 0 u.bad D R) (i : ℕ) :
    let e := layer (count u S) (capacity u S) i
    ∀ w, Growth (BoundedTest u s S (clip D R) e) w →
    let F := fun n => optionCode u s S D R (w n) e
    (∀ n Y d, WithOracle Y d (F n) → 3 ≤ d ∧ ComputesBranch Y (allowedAt i)) ∧
    ∃ N, (∀ n ≥ N, F n = F N) ∧
      (∀ d, Ordinary d (F N) ↔ 3 ≤ d ∧ ∃ f, Branch (allowedAt i) f) ∧
      ∀ Y d, WithOracle Y d (F N) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  intro e w r F
  have h : 6*capacity u S*count u S + 1 ≤ e := Nat.right_le_pair _ _
  obtain ⟨_,a,N,k,z⟩ := stabilized_code pr hd hr g (by omega) (by omega) r
  have eq (Y : ℕ → ℕ) : Solved U e (supply Y) ↔ ComputesBranch Y (allowedAt i) := by
    rw [← branch_oracle]
    have h := H e
    simp only [e,layer,Nat.unpair_pair] at h
    constructor
    · rintro ⟨v,o,l,a⟩
      exact ⟨_,PathCodes.decode_path ((h v o).mp l),PathCodes.decode_palette a⟩
    rintro ⟨f,b,z⟩
    let t := PathCodes.mark_valid b
    exact ⟨_,t.2.1,(h _ t.2.1).mpr t,PathCodes.mark_palette z⟩
  have iffY (Y d) : WithOracle Y d (F N) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) :=
    oracle_iff.trans ((z _ _).trans (and_congr_right fun _ => eq Y))
  refine ⟨fun n Y d m => (a n _ d (oracle_iff.mp m)).imp_right (eq Y).mp,
    N,fun n hn => congrArg (fun v => optionCode u s S D R v e) (k n hn),fun d => ?_,iffY⟩
  constructor
  · intro a
    obtain ⟨Y,w⟩ := some_oracle
    obtain ⟨m,f,t,_⟩ := (iffY Y d).mp (oracle_threshold.mpr w d _ a)
    exact ⟨m,f,t⟩
  rintro ⟨m,f,t⟩
  let Y := fun n => (f n).toNat
  exact (oracle_iff.mp ((iffY Y d).mpr ⟨m,f,t,TuringReducible.refl _⟩)).ordinary

#print axioms chain_spectrum
end NeuralCode
end

