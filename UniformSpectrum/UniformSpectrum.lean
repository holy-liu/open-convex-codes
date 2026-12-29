import ComputedTable
import OracleThreshold

/-! # A computable selector for the realization spectra of closed classes

All finite choices precede the index. Empty classes correspond to codes
with no ordinary realization in any dimension. No choice of a branch is
needed to compute the output. -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open PositiveInfo NeuralCode RealizationDegrees RationalSetup ExactRequest
open PathCodes.Indexed PairBoard TransferCE
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {A : ℕ → Prop} {e d : ℕ} {u : Device (PathCodes.Indexed.tests U)}
  {s : Size u.k} {S : TestSet} {D : Dirs} {R : ℝ} {N : ℕ} {p : Hist U}

theorem pad (u : Device (PathCodes.Indexed.tests U)) (S : TestSet) (p : Hist U) (N : ℕ) :
    ∃ j : ℕ → ℕ, Primrec j ∧ ∀ x, (j x).unpair.1 = x ∧ GoodLayer u S p N (j x) := by
  obtain ⟨k,b⟩ := (Set.finite_range u.k).bddAbove
  let M := k + p.cut + p.low + 12*count u S + N + 1
  refine ⟨fun x => Nat.pair x M,PathCodes.System.pair_pr.comp Primrec.id (Primrec.const M),
    fun x => ⟨by simp,?_⟩⟩
  let e := Nat.pair x M
  have l : k + p.cut + p.low + 12*count u S + N + 1 ≤ e := Nat.right_le_pair x M
  have i : ∀ j, u.k j ≤ e := fun j => (b (Set.mem_range_self j)).trans (by omega)
  have a : e ≤ PathCodes.Indexed.size e := Nat.le_add_right _ _
  have v : GridCode.Tape.factor 0 ^ e ≤ PathCodes.Indexed.size e :=
    (Nat.le_mul_of_pos_right _ (pow_pos (Tape.prime 1).pos _)).trans (Nat.le_add_left _ _)
  have h : e ≤ PathCodes.Indexed.radius e := by
    have g : 0 < PathCodes.Indexed.size e := by omega
    unfold PathCodes.Indexed.radius CrossReadout.span
    exact a.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  change GoodLayer u S p N e
  refine ⟨by omega,by omega,by omega,by omega,i,?_⟩
  have t : u.k 0 ^ e ≤ PathCodes.Indexed.size e := v
  have k0 := (i 0).trans a
  unfold PathCodes.Indexed.radius CrossReadout.span
  rw [pow_one]
  gcongr

def Stable (u : Device (PathCodes.Indexed.tests U)) (s : Size u.k) (S : TestSet) (f : Tri → Large)
    (p : Hist U) (N : ℕ) :=
  ∀ e > N, ∀ n ≥ p.low, ∃ q : Hist U, p ≤ q ∧
    (∀ i ≤ LocalReadout.budget n, q.B.val i = p.B.val i) ∧
    ∀ w ∈ alphabet u s S f p, quietSet u s S f e n q.B.val w

variable [Fintype u.T]

theorem build (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.indexed s S 0 u.bad D R)
    (a : Stable u s S (clip D R) p N) (b : GoodLayer u S p N e)
    (big : 3 ≤ d) (t : Solved U e A) :
    ModelIn A d (output u s S D R p e) := by
  obtain ⟨q,h,l,r⟩ := a e b.1 _ b.2.2.1
  obtain ⟨x,o,k,w⟩ := t
  obtain ⟨C,c,z,y⟩ := active (U := U) k o w
  have en : Enabled (patch q.B.val e C) e := by
    simpa only [Enabled,rows,patch,if_pos] using y
  have v := patched q.B.property.1 c
  have pos := Nat.zero_lt_of_lt b.1
  let run := make u v pos en
  have eq : Set.range (whole s S 0 (clip D R) e run 0) = table u s S (clip D R) p e :=
    exact_table u s S _ p run (matches_mock u l y) (exact_outer u s S _ b h r c en) b.2.2.2.2.2
  obtain ⟨B,t,m⟩ := g e run 0 (goal u v pos en) (fun _ _ j => j.2 trivial)
  have qx : (fun x => (B.b x,B.g x)) = whole s S 0 (clip D R) e run 0 := by rw [t,m]; rfl
  unfold output
  apply serialize B (by rw [qx,eq]) big
  intro i
  rw [t,m]
  exact relative_chart pr hd hr run (visible_patch u q.B z e) 0 e 0 i


theorem represent (U : Family) :
    ∃ (F : ℕ → Instance) (j : ℕ → ℕ), Computable F ∧ Primrec j ∧
    ∀ x, (j x).unpair.1 = x ∧ CurveSplit.Rigid (F x) ∧
      ∀ A d, ModelIn A d (F x) ↔ 3 ≤ d ∧ Solved U (j x) A := by
  obtain ⟨u⟩ := device (PathCodes.Indexed.tests U)
  let _ := Fintype.ofFinite u.T
  obtain ⟨s,S,pr⟩ := prepare u.k (fun i => (Tape.prime i.val).one_le)
  obtain ⟨D,R,hd,hr,g⟩ := chart (r := u.indexed) s S 0 u.bad
  obtain ⟨p,N,a⟩ := choose_background u s S (clip D R)
  obtain ⟨j,b,h⟩ := pad u S p N
  refine ⟨_,j,(algorithm u pr hd hr p).comp b.to_comp,b,fun x => ⟨(h x).1,?_,?_⟩⟩
  · exact u.indexrigid pr _
  intro A d
  constructor
  · intro q
    have r := q.ordinary
    rw [ordinary_eq] at r
    exact ⟨(u.indexrigid pr _).lower r,read_model pr _ q⟩
  exact fun y => build pr hd hr g a (h x).2 y.1 y.2

theorem path_table {P : ℕ → List Bool → Prop}
    (neg : REPred (fun z : ℕ × List Bool => ¬P z.1 z.2)) :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ x, CurveSplit.Rigid (F x) ∧
      ∀ A d, ModelIn A d (F x) ↔ 3 ≤ d ∧ PathCodes.HasPath A (P x) := by
  obtain ⟨U,H⟩ := PathCodes.Indexed.family neg
  obtain ⟨F,j,c,_,r⟩ := represent U
  refine ⟨F,c,fun x => ⟨(r x).2.1,fun A d => ?_⟩⟩
  rw [(r x).2.2]
  apply and_congr_right
  intro _
  have h := H (j x)
  rw [(r x).1] at h
  constructor
  · rintro ⟨v,o,l,a⟩
    exact ⟨_,PathCodes.decode_path ((h v o).mp l),PathCodes.decode_palette a⟩
  rintro ⟨f,g,k⟩
  have t := PathCodes.mark_valid g
  exact ⟨_,t.2.1,(h _ t.2.1).mpr t,PathCodes.mark_palette k⟩

#print axioms path_table
end UniformCodes

namespace NeuralCode
open RealDec OracleLevel

theorem some_oracle : ∃ Y, BinaryDNR Y := by
  let f : ℕ → ℕ := fun i => if 0 ∈ (parseN i : Nat.Partrec.Code).eval i then 1 else 0
  refine ⟨f,f,fun i => by unfold f; split <;> omega,TuringReducible.refl _,?_⟩
  intro c
  unfold f
  rw [parse_pack]
  split
  · intro h
    exact one_ne_zero (Part.mem_unique h (by assumption))
  assumption

theorem unrestricted_spectrum {P : ℕ → List Bool → Prop}
    (neg : REPred (fun z : ℕ × List Bool => ¬P z.1 z.2)) :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ x,
      ((∃ g, Branch (P x) g) → Geometry (F x)) ∧
      (∀ d, Ordinary d (F x) ↔ 3 ≤ d ∧ ∃ g, Branch (P x) g) ∧
      ∀ Y d, WithOracle Y d (F x) ↔ 3 ≤ d ∧ ComputesBranch Y (P x) := by
  obtain ⟨F,c,h⟩ := UniformCodes.path_table neg
  refine ⟨F,c,fun x => ?_⟩
  have v (Y : ℕ → ℕ) (d) : WithOracle Y d (F x) ↔ 3 ≤ d ∧ ComputesBranch Y (P x) :=
    oracle_iff.trans (((h x).2 (supply Y) d).trans (and_congr_right fun _ => branch_oracle))
  have r (d) : Ordinary d (F x) ↔ 3 ≤ d ∧ ∃ g, Branch (P x) g := by
    constructor
    · intro a
      obtain ⟨Y,w⟩ := some_oracle
      obtain ⟨m,g,t,_⟩ := (v Y d).mp (oracle_threshold.mpr w d _ a)
      exact ⟨m,g,t⟩
    rintro ⟨m,g,t⟩
    let Y := fun n => (g n).toNat
    exact (oracle_iff.mp ((v Y d).mpr ⟨m,g,t,TuringReducible.refl _⟩)).ordinary
  refine ⟨fun a => geometry_of_rigid ?_ (h x).1,r,v⟩
  rw [← ordinary_eq]
  exact (r 3).mpr ⟨le_rfl,a⟩

/-- An arbitrary program enumerates forbidden prefixes by its halting domain.
No promise of nonemptiness, totality or prefix closure is needed. -/
def allowedAt (i : ℕ) (L : List Bool) :=
  ¬((parseN i : Nat.Partrec.Code).eval (packN L)).Dom

theorem forbidden_re : REPred (fun z : ℕ × List Bool => ¬allowedAt z.1 z.2) := by
  have u := Nat.Partrec.Code.eval_part.comp
    ((parseN_pr (A := Nat.Partrec.Code)).comp (Primrec.fst (β := List Bool))).to_comp
    (Primrec.encode.comp Primrec.snd).to_comp
  exact u.dom_re.of_eq fun _ => by simp [allowedAt,packN]

/-- A single computable family for all indices, all oracles and all dimensions. -/
theorem uniform_path_spectrum :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ i,
      ((∃ g, Branch (allowedAt i) g) → Geometry (F i)) ∧
      (∀ d, Ordinary d (F i) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
      (∀ d, Effective d (F i) ↔ 3 ≤ d ∧ ComputesBranch (fun _ => 0) (allowedAt i)) ∧
      ∀ Y d, WithOracle Y d (F i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  obtain ⟨F,h,p⟩ := unrestricted_spectrum forbidden_re
  exact ⟨F,h,fun i => ⟨(p i).1,(p i).2.1,
    fun d => zero_oracle.symm.trans ((p i).2.2 _ d),(p i).2.2⟩⟩

#print axioms unrestricted_spectrum
#print axioms uniform_path_spectrum
end NeuralCode
end

