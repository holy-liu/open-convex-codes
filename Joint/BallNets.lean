import EffectiveUpper
import RecognitionTypes

/-! # Binary certificates for a realization in a specified dimension

The size of each net is fixed before any finite answers are selected.
A bounded amount of overlap in one round forces an answer in the next.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words}

abbrev Mask := ℕ → Vertex → Bool
abbrev Plan := ℕ → Mask

def scale (s n : ℕ) := (s+2)^(n+1)
def level (s n : ℕ) := scale s n - 1
def gap (s n : ℕ) := rad (level s n) / 4
def resolution (d s n : ℕ) := (16 * (d+1)) * scale s n
def nodes (d R s n : ℕ) := sites d (R+1) (resolution d s n)
def ptAt (d s n : ℕ) := RatTest.point d (resolution d s n)

def cell (R s n : ℕ) (u : Mask) (i : ℕ) (x : Space d) :=
  ‖x‖ < (R:ℝ)+1 ∧ ∃ a ∈ nodes d R s n,
    u i a = true ∧ dist x (ptAt d s n a) < gap s n

def core (R s : ℕ) (u : Mask) (i : ℕ) (x : Space d) :=
  ∃ a ∈ nodes d R s 0, u i a = true ∧ dist x (ptAt d s 0 a) ≤ gap s 0 / 2

def Fill (d l R s n : ℕ) (u v : Mask) :=
  ∀ i : Fin l, ∀ x y : Space d, cell R s n u i.val x → cell R s n u i.val y →
    cell R s (n+1) v i.val (midpoint ℝ x y)

def Omit (d l R s n : ℕ) (L : Words) (u v : Mask) :=
  ∀ w ∉ code l L, ∀ x : Space d, ‖x‖ < (R:ℝ)+1 →
    (∀ i ∈ w, cell R s n u i.val x) → ∃ i ∉ w, cell R s (n+1) v i.val x

def Keep (d l R s n : ℕ) (L : Words) (u v : Mask) :=
  ∀ w ∈ code l L, ∃ x : Space d, ‖x‖ ≤ R ∧
    (∀ i ∈ w, core R s u i.val x) ∧ ∀ i ∉ w, ¬cell R s n v i.val x

def Step (d l R s n : ℕ) (L : Words) (u v : Mask) :=
  Fill d l R s n u v ∧ Omit d l R s n L u v

def Valid (d l R s : ℕ) (L : Words) (p : Plan) :=
  ∀ n, Step d l R s n L (p n) (p (n+1)) ∧ Keep d l R s n L (p 0) (p n)

def region (R s : ℕ) (p : Plan) (i : ℕ) : Set (Space d) :=
  {x | ∃ n, cell R s n (p n) i x}

theorem gap_pos (s n : ℕ) : 0 < gap s n := by unfold gap rad; positivity

theorem grid_fine (d s n : ℕ) : eps d (resolution d s n) < gap s n / 2 := by
  have h : 0 < scale s n := by unfold scale; positivity
  have e : (level s n:ℝ) + 1 = scale s n := by
    exact_mod_cast (show level s n + 1 = scale s n by unfold level; omega)
  rw [eps,size,gap,rad,e,resolution]
  push_cast
  have t : (0:ℝ) < scale s n := by exact_mod_cast h
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem dense {x : Space d} (b : ‖x‖ ≤ (R:ℝ)+1) (s n : ℕ) :
    ∃ a ∈ nodes d R s n, dist x (ptAt d s n a) < gap s n / 2 := by
  let m := resolution d s n
  have h : ‖x‖ ≤ ((R+1 : ℕ):ℝ)+m := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨a,y,z⟩ := grid_pt.mp ((mesh d (R+1)).member m x)
  refine ⟨a,y,?_⟩
  change dist x (RatTest.point d m a) < _
  rw [z,dist_comm]
  exact (near _ _ _ _ h).trans_lt (grid_fine d s n)

end BallNet
end
#print axioms BallNet.grid_fine
#print axioms BallNet.dense

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}

theorem cell_open (d R s n : ℕ) (u : Mask) (i : ℕ) :
    IsOpen {x : Space d | cell R s n u i x} := by
  unfold cell
  simp only [ofPred_and,ofPred_exists]
  refine (isOpen_lt continuous_norm continuous_const).inter (isOpen_iUnion fun a => ?_)
  by_cases h : a ∈ nodes d R s n ∧ u i a = true
  · simp only [h.1,h.2,ofPred_true,univ_inter]
    exact isOpen_ball
  · simp only [not_and_or] at h
    rcases h with h|h <;> simp [h]

theorem core_closed (d R s : ℕ) (u : Mask) (i : ℕ) :
    IsClosed {x : Space d | core R s u i x} := by
  let T := {a | a ∈ nodes d R s 0 ∧ u i a = true}
  have f : T.Finite := (nodes d R s 0).finite_toSet.subset fun _ h => h.1
  have e : {x : Space d | core R s u i x} =
      ⋃ a ∈ T, closedBall (ptAt d s 0 a) (gap s 0 / 2) := by
    ext x
    simp only [T,core,mem_ofPred_eq,mem_iUnion,mem_closedBall]
    aesop
  rw [e]
  exact f.isClosed_biUnion fun _ _ => isClosed_closedBall

theorem Valid.mono (h : Valid d l R s L p) (i : Fin l) :
    Monotone (fun n => {x : Space d | cell R s n (p n) i.val x}) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  simpa only [Set.mem_ofPred_eq,midpoint_self] using (h n).1.1 i x x hx hx

theorem region_open (d R s : ℕ) (p : Plan) (i : ℕ) : IsOpen (region (d := d) R s p i) := by
  simp only [region,ofPred_exists]
  exact isOpen_iUnion fun n => cell_open d R s n _ i

theorem Valid.convex (h : Valid d l R s L p) (i : Fin l) :
    Convex ℝ (region (d := d) R s p i.val) := by
  apply by_mid (region_open ..)
  rintro x ⟨a,ha⟩ y ⟨b,hb⟩
  exact ⟨max a b + 1,(h _).1.1 i x y (h.mono i (le_max_left a b) ha)
    (h.mono i (le_max_right a b) hb)⟩

end BallNet
end
#print axioms BallNet.Valid.convex

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}

def witnesses (R s : ℕ) (p : Plan) (w : Set (Fin l)) (n : ℕ) : Set (Space d) :=
  closedBall 0 (R:ℝ) ∩ (⋂ i ∈ w, {x | core R s (p 0) i.val x}) ∩
    (⋂ i ∈ wᶜ, {x | cell R s n (p n) i.val x}ᶜ)

theorem witness_mem {x : Space d} {w : Set (Fin l)} :
    x ∈ witnesses R s p w n ↔ ‖x‖ ≤ R ∧
    (∀ i ∈ w, core R s (p 0) i.val x) ∧ ∀ i ∉ w, ¬cell R s n (p n) i.val x := by
  simp [witnesses,and_assoc]

theorem Valid.hit (h : Valid d l R s L p) {w : Set (Fin l)} (hw : w ∈ code l L) :
    ∃ x : Space d, ∀ i, i ∈ w ↔ x ∈ region R s p i.val := by
  let T := witnesses (d := d) R s p w
  have ht (n : ℕ) : T (n+1) ⊆ T n := by
    intro x hx
    obtain ⟨a,b,c⟩ := witness_mem.mp hx
    exact witness_mem.mpr ⟨a,b,fun i hi u => c i hi (h.mono i n.le_succ u)⟩
  have hn (n : ℕ) : (T n).Nonempty := by
    obtain ⟨x,hx⟩ := (h n).2 w hw
    exact ⟨x,witness_mem.mpr hx⟩
  have hc (n : ℕ) : IsClosed (T n) := by
    refine (isClosed_closedBall.inter (isClosed_biInter fun i _ =>
      core_closed d R s (p 0) i.val)).inter (isClosed_biInter fun i _ =>
        (cell_open d R s n (p n) i.val).isClosed_compl)
  have hc0 : IsCompact (T 0) :=
    (isCompact_closedBall 0 (R:ℝ)).of_isClosed_subset (hc 0) fun _ hx => hx.1.1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T ht hn hc0 hc
  have a := fun n => witness_mem.mp (mem_iInter.mp hx n)
  refine ⟨x,fun i => ⟨?_,?_⟩⟩
  · intro hi
    obtain ⟨v,hv,bv,tv⟩ := (a 0).2.1 i hi
    exact ⟨0,(a 0).1.trans_lt (lt_add_one _),v,hv,bv,by linarith [gap_pos s 0]⟩
  · rintro ⟨n,hn'⟩
    exact by_contra fun hn'' => (a n).2.2 i hn'' hn'

theorem empty (l : ℕ) (L : Words) : ∅ ∈ code l L :=
  ⟨[],by simp,by ext; simp [word]⟩

theorem Valid.only (h : Valid d l R s L p) {w : Set (Fin l)} (x : Space d)
    (hx : ∀ i, i ∈ w ↔ x ∈ region R s p i.val) : w ∈ code l L := by
  by_contra bad
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show w ≠ ∅ from fun e => bad (e.symm ▸ empty l L))
  have ev : ∀ᶠ n in atTop, ∀ i ∈ w, cell R s n (p n) i.val x := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ w
    · obtain ⟨m,b⟩ := (hx i).mp hi
      exact (eventually_ge_atTop m).mono fun _ hn _ => h.mono i hn b
    · exact Eventually.of_forall fun _ a => (hi a).elim
  obtain ⟨n,t⟩ := ev.exists
  obtain ⟨i,hi,m⟩ := (h n).1.2 w bad x (t j hj).1 t
  exact hi ((hx i).mpr ⟨_,m⟩)

theorem Valid.realizes (h : Valid d l R s L p) :
    NeuralCode.Realizes (d := d) (l,L) (fun i => region R s p i.val) :=
  ⟨fun _ => region_open ..,fun i => h.convex i,fun _ =>
    ⟨h.hit,fun ⟨x,hx⟩ => h.only x hx⟩⟩

end BallNet
end
#print axioms BallNet.Valid.realizes

