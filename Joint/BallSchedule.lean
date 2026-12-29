import BallSearch
import BallEnumeration
import IncreasingIndices
import OracleThreshold

/-! # A computable path from an oracle presentation

All positive observations are sound. On each fixed grid, the entire
finite supply of true answers is eventually available. The procedure
searches for a passing transition without testing completeness.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]
open OracleLevel
variable {Y : ℕ → ℕ}

abbrev Report := (ℕ × Ball) × Stage → Prop

def latest (r : Report) (d l R s n : ℕ) (m : Stage) : Mask :=
  fun i a => if live d l R s n i a then decide (r ((i,probe d s n a),m)) else false

def time (Y : ℕ → ℕ) (m : ℕ) := (m,PositiveInfo.initial Y m)

def Tracks (r : Report) (Y : ℕ → ℕ) (U : Fin l → Set (Space d)) : Prop :=
  ∀ x, (∀ m, r (x,time Y m) → LabelSafe U x) ∧
    (LabelSafe U x → ∀ᶠ m in atTop, r (x,time Y m))

theorem tracking (h : ∀ i, OpenIn (supply Y) (U i)) :
    ∃ r, PrimrecPred r ∧ Tracks r Y U := by
  obtain ⟨r,f,t⟩ := labels_pos h
  exact ⟨r,f,fun x => ⟨fun m => (t x).1 _ (initial_valid m),
    fun a => (fed Y).eventually ((t x).2 a)⟩⟩

variable {r : Report}

theorem latest_read {a : Vertex} (ha : a ∈ nodes d R s n) (i : Fin l) (m : Stage) :
    latest r d l R s n m i.val a = true ↔ r ((i.val,probe d s n a),m) := by
  have b : live d l R s n i.val a := ⟨i.isLt,ha⟩
  simp only [latest,if_pos b,decide_eq_true_eq]

theorem Tracks.honest (t : Tracks r Y U) (R s n m : ℕ) :
    Honest U R s n (latest r d l R s n (time Y m)) := by
  intro i a ha q
  obtain ⟨j,e,b⟩ := (t _).1 m ((latest_read ha i _).mp q)
  exact Fin.ext e ▸ b

theorem Tracks.full (t : Tracks r Y U) (R s n : ℕ) :
    ∀ᶠ m in atTop, Full U R s n (latest r d l R s n (time Y m)) := by
  unfold Full
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finite (nodes d R s n).finite_toSet).mpr
  intro a ha
  by_cases e : Safe (U i) (probe d s n a)
  · have g : LabelSafe U (i.val,probe d s n a) := ⟨i,rfl,e⟩
    exact ((t _).2 g).mono fun _ k _ => (latest_read ha i _).mpr k
  exact Eventually.of_forall fun _ b => (e b).elim

theorem latest_pr (f : PrimrecPred r) (d l R s : ℕ) {N : X → ℕ} {m : X → Stage}
    (b : Primrec N) (a : Primrec m) :
    MaskPR fun x => latest r d l R s (N x) (m x) := by
  have z := Primrec.fst (α := X) (β := ℕ × Vertex)
  have i := Primrec.fst.comp (Primrec.snd (α := X) (β := ℕ × Vertex))
  have v := Primrec.snd.comp (Primrec.snd (α := X) (β := ℕ × Vertex))
  have g := probe_pr (.const d) (.const s) (b.comp z) v
  exact Primrec.ite (live_pr (.const d) (.const l) (.const R) (.const s) (b.comp z) i v)
    (f.decide.comp ((i.pair g).pair (a.comp z))) (.const false)

end BallNet
end
#print axioms BallNet.Tracks.honest
#print axioms BallNet.Tracks.full
#print axioms BallNet.latest_pr

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]
open OracleLevel
variable {Y : ℕ → ℕ}

variable {r : Report}

def transition (r : Report) (d l R s : ℕ) (L : Words) (x : ℕ × Stage × Stage) :=
  Forward d l R s x.1 L (latest r d l R s x.1 x.2.1) (latest r d l R s (x.1+1) x.2.2)

def record (r : Report) (d l R s : ℕ) (Y e : ℕ → ℕ) : Plan :=
  fun n => latest r d l R s n (time Y (e n))

theorem transition_pr (f : PrimrecPred r) (d l R s : ℕ) (L : Words) :
    PrimrecPred (transition r d l R s L) :=
  forward_pr (.const d) (.const l) (.const R) (.const s) .fst (.const L)
    (latest_pr f d l R s .fst (Primrec.fst.comp .snd))
    (latest_pr f d l R s (Primrec.succ.comp .fst) (Primrec.snd.comp .snd))

theorem Tracks.schedule (t : Tracks r Y U) (f : PrimrecPred r) (a : Adequate U R s L) :
    ∃ e, Total Y e ∧ Pass d l R s L (record r d l R s Y e) := by
  obtain ⟨k,hk⟩ := (t.full R s 0).exists
  have b (n i : ℕ) : ∃ j : ℕ, transition r d l R s L (n,time Y i,time Y j) := by
    obtain ⟨j,m⟩ := (t.full R s (n+1)).exists
    exact ⟨j,a.1 n _ _ (t.honest R s n i) m⟩
  obtain ⟨e,c,z,g⟩ := chain (Y := Y) (transition_pr f d l R s L) b k
  refine ⟨e,c,fun n => ⟨g n,a.2 n _ _ ?_ (t.honest R s n (e n))⟩⟩
  unfold record
  rw [z]
  exact hk

theorem record_eq (r : Report) (d l R s : ℕ) (Y e : ℕ → ℕ) :
    decode d l R s (encode (record r d l R s Y e)) = record r d l R s Y e := by
  funext n i a
  simp only [decode,at_key,record,latest]
  split <;> rfl

theorem record_value (f : PrimrecPred r) (d l R s : ℕ) {e : ℕ → ℕ} (h : Total Y e) :
    Value Y (encode (record r d l R s Y e)) := by
  have t := parseN_pr (A := Register)
  have n := Primrec.fst.comp t
  have v : Value Y (fun j => (parseN (A := Register) j,time Y (e (parseN (A := Register) j).1))) :=
    (Value.of_pr t).pair ((Value.graph Y).pre (h.comp (.prim n)))
  let read := fun x : Register × Stage => latest r d l R s x.1.1 x.2 x.1.2.1 x.1.2.2
  have pr : Primrec read := by
    have u := Primrec.fst (α := Register) (β := Stage)
    exact Primrec.comp (latest_pr f d l R s (Primrec.fst.comp u) (.snd))
      (Primrec.id.pair (Primrec.snd.comp u))
  exact v.map pr

theorem record_relative (f : PrimrecPred r) (d l R s : ℕ) {e : ℕ → ℕ} (h : Total Y e) :
    TuringReducible (fun n => (encode (record r d l R s Y e) n).toNat) Y :=
  RecursiveIn.iff_nat.mpr (Value.nat.mp ((record_value f d l R s h).map InputFamily.bit_pr))

end BallNet
end
#print axioms BallNet.Tracks.schedule
#print axioms BallNet.record_relative

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]
open OracleLevel
variable {Y : ℕ → ℕ}

open NeuralCode
theorem oracle_branch (Y : ℕ → ℕ) (d l : ℕ) (L : Words) :
    WithOracle Y d (l,L) ↔ ∃ R s, ComputesBranch Y (Accept d l R s L) := by
  rw [oracle_iff]
  constructor
  · rintro ⟨V,h,o⟩
    obtain ⟨R,s,a⟩ := adequate h
    obtain ⟨r,f,t⟩ := tracking o
    obtain ⟨e,c,g⟩ := t.schedule f a
    refine ⟨R,s,_,accept_iff.mpr ?_,record_relative f d l R s c⟩
    rw [record_eq]
    exact g
  · rintro ⟨R,s,g,h,c⟩
    exact model_of_branch h ((bool_palette Y g).mpr c)

theorem effective_branch (d l : ℕ) (L : Words) :
    NeuralCode.Effective d (l,L) ↔ ∃ R s, ComputesBranch (fun _ => 0) (Accept d l R s L) := by
  rw [← zero_oracle,oracle_branch]

end BallNet
end
#print axioms BallNet.oracle_branch
#print axioms BallNet.effective_branch

