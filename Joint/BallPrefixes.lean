import BallChecks
import BallRounds
import PathSpectrum

/-! # Finite prefix tests and infinite plans

One bit address records a level, a label and a grid point. The same
finite code works whether the path is computable or arbitrary.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}
open RealDec
variable {F : X → List Bool} {g : ℕ → Bool}

abbrev Register := ℕ × ℕ × Vertex

def key (n i : ℕ) (a : Vertex) := packN (n,i,a)
def encode (p : Plan) (k : ℕ) : Bool :=
  let z : Register := parseN k
  p z.1 z.2.1 z.2.2

theorem at_key (p : Plan) (n i : ℕ) (a : Vertex) : encode p (key n i a) = p n i a := by
  simp only [encode,key,parse_pack]

def live (d l R s n i : ℕ) (a : Vertex) : Prop := i < l ∧ a ∈ nodes d R s n

def decode (d l R s : ℕ) (g : ℕ → Bool) : Plan :=
  fun n i a => if live d l R s n i a then g (key n i a) else false

theorem at_node (g : ℕ → Bool) (i : Fin l) {a : Vertex} (ha : a ∈ nodes d R s n) :
    decode d l R s g n i.val a = g (key n i.val a) :=
  if_pos (show live d l R s n i.val a from ⟨i.isLt,ha⟩)

def Enough (d l R s n m : ℕ) :=
  ∀ i ∈ List.range l, ∀ a ∈ nodes d R s n, key n i a < m

def slice (H : List Bool) (n : ℕ) : Bool := H.getD n false

theorem Enough.agree {H : List Bool} (h : Enough d l R s n H.length)
    (t : PathCodes.Follows g H) :
    decode d l R s (slice H) n = decode d l R s g n := by
  funext i a
  unfold decode
  by_cases k : live d l R s n i a
  · rw [if_pos k,if_pos k]
    exact ((PathCodes.follows_iff g H).mp t _ (List.mem_range.mpr (h i
      (List.mem_range.mpr k.1) a k.2))).symm
  rw [if_neg k,if_neg k]

theorem eventually_enough (d l R s n : ℕ) : ∀ᶠ m in atTop, Enough d l R s n m := by
  unfold Enough
  apply (eventually_all_finite (List.range l).finite_toSet).mpr
  intro i _
  apply (eventually_all_finite (nodes d R s n).finite_toSet).mpr
  intro a _
  exact eventually_gt_atTop _

def Check (d l R s n : ℕ) (L : Words) (p : Plan) : Prop :=
  Forward d l R s n L (p n) (p (n+1)) ∧ Retain d l R s n L (p 0) (p n)

def Accept (d l R s : ℕ) (L : Words) (H : List Bool) :=
  ∀ n ∈ List.range H.length,
    Enough d l R s 0 H.length → Enough d l R s n H.length → Enough d l R s (n+1) H.length →
    Check d l R s n L (decode d l R s (slice H))

end BallNet
end
#print axioms BallNet.Enough.agree
#print axioms BallNet.eventually_enough

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}
open RealDec
variable {F : X → List Bool} {g : ℕ → Bool}

theorem initial (g : ℕ → Bool) (m : ℕ) : PathCodes.Follows g (PathCodes.initial g m) := by
  simp [PathCodes.Follows]

theorem agree {H : List Bool} (t : PathCodes.Follows g H) (a : Enough d l R s 0 H.length)
    (b : Enough d l R s n H.length) (c : Enough d l R s (n+1) H.length) :
    Check d l R s n L (decode d l R s (slice H)) ↔ Check d l R s n L (decode d l R s g) := by
  unfold Check
  rw [a.agree t,b.agree t,c.agree t]

theorem accept_iff : NeuralCode.Branch (Accept d l R s L) g ↔ Pass d l R s L (decode d l R s g) := by
  rw [← NeuralCode.branch_iff]
  constructor
  · intro h n
    obtain ⟨m,u,a,b,c⟩ := ((eventually_gt_atTop n).and ((eventually_enough d l R s 0).and
      ((eventually_enough d l R s n).and (eventually_enough d l R s (n+1))))).exists
    have t : n ∈ List.range (PathCodes.initial g m).length := by simpa using u
    have a' : Enough d l R s 0 (PathCodes.initial g m).length := by simpa using a
    have b' : Enough d l R s n (PathCodes.initial g m).length := by simpa using b
    have c' : Enough d l R s (n+1) (PathCodes.initial g m).length := by simpa using c
    exact (agree (initial g m) a' b' c').mp (h m n t a' b' c')
  · intro h m n _ a b c
    exact (agree (initial g m) a b c).mpr (h n)

theorem Adequate.binary {U : Fin l → Set (Space d)} (h : Adequate U R s L) :
    NeuralCode.Branch (Accept d l R s L) (encode (completePlan U s)) := by
  rw [accept_iff]
  have a (n) : Honest U R s n (decode d l R s (encode (completePlan U s)) n) := by
    intro i v hv
    rw [at_node _ i hv,at_key]
    exact completePlan_honest U R s n i v hv
  have b (n) : Full U R s n (decode d l R s (encode (completePlan U s)) n) := by
    intro i v hv
    rw [at_node _ i hv,at_key]
    exact completePlan_full U R s n i v hv
  exact fun n => ⟨h.1 n _ _ (a n) (b (n+1)),h.2 n _ _ (b 0) (a n)⟩

theorem ordinary_branch (d l : ℕ) (L : Words) :
    NeuralCode.Ordinary d (l,L) ↔ ∃ R s g, NeuralCode.Branch (Accept d l R s L) g := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨R,s,a⟩ := adequate h
    exact ⟨R,s,_,a.binary⟩
  · rintro ⟨R,s,g,h⟩
    exact ⟨_,(accept_iff.mp h).valid.realizes⟩

end BallNet
end
#print axioms BallNet.accept_iff
#print axioms BallNet.ordinary_branch

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}
open RealDec
variable {F : X → List Bool} {g : ℕ → Bool}

theorem live_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (i : Primrec I) (z : Primrec Z) :
    PrimrecPred fun x => live (D x) (J x) (A x) (S x) (N x) (I x) (Z x) := by
  refine (Primrec.nat_lt.comp i j).and ?_
  apply (Primrec.eq.exists_mem_list.comp (nodes_pr d r s n) z).of_eq
  simp

theorem key_pr (n : Primrec N) (i : Primrec I) (z : Primrec Z) :
    Primrec fun x => key (N x) (I x) (Z x) := Primrec.encode.comp (n.pair (i.pair z))

theorem enough_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (i : Primrec I) :
    PrimrecPred fun x => Enough (D x) (J x) (A x) (S x) (N x) (I x) := by
  unfold Enough
  refine RatTest.ball (rangeP j) ?_
  refine RatTest.ball (takeF (nodes_pr d r s n)) ?_
  exact Primrec.nat_lt.comp (key_pr (takeF (takeF n)) (takeF .snd) .snd) (takeF (takeF i))

theorem slice_pr (h : Primrec F) (n : Primrec N) :
    Primrec fun x => slice (F x) (N x) := (Primrec.list_getD false).comp h n

theorem decode_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (h : Primrec F) :
    MaskPR (fun x => decode (D x) (J x) (A x) (S x) (slice (F x)) (N x)) := by
  have q := Primrec.fst (α := X) (β := ℕ × Vertex)
  have t := Primrec.snd (α := X) (β := ℕ × Vertex)
  have i := Primrec.fst.comp t
  have z := Primrec.snd.comp t
  exact Primrec.ite (live_pr (d.comp q) (j.comp q) (r.comp q) (s.comp q) (n.comp q) i z)
    (slice_pr (h.comp q) (key_pr (n.comp q) i z)) (.const false)

theorem check_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (w : Primrec W) (h : Primrec F) :
    PrimrecPred fun x => Check (D x) (J x) (A x) (S x) (N x) (W x)
      (decode (D x) (J x) (A x) (S x) (slice (F x))) :=
  (forward_pr d j r s n w (decode_pr d j r s n h)
    (decode_pr d j r s (Primrec.succ.comp n) h)).and
  (retain_pr d j r s n w (decode_pr d j r s (.const 0) h) (decode_pr d j r s n h))

theorem accept_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (w : Primrec W) (h : Primrec F) :
    PrimrecPred fun x => Accept (D x) (J x) (A x) (S x) (W x) (F x) := by
  unfold Accept
  refine RatTest.ball (rangeP (listP h)) ?_
  have q := Primrec.fst (α := X) (β := ℕ)
  have e := fun {k} (a : Primrec k) => enough_pr (d.comp q) (j.comp q) (r.comp q) (s.comp q)
    a ((listP h).comp q)
  exact imp (e (.const 0)) (imp (e .snd) (imp (e (Primrec.succ.comp .snd))
    (check_pr (d.comp q) (j.comp q) (r.comp q) (s.comp q) .snd (w.comp q) (h.comp q))))

end BallNet
end
#print axioms BallNet.decode_pr
#print axioms BallNet.accept_pr

