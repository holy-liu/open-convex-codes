import FiniteElim
import EffectiveUpper

/-! # Fast rational names by certificate search -/
open scoped Classical
open CEBalls
noncomputable section
namespace RealDec

variable {α β I : Type} [Primcodable α] [Primcodable β]

theorem cpComp {p : β → Prop} (e : ComputablePred p) {f : α → β} (u : Computable f) :
    ComputablePred (fun a => p (f a)) :=
  computablePred_iff_computable_decide.mpr (e.decide.comp u)

theorem cpAnd {p q : α → Prop} (a : ComputablePred p) (b : ComputablePred q) :
    ComputablePred (fun z => p z ∧ q z) := by
  apply computablePred_iff_computable_decide.mpr
  apply (Primrec.and.to_comp.comp a.decide b.decide).of_eq
  intro z
  simp

theorem cpAll [Finite I] {p : I → α → Prop} (h : ∀ i, ComputablePred (p i)) :
    ComputablePred (fun a => ∀ i, p i a) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ComputablePred (fun a => ∀ i ∈ s, p i a) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have t : ComputablePred (fun _ : α => True) :=
      computablePred_iff_computable_decide.mpr (Computable.const _)
    simpa using t
  | insert i s _ ih => simpa using cpAnd (h i) ih

theorem search [Inhabited β] (p : α → β → Prop)
    (test : ComputablePred (fun z : α × β => p z.1 z.2)) (total : ∀ a, ∃ b, p a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, p a (f a) := by
  let q := fun a : α => fun n : ℕ => p a (unpack n)
  have tq : ComputablePred (fun z : α × ℕ => q z.1 z.2) :=
    cpComp test (Computable.fst.pair (unpack_pr.to_comp.comp Computable.snd))
  have e (a : α) : ∃ n, q a n := by
    obtain ⟨b,hb⟩ := total a
    exact ⟨Encodable.encode b,by simpa [q,full] using hb⟩
  exact ⟨_,unpack_pr.to_comp.comp (Computable.find (P := q) tq e),fun a => Nat.find_spec (e a)⟩

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

variable {D Ω : Type} [Primcodable D]

theorem V.rad (M : RingData D Ω) {n : α → ℕ} (p : Primrec n) :
    V M (fun a _ => CEBalls.rad (n a)) :=
  (V.one M).div ((V.nat M p).add (V.one M))

/-- Every input has the same prescribed modulus. The approximations are
uniform in the discrete input. -/
def Fast (f : α → ℝ) :=
  ∃ t : α × ℕ → RQ, Computable t ∧ ∀ a n, dist (valQ (t (a,n))) (f a) < rad n

def Binary (g : ℝ → ℝ → ℝ) :=
  ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (x y : D),
    V M (fun _ : Unit => fun w => g (M.ev w x) (M.ev w y))

abbrev Trial := RQ × RQ × ℕ × ℕ × RQ

def safe (g : ℝ → ℝ → ℝ) (z : Trial) := ∀ x y : ℝ,
  dist (valQ z.1) x < rad z.2.2.1 → dist (valQ z.2.1) y < rad z.2.2.1 →
  dist (valQ z.2.2.2.2) (g x y) < rad z.2.2.2.1

theorem safe_pr {g : ℝ → ℝ → ℝ} (h : Binary g) : PrimrecPred (safe g) := by
  have e : PrimrecPred (fun z : Trial => ∀ p : Bool → ℝ,
      dist (valQ z.1) (p false) < rad z.2.2.1 →
      dist (valQ z.2.1) (p true) < rad z.2.2.1 →
      dist (valQ z.2.2.2.2) (g (p false) (p true)) < rad z.2.2.2.1) := by
    apply finite_test
    intro D Ω inst M p
    have t := Primrec.snd (α := RQ) (β := RQ × ℕ × ℕ × RQ)
    have i := Primrec.snd.comp t
    have j := Primrec.snd.comp i
    have k := V.rad M (Primrec.fst.comp i)
    have a := (V.rat M Primrec.fst).ball (V.var M (p false)) k
    have b := (V.rat M (Primrec.fst.comp t)).ball (V.var M (p true)) k
    have u := (h M (p false) (p true)).pre (Primrec.const (α := Trial) ())
    exact a.imp (b.imp ((V.rat M (Primrec.snd.comp j)).ball u (V.rad M (Primrec.fst.comp j))))
  apply e.of_eq
  intro z
  constructor
  · intro t x y
    exact t (fun b => if b then y else x)
  exact fun t p => t _ _

namespace Fast
variable {f t : α → ℝ}

theorem pre (h : Fast f) {u : β → α} (p : Computable u) : Fast (fun a => f (u a)) := by
  obtain ⟨w,c,b⟩ := h
  exact ⟨_,c.comp ((p.comp Computable.fst).pair Computable.snd),fun _ _ => b _ _⟩

theorem congr (h : Fast f) (e : ∀ a, f a = t a) : Fast t := funext e ▸ h

theorem exactQ {r : α → RQ} (p : Computable r) : Fast (fun a => valQ (r a)) :=
  ⟨_,p.comp Computable.fst,fun a n => by simpa using rad_pos n⟩

theorem nat {n : α → ℕ} (p : Computable n) : Fast (fun a => (n a:ℝ)) :=
  (exactQ ((intCast.to_comp.comp p).pair (Computable.const 1))).congr
    (by intro; simp [valQ_eq])

theorem combine (a : Fast f) (b : Fast t) {g : ℝ → ℝ → ℝ} (op : Binary g)
    (cts : ∀ i, ContinuousAt (fun z : ℝ × ℝ => g z.1 z.2) (f i,t i)) :
    Fast (fun i => g (f i) (t i)) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  let trial := fun z : α × ℕ => fun s : ℕ × RQ =>
    safe g (u (z.1,s.1), v (z.1,s.1), s.1,z.2,s.2)
  have ok : ComputablePred (fun p : (α × ℕ) × ℕ × RQ => trial p.1 p.2) := by
    have i := Computable.fst (α := α × ℕ) (β := ℕ × RQ)
    have j := Computable.snd (α := α × ℕ) (β := ℕ × RQ)
    have m := Computable.fst.comp j
    have r := (Computable.fst.comp i).pair m
    exact cpComp (safe_pr op).computablePred ((hu.comp r).pair ((hv.comp r).pair
      (m.pair ((Computable.snd.comp i).pair (Computable.snd.comp j)))))
  have total : ∀ z, ∃ s, trial z s := by
    rintro ⟨i,n⟩
    obtain ⟨δ,d,hδ⟩ := Metric.continuousAt_iff.mp (cts i) _ (half_pos (rad_pos n))
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos d)
    change rad k < δ/2 at hk
    obtain ⟨q,hq⟩ := closeQ (g (f i) (t i)) (half_pos (rad_pos n))
    refine ⟨(k,q),?_⟩
    change safe g (u (i,k),v (i,k),k,n,q)
    intro x y ex ey
    change dist (valQ (u (i,k))) x < rad k at ex
    change dist (valQ (v (i,k))) y < rad k at ey
    have h : dist (x,y) (f i,t i) < δ := by
      rw [Prod.dist_eq,max_lt_iff]
      constructor
      · exact (dist_triangle_left _ _ (valQ (u (i,k)))).trans_lt (by linarith [eu i k])
      exact (dist_triangle_left _ _ (valQ (v (i,k)))).trans_lt (by linarith [ev i k])
    have e : dist (g x y) (g (f i) (t i)) < rad n / 2 := hδ h
    change dist (valQ q) (g x y) < rad n
    exact (dist_triangle_right _ _ (g (f i) (t i))).trans_lt (by linarith)
  obtain ⟨w,c,h⟩ := search trial ok total
  exact ⟨_,Computable.snd.comp c,fun i n => h (i,n) _ _ (eu i _) (ev i _)⟩

#print axioms combine
end Fast
end RealDec
end
