import PositiveClosure
import FastField

/-! # Uniform real names from positive information -/
open Filter RealDec CEBalls
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {A : ℕ → Prop} {f t : α → ℝ}

/-- At least one acceptable rational per precision, with an absolute
error strictly below the prescribed reciprocal. -/
def Named (A : ℕ → Prop) (f : α → ℝ) :=
  ∃ r : α × ℕ × RQ → Prop, Pos A r ∧
    (∀ x n, ∃ q, r (x,n,q)) ∧ ∀ x n q, r (x,n,q) → dist (valQ q) (f x) < rad n

namespace Named

theorem pre (h : Named A f) {u : β → α} (k : Primrec u) : Named A (fun j => f (u j)) := by
  obtain ⟨r,v,e,s⟩ := h
  exact ⟨_,v.pre ((k.comp Primrec.fst).pair Primrec.snd),fun i n => e (u i) n,
    fun i n q => s (u i) n q⟩

theorem congr (h : Named A f) (e : ∀ x, f x = t x) : Named A t := funext e ▸ h

theorem fast (h : Fast f) : Named A f := by
  obtain ⟨r,u,v⟩ := h
  let b := fun z : α × ℕ × RQ => r (z.1,z.2.1) = z.2.2
  have c : ComputablePred b := cpComp Primrec.eq.computablePred
    ((u.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))).pair
      (Computable.snd.comp Computable.snd))
  refine ⟨b,Pos.of_computable c,fun x n => ⟨r (x,n),rfl⟩,fun x n q w => ?_⟩
  exact (show r (x,n) = q from w) ▸ v x n

theorem nat {n : α → ℕ} (h : Primrec n) : Named A (fun j => (n j:ℝ)) :=
  fast (Fast.nat h.to_comp)

abbrev Mix (α : Type) := (α × ℕ × RQ) × ℕ × RQ × RQ

theorem combine (a : Named A f) (b : Named A t) {g : ℝ → ℝ → ℝ} (op : Binary g)
    (cts : ∀ i, ContinuousAt (fun z : ℝ × ℝ => g z.1 z.2) (f i,t i)) :
    Named A (fun i => g (f i) (t i)) := by
  obtain ⟨u,hu,tu,eu⟩ := a
  obtain ⟨v,hv,tv,ev⟩ := b
  let y := fun z : Mix α => u (z.1.1,z.2.1,z.2.2.1) ∧ v (z.1.1,z.2.1,z.2.2.2) ∧
    safe g (z.2.2.1,z.2.2.2,z.2.1,z.1.2)
  have h : Pos A y := by
    have i := Primrec.fst (α := α × ℕ × RQ) (β := ℕ × RQ × RQ)
    have j := Primrec.snd (α := α × ℕ × RQ) (β := ℕ × RQ × RQ)
    have m := Primrec.fst.comp j
    have c := Primrec.fst.comp (Primrec.snd.comp j)
    have d := Primrec.snd.comp (Primrec.snd.comp j)
    exact (hu.pre ((Primrec.fst.comp i).pair (m.pair c))).and
      ((hv.pre ((Primrec.fst.comp i).pair (m.pair d))).and
        (Pos.prim ((safe_pr op).comp (c.pair (d.pair (m.pair (Primrec.snd.comp i)))))))
  refine ⟨_,h.ex,?_,?_⟩
  · intro i n
    obtain ⟨δ,d,hδ⟩ := Metric.continuousAt_iff.mp (cts i) _ (half_pos (rad_pos n))
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos d)
    change rad k < δ/2 at hk
    obtain ⟨q,hq⟩ := closeQ (g (f i) (t i)) (half_pos (rad_pos n))
    obtain ⟨r,hr⟩ := tu i k
    obtain ⟨s,hs⟩ := tv i k
    refine ⟨q,(k,r,s),hr,hs,?_⟩
    change safe g (r,s,k,n,q)
    intro x z ex ez
    change dist (valQ r) x < rad k at ex
    change dist (valQ s) z < rad k at ez
    have l : dist (x,z) (f i,t i) < δ := by
      rw [Prod.dist_eq,max_lt_iff]
      constructor
      · exact (dist_triangle_left _ _ (valQ r)).trans_lt (by linarith [eu i k r hr])
      exact (dist_triangle_left _ _ (valQ s)).trans_lt (by linarith [ev i k s hs])
    have e : dist (g x z) (g (f i) (t i)) < rad n / 2 := hδ l
    change dist (valQ q) (g x z) < rad n
    exact (dist_triangle_right _ _ (g (f i) (t i))).trans_lt (by linarith)
  rintro x n q ⟨⟨k,r,s⟩,a,b,h⟩
  exact h _ _ (eu x k r a) (ev x k s b)

#print axioms combine
end Named
end PositiveInfo
end
