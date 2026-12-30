import OracleBarrier

/-! # Primitive recursive approximations to the least obstruction -/
open Filter RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

def first (P : ℕ → Prop) (s : ℕ) :=
  Nat.findGreatest (fun b => P b ∧ ∀ i ∈ List.range b, ¬P i) s

theorem first_eq {P : ℕ → Prop} {s j : ℕ}
    (a : j ≤ s) (b : P j) (c : ∀ i < j, ¬P i) : first P s = j := by
  apply Nat.findGreatest_eq_iff.mpr
  exact ⟨a,fun _ => ⟨b,fun _ h => c _ (List.mem_range.mp h)⟩,
    fun _ h _ t => t.2 j (List.mem_range.mpr h) b⟩

theorem first_pr {D : Type} [Primcodable D] {P : D → ℕ → Prop} {S : D → ℕ}
    (a : PrimrecPred (fun z : D × ℕ => P z.1 z.2)) (b : Primrec S) :
    Primrec fun x => first (P x) (S x) := by
  have p := Primrec.fst (α := D × ℕ) (β := ℕ)
  have k := RatTest.ball (p := fun z i => ¬P z.1 i)
    (Primrec.list_range.comp (Primrec.snd (α := D)))
    (a.not.comp ((Primrec.fst.comp p).pair .snd))
  exact Primrec.nat_findGreatest b (a.and k)

theorem first_stable {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} (a : ∃ i, P i)
    (b : ∀ i, ∀ᶠ s in atTop, Q s i ↔ P i) :
    ∀ᶠ s in atTop, first (Q s) s = Nat.find a := by
  have w : ∀ᶠ s in atTop, ∀ i ∈ List.range (Nat.find a), Q s i ↔ P i :=
    (eventually_all_finite (List.range _).finite_toSet).mpr (fun i _ => b i)
  filter_upwards [eventually_ge_atTop (Nat.find a),b (Nat.find a),w] with s t r h
  exact first_eq t (r.mpr (Nat.find_spec a))
    fun i d k => Nat.find_min a d ((h i (List.mem_range.mpr d)).mp k)

end OracleBarrier
end
#print axioms OracleBarrier.first_stable

open Filter RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

abbrev Candidate := Seq × ℕ

def TrueAt (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) (i : ℕ) :=
  let w := parseN (A := Candidate) i
  Blocks R x e u w.1 w.2

def Trial (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) (s i : ℕ) :=
  let w := parseN (A := Candidate) i
  u <+: w.1 ∧ ∀ k ∈ List.range s, ¬Hit R x e w.2 w.1 k

theorem trial_true (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) (i : ℕ) :
    ∀ᶠ s in atTop, Trial R x e u s i ↔ TrueAt R x e u i := by
  by_cases h : TrueAt R x e u i
  · exact Eventually.of_forall fun s => iff_of_true ⟨h.1,fun k _ => h.2 k⟩ h
  unfold TrueAt Blocks at h
  dsimp only at h
  by_cases p : u <+: (parseN (A := Candidate) i).1
  · have b : ¬∀ k, ¬Hit R x e (parseN (A := Candidate) i).2 (parseN (A := Candidate) i).1 k :=
      fun t => h ⟨p,t⟩
    push Not at b
    obtain ⟨k,d⟩ := b
    filter_upwards [eventually_gt_atTop k] with s t
    exact iff_of_false (fun a => a.2 k (List.mem_range.mpr t) d) h
  exact Eventually.of_forall fun s => iff_of_false (fun a => p a.1) h

def attempt (R : Query X → Prop) (x : X) (e : ℕ) (u : Seq) (s : ℕ) : Seq :=
  (parseN (A := Candidate) (first (Trial R x e u s) s)).1

theorem converges [Primcodable X] (a : PrimrecPred R) (p : ExcludesZero R x)
    (e : ℕ) (u : Seq) : ∃ v, (∃ n, Blocks R x e u v n) ∧
      ∀ᶠ s in atTop, attempt R x e u s = v := by
  obtain ⟨l,m,h⟩ := p.barrier a e u
  have z : ∃ j, TrueAt R x e u j :=
    ⟨packN (l,m),by simpa only [TrueAt,parse_pack] using h⟩
  have q := first_stable z (trial_true R x e u)
  refine ⟨_,⟨_,Nat.find_spec z⟩,?_⟩
  filter_upwards [q] with s t
  rw [attempt,t]

end OracleBarrier
end
#print axioms OracleBarrier.converges

open Filter RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

variable [Primcodable X] {D : Type} [Primcodable D]

theorem trial_pr {F : D → X} {E S I : D → ℕ} {U : D → Seq}
    (a : PrimrecPred R) (f : Primrec F) (e : Primrec E) (u : Primrec U)
    (s : Primrec S) (i : Primrec I) :
    PrimrecPred fun z => Trial R (F z) (E z) (U z) (S z) (I z) := by
  have w := (parseN_pr (A := Candidate)).comp i
  have v := Primrec.fst.comp w
  have n := Primrec.snd.comp w
  have p := Primrec.fst (α := D) (β := ℕ)
  have h := hit_pr a (f.comp p) (e.comp p) (n.comp p) (v.comp p) .snd
  exact (prefix_pr u v).and (RatTest.ball (Primrec.list_range.comp s) h.not)

theorem attempt_pr {F : D → X} {E S : D → ℕ} {U : D → Seq}
    (a : PrimrecPred R) (f : Primrec F) (e : Primrec E) (u : Primrec U)
    (s : Primrec S) :
    Primrec fun z => attempt R (F z) (E z) (U z) (S z) := by
  have p := Primrec.fst (α := D) (β := ℕ)
  have h := trial_pr a (f.comp p) (e.comp p) (u.comp p) (s.comp p) .snd
  exact Primrec.fst.comp ((parseN_pr (A := Candidate)).comp
    (first_pr (P := fun z => Trial R (F z) (E z) (U z) (S z)) h s))

end OracleBarrier
end
#print axioms OracleBarrier.attempt_pr

open Filter RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec
open scoped Classical
noncomputable section
namespace OracleBarrier
variable {X : Type} {R : Query X → Prop} {x : X} {e n : ℕ} {u v : Seq}

/-- A separate coordinate will exclude every computable oracle from a
new branch, even if the target comparison itself already fails. -/
def diagonal (e i : ℕ) : ℕ :=
  if 0 ∈ (parseN (A := Machine) e).eval i then 1 else 0

def diagonalAt (e i s : ℕ) : ℕ :=
  if Code.evaln s (parseN e) i = some 0 then 1 else 0

theorem diagonal_pr {D : Type} [Primcodable D] {E I S : D → ℕ}
    (e : Primrec E) (i : Primrec I) (s : Primrec S) :
    Primrec fun z => diagonalAt (E z) (I z) (S z) :=
  Primrec.ite (Primrec.eq.comp (Code.primrec_evaln.comp
    ((s.pair (parseN_pr.comp e)).pair i)) (.const (some 0))) (.const 1) (.const 0)

theorem diagonal_limit (e i : ℕ) : ∀ᶠ s in atTop, diagonalAt e i s = diagonal e i := by
  by_cases h : 0 ∈ (parseN (A := Machine) e).eval i
  · obtain ⟨k,t⟩ := Code.evaln_complete.mp h
    filter_upwards [eventually_ge_atTop k] with s a
    exact (if_pos (Code.evaln_mono a t)).trans (if_pos h).symm
  exact Eventually.of_forall fun _ =>
    (if_neg (fun a => h (Code.evaln_sound a))).trans (if_neg h).symm

theorem diagonal_escapes {Y : Oracle} (a : ∀ e, ∃ i, Y i = diagonal e i) :
    ¬Total zero Y := by
  intro t
  have p : TuringReducible (answer Y) (fun _ => Part.some 0) := RecursiveIn.iff_nat.mpr t
  have q : Partrec (answer Y) := RecursiveIn.partrec_of_const (s := Part.some 0) p
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp q)
  obtain ⟨i,d⟩ := a (packN c)
  rw [diagonal,parse_pack,h] at d
  simp only [answer,Part.mem_some_iff] at d
  split at d <;> omega

end OracleBarrier
end
#print axioms OracleBarrier.diagonal_escapes

