import FastNames

/-! # Diagonalization with a lower-level promise

The universal predicate sends its entire input to its indexed program.
This gives self-reference by pairing, without a separate fixed point
theorem. -/
open scoped Classical
open GridCode GridCode.Board RealDec Nat.Partrec
noncomputable section
namespace ConvexRecognition

variable {α β : Type} [Primcodable α] [Primcodable β]

def Two (P : α → Prop) : Prop := ∃ R : (α × ℕ) × ℕ → Prop,
  ComputablePred R ∧ ∀ x, P x ↔ ∃ a, ∀ b, R ((x,a),b)

def Three (P : α → Prop) : Prop := ∃ R : ((α × ℕ) × ℕ) × ℕ → Prop,
  ComputablePred R ∧ ∀ x, P x ↔ ∃ a, ∀ b, ∃ t, R (((x,a),b),t)

theorem semi {p : α × ℕ → Prop} (h : ComputablePred p) :
    REPred (fun x => ∃ n, p (x,n)) := by
  have u : Partrec₂ (fun x n => Part.some (decide (p (x,n)))) := h.decide.to₂
  apply (Partrec.rfind u).dom_re.of_eq
  intro x
  apply Nat.rfind_dom.trans
  constructor
  · rintro ⟨n,e,_⟩
    exact ⟨n,of_decide_eq_true (Part.mem_some_iff.mp e).symm⟩
  rintro ⟨n,e⟩
  exact ⟨n,Part.mem_some_iff.mpr (decide_eq_true e).symm,fun _ => trivial⟩

theorem normal {P : α → Prop} : Three P ↔ CEBalls.SigmaThree P := by
  constructor
  · rintro ⟨R,r,h⟩
    obtain ⟨q,t,e⟩ := GridCode.Board.Check.approx (semi r)
    refine ⟨fun z => q z.1 z.2,t,?_⟩
    intro x
    apply (h x).trans
    exact exists_congr fun a => forall_congr' fun b => e ((x,a),b)
  rintro ⟨R,r,h⟩
  exact ⟨R,r.computablePred,h⟩

theorem Two.pre {P : α → Prop} (h : Two P) {f : β → α} (c : Computable f) :
    Two (fun z => P (f z)) := by
  obtain ⟨R,r,t⟩ := h
  have x := Computable.fst (α := β × ℕ) (β := ℕ)
  exact ⟨_,cpComp r (((c.comp (Computable.fst.comp x)).pair
    (Computable.snd.comp x)).pair Computable.snd),fun _ => t _⟩

theorem Three.pre {P : α → Prop} (h : Three P) {f : β → α} (c : Computable f) :
    Three (fun z => P (f z)) := by
  obtain ⟨R,r,t⟩ := h
  have x := Computable.fst (α := (β × ℕ) × ℕ) (β := ℕ)
  have y := Computable.fst.comp x
  exact ⟨_,cpComp r ((((c.comp (Computable.fst.comp y)).pair
    (Computable.snd.comp y)).pair (Computable.snd.comp x)).pair Computable.snd),fun _ => t _⟩

theorem Three.or_compl {P H : α → Prop} (h : Three P) (k : Two H) :
    Three (fun x => P x ∨ ¬H x) := by
  obtain ⟨R,r,t⟩ := h
  obtain ⟨S,s,u⟩ := k
  let f := fun z : ((α × ℕ) × ℕ) × ℕ =>
    if z.1.1.2 = 0 then ¬S ((z.1.1.1,z.1.2),z.2)
    else R (((z.1.1.1,z.1.1.2-1),z.1.2),z.2)
  have a := Computable.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  have b := Computable.fst.comp a
  have x := Computable.fst.comp b
  have i := Computable.snd.comp b
  have j := Computable.snd.comp a
  have test := (Primrec.eq.decide.to_comp.comp i (Computable.const 0))
  have left := (cpComp s ((x.pair j).pair Computable.snd)).not
  have right := cpComp r (((x.pair
    (Primrec.nat_sub.to_comp.comp i (Computable.const 1))).pair j).pair Computable.snd)
  have comp : ComputablePred f := by
    apply computablePred_iff_computable_decide.mpr
    apply (Computable.cond test left.decide right.decide).of_eq
    intro z
    unfold f
    by_cases g : z.1.1.2 = 0 <;> simp [g]
  refine ⟨f,comp,?_⟩
  intro x
  dsimp only
  rw [t,u]
  constructor
  · rintro (⟨a,h⟩|e)
    · exact ⟨a+1,by simpa [f] using h⟩
    push Not at e
    exact ⟨0,by simpa [f] using e⟩
  rintro ⟨_|a,h⟩
  · right
    push Not
    simpa [f] using h
  exact Or.inl ⟨a,by simpa [f] using h⟩

def mach (i : ℕ) := CEBalls.unpack i (α := Nat.Partrec.Code)

def universal (z : ℕ) := ∃ a : ℕ, ∀ b : ℕ,
  ((mach z.unpair.1).eval (Encodable.encode ((z,a),b))).Dom

theorem universal_three : CEBalls.SigmaThree universal := by
  let v := fun s : (ℕ × ℕ) × ℕ => mach s.1.1.unpair.1
  have pv : Primrec v := CEBalls.unpack_pr.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
  have h : REPred (fun s : (ℕ × ℕ) × ℕ => ((v s).eval (Encodable.encode s)).Dom) :=
    (Code.eval_part.comp pv.to_comp Primrec.encode.to_comp).dom_re
  obtain ⟨r,c,e⟩ := GridCode.Board.Check.approx h
  refine ⟨fun z => r z.1 z.2,c,?_⟩
  intro z
  exact exists_congr fun a => forall_congr' fun b => e ((z,a),b)

theorem machine_index {p : α → Prop} (h : REPred p) :
    ∃ i, ∀ s : α, ((mach i).eval (Encodable.encode s)).Dom ↔ p s := by
  unfold REPred Partrec at h
  obtain ⟨c,e⟩ := Code.exists_code.mp h
  refine ⟨Encodable.encode c,?_⟩
  intro s
  rw [mach,CEBalls.full,e]
  simp [Part.assert]

theorem column {P : ℕ → Prop} (h : Three P) :
    ∃ i, ∀ x, universal (Nat.pair i x) ↔ P (Nat.pair i x) := by
  obtain ⟨R,r,t⟩ := h
  obtain ⟨i,e⟩ := machine_index (semi r)
  refine ⟨i,fun x => ?_⟩
  rw [t,universal,Nat.unpair_pair]
  exact exists_congr fun a => forall_congr' fun b => e ((Nat.pair i x,a),b)

theorem slice_pr (i : ℕ) : Primrec (Nat.pair i) :=
  (show Primrec₂ Nat.pair from Primrec₂.mk Primrec.encode).comp (Primrec.const i) Primrec.id

/-- A fixed many-one reduction of the universal predicate into a set
contained in a Σ⁰₂ promise can be made to respect the promise even on
negative inputs. -/
theorem restrict {H : ℕ → Prop} (h : Two H) (yes : ∀ z, universal z → H z)
    {P : ℕ → Prop} (p : Three P) :
    ∃ i, ∀ x, H (Nat.pair i x) ∧ (universal (Nat.pair i x) ↔ P x) := by
  have u := p.pre (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨i,c⟩ := column (u.or_compl h)
  refine ⟨i,fun x => ?_⟩
  have g : universal (Nat.pair i x) ↔ P x ∨ ¬H (Nat.pair i x) := by
    simpa only [Nat.unpair_pair] using c x
  have hx : H (Nat.pair i x) := by
    by_contra bad
    exact bad (yes _ (g.mpr (.inr bad)))
  exact ⟨hx,g.trans (by simp [hx])⟩

/-- Diagonal opposition to every Σ⁰₂ matrix. -/
def diag (i : ℕ) := ∀ a : ℕ, ((mach i).eval (Encodable.encode (i,a))).Dom

theorem diag_three : Three diag := by
  have h : REPred (fun z : ℕ × ℕ => ((mach z.1).eval (Encodable.encode z)).Dom) :=
    (Code.eval_part.comp (CEBalls.unpack_pr.comp Primrec.fst).to_comp Primrec.encode.to_comp).dom_re
  obtain ⟨r,c,e⟩ := GridCode.Board.Check.approx h
  have a := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have t := (Primrec.fst.comp (Primrec.fst.comp a)).pair (Primrec.snd.comp a)
  refine ⟨_,(c.comp t Primrec.snd).computablePred,?_⟩
  intro i
  exact ⟨fun v => ⟨0,fun a => (e (i,a)).mp (v a)⟩,fun ⟨_,v⟩ a => (e (i,a)).mpr (v a)⟩

theorem diag_not_two : ¬ Two diag := by
  rintro ⟨R,c,r⟩
  obtain ⟨i,e⟩ := machine_index (semi c.not)
  have g : diag i ↔ ¬diag i := by
    conv_rhs => rw [r]
    push Not
    exact forall_congr' fun a => e (i,a)
  exact not_iff_self g.symm

#print axioms restrict
#print axioms diag_not_two
end ConvexRecognition
end
