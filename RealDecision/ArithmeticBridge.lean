import WordCompiler
import DenseOrbit

/-! # A single arithmetic decision problem for both constructions -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice
open MultipleRows ExactRequest LocalReadout RationalSetup EffectiveBoard TransferCE
open scoped Classical
noncomputable section
namespace FieldProgram
open Tape.Effective

variable {α : Type} [Primcodable α]
theorem pull {P : α → Prop} (h : ComputablePred unbounded)
    (e : ∃ c : α → Code, Computable c ∧ ∀ a, P a ↔ unbounded (c a)) :
    ComputablePred P := by
  obtain ⟨c,hc,t⟩ := e
  exact (computablePred_iff_computable_decide.mpr (h.decide.comp hc)).of_eq fun a => (t a).symm

theorem cpPre {β : Type} [Primcodable β] {P : β → Prop} (hp : ComputablePred P)
    {f : α → β} (hf : Computable f) : ComputablePred (fun z => P (f z)) :=
  computablePred_iff_computable_decide.mpr (hp.decide.comp hf)

abbrev Job := ℕ × List ℕ

theorem ordinaryProgram {P : ℕ → Prop} (u : Plan P) [Fintype u.A]
    {s : Size u.k} {S : TestSet} (q : Prepared s S)
    {D : Dirs} {R : ℝ} (hd : D ∈ pts) (hr : R ∈ pts)
    (p : Hist P) (N : ℕ) (A : Ext u S → Prop) :
    ∃ c : Job → Code, Computable c ∧ ∀ z,
      parse (FullImage.B (J' u) (T' u) S) Slot (request p z.1) z.2 ∈
        ExactRequest.code u s S D R p N A z.1 ↔ unbounded (c z) := by
  have f := Primrec.fst (α := ℕ) (β := List ℕ)
  have hc : Colours (fun z : Job => (guess u p z.1).val) := fun t =>
    ((guess_pr u p t).comp ((f.comp Primrec.fst).pair Primrec.snd)).computablePred
  exact compile q hd hr ((radius_pr u p N).comp f).to_comp hc 0
    ((req_pr p).comp f).to_comp Primrec.snd (fun z => guess u p z.1) (fun _ _ _ => rfl) A

theorem ordinary (h : ComputablePred unbounded) {P : ℕ → Prop} (hp : Tape.SigmaTwo P) :
    ∃ F : ℕ → Input, Computable F ∧
      ∀ x, (P x ↔ target (F x)) ∧ ∀ d ≥ 3, P x ↔ fixed d (F x) := by
  obtain ⟨u⟩ := MultipleRows.prepare hp
  let _ := u.fin
  let _ := Fintype.ofFinite u.A
  obtain ⟨s,S,D,R,q,hd,hr,p,N,A,v,w⟩ := singleQ u
  exact ⟨_,w (pull h (ordinaryProgram u q hd hr p N A)),v⟩

def ManyTwo (Q : Input → Prop) := RatTest.LevelTwo Q ∧
  ∀ P : ℕ → Prop, Tape.SigmaTwo P → ∃ F : ℕ → Input, Computable F ∧ ∀ x, P x ↔ Q (F x)

theorem ordinaryClassification (h : ComputablePred unbounded) :
    ManyTwo target ∧ ∀ d ≥ 3, ManyTwo (fixed d) := by
  constructor
  · refine ⟨RatTest.upper_unrestricted,fun _ hp => ?_⟩
    obtain ⟨F,hF,r⟩ := ordinary h hp
    exact ⟨F,hF,fun x => (r x).1⟩
  intro d hd
  refine ⟨RatTest.upper_fixed d,fun _ hp => ?_⟩
  obtain ⟨F,hF,r⟩ := ordinary h hp
  exact ⟨F,hF,fun x => (r x).2 d hd⟩

variable (u : Kit) {s : Size u.k} {S : TestSet} {D : Dirs} {R : ℝ}

theorem sizePR (N : ℕ) : Primrec (Graft.sizeAt u N) := by
  have sq : Primrec (fun x : ℕ => (u.k 0 ^ x + 1)^2) :=
    power.comp (Primrec.nat_add.comp (power.comp (Primrec.const _) Primrec.id)
      (Primrec.const _)) (Primrec.const _)
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) sq) (Primrec.const _)))

variable [Fintype u.T]

theorem onJobs {T : Type} {v : ℕ → ℕ → T} (h : Colours v) :
    Colours (fun z : Job => v z.1) := by
  intro t
  have f := Computable.fst (α := ℕ) (β := List ℕ)
  exact cpPre (h t) ((f.comp (Computable.fst (β := ℕ))).pair Computable.snd)

theorem effectiveProgram (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (p : Graft.History u) (N : ℕ) (A : Set (FullImage.Outer u.J u.T S)) :
    ∃ c : Job → Code, Computable c ∧ ∀ z,
      parse (FullImage.B u.J u.T S) Slot z.1 z.2 ∈ Graft.code u s S D R p N A z.1 ↔
        unbounded (c z) := by
  have f := Computable.fst (α := ℕ) (β := List ℕ)
  have hc := onJobs (v := Graft.mock u p) (Graft.computable_mock u p)
  exact compile q hd hr ((sizePR u N).to_comp.comp f) hc 0 f Primrec.snd
    (fun z => Graft.sim u p z.1 (budget (Graft.sizeAt u N z.1)))
    (fun z => Graft.initial u p z.1 _) A

theorem listing (h : ComputablePred unbounded) (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) :
    listable u s S D R :=
  fun p N A => pull h (effectiveProgram u q hd hr p N A)

theorem effectiveClassification (h : ComputablePred unbounded)
    (ce : ∀ (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ),
      Prepared s S → D ∈ pts → R ∈ pts → enumerable u s S D R)
    (points : ∀ (s : Size u.k) (S : TestSet), Prepared s S →
      ∀ d e, ∀ v : Drawing (TransferCE.spec u s S) e (RSpace d),
        baseCE v → ∃ Q, DenseOrbit.Atlas u v Q) :
    (∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z) := by
  obtain ⟨s,S,q⟩ := RationalSetup.prepare u.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨D,R,hd,hr,ch⟩ := RationalSetup.chart (r := u.law) s S 0 u.bad
  exact DenseOrbit.conditional u q.ready q.focus ch (listing u h q hd hr)
    (ce s S D R q hd hr) (points s S q)

#print axioms ordinaryProgram
#print axioms ordinaryClassification
#print axioms effectiveProgram
#print axioms effectiveClassification
end FieldProgram
end

