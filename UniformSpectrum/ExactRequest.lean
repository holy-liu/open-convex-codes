import FullImage

/-! # A single exact output list and its remaining decision test -/
open Filter GridCode GridCode.Board GridCode.Pen LocalReadout Set
open scoped Classical
noncomputable section
namespace ExactRequest
open FullImage MultipleRows

theorem filterComp {L : ℕ → Board.Lists} (l : Computable L)
    {p : ℕ × List ℕ → Prop} (h : ComputablePred p) :
    Computable fun e => (L e).filter fun z => decide (p (e,z)) := by
  let step := fun e (a : ℕ × Board.Lists) =>
    let z := (L e)[a.1]?.getD []
    bif decide (p (e,z)) then a.2 ++ [z] else a.2
  have cs : Computable₂ step := by
    have f := Computable.fst (α := ℕ) (β := ℕ × Board.Lists)
    have s := Computable.snd (α := ℕ) (β := ℕ × Board.Lists)
    have a := Computable.snd.comp s
    have z := Primrec.option_getD.to_comp.comp
      (Primrec.list_getElem?.to_comp.comp (l.comp f) (Computable.fst.comp s))
      (Computable.const [])
    apply Computable₂.mk
    exact Computable.cond (h.decide.comp (f.pair z))
      (Primrec.list_append.to_comp.comp a (Primrec.list_cons.to_comp.comp z (Computable.const []))) a
  apply (Computable.nat_rec (Primrec.list_length.to_comp.comp l) (Computable.const []) cs).of_eq
  intro e
  suffices ∀ n ≤ (L e).length, Nat.rec ([] : Board.Lists) (fun i acc => step e (i,acc)) n =
      ((L e).take n).filter (fun z => decide (p (e,z))) by
    simpa only [List.take_length] using this (L e).length le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem hn,List.filter_append]
    simp only [ih (by omega),step,List.getElem?_eq_getElem hn,Option.getD_some]
    by_cases hp : p (e,(L e)[n]) <;> simp [hp]

variable {B H : Type} [Fintype B] [Fintype H]
abbrev Both (B H : Type) (e : ℕ) := Word B × (Fin (e+1) → Word H)
def parse (B H : Type) [Fintype B] [Fintype H] (e : ℕ) (l : List ℕ) : Both B H e :=
  (baseList B l,fun j => unitList B H j.val l)

def serial {e : ℕ} (C : Set (Both B H e)) : Board.Lists :=
  (List.range (width B H e)).sublists'.filter fun l => decide (parse B H e l ∈ C)

theorem comp {j : ℕ → ℕ} (hj : Computable j) {C : ∀ x, Set (Both B H (j x))}
    (h : ComputablePred (fun p : ℕ × List ℕ => parse B H (j p.1) p.2 ∈ C p.1)) :
    Computable (fun x => serial (C x)) :=
  filterComp ((Check.subs.comp (RatTest.rangeP (Check.width_pr B H))).to_comp.comp hj) h

variable {e : ℕ} {A : Template B H}

theorem rep (z : Both B H e) :
    ∃ l ∈ (List.range (width B H e)).sublists', parse B H e l = z := by
  let f := unpack e z.1 z.2
  let l := (List.range (width B H e)).filter fun j => decide (∃ i, i.val = j ∧ f i)
  have h (j : Fin (width B H e)) : f j ↔ j.val ∈ l := by
    simp [l,j.isLt,← Fin.ext_iff]
  have a := read_back z.1 z.2 h
  exact ⟨l,List.mem_sublists'.mpr List.filter_sublist,Prod.ext a.1.symm a.2.symm⟩

theorem agrees (z : Both B H e) {l : List ℕ} (eq : parse B H e l = z)
    (j : Fin (width B H e)) : unpack e z.1 z.2 j ↔ j.val ∈ l := by
  subst z
  obtain ⟨b,rfl⟩ := (ord B H e).surjective j
  rw [unpack,Equiv.symm_apply_apply]
  cases b <;> rfl

theorem positive (u : Drawing A e Slice.Tri) {C : Set (Both B H e)}
    (eq : range (fun x => (u.b x,u.g x)) = C) :
    A.Valid e (serial C) ∧ ∀ d ≥ 3, fixed d (width B H e,serial C) := by
  subst C
  let L := serial (range (fun x => (u.b x,u.g x)))
  have fwd (x) : ∃ l ∈ ([] :: L), parse B H e l = (u.b x,u.g x) := by
    obtain ⟨l,h,eq⟩ := rep (u.b x,u.g x)
    exact ⟨l,List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨h,decide_eq_true ⟨x,eq.symm⟩⟩),eq⟩
  have rev (l) (h : l ∈ [] :: L) : ∃ x, (u.b x,u.g x) = parse B H e l := by
    rcases List.mem_cons.mp h with rfl|m
    · obtain ⟨x,hx,gx⟩ := u.outside
      refine ⟨x,?_⟩
      rw [hx,gx]
      apply Prod.ext
      · funext z; simp [parse,baseList,blank]
      funext j z; simp [parse,unitList,blank]
    exact of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l h
    obtain ⟨x,hx⟩ := rev l h
    change A.Legal e (parse B H e l).1 (parse B H e l).2
    rw [← hx]
    exact u.legal x
  · suffices {b | ∃ l ∈ ([] :: L), baseList B l = b} = range u.b from this.symm ▸ u.all
    ext b
    constructor
    · rintro ⟨l,h,rfl⟩
      obtain ⟨x,g⟩ := rev _ h
      exact ⟨x,congrArg Prod.fst g⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨l,h,g⟩ := fwd x
      exact ⟨l,h,congrArg Prod.fst g⟩
  intro d hd
  apply list_fixed (fun x => unpack e (u.b x) (u.g x)) _ _ hd
  · intro t
    unfold unpack
    rcases (ord B H e).symm t with a|⟨j,a⟩
    · exact u.reg a
    exact u.reg' j a
  constructor
  · intro x
    obtain ⟨l,h,g⟩ := fwd x
    exact ⟨l,h,agrees _ g⟩
  intro l h
  obtain ⟨x,g⟩ := rev l h
  exact ⟨x,agrees _ g.symm⟩

theorem reject : ∃ p, ¬target p := by
  by_contra! h
  apply Tape.not_enumerable
  have a : ComputablePred (fun _ : ℕ × Board.Lists => True) :=
    computablePred_iff_computable_decide.mpr (Computable.const true)
  exact (a.of_eq fun p => iff_of_true trivial (h p)).to_re

def emit (A : Template B H) (e : ℕ) (C : Set (Both B H e)) :=
  if A.Valid e (serial C) then (width B H e,serial C) else reject.choose

theorem machine {j : ℕ → ℕ} (hj : Computable j) {C : ∀ x, Set (Both B H (j x))}
    (h : ComputablePred (fun p : ℕ × List ℕ => parse B H (j p.1) p.2 ∈ C p.1)) :
    Computable (fun x => emit A (j x) (C x)) := by
  have l := comp hj h
  have v := (Check.valid A).decide.to_comp.comp (hj.pair l)
  apply (Computable.cond v (((Check.width_pr B H).to_comp.comp hj).pair l)
    (Computable.const reject.choose)).of_eq
  intro x
  by_cases q : A.Valid (j x) (serial (C x)) <;> simp [emit,q]

theorem dichotomy (P : ℕ → Prop) (j : ℕ → ℕ) (C : ∀ x, Set (Both B H (j x)))
    (yes : ∀ x, P x → ∃ u : Drawing A (j x) Slice.Tri,
      range (fun y => (u.b y,u.g y)) = C x)
    (no : ∀ x, compliant A (j x) → P x) (x : ℕ) :
    (P x ↔ target (emit A (j x) (C x))) ∧
      (∀ d ≥ 3, P x ↔ fixed d (emit A (j x) (C x))) := by
  have a (h : P x) (d : ℕ) (hd : 3 ≤ d) : fixed d (emit A (j x) (C x)) := by
    obtain ⟨u,hu⟩ := yes x h
    obtain ⟨v,t⟩ := positive u hu
    rw [emit,if_pos v]
    exact t d hd
  have b (h : target (emit A (j x) (C x))) : P x := by
    unfold emit at h
    split at h
    · next v => exact no x ⟨_,v,h⟩
    exact (reject.choose_spec h).elim
  exact ⟨⟨fun h => ⟨3,a h 3 le_rfl⟩,b⟩,fun d hd => ⟨fun h => a h d hd,fun h => b ⟨d,h⟩⟩⟩

open GridCode.Tape GridCode.Tape.Effective
variable {P : ℕ → Prop} (u : Plan P) (s : Size u.k) (S : TestSet)

def radius (p : Hist P) (N x : ℕ) := N + CrossReadout.span (u.k 0) (request p x)

theorem radius_pr (p : Hist P) (N : ℕ) : Primrec (radius u p N) := by
  have sq : Primrec (fun x => (u.k 0 ^ request p x + 1)^2) :=
    power.comp (Primrec.nat_add.comp (power.comp (Primrec.const _) (req_pr p))
      (Primrec.const _)) (Primrec.const _)
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) sq) (Primrec.const _)))

def guess (p : Hist P) (x : ℕ) := u.runs (request p x :: p.rows)

theorem guess_pr (p : Hist P) (c : u.A × Prop) :
    PrimrecPred fun z : ℕ × ℕ => (guess u p z.1).val z.2 = c :=
  u.colours (Primrec.list_cons.comp ((req_pr p).comp Primrec.fst)
    (Primrec.const _)) Primrec.snd c

abbrev J' := Fin (u.d+1+1)
abbrev T' := u.A × Prop
abbrev Ext := Outer (J' u) (T' u) S

def code (D : Slice.Dirs) (R : ℝ) (p : Hist P) (N : ℕ) (A : Ext u S → Prop) (x : ℕ) :=
  candidate s S 0 (Slice.clip D R) A (request p x) (radius u p N x) (guess u p x)

theorem confirmed :
    ∃ D R p N A, ∀ x, P x → ∃ b : Drawing (u.fixedSpec s S) (request p x) Slice.Tri,
      range (fun y => (b.b y,b.g y)) = code u s S D R p N A x := by
  let a := fun h : Hist P => u.runs h.rows
  have lock : ∀ h n, ∃ q, h ≤ q ∧ ∀ l, q ≤ l → ∀ m ≤ n, (a l).val m = (a h).val m := by
    intro h n
    let q : Hist P := ⟨max h.cut n,h.rows,h.valid⟩
    exact ⟨q,⟨le_max_left _ _,fun _ _ => Iff.rfl⟩,fun l hl =>
      u.initial (fun z hz => (hl.2 z (hz.trans (le_max_right _ _))).symm)⟩
  obtain ⟨D,R,p,N,A,t⟩ := prescribed s S 0 (fun j => (prime j.val).one_le) u.mark a lock u.quiet
  refine ⟨D,R,p,N,A,fun x hx => ?_⟩
  let j := request p x
  let n := radius u p N x
  obtain ⟨q,pq,big,rows⟩ := MultipleRows.extend p x (max (budget n) j) hx
  have ok (v : Hist P) (hv : q ≤ v) : u.law.goal ((a v).val (u.k 0 ^ j)) ∧
      ∀ m ≤ budget n, (a v).val m = (guess u p x).val m := by
    constructor
    · refine ⟨j,(hv.2 j ((le_max_right _ _).trans big)).mp ?_,0,?_⟩
      · simp [rows,j]
      simp [Row.pos,Plan.k,Tape.scale]
    apply u.initial
    intro z hz
    rw [← hv.2 z ((hz.trans (le_max_left _ _)).trans big),rows]
  obtain ⟨_,_,b,_,hb⟩ := t j n (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    (guess u p x) ⟨q,pq,ok⟩
  exact ⟨b,hb⟩

variable [Fintype u.A]

/-- One prescribed list, uniformly for all target dimensions. Only membership
in the specified geometric candidate is still needed for computability. -/
theorem single (hr : Ready s S) (ha : Anchors S s.m s.n) :
    ∃ D R p N A, let C := code u s S D R p N A
    let F := fun x => emit (u.fixedSpec s S) (request p x) (C x)
    (∀ x, (P x ↔ target (F x)) ∧ ∀ d ≥ 3, P x ↔ fixed d (F x)) ∧
    (ComputablePred (fun z : ℕ × List ℕ =>
      parse (FullImage.B (J' u) (T' u) S) Slot (request p z.1) z.2 ∈ C z.1) →
        Computable F) := by
  obtain ⟨D,R,p,N,A,yes⟩ := confirmed u s S
  refine ⟨D,R,p,N,A,?_,fun h => machine (req_pr p).to_comp h⟩
  apply dichotomy P _ _ yes
  intro x h
  simpa [request] using (u.models s S hr ha (request p x)).2.mpr h

#print axioms machine
#print axioms radius_pr
#print axioms guess_pr
#print axioms single
end ExactRequest
end

