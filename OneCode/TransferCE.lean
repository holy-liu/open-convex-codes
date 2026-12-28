import Graft
import ExactRequest
import OrbitRead

/-! # Conditional many-one classification with explicit geometric obligations -/
open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead Set
open QuantCover.Lattice ExactRequest
open scoped Classical
noncomputable section
namespace TransferCE

variable {d e : ℕ} {B H : Type} [Fintype B] [Fintype H] {A : Template B H}
abbrev RSpace := QuantCover.Lattice.Space

def baseCE (b : Drawing A e (RSpace d)) : Prop :=
  ∀ z, ∃ c l, ∀ x, b.b x z ↔ x ∈ CEBalls.region c d l

theorem decode {L : Board.Lists} (v : A.Valid e L)
    (ce : CEBalls.effective d (width B H e,L)) :
    ∃ b : Drawing A e (RSpace d), baseCE b := by
  obtain ⟨c,cv,eq⟩ := ce
  let g := fun (x : RSpace d) (i : Fin (width B H e)) => x ∈ CEBalls.region c d i.val
  have m : ListsMatch g L := by
    constructor
    · intro x
      obtain ⟨l,hl,h⟩ := (eq {i | g x i}).mpr ⟨x,fun _ => Iff.rfl⟩
      exact ⟨l,hl,fun i => (Set.ext_iff.mp h i).symm⟩
    intro l hl
    obtain ⟨x,h⟩ := (eq (RatTest.word _ l)).mp ⟨l,hl,rfl⟩
    exact ⟨x,fun i => (h i).symm⟩
  obtain ⟨b,hb⟩ := recoverDrawing v g (fun i => ⟨CEBalls.opened _ _ _,cv i⟩) m
  exact ⟨b,fun z => ⟨c,_,fun x => Iff.of_eq (hb x z)⟩⟩

def named (d e : ℕ) (g : Slice.Tri → Both B H e) :=
  ∃ (π : RSpace d →ₗ[ℝ] Slice.Tri) (_ : Function.Surjective π) (c : Nat.Partrec.Code),
    ∀ (x : RSpace d) (i : Fin (width B H e)),
      unpack e (g (π x)).1 (g (π x)).2 i ↔ x ∈ CEBalls.region c d i.val

theorem encode {C : Set (Both B H e)} (b : Drawing A e Slice.Tri)
    (eq : range (fun x => (b.b x,b.g x)) = C)
    (h : named d e (fun x => (b.b x,b.g x))) :
    CEBalls.effective d (emit A e C) := by
  rw [emit,if_pos (positive b eq).1]
  obtain ⟨π,onto,c,hc⟩ := h
  refine ⟨c,?_,?_⟩
  · intro i
    have reg : Region (fun y => unpack e (b.b y) (b.g y) i) := by
      unfold unpack
      rcases (ord B H e).symm i with t|⟨j,t⟩
      · exact b.reg t
      exact b.reg' j t
    have z : CEBalls.region c d i.val = π ⁻¹' {y | unpack e (b.b y) (b.g y) i} :=
      Set.ext fun x => (hc x i).symm
    rw [z]
    exact reg.2.linear_preimage π
  intro w
  constructor
  · rintro ⟨l,hl,rfl⟩
    have a : parse B H e l ∈ C := by
      rcases List.mem_cons.mp hl with rfl|m
      · rw [← eq]
        obtain ⟨x,hx,gx⟩ := b.outside
        refine ⟨x,?_⟩
        change (b.b x,b.g x) = _
        rw [hx,gx]
        apply Prod.ext
        · funext z; simp [parse,baseList,blank]
        funext j z; simp [parse,unitList,blank]
      exact of_decide_eq_true (List.mem_filter.mp m).2
    rw [← eq] at a
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,rfl⟩ := onto x
    exact ⟨y,fun i => (agrees _ hx.symm i).symm.trans (hc y i)⟩
  rintro ⟨x,hx⟩
  obtain ⟨l,m,t⟩ := rep (b.b (π x),b.g (π x))
  have hmem : parse B H e l ∈ C := by rw [← eq]; exact ⟨π x,t.symm⟩
  exact ⟨l,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,decide_eq_true hmem⟩),
    Set.ext fun i => (agrees _ t i).symm.trans ((hc x i).trans (hx i).symm)⟩

variable (u : Kit) [Fintype u.T] (s : Size u.k) (S : TestSet)

def spec := tailSpec s S u.law 0 u.bad
def canRead (b : Drawing (spec u s S) e (RSpace d)) :=
  ∃ w : World s S u.law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
    ∀ t, computablePoints (fun j => Drawing.down (w.a.X (Kit.index e j t)))

def calibrated :=
  ∀ d e, ∀ b : Drawing (spec u s S) e (RSpace d), baseCE b → canRead u s S b

theorem no (h : calibrated u s S)
    (C : Set (FullImage.Joint u.J u.T S e))
    (ce : CEBalls.effective d (emit (spec u s S) e C)) :
    BinaryExtension.solvable (program e) := by
  unfold emit at ce
  split at ce
  · next v =>
    obtain ⟨b,hb⟩ := decode v ce
    obtain ⟨w,center,eff⟩ := h d e b hb
    exact recovery u b w center (fun t => hb (some (.inr (color t,.base)))) eff
  have a : Board.fixed d reject.choose := CEBalls.forget ce
  exact (reject.choose_spec ⟨d,a⟩).elim

open FullImage Slice LocalReadout
def Chart {J T : Type} {k : J → ℕ} (r : Rules J T)
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) (D : Dirs) (R : ℝ) :=
  ∀ e (a : Run k r) (N : ℕ),
    r.goal (a.val (k i ^ e)) → (∀ n ≥ N, ¬bad (a.val n)) →
    ∃ b : Drawing (tailSpec s S r i bad) e Slice.Tri,
      b.b = raised s S a N ∘ clip D R ∧ b.g = slots s i (clip D R) e

def listable (D : Dirs) (R : ℝ) :=
  ∀ (p : Graft.History u) N A,
    ComputablePred (fun z : ℕ × List ℕ =>
      parse (FullImage.B u.J u.T S) Slot z.1 z.2 ∈ Graft.code u s S D R p N A z.1)

def enumerable (D : Dirs) (R : ℝ) :=
  ∀ d ≥ 3, ∀ e (v : Graft.History u) t,
    named d e (whole s S 0 (clip D R) e v.a t)

def Many (Q : (ℕ × Board.Lists) → Prop) := CEBalls.SigmaThree Q ∧
  ∀ P : ℕ → Prop, CEBalls.SigmaThree P →
    ∃ F, Computable F ∧ ∀ x, P x ↔ Q (F x)

theorem reduce {D : Dirs} {R : ℝ} (chart : Chart u.law s S 0 u.bad D R)
    (lists : listable u s S D R) (ce : enumerable u s S D R) (read : calibrated u s S)
    {P : ℕ → Prop} (hp : CEBalls.SigmaThree P) :
    ∃ F, Computable F ∧ ∀ x, (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧
      ((∃ d, CEBalls.effective d (F x)) → P x) := by
  have sc := fun i : u.J => (Tape.prime i.val).one_le
  obtain ⟨p,N,A,pick⟩ := FullImage.select s S 0 (clip D R) sc
    (Graft.History.a (u := u)) (Graft.lock u)
  obtain ⟨f,hf,e⟩ := BinaryExtension.hard hp
  let j := fun x => Graft.pad p.cut (f x)
  have cj : Computable j := (Graft.pad_pr _).to_comp.comp hf
  have solve (x) : P x ↔ BinaryExtension.solvable (program (j x)) :=
    (e x).trans (Graft.same _ _).symm
  let C := Graft.code u s S D R p N A
  let F := fun x => emit (spec u s S) (j x) (C (j x))
  have cm : Computable (fun z => emit (spec u s S) z (C z)) :=
    machine (j := id) (C := C) Computable.id (lists p N A)
  refine ⟨F,cm.comp cj,fun x => ⟨?_,?_⟩⟩
  · intro hx d hd
    let n := Graft.sizeAt u N (j x)
    obtain ⟨q,pq,g⟩ := Graft.extend u p (j x) (budget n) (Graft.large _ _) ((solve x).mp hx)
    obtain ⟨v,hv,out⟩ := pick q pq n (Nat.le_add_right _ _)
    obtain ⟨goal,eq⟩ := g v hv
    have bn : CrossReadout.span (u.k 0) (j x) ≤ n := Nat.le_add_left _ _
    have ev := realize s S 0 (clip D R) sc bn eq out
    obtain ⟨M,hM⟩ := eventually_atTop.mp v.calm
    obtain ⟨t,ht,mt⟩ := (ev.and (eventually_ge_atTop M)).exists
    obtain ⟨b,hb,hg⟩ := chart _ v.a t goal (fun m l => hM m (mt.trans l))
    have z : (fun y => (b.b y,b.g y)) = whole s S 0 (clip D R) (j x) v.a t := by
      rw [hb,hg]; rfl
    exact encode b (by rw [z]; exact ht) (by rw [z]; exact ce d hd _ v t)
  rintro ⟨d,h⟩
  exact (solve x).mpr (no u s S read (C (j x)) h)

theorem classification {D : Dirs} {R : ℝ} (chart : Chart u.law s S 0 u.bad D R)
    (lists : listable u s S D R) (ce : enumerable u s S D R) (read : calibrated u s S) :
    (∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z) := by
  constructor
  · intro d hd
    refine ⟨CEBalls.fixed d,fun P hp => ?_⟩
    obtain ⟨F,hF,a⟩ := reduce u s S chart lists ce read hp
    exact ⟨F,hF,fun x => ⟨fun h => (a x).1 h d hd,fun h => (a x).2 ⟨d,h⟩⟩⟩
  refine ⟨CEBalls.unrestricted,fun P hp => ?_⟩
  obtain ⟨F,hF,a⟩ := reduce u s S chart lists ce read hp
  exact ⟨F,hF,fun x => ⟨fun h => ⟨3,(a x).1 h 3 le_rfl⟩,(a x).2⟩⟩

#print axioms decode
#print axioms encode
#print axioms classification
end TransferCE
end

