import TrackedTape
import BinaryExtension

/-! # A single finite system with Sigma^0_3-complete effective runs

The three distinguished coordinates record a program index, a bit position,
and a time. The program row starts with a delay that can exceed any fixed
finite observation bound. The lane is then required to stabilize each bit.
All ordinary instances are positive.
-/

open Filter GridCode GridCode.Board GridCode.Tape GridCode.Tape.Effective Nat.Partrec
open scoped Classical
noncomputable section
namespace EffectiveBoard

def program (e : ℕ) : Code := CEBalls.unpack e

def signal (b : Bool) (v : (ℕ × ℕ) × ℕ) :=
  let z := Code.evaln v.2 (program v.1.1) v.1.2
  z.isSome = true ∧ decide (z.getD 0 = 0) = b

theorem signal_pr (b : Bool) : PrimrecPred (signal b) := by
  have f := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  have z := Code.primrec_evaln.comp ((Primrec.snd.pair
    (CEBalls.unpack_pr.comp (Primrec.fst.comp f))).pair (Primrec.snd.comp f))
  exact (Primrec.eq.comp (Primrec.option_isSome.comp z) (Primrec.const true)).and
    (Primrec.eq.comp (Primrec.eq.comp (Primrec.option_getD.comp z (Primrec.const 0))
      (Primrec.const 0)).decide (Primrec.const b))

theorem three_axes (p : (ℕ × ℕ) × ℕ → Prop) (h : PrimrecPred p) :
    Tracked (fun x => p ((x 0,x 1),x 2)) := by
  have pp : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  have a : Tracked (fun x => Nat.pair (x 0) (x 1) = x 3) := by
    apply ((GridCode.Tape.Effective.graph_pair pp).subst (show (3:ℕ) ≠ 2 by decide)).of_iff
    intro x; simp [Finsupp.update_apply]
  have d : Tracked (fun x => p ((x 3).unpair,x 2)) := by
    have t := Effective.plane (p := fun v => p (v.1.unpair,v.2))
      (h.comp ((Primrec.unpair.comp Primrec.fst).pair Primrec.snd))
    apply ((t.subst (show (3:ℕ) ≠ 0 by decide)).subst (show (2:ℕ) ≠ 1 by decide)).of_iff
    intro x; simp [Finsupp.update_apply]
  apply (a.and d).batch {3}
  · exact fastProp fun _ hu => h.comp (((hu 0).pair (hu 1)).pair (hu 2))
  intro x
  constructor
  · rintro ⟨y,hy,h1,h2⟩
    rw [← h1,Nat.unpair_pair,hy 0 (by decide),hy 1 (by decide),hy 2 (by decide)] at h2
    exact h2
  intro hx
  exact ⟨x.update 3 (Nat.pair (x 0) (x 1)),fun j hj => update_at (by simpa using hj) _ _,
    by simp [Finsupp.update_apply,hx]⟩

structure Sensor (b : Bool) where
  A : Type
  fin : Finite A
  r : Point → A
  o : A → Prop
  sm : Small r
  fast : Fast r
  exactBit : ∀ x, o (r x) ↔ signal b ((x 0,x 1),x 2)
  force : ∀ a, Copy r a → ∀ x, signal b ((x 0,x 1),x 2) → o (a x)

theorem sensors (b : Bool) : Nonempty (Sensor b) := by
  obtain ⟨A,f,r,o,s,t,h,u⟩ := three_axes _ (signal_pr b)
  exact ⟨⟨A,f,r,o,s,t,h,u⟩⟩

instance {b : Bool} (s : Sensor b) : Finite s.A := s.fin

/-- Decidable fibres, independent of the names assigned to finite colours. -/
def Effective {T : Type} (a : ℕ → T) :=
  ∀ t, ComputablePred fun n => a n = t

theorem both {p q : ℕ → Prop} (h : ComputablePred p) (g : ComputablePred q) :
    ComputablePred (fun n => p n ∧ q n) := by
  apply computablePred_iff_computable_decide.mpr
  apply (Computable.cond h.decide g.decide (Computable.const false)).of_eq
  intro n
  by_cases a : p n <;> simp [a]

theorem eitherP {p q : ℕ → Prop} (h : ComputablePred p) (g : ComputablePred q) :
    ComputablePred (fun n => p n ∨ q n) :=
  (both h.not g.not).not.of_eq (by simp [imp_iff_not_or])

theorem Effective.prod {A B : Type} {a : ℕ → A} {b : ℕ → B}
    (h : Effective a) (g : Effective b) : Effective (fun n => (a n,b n)) :=
  fun t => (both (h t.1) (g t.2)).of_eq (by simp [Prod.ext_iff])

theorem Effective.event {q : ℕ → Prop} (h : ComputablePred q) : Effective q := by
  intro t
  by_cases ht : t
  · exact h.of_eq (by simp [ht])
  exact h.not.of_eq (by simp [ht])

theorem Effective.map {A : Type} [Finite A] {a : ℕ → A} (h : Effective a) (p : A → Prop) :
    ComputablePred (fun n => p (a n)) := by
  let _ := Fintype.ofFinite A
  have ex (s : Finset A) : ComputablePred (fun n => ∃ t ∈ s, a n = t ∧ p t) := by
    induction s using Finset.induction_on with
    | empty => exact (computablePred_iff_computable_decide.mpr
        (Computable.const false) : ComputablePred (fun _ : ℕ => False)).of_eq (by simp)
    | insert t s _ ih =>
      by_cases eq : p t
      · exact (eitherP (h t) ih).of_eq (by simp; grind)
      exact ih.of_eq (by simp; grind)
  exact (ex Finset.univ).of_eq (by simp)

theorem toComp {p : ℕ → Prop} (h : PrimrecPred p) : ComputablePred p :=
  computablePred_iff_computable_decide.mpr h.decide.to_comp

def solves {J T : Type} (k : J → ℕ) (r : Rules J T) (i : J) (bad : T → Prop) (e : ℕ) :=
  ∃ a : Run k r, Effective a.val ∧ r.goal (a.val (k i ^ e)) ∧
    ∀ᶠ m in atTop, ¬bad (a.val m)

def weak {J T : Type} (k : J → ℕ) (r : Rules J T) (i : J) (bad : T → Prop) (e : ℕ) :=
  ∃ a : PartialRun k r, Effective a.val ∧ r.goal (a.val (k i ^ e)) ∧
    ∀ᶠ m in atTop, Reach k m → ¬bad (a.val m)

structure Kit where
  a : Sensor true
  b : Sensor false
  d : ℕ
  smallA : ∀ i ≥ d, ∀ x, a.r (bump i x) = a.r x
  smallB : ∀ i ≥ d, ∀ x, b.r (bump i x) = b.r x

theorem kit : Nonempty Kit := by
  obtain ⟨a⟩ := sensors true
  obtain ⟨b⟩ := sensors false
  obtain ⟨d,h⟩ := eventually_atTop.mp (a.sm.and b.sm)
  exact ⟨⟨a,b,d,fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩

namespace Kit
variable (u : Kit)

abbrev J := Fin (u.d+3)
abbrev T := u.a.A × u.b.A × Prop × Prop × Prop × Prop
abbrev k := Tape.scale (u.d+2)
def col : u.J := ⟨1,by omega⟩
def tick : u.J := ⟨2,by omega⟩

def seed (t : u.T) := t.2.2.1
def lane (t : u.T) := t.2.2.2.1
def live (t : u.T) := t.2.2.2.2.1
def bit (t : u.T) := t.2.2.2.2.2
def bad (t : u.T) := u.seed t ∧ ¬u.live t

def law : Rules u.J u.T where
  start t := t.1 = u.a.r 0 ∧ t.2.1 = u.b.r 0
  goal t := u.seed t ∧ u.lane t
  edge i t z :=
    (∃ x, t.1 = u.a.r x ∧ z.1 = u.a.r (bump i.val x)) ∧
    (∃ x, t.2.1 = u.b.r x ∧ z.2.1 = u.b.r (bump i.val x)) ∧
    (i = u.tick → u.seed t → u.seed z ∧ u.lane z) ∧
    (i = u.col → u.lane t → u.lane z ∧ (u.live t → u.live z)) ∧
    (i = u.tick → u.lane t → u.live t → u.lane z ∧ u.live z ∧ (u.bit t ↔ u.bit z)) ∧
    (u.lane t → u.live t → (u.a.o t.1 → u.bit t) ∧ (u.b.o t.2.1 → ¬u.bit t))

def rootAt (e t : ℕ) := factor 2 ^ t * factor 0 ^ e
theorem root_step (e t : ℕ) : rootAt e (t+1) = factor 2 * rootAt e t := by
  simp [rootAt,pow_succ',mul_assoc]

def cells (e D : ℕ) (g : ℕ → ℕ) (m : ℕ) : u.T :=
  let x := Tape.point m
  (u.a.r x,u.b.r x,m = rootAt e (x 2),x 0 = e,D ≤ x 2,D ≤ x 2 ∧ g (x 1) = 1)

theorem hidden {e D m : ℕ} (h : m < D) (g f : ℕ → ℕ) :
    u.cells e D g m = u.cells e D f m := by
  have hm : Tape.point m 2 ≤ m := by
    rcases eq_or_ne m 0 with rfl|ne
    · simp [point_at]
    exact (Nat.lt_pow_self (prime 2).one_lt).le.trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
        (((prime 2).pow_dvd_iff_le_factorization ne).mpr le_rfl))
  simp [cells,show ¬D ≤ Tape.point m 2 by omega]

def run (e D : ℕ) {g : ℕ → ℕ} (p : BinaryExtension.Path (program e) g) : Run u.k u.law where
  val := u.cells e D g
  init := by simp [law,cells]
  next i m hm := by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have s : Tape.point (u.k i * m) = bump i.val (Tape.point m) := point_mul _ _ hm
    refine ⟨⟨_,rfl,congrArg u.a.r s⟩,⟨_,rfl,congrArg u.b.r s⟩,?_,?_,?_,?_⟩
    · rintro rfl
      unfold tick at s
      simp only [seed,lane,cells,s,tick,here,root_step,away (by decide : (0:ℕ) ≠ 2)]
      intro h
      refine ⟨congrArg (factor 2 * ·) h,?_⟩
      have root (t : ℕ) : Tape.point (rootAt e t) 0 = e := by
        induction t with
        | zero => simp [rootAt,point_pow]
        | succ t ih =>
          have p : 0 < rootAt e t := Nat.mul_pos (pow_pos (prime 2).pos _) (pow_pos (prime 0).pos _)
          rw [root_step,point_mul _ _ p,away (by decide : (0:ℕ) ≠ 2),ih]
      exact (congrArg (fun m => Tape.point m 0) h).trans (root _)
    · rintro rfl
      unfold col at s
      simp only [lane,live,cells,s,col,away (by decide : (0:ℕ) ≠ 1),
        away (by decide : (2:ℕ) ≠ 1)]
      exact fun h => ⟨h,id⟩
    · rintro rfl
      unfold tick at s
      simp only [lane,live,bit,cells,s,tick,away (by decide : (0:ℕ) ≠ 2),
        away (by decide : (1:ℕ) ≠ 2),here]
      exact fun h l => ⟨h,by omega,by simp [l,show D ≤ Tape.point m 2 + 1 by omega]⟩
    · simp only [lane,live,bit,cells,u.a.exactBit,u.b.exactBit,signal]
      intro eq l
      rw [eq]
      constructor
      · rintro ⟨ok,h⟩
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
        simp only [hv,Option.getD_some,decide_eq_true_eq] at h
        exact ⟨l,by rw [p.2 _ _ (Code.evaln_sound hv)]; simp [BinaryExtension.flip,h]⟩
      rintro ⟨ok,h⟩ ⟨_,hv'⟩
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
      simp only [hv,Option.getD_some,decide_eq_false_iff_not] at h
      rw [p.2 _ _ (Code.evaln_sound hv)] at hv'
      simp [BinaryExtension.flip,h] at hv'

theorem fast (e D : ℕ) {g : ℕ → ℕ} (hg : Computable g) : Effective (u.cells e D g) := by
  have first : Effective (fun m => u.a.r (Tape.point m)) :=
    fun t => toComp (u.a.fast Tape.point valuation t)
  have second : Effective (fun m => u.b.r (Tape.point m)) :=
    fun t => toComp (u.b.fast Tape.point valuation t)
  have s := toComp (Primrec.eq.comp Primrec.id (Primrec.nat_mul.comp
    (power.comp (Primrec.const (factor 2)) (valuation 2)) (Primrec.const (factor 0 ^ e))))
  have l := toComp (Primrec.eq.comp (valuation 0) (Primrec.const e))
  have a := toComp (Primrec.nat_le.comp (Primrec.const D) (valuation 2))
  have b : ComputablePred (fun m => g (Tape.point m 1) = 1) := by
    apply computablePred_iff_computable_decide.mpr
    exact (Primrec.eq.comp Primrec.id (Primrec.const (1:ℕ))).decide.to_comp.comp
      (hg.comp (valuation 1).to_comp)
  exact first.prod (second.prod ((Effective.event s).prod ((Effective.event l).prod
    ((Effective.event a).prod (Effective.event (both a b))))))

theorem good (e D : ℕ) {g : ℕ → ℕ} (p : BinaryExtension.Path (program e) g) :
    u.law.goal ((u.run e D p).val (u.k 0 ^ e)) ∧
    ∀ᶠ m in atTop, ¬u.bad ((u.run e D p).val m) := by
  constructor
  · simp [run,law,cells,k,Tape.scale,seed,lane,point_pow,rootAt]
  filter_upwards [eventually_gt_atTop (rootAt e D)] with m hm
  rintro ⟨s,l⟩
  change m = rootAt e (Tape.point m 2) at s
  change ¬D ≤ Tape.point m 2 at l
  exact hm.not_ge (s.le.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (prime 2).pos (Nat.lt_of_not_ge l).le)))

theorem ordinary (e : ℕ) : GoodTail u.k u.law 0 u.bad e := by
  obtain ⟨g,p⟩ := BinaryExtension.inhabited (program e)
  exact ⟨_,u.good e 0 p⟩

theorem forward {e : ℕ} (h : BinaryExtension.solvable (program e)) :
    solves u.k u.law 0 u.bad e := by
  obtain ⟨g,hg,p⟩ := h
  exact ⟨_,u.fast e 0 hg,u.good e 0 p⟩

def xyz (e j t : ℕ) : Point :=
  Finsupp.single 0 e + Finsupp.single 1 j + Finsupp.single 2 t
def index (e j t : ℕ) := factor 1 ^ j * rootAt e t

theorem idxT (e j t : ℕ) : index e j (t+1) = factor 2 * index e j t := by
  rw [index,index,root_step,mul_left_comm]
theorem idxJ (e j t : ℕ) : index e (j+1) t = factor 1 * index e j t := by
  simp [index,pow_succ',mul_assoc]

theorem coordinate (e j t : ℕ) : addr u.k (xyz e j t) = index e j t := by
  induction t with
  | zero =>
    induction j with
    | zero =>
      simp only [xyz,Finsupp.single_zero,add_zero,index,rootAt,pow_zero,one_mul]
      exact addr_pow u.k 0 e
    | succ j ih =>
      rw [show xyz e (j+1) 0 = bump u.col.val (xyz e j 0) by
        simp [xyz,bump,col,Finsupp.single_add,add_assoc],addr_step,ih,idxJ]
      rfl
  | succ t ih =>
    rw [show xyz e j (t+1) = bump u.tick.val (xyz e j t) by
      simp [xyz,bump,tick,Finsupp.single_add,add_assoc],addr_step,ih,idxT]
    rfl

variable (a : PartialRun u.k u.law)

theorem copied {A : Type} (r : Point → A) (p : u.T → A)
    (init : p (a.val 1) = r 0)
    (edge : ∀ i t z, u.law.edge i t z →
      ∃ x, p t = r x ∧ p z = r (bump i.val x))
    (sm : ∀ i ≥ u.d, ∀ x, r (bump i x) = r x) :
    Copy r (fun x => p (a.val (addr u.k x))) := by
  constructor
  · rw [addr_zero]; exact init
  intro i x
  by_cases h : i < u.d+3
  · let l : u.J := ⟨i,h⟩
    rw [addr_step u.k x l]
    exact edge l _ _ (a.next l _ (addr_reach _ _))
  obtain ⟨y,t,_⟩ := edge 0 _ _ (a.next 0 _ (addr_reach u.k x))
  exact ⟨y,t,by rw [addr_skip u.k x (by omega : u.d+3 ≤ i),sm i (by omega)]; exact t⟩

def atCell (e j t : ℕ) := a.val (index e j t)

theorem up (e j t : ℕ) :
    u.law.edge u.tick (u.atCell a e j t) (u.atCell a e j (t+1)) := by
  unfold atCell
  rw [idxT]
  exact a.next u.tick _ (by rw [← u.coordinate]; exact addr_reach _ _)

theorem right (e j t : ℕ) :
    u.law.edge u.col (u.atCell a e j t) (u.atCell a e (j+1) t) := by
  unfold atCell
  rw [idxJ]
  exact a.next u.col _ (by rw [← u.coordinate]; exact addr_reach _ _)

theorem startLive {e : ℕ} (goal : u.law.goal (a.val (u.k 0 ^ e)))
    (ev : ∀ᶠ m in atTop, Reach u.k m → ¬u.bad (a.val m)) :
    ∃ t, ∀ j, u.lane (u.atCell a e j t) ∧ u.live (u.atCell a e j t) := by
  have seedAll (t : ℕ) : u.seed (u.atCell a e 0 t) ∧ u.lane (u.atCell a e 0 t) := by
    induction t with
    | zero =>
      rw [atCell,index,rootAt,pow_zero,pow_zero,one_mul,one_mul]
      exact goal
    | succ t ih => exact (u.up a e 0 t).2.2.1 rfl ih.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  have ge : N ≤ index e 0 N := by
    rw [index,pow_zero,one_mul,rootAt]
    exact (Nat.lt_pow_self (prime 2).one_lt).le.trans
      (Nat.le_mul_of_pos_right _ (pow_pos (prime 0).pos _))
  have good := hN _ ge (by rw [← u.coordinate]; exact addr_reach _ _)
  refine ⟨N,fun j => ?_⟩
  induction j with
  | zero =>
    exact ⟨(seedAll N).2,by_contra fun l => good ⟨(seedAll N).1,l⟩⟩
  | succ j ih =>
    obtain ⟨l,g⟩ := (u.right a e j N).2.2.2.1 rfl ih.1
    exact ⟨l,g ih.2⟩

theorem readBit (e j t v : ℕ) (l : u.lane (u.atCell a e j t)) (on : u.live (u.atCell a e j t))
    (hv : v ∈ Code.evaln t (program e) j) : u.bit (u.atCell a e j t) ↔ v = 0 := by
  have rule := (u.up a e j t).2.2.2.2.2 l on
  have ca := u.copied a u.a.r Prod.fst a.init.1 (fun _ _ _ h => h.1) u.smallA
  have cb := u.copied a u.b.r (fun z => z.2.1) a.init.2 (fun _ _ _ h => h.2.1) u.smallB
  have sa := u.a.force _ ca (xyz e j t)
  have sb := u.b.force _ cb (xyz e j t)
  rw [u.coordinate] at sa sb
  have h (b : Bool) : signal b ((xyz e j t 0,xyz e j t 1),xyz e j t 2) ↔
      decide (v = 0) = b := by
    simp [signal,xyz,Option.mem_def.mp hv]
  constructor
  · intro yes
    by_contra no
    exact rule.2 (sb ((h _).mpr (by simp [no]))) yes
  exact fun yes => rule.1 (sa ((h _).mpr (by simp [yes])))

theorem persist {e j t : ℕ} (go : u.lane (u.atCell a e j t) ∧ u.live (u.atCell a e j t))
    {s : ℕ} (hs : t ≤ s) : u.lane (u.atCell a e j s) ∧ u.live (u.atCell a e j s) ∧
      (u.bit (u.atCell a e j t) ↔ u.bit (u.atCell a e j s)) := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨go.1,go.2,Iff.rfl⟩
  | succ n _ ih =>
    obtain ⟨l,h,g⟩ := (u.up a e j n).2.2.2.2.1 rfl ih.1 ih.2.1
    exact ⟨l,h,ih.2.2.trans g⟩

theorem from_bits {e : ℕ} (goal : u.law.goal (a.val (u.k 0 ^ e)))
    (tail : ∀ᶠ m in atTop, Reach u.k m → ¬u.bad (a.val m))
    (eff : ∀ t, ComputablePred (fun j => u.bit (u.atCell a e j t))) :
    BinaryExtension.solvable (program e) := by
  obtain ⟨t,ht⟩ := u.startLive a goal tail
  let g := fun j => if u.bit (u.atCell a e j t) then 1 else 0
  have cg : Computable g := by
    have cb := (eff t).decide
    apply (Computable.cond cb (Computable.const (1:ℕ)) (Computable.const 0)).of_eq
    intro j
    by_cases h : u.bit (a.val (index e j t)) <;> simp [g,atCell,h]
  refine ⟨g,cg,BinaryExtension.at_stage.mpr ⟨fun j => by unfold g; split <;> omega,?_⟩⟩
  intro j s v hv
  obtain ⟨l,on,hb⟩ := u.persist a (ht j) (le_max_left t s)
  have eq := hb.trans (u.readBit a e j _ v l on (Code.evaln_mono (le_max_right t s) hv))
  simp only [g,eq,BinaryExtension.flip]

theorem backward {e : ℕ} (h : weak u.k u.law 0 u.bad e) :
    BinaryExtension.solvable (program e) := by
  obtain ⟨a,eff,goal,tail⟩ := h
  apply u.from_bits a goal tail
  intro t
  have ind : Primrec (fun j => index e j t) :=
    Primrec.nat_mul.comp (power.comp (Primrec.const _) Primrec.id) (Primrec.const _)
  exact computablePred_iff_computable_decide.mpr ((eff.map u.bit).decide.comp ind.to_comp)

theorem iff_weak (e : ℕ) : weak u.k u.law 0 u.bad e ↔ BinaryExtension.solvable (program e) := by
  refine ⟨u.backward,fun h => ?_⟩
  obtain ⟨a,eff,goal,tail⟩ := u.forward h
  exact ⟨⟨a.val,a.init,fun i n hn => a.next i n (by
    induction hn with
    | start => exact le_rfl
    | step i _ ih => exact Nat.mul_pos (prime i.val).pos ih)⟩,eff,goal,
    tail.mono fun _ t _ => t⟩

theorem iff_full (e : ℕ) : solves u.k u.law 0 u.bad e ↔ BinaryExtension.solvable (program e) := by
  refine ⟨?_,u.forward⟩
  rintro ⟨a,eff,goal,tail⟩
  apply u.backward
  exact ⟨⟨a.val,a.init,fun i n hn => a.next i n (by
    induction hn with
    | start => exact le_rfl
    | step i _ ih => exact Nat.mul_pos (prime i.val).pos ih)⟩,eff,goal,
    tail.mono fun _ t _ => t⟩

end Kit

def Complete (Q : ℕ → Prop) :=
  CEBalls.SigmaThree Q ∧ ∀ P : ℕ → Prop, CEBalls.SigmaThree P →
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, P e ↔ Q (f e)

theorem transfer {Q : ℕ → Prop} (h : ∀ e, Q e ↔ BinaryExtension.solvable (program e)) :
    Complete Q := by
  constructor
  · obtain ⟨R,r,eq⟩ := BinaryExtension.upper
    have a := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
    have b := Primrec.fst.comp a
    have d := (CEBalls.unpack_pr (α := Code)).comp (Primrec.fst.comp b)
    exact ⟨_,r.comp (((d.pair (Primrec.snd.comp b)).pair (Primrec.snd.comp a)).pair
      Primrec.snd),fun e => (h e).trans (eq _)⟩
  intro P hp
  obtain ⟨f,hf,e⟩ := BinaryExtension.hard hp
  refine ⟨fun n => Encodable.encode (f n),Primrec.encode.to_comp.comp hf,fun n => ?_⟩
  rw [h,program,CEBalls.full,e]

/-- One fixed finite system. Every ordinary instance has a solution.
Both effective full and effective reachable-site solutions are complete. -/
theorem complete :
    ∃ (J T : Type) (_ : Finite J) (_ : Finite T) (k : J → ℕ) (r : Rules J T)
      (i : J) (bad : T → Prop),
      (∀ j, (k j).Prime) ∧
      (∀ e, GoodTail k r i bad e) ∧
      Complete (solves k r i bad) ∧ Complete (weak k r i bad) ∧
      (∀ e, solves k r i bad e ↔ weak k r i bad e) := by
  obtain ⟨u⟩ := kit
  exact ⟨u.J,u.T,inferInstance,inferInstance,u.k,u.law,0,u.bad,fun j => prime j.val,
    u.ordinary,transfer u.iff_full,transfer u.iff_weak,
    fun e => (u.iff_full e).trans (u.iff_weak e).symm⟩

#print axioms complete
#print axioms Kit.from_bits
#print axioms Kit.hidden
end EffectiveBoard
end

