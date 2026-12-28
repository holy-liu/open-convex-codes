import FullImage
import EffectiveBoard

/-! # A fresh program row without changing a finite prefix -/
open Filter GridCode GridCode.Board GridCode.Pen GridCode.Tape EffectiveBoard Nat.Partrec
open scoped Classical
noncomputable section
namespace Graft

def clones : ℕ → Code
  | 0 => Code.id
  | n+1 => Code.comp Code.id (clones n)

theorem clones_eval (n j : ℕ) : (clones n).eval j = Part.some j := by
  induction n with
  | zero => exact Code.eval_id _
  | succ n ih => rw [clones,Code.eval]; simp only [ih]; exact (Part.bind_some j Code.id.eval).trans (Code.eval_id _)

theorem length_le (n : ℕ) : n ≤ Code.encodeCode (clones n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clones,Code.encodeCode]
    have := Nat.right_le_pair (Code.encodeCode Code.id) (Code.encodeCode (clones n))
    omega

def pad (n : ℕ) (c : Code) := Encodable.encode (Code.comp c (clones n))
theorem pad_pr (n : ℕ) : Primrec (pad n) :=
  Primrec.encode.comp (Code.primrec₂_comp.comp Primrec.id (Primrec.const _))

theorem large (n : ℕ) (c : Code) : n < pad n c := by
  rw [pad,Code.encodeCode_eq,Code.encodeCode]
  have := Nat.right_le_pair (Code.encodeCode c) (Code.encodeCode (clones n))
  have := length_le n
  omega

theorem same (n : ℕ) (c : Code) : BinaryExtension.solvable (program (pad n c)) ↔
    BinaryExtension.solvable c := by
  have e : (program (pad n c)).eval = c.eval := by
    funext j
    rw [pad,program,CEBalls.full,Code.eval]
    simp only [clones_eval]
    exact Part.bind_some j c.eval
  simp only [BinaryExtension.solvable,BinaryExtension.Path,e]

variable (u : Kit)

def standard (a : Run u.k u.law) : Prop := ∀ m,
  (a.val m).1 = u.a.r (Tape.point m) ∧ (a.val m).2.1 = u.b.r (Tape.point m)

def graft (a b : Run u.k u.law) (e : ℕ) (m : ℕ) :=
  if Tape.point m 0 = e then b.val m else a.val m

def combine (a b : Run u.k u.law) (ha : standard u a) (hb : standard u b) (e : ℕ) :
    Run u.k u.law where
  val := graft u a b e
  init := by unfold graft; split <;> first | exact a.init | exact b.init
  next i m hm := by
    by_cases zi : i.val = 0
    · have c : i ≠ u.col := fun h => by rw [h] at zi; simp [Kit.col] at zi
      have t : i ≠ u.tick := fun h => by rw [h] at zi; simp [Kit.tick] at zi
      have st (l) : (graft u a b e l).1 = u.a.r (Tape.point l) ∧
          (graft u a b e l).2.1 = u.b.r (Tape.point l) := by
        unfold graft
        split
        · exact hb _
        exact ha _
      have g := st (u.k i * m)
      rw [show Tape.point (u.k i*m) = bump i.val (Tape.point m) from point_mul _ _ hm] at g
      refine ⟨⟨_,(st _).1,g.1⟩,⟨_,(st _).2,g.2⟩,fun h => (t h).elim,
        fun h => (c h).elim,fun h => (t h).elim,?_⟩
      unfold graft
      split
      · exact (b.next i m hm).2.2.2.2.2
      exact (a.next i m hm).2.2.2.2.2
    have z : Tape.point (u.k i * m) 0 = Tape.point m 0 := by
      rw [show Tape.point (u.k i*m) = bump i.val (Tape.point m) from point_mul _ _ hm,
        away (Ne.symm zi)]
    unfold graft
    rw [z]
    split
    · exact b.next i m hm
    exact a.next i m hm

structure History (u : Kit) where
  cut : ℕ
  a : Run u.k u.law
  st : standard u a
  ce : EffectiveBoard.Effective a.val
  calm : ∀ᶠ m in atTop, ¬u.bad (a.val m)

instance : Preorder (History u) where
  le p q := p.cut ≤ q.cut ∧ ∀ m ≤ p.cut, q.a.val m = p.a.val m
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ s t := ⟨s.1.trans t.1,fun m hm =>
    (t.2 m (hm.trans s.1)).trans (s.2 m hm)⟩

instance : Nonempty (History u) := by
  let j := Encodable.encode Code.zero
  have h : BinaryExtension.Path (program j) (fun _ => 1) := by
    rw [program,show j = _ from rfl,CEBalls.full]
    refine ⟨fun _ => le_rfl,fun m z hz => ?_⟩
    change z ∈ Part.some 0 at hz
    simp [Part.mem_some_iff.mp hz,BinaryExtension.flip]
  exact ⟨⟨0,u.run j 0 h,fun _ => ⟨rfl,rfl⟩,
    u.fast j 0 (Computable.const _),(u.good j 0 h).2⟩⟩

theorem lock (p : History u) (n : ℕ) : ∃ q, p ≤ q ∧ ∀ v, q ≤ v →
    ∀ m ≤ n, v.a.val m = p.a.val m :=
  ⟨{p with cut := max p.cut n},⟨le_max_left _ _,fun _ _ => rfl⟩,
    fun _ hv m hm => hv.2 m (hm.trans (le_max_right _ _))⟩

theorem effective (a b : Run u.k u.law) (ha : EffectiveBoard.Effective a.val)
    (hb : EffectiveBoard.Effective b.val) (e : ℕ) :
    EffectiveBoard.Effective (graft u a b e) := by
  have t := toComp (Primrec.eq.comp (Tape.Effective.valuation 0) (Primrec.const e))
  intro c
  apply (eitherP (both t (hb c)) (both t.not (ha c))).of_eq
  intro m
  by_cases h : Tape.point m 0 = e <;> simp [graft,h]

theorem low (m : ℕ) : Tape.point m 0 ≤ m := by
  rcases eq_or_ne m 0 with rfl|ne
  · simp [point_at]
  exact (Nat.lt_pow_self (prime 0).one_lt).le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
      (((prime 0).pow_dvd_iff_le_factorization ne).mpr le_rfl))

def sim (p : History u) (e n : ℕ) :=
  combine u p.a (u.run e (n+1) (BinaryExtension.inhabited (program e)).choose_spec)
    p.st (fun _ => ⟨rfl,rfl⟩) e

theorem invisible (p : History u) (e n m : ℕ) (hm : m ≤ n) :
    (sim u p e n).val m =
    if Tape.point m 0 = e then u.cells e (n+1) (fun _ => 0) m else p.a.val m := by
  unfold sim combine graft
  dsimp only [Kit.run]
  split
  · exact u.hidden (Nat.lt_succ_of_le hm) _ _
  rfl

theorem extend (p : History u) (e n : ℕ) (fresh : p.cut < e)
    (h : BinaryExtension.solvable (program e)) :
    ∃ q, p ≤ q ∧ ∀ v, q ≤ v →
      u.law.goal (v.a.val (u.k 0 ^ e)) ∧ ∀ m ≤ n, v.a.val m = (sim u p e n).val m := by
  obtain ⟨g,hg,path⟩ := h
  let b := u.run e (n+1) path
  let a := combine u p.a b p.st (fun _ => ⟨rfl,rfl⟩) e
  have st : standard u a := by
    intro m
    change (graft _ _ _ _ _).1 = _ ∧ (graft _ _ _ _ _).2.1 = _
    unfold graft
    split
    · exact ⟨rfl,rfl⟩
    exact p.st m
  have qu : ∀ᶠ m in atTop, ¬u.bad (a.val m) := by
    filter_upwards [p.calm,(u.good e (n+1) path).2] with m l r
    change ¬u.bad (graft u p.a b e m)
    unfold graft
    split
    · exact r
    exact l
  let q : History u := ⟨max p.cut (max n (u.k 0 ^ e)),a,st,
    effective u p.a b p.ce (u.fast e (n+1) hg) e,qu⟩
  refine ⟨q,⟨le_max_left _ _,fun m hm => ?_⟩,fun v hv => ⟨?_,?_⟩⟩
  · exact if_neg (((low m).trans hm).trans_lt fresh).ne
  · rw [hv.2 _ ((le_max_right n _).trans (le_max_right p.cut _))]
    change u.law.goal (graft u p.a b e (u.k 0 ^ e))
    rw [graft,if_pos (by simp [Kit.k,Tape.scale,point_pow])]
    exact (u.good e (n+1) path).1
  intro m hm
  rw [hv.2 _ ((hm.trans (le_max_left _ _)).trans (le_max_right _ _)),invisible u p e n m hm]
  change graft u p.a b e m = _
  unfold graft
  split
  · exact u.hidden (Nat.lt_succ_of_le hm) _ _
  rfl

def mock (p : History u) (e m : ℕ) : u.T :=
  let x := Tape.point m
  if x 0 = e then
    (u.a.r x,u.b.r x,m = Kit.rootAt e (x 2),True,False,False)
  else p.a.val m

theorem initial (p : History u) (e n m : ℕ) (hm : m ≤ n) :
    (sim u p e n).val m = mock u p e m := by
  rw [invisible u p e n m hm]
  unfold mock
  have t : Tape.point m 2 ≤ m := by
    rcases eq_or_ne m 0 with rfl|ne
    · simp [point_at]
    exact (Nat.lt_pow_self (prime 2).one_lt).le.trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
        (((prime 2).pow_dvd_iff_le_factorization ne).mpr le_rfl))
  by_cases he : Tape.point m 0 = e <;> simp [he,Kit.cells,show ¬n+1 ≤ Tape.point m 2 by omega]

theorem event {D : Type} [Primcodable D] {q : D → Prop} (h : PrimrecPred q) (t : Prop) :
    PrimrecPred fun a => q a = t := by
  by_cases b : t
  · exact h.of_eq (by simp [b])
  exact h.not.of_eq (by simp [b])

theorem computable_mock (p : History u) (z : u.T) :
    ComputablePred (fun a : ℕ × ℕ => mock u p a.1 a.2 = z) := by
  have m := Primrec.snd (α := ℕ) (β := ℕ)
  have e := Primrec.fst (α := ℕ) (β := ℕ)
  have flag := Primrec.eq.comp ((Tape.Effective.valuation 0).comp m) e
  have a := (u.a.fast Tape.point Tape.Effective.valuation z.1).comp m
  have b := (u.b.fast Tape.point Tape.Effective.valuation z.2.1).comp m
  have c := Primrec.eq.comp m (Primrec.nat_mul.comp
    (Tape.Effective.power.comp (Primrec.const (factor 2)) ((Tape.Effective.valuation 2).comp m))
    (Tape.Effective.power.comp (Primrec.const (factor 0)) e))
  have d := event c z.2.2.1
  have eq : PrimrecPred (fun _ : ℕ × ℕ => (True,False,False) = z.2.2.2) :=
    primrecPred_iff_primrec_decide.mpr (Primrec.const _)
  have r := (flag.and (a.and (b.and (d.and eq))))
  have s := computablePred_iff_computable_decide.mpr ((p.ce z).decide.comp m.to_comp)
  have t := computablePred_iff_computable_decide.mpr r.decide.to_comp
  apply computablePred_iff_computable_decide.mpr
  apply (Computable.cond flag.decide.to_comp t.decide s.decide).of_eq
  intro v
  apply Bool.eq_iff_iff.mpr
  by_cases h : Tape.point v.2 0 = v.1 <;> simp [h,mock,Kit.rootAt,Prod.ext_iff]

open LocalReadout FullImage Slice Set
variable (s : Size u.k) (S : TestSet)

def sizeAt (N e : ℕ) := N + CrossReadout.span (u.k 0) e

def code (D : Dirs) (R : ℝ) (p : History u) (N : ℕ) (A : Set (Outer u.J u.T S)) (e : ℕ) :=
  candidate s S 0 (clip D R) A e (sizeAt u N e) (sim u p e (budget (sizeAt u N e)))

/-- All inputs use one chart, one finite exterior and one fixed, effective
history. On true inputs the required *joint* image is obtained by an
effective full run. The existence of a drawing is not a c.e. presentation
of its labels. -/
theorem forward {P : ℕ → Prop} (hp : CEBalls.SigmaThree P) :
    ∃ D R p N A, ∃ j : ℕ → ℕ, Computable j ∧
      (∀ x, P x ↔ BinaryExtension.solvable (program (j x))) ∧
      ∀ x, P x →
      ∃ (v : History u) (t : ℕ) (b : Drawing (tailSpec s S u.law 0 u.bad) (j x) Tri),
        (fun y => (b.b y,b.g y)) = whole s S 0 (clip D R) (j x) v.a t ∧
        range (fun y => (b.b y,b.g y)) = code u s S D R p N A (j x) := by
  obtain ⟨f,hf,g⟩ := BinaryExtension.hard hp
  obtain ⟨D,R,p,N,A,t⟩ := prescribed s S 0 (fun i => (prime i.val).one_le)
    u.bad (History.a (u := u)) (lock u) History.calm
  let j := fun x => pad p.cut (f x)
  have yes (x) : P x ↔ BinaryExtension.solvable (program (j x)) :=
    (g x).trans (same _ _).symm
  refine ⟨D,R,p,N,A,j,(pad_pr _).to_comp.comp hf,yes,fun x hx => ?_⟩
  exact t (j x) (sizeAt u N (j x)) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ (extend u p _ _ (large _ _) ((yes x).mp hx))

#print axioms forward
#print axioms computable_mock
#print axioms initial
end Graft
end

