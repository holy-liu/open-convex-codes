import TrackedTape
import Locality
import Compiler

/-! # One fixed finite template, with simultaneous requests

The template uses one reference colouring, with an extra bit propagated
along each selected row. All true finite batches can be handled simultaneously.
The selection theorem is for the projection to the fixed base alphabet.
The variable slot labels are explicitly kept separate.
-/

open Filter GridCode GridCode.Board GridCode.Tape GridCode.Tape.Effective GridCode.Pen
open scoped Classical
noncomputable section
namespace MultipleRows

structure Plan (P : ℕ → Prop) where
  A : Type
  fin : Finite A
  d : ℕ
  r : Point → A
  o : A → Prop
  q : ℕ × ℕ → Prop
  small : ∀ i ≥ d, ∀ x, r (bump i x) = r x
  fast : Fast r
  exactBit : ∀ x, o (r x) ↔ q (x 0,x 1)
  force : ∀ a, Copy r a → ∀ x, q (x 0,x 1) → o (a x)
  tail : ∀ e, P e.unpair.2 ↔ ∀ᶠ b in atTop, ¬q (e,b)

variable {P : ℕ → Prop}

theorem prepare (hp : SigmaTwo P) : Nonempty (Plan P) := by
  have lift : SigmaTwo (fun e => P e.unpair.2) := by
    obtain ⟨R,r,h⟩ := hp
    let f := fun x : (ℕ × ℕ) × ℕ => ((x.1.1.unpair.2,x.1.2),x.2)
    have hf : Primrec f := ((Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
    exact ⟨_,computablePred_iff_computable_decide.mpr
      (r.decide.comp hf.to_comp),fun x => h _⟩
  obtain ⟨q,hq,t⟩ := alarms lift
  obtain ⟨A,fin,r,o,sm,fa,m,f⟩ := Effective.plane hq
  obtain ⟨d,hd⟩ := eventually_atTop.mp sm
  exact ⟨⟨A,fin,d,r,o,q,hd,fa,m,f,t⟩⟩

structure Hist (P : ℕ → Prop) where
  cut : ℕ
  rows : List ℕ
  valid : ∀ e ∈ rows, P e.unpair.2

instance : Nonempty (Hist P) := ⟨⟨0,[],by simp⟩⟩

instance : Preorder (Hist P) where
  le a b := a.cut ≤ b.cut ∧ ∀ e ≤ a.cut, e ∈ a.rows ↔ e ∈ b.rows
  le_refl _ := ⟨le_rfl,fun _ _ => Iff.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,fun e he => (h.2 e he).trans (g.2 e (he.trans h.1))⟩

def request (p : Hist P) (e : ℕ) := Nat.pair (p.cut+1) e
theorem req_pr (p : Hist P) : Primrec (request p) :=
  (show Primrec₂ Nat.pair from Primrec₂.mk Primrec.encode).comp (Primrec.const _) Primrec.id

theorem extend (p : Hist P) (e N : ℕ) (he : P e) :
    ∃ h : Hist P, p ≤ h ∧ N ≤ h.cut ∧ h.rows = request p e :: p.rows := by
  have a : p.cut < request p e := Nat.left_le_pair (p.cut+1) e
  have b : ∀ j ∈ request p e :: p.rows, P j.unpair.2 := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · simpa [request] using he
    exact p.valid _ h
  exact ⟨⟨max p.cut N,_,b⟩,⟨le_max_left _ _,fun j hj => by
    simp [show j ≠ request p e by omega]⟩,le_max_right _ _,rfl⟩

namespace Plan
variable (u : Plan P)
instance : Finite u.A := u.fin

abbrev k := Tape.scale (u.d+1)
abbrev law := Row.rules u.d u.r
abbrev mark := Row.marked u.o

def runs (L : List ℕ) : Run u.k u.law where
  val m := (u.r (point m),∃ e ∈ L, ∃ b, m = Row.pos e b)
  init := congrArg u.r point_one
  next i m h := by
    refine ⟨⟨_,rfl,congrArg u.r (point_mul i m h)⟩,?_⟩
    rintro rfl ⟨e,he,b,rfl⟩
    exact ⟨e,he,b+1,(Row.next e b).symm⟩

theorem short (e b : ℕ) : e < Row.pos e b :=
  (Nat.lt_pow_self (prime 0).one_lt).trans_le
    (Nat.le_mul_of_pos_left _ (pow_pos (prime 1).pos b))

theorem initial {L M : List ℕ} {N : ℕ} (h : ∀ e ≤ N, e ∈ L ↔ e ∈ M) :
    ∀ m ≤ N, (u.runs L).val m = (u.runs M).val m := by
  intro m hm
  refine Prod.ext ?_ ?_
  · rfl
  apply propext
  constructor
  · rintro ⟨e,a,b,rfl⟩
    exact ⟨e,(h e ((short _ b).le.trans hm)).mp a,b,rfl⟩
  rintro ⟨e,a,b,rfl⟩
  exact ⟨e,(h e ((short _ b).le.trans hm)).mpr a,b,rfl⟩

theorem quiet (p : Hist P) : ∀ᶠ n in atTop, ¬u.mark ((u.runs p.rows).val n) := by
  have one (e : ℕ) (he : e ∈ p.rows) :
      ∀ᶠ n in atTop, ∀ b, n = Row.pos e b → ¬u.o (u.r (point n)) := by
    obtain ⟨B,hB⟩ := eventually_atTop.mp ((u.tail e).mp (p.valid e he))
    filter_upwards [eventually_gt_atTop (Row.pos e B)] with n hn
    rintro b rfl
    have hb : B ≤ b := by
      by_contra! l
      exact hn.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (prime 1).pos l.le))
    rw [u.exactBit,Row.pt]
    simpa [Finsupp.single_apply] using hB b hb
  have every := (eventually_all_finite (p.rows.finite_toSet)).mpr one
  filter_upwards [every] with n hn
  rintro ⟨⟨e,he,b,eq⟩,yes⟩
  exact hn e he b eq yes

open Row in
theorem sound (e : ℕ) (h : WeakTail u.k u.law 0 u.mark e) : P e.unpair.2 := by
  obtain ⟨a,g,tail⟩ := h
  let k := Tape.scale (u.d+1)
  let b := fun x => (a.val (addr k x)).1
  have c : Copy u.r b := by
    constructor
    · unfold b
      rw [addr_zero]
      exact a.init
    intro i x
    by_cases t : i < u.d+1+1
    · let l : Fin (u.d+1+1) := ⟨i,t⟩
      unfold b
      rw [addr_step k x l]
      exact (a.next l _ (addr_reach k x)).1
    · obtain ⟨y,z,_⟩ := (a.next 0 _ (addr_reach k x)).1
      refine ⟨y,z,?_⟩
      unfold b
      rw [addr_skip k x (le_of_not_gt t),u.small i (by omega)]
      exact z
  have light (n : ℕ) : Reach k (pos e n) ∧ (a.val (pos e n)).2 := by
    induction n with
    | zero =>
      rw [show pos e 0 = k 0 ^ e by simp [pos]; rfl]
      exact ⟨Reach.pow 0 e,g⟩
    | succ n ih =>
      rw [next]
      exact ⟨Reach.step (col u.d) ih.1,(a.next (col u.d) _ ih.1).2 rfl ih.2⟩
  obtain ⟨N,H⟩ := eventually_atTop.mp tail
  apply (u.tail e).mpr
  filter_upwards [eventually_ge_atTop N] with m hm bad
  apply H (pos e m) (hm.trans (growth e m).le) (light m).1
  refine ⟨(light m).2,?_⟩
  have eval (n : ℕ) : addr k (Finsupp.single 0 e + Finsupp.single 1 n) = pos e n := by
    induction n with
    | zero =>
      rw [Finsupp.single_zero,add_zero]
      erw [addr_pow k 0 e]
      simp [pos]; rfl
    | succ n ih =>
      rw [Finsupp.single_add,← add_assoc,← bump]
      erw [addr_step k _ (col u.d),ih,next]
      rfl
  have v := u.force _ c (Finsupp.single 0 e + Finsupp.single 1 m)
  unfold b at v
  rw [eval] at v
  apply v
  simpa [Finsupp.single_apply] using bad

theorem colours {D : Type} [Primcodable D] {L : D → List ℕ} {M : D → ℕ}
    (l : Primrec L) (m : Primrec M) (a : u.A × Prop) :
    PrimrecPred (fun j => (u.runs (L j)).val (M j) = a) := by
  have first := (u.fast point valuation a.1).comp m
  have second : PrimrecPred (fun j => ∃ e ∈ L j, ∃ b ∈ List.range (M j),
      M j = Row.pos e b) := by
    refine RatTest.bex l ?_
    refine RatTest.bex (RatTest.takeF (RatTest.rangeP m)) ?_
    exact Primrec.eq.comp (RatTest.takeF (RatTest.takeF m)) (Primrec.nat_mul.comp
      (power.comp (Primrec.const _) Primrec.snd)
      (power.comp (Primrec.const _) (RatTest.takeF Primrec.snd)))
  have second' : PrimrecPred (fun j => (u.runs (L j)).val (M j) |>.2) := by
    apply second.of_eq
    intro j
    exact ⟨fun ⟨e,he,b,_,eq⟩ => ⟨e,he,b,eq⟩,
      fun ⟨e,he,b,eq⟩ => ⟨e,he,b,List.mem_range.mpr (eq.symm ▸ Row.growth e b),eq⟩⟩
  by_cases h : a.2
  · exact (first.and second').of_eq (fun _ => by rw [Prod.ext_iff]; simp [runs,h])
  exact (first.and second'.not).of_eq (fun _ => by rw [Prod.ext_iff]; simp [runs,h])

theorem board (p : Hist P) (e : ℕ) :
    (P e → GoodTail u.k u.law 0 u.mark (request p e)) ∧
    (WeakTail u.k u.law 0 u.mark (request p e) → P e) := by
  constructor
  · intro h
    obtain ⟨q,_,_,eq⟩ := MultipleRows.extend p e 0 h
    refine ⟨u.runs q.rows,⟨request p e,by simp [eq],0,?_⟩,u.quiet q⟩
    simp [Row.pos,k,Tape.scale]
  intro h
  simpa [request] using u.sound _ h

open Set LocalReadout Slice

def win (f : Slice.Tri → Large) (n : ℕ) : Set Slice.Tri :=
  {x | Window n (f x).1.1}

theorem grows (f : Slice.Tri → Large) : Monotone (win f) := by
  intro m n h x hx
  obtain ⟨hw,hx,hy,l,r,lt⟩ := hx
  exact ⟨hw,hx,hy,l,r,lt.trans_le (mul_le_mul_of_nonneg_right
    (add_le_add_left (by exact_mod_cast h : (m:ℝ) ≤ n) _) hw.le)⟩

def threshold (f : Slice.Tri → Large) (t : ℕ) : Set Slice.Tri :=
  {x | 0 ≤ W (f x).1.1 ↔ 0 < roof t (f x).1.1}

theorem falls (f : Slice.Tri → Large) : Antitone (threshold f) := by
  intro m n h x hx
  let v := (f x).1.1
  change (0 ≤ W v ↔ 0 < 2*Y v + Z v - 2*((n:ℝ)+1)^2 * W v) at hx
  change 0 ≤ W v ↔ 0 < 2*Y v + Z v - 2*((m:ℝ)+1)^2 * W v
  have ineq : 2*((m:ℝ)+1)^2 ≤ 2*((n:ℝ)+1)^2 := by gcongr
  constructor
  · intro w
    linarith [hx.mp w,mul_le_mul_of_nonneg_right ineq w]
  intro a
  by_contra! w
  exact w.not_ge (hx.mpr (by linarith [mul_le_mul_of_nonpos_right ineq w.le]))

theorem low {n t : ℕ} (h : n < t) {v : Space} (w : Window n v) : ¬ 0 < roof t v := by
  obtain ⟨a,b,_,_,c,g⟩ := w
  have l : 2*((n:ℝ)+1)+1/2 ≤ 2*((t:ℝ)+1)^2 := by
    have z : (n:ℝ)+1 ≤ t := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) t,sq_nonneg (t:ℝ)]
  change ¬0 < 2*Y v + Z v - 2*((t:ℝ)+1)^2 * W v
  linarith [mul_le_mul_of_nonneg_right l a.le]

variable (s : Size u.k) (S : TestSet)

theorem panels {L M : List ℕ} {n : ℕ} (h : ∀ e ≤ budget n, e ∈ L ↔ e ∈ M)
    {x : Large} (w : Window n x.1.1) :
    mainWord s S (u.runs L) x = mainWord s S (u.runs M) x := by
  funext t
  rcases t with ⟨_,_⟩|⟨l,i⟩
  · rfl
  exact propext (panel (k := u.k) (r := u.law) (fun j => (prime j.val).one_le) s _ _ (u.initial h) w i l)

def insideWord (L : List ℕ) (x : Large) : Word (Option (Base (Fin (u.d+1+1)) (u.A × Prop) S))
  | none => False
  | some l => mainWord s S (u.runs L) x l

theorem match_inside {L M : List ℕ} {n t : ℕ} (h : ∀ e ≤ budget n, e ∈ L ↔ e ∈ M)
    (ht : n < t) {x : Large} (w : Window n x.1.1) :
    raised s S (u.runs L) t x = u.insideWord s S M x := by
  funext l
  cases l with
  | none => exact eq_false (low ht w)
  | some l => exact congrFun (u.panels s S h w) l

def readings (f : Slice.Tri → Large) (p : Hist P) (t : ℕ) (x : Slice.Tri) :=
  raised s S (u.runs p.rows) t (f x)

theorem selection (f : Slice.Tri → Large) :
    ∃ p : Hist P, ∃ N A, ∀ q, p ≤ q → ∀ n : ℕ, N ≤ n →
      ∃ r, q ≤ r ∧ ∀ᶠ t in atTop, u.readings s S f r t '' (win f n)ᶜ = A := by
  let base := fun (h : Hist P) x =>
    (mainWord s S (u.runs h.rows) (f x),0 ≤ W (f x).1.1)
  let obs := fun h t x => (base h x,x ∈ threshold f t)
  have freeze (h : Hist P) (n : ℕ) : ∃ k, h ≤ k ∧ ∀ l, k ≤ l →
      ∀ᶠ t in atTop, ∀ x ∈ win f n, obs l t x = obs h t x := by
    let k : Hist P := ⟨max h.cut (budget n),h.rows,h.valid⟩
    refine ⟨k,⟨le_max_left _ _,fun _ _ => Iff.rfl⟩,fun l hl =>
      Eventually.of_forall (fun t x hx => ?_)⟩
    exact Prod.ext (Prod.ext (u.panels s S
      (fun e he => (hl.2 e (he.trans (le_max_right _ _))).symm) hx) rfl) rfl
  obtain ⟨p,N,A,sel⟩ := ExactWindows.window_selection (win f) (grows f) obs freeze
    (ExactWindows.exterior (win f) obs)
    (ExactWindows.eventual_exterior (win f) base (threshold f) (falls f))
  let undo : (Word (Base (Fin (u.d+1+1)) (u.A × Prop) S) × Prop) × Prop →
      Word (Option (Base (Fin (u.d+1+1)) (u.A × Prop) S)) := fun z l => match l with
    | some b => z.1.1 b
    | none => (z.1.2 ↔ z.2)
  refine ⟨p,N,undo '' A,fun q hq n hn => ?_⟩
  obtain ⟨r,hr,agree⟩ := sel q hq n hn
  refine ⟨r,hr,agree.mono fun t he => ?_⟩
  rw [← he,← Set.image_comp]
  have same : u.readings s S f r t = undo ∘ obs r t := by
    funext x l
    cases l with
    | some => rfl
    | none =>
      change (0 < roof t (f x).1.1) = (0 ≤ W (f x).1.1 ↔
        (0 ≤ W (f x).1.1 ↔ 0 < roof t (f x).1.1))
      exact propext (by tauto)
  rw [same]

/-- One fixed chart supports all runs, thresholds and input indices. -/
theorem chart {J T : Type} [Finite J] {k : J → ℕ} {r : Rules J T}
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) :
    ∃ f : Slice.Tri → Large, ∀ (e : ℕ) (a : Run k r) (N : ℕ),
      r.goal (a.val (k i ^ e)) → (∀ n ≥ N, ¬bad (a.val n)) →
      ∃ b : Drawing (tailSpec s S r i bad) e Slice.Tri,
        b.b = raised s S a N ∘ f ∧
        b.g = fun x l => slotWord s i l.val (f x) := by
  obtain ⟨D,st,rich⟩ := generic S (stable s S)
  obtain ⟨R,j⟩ := cutoff (fun x => Active s S (Slice.plane D x))
  let f := clip D R
  refine ⟨f,fun e a N ok few => ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩,rfl,rfl⟩⟩
  · rintro (_|⟨h,b⟩|⟨t,u⟩)
    · exact region (region_sign (test (roof N)) true) (by simp [Sign]) D R
    · exact region (region_sign h.val b) (by cases b <;> simp [Sign]) D R
    · exact region ((shade_geom (main_geom s a t) u).pull root)
        (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · rintro l ⟨b,t⟩
    exact region ((shade_geom (slot_geom s i l b) t).pull root)
      (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · refine ⟨(R,0,0),?_,?_⟩
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t
      apply eq_false
      rcases t with _|⟨h,b⟩|⟨l,u⟩
      · simp [raised]
      · cases b <;> simp [raised,mainWord,Sign]
      · exact shade_zero _ _
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t l
      exact eq_false (shade_zero _ _)
  · intro t
    exact ⟨⟨f t,a,N,rfl,rfl,few⟩,fun l => ⟨f t,a,l.val,rfl,rfl,rfl⟩,⟨f t,a,e,rfl,rfl,ok⟩⟩
  · change covers s S (strip '' range (fun t => raised s S a N (f t)))
    rw [← range_comp]
    have cov (x : Tri) : coverPoint s S (range (fun t => mainWord s S a (f t))) (Slice.plane D x) := by
      obtain ⟨y,hy,m⟩ := j x
      refine ⟨mainWord s S a (f y),⟨y,rfl⟩,?_,?_⟩
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact fun h u => Iff.of_eq (congrFun m (some (h,u)))
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact Iff.of_eq (congrFun m none)
    constructor
    · intro h hh k hk l hl v
      obtain ⟨t,b⟩ := rich h hh k hk l hl v
      exact ⟨_,cov t,b⟩
    · intro v hv
      obtain ⟨t,b⟩ := st v hv
      exact ⟨_,cov t,b⟩

def fixedSpec := tailSpec s S u.law 0 u.mark

/-- For a true request there is a three-dimensional drawing with a prescribed
base word function inside the window and one fixed exterior code. -/
def Target (f : Slice.Tri → Large) (p : Hist P) (N : ℕ)
    (A : Set (Word (Option (Base (Fin (u.d+1+1)) (u.A × Prop) S)))) :=
  ∀ e, P e → ∀ n ≥ N,
    ∃ b : Drawing (u.fixedSpec s S) (request p e) Slice.Tri,
      (∀ x ∈ win f n, b.b x = u.insideWord s S (request p e :: p.rows) (f x)) ∧
      b.b '' (win f n)ᶜ = A ∧ b.g = fun x l => slotWord s 0 l.val (f x)

theorem projected : ∃ f p N A, u.Target s S f p N A := by
  obtain ⟨f,draw⟩ := chart (r := u.law) s S 0 u.mark
  obtain ⟨p,N,A,pick⟩ := u.selection s S f
  refine ⟨f,p,N,A,fun e he n hn => ?_⟩
  let j := request p e
  obtain ⟨q,le,big,rows⟩ := MultipleRows.extend p e (max (budget n) j) he
  obtain ⟨r,lr,ev⟩ := pick q le n hn
  have yes : u.law.goal ((u.runs r.rows).val (u.k 0 ^ j)) := by
    refine ⟨j,(lr.2 j ((le_max_right _ _).trans big)).mp ?_,0,?_⟩
    · simp [rows,j]
    simp [Row.pos,k,Tape.scale]
  obtain ⟨M,tail⟩ := eventually_atTop.mp (u.quiet r)
  obtain ⟨t,⟨outside,ht⟩,tm⟩ :=
    ((ev.and (eventually_gt_atTop n)).and (eventually_ge_atTop M)).exists
  obtain ⟨b,hb,hg⟩ := draw j (u.runs r.rows) t yes (fun i l => tail i (tm.trans l))
  refine ⟨b,?_,by rw [hb]; exact outside,hg⟩
  intro x hx
  rw [hb,Function.comp_apply,← rows]
  exact u.match_inside s S (fun a ha =>
    (lr.2 a ((ha.trans (le_max_left _ _)).trans big)).symm) ht hx

theorem models [Fintype u.A] (hr : Ready s S) (ha : Anchors S s.m s.n) (j : ℕ) :
    (P j.unpair.2 ↔ Nonempty (Drawing (u.fixedSpec s S) j Slice.Tri)) ∧
    (P j.unpair.2 ↔ compliant (u.fixedSpec s S) j) := by
  have yes (h : P j.unpair.2) : Nonempty (Drawing (u.fixedSpec s S) j Slice.Tri) := by
    let p : Hist P := ⟨j,[j],by simpa using h⟩
    apply draw_tail
    refine ⟨u.runs p.rows,⟨j,by simp [p],0,?_⟩,u.quiet p⟩
    simp [Row.pos,k,Tape.scale]
  have no (h : compliant (u.fixedSpec s S) j) : P j.unpair.2 := by
    obtain ⟨_,⟨b⟩⟩ := h.model
    exact u.sound _ (b.extract_tail hr ha)
  exact ⟨⟨yes,fun ⟨b⟩ => no b.output⟩,⟨fun h => (yes h).some.output,no⟩⟩

end Plan

open Nat.Partrec

def prog (n : ℕ) : Code := (Encodable.decode n).getD default
def waitFor (e a t : ℕ) :=
  (Code.evaln t (prog e.unpair.1) (Nat.pair e.unpair.2 a)).isSome = true

def universalSet (e : ℕ) := ∃ a, ∀ t, ¬waitFor e a t

theorem universalLevel : SigmaTwo universalSet := by
  have f := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  have x := Primrec.unpair.comp (Primrec.fst.comp f)
  have cp : Primrec prog := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have pp : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  have e := Code.primrec_evaln.comp ((Primrec.snd.pair (cp.comp (Primrec.fst.comp x))).pair
    (pp.comp (Primrec.snd.comp x) (Primrec.snd.comp f)))
  have t := (Primrec.eq.comp (Primrec.option_isSome.comp e) (Primrec.const true)).not
  exact ⟨_,computablePred_iff_computable_decide.mpr t.decide.to_comp,fun _ => Iff.rfl⟩

theorem universalHard (hp : SigmaTwo P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, P e ↔ universalSet (f e) := by
  obtain ⟨p,hp,h⟩ := normal hp
  unfold REPred Partrec at hp
  obtain ⟨c,hc⟩ := Code.exists_code.mp hp
  have pp : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  refine ⟨Nat.pair (Encodable.encode c),pp.comp (Primrec.const _) Primrec.id,fun e => ?_⟩
  rw [h]
  apply exists_congr
  intro a
  have d : (c.eval (Nat.pair e a)).Dom ↔ p (e,a) := by
    change (c.eval (Encodable.encode (e,a))).Dom ↔ _
    rw [hc]
    simp [Part.assert]
  rw [← d,Part.dom_iff_mem]
  simp only [waitFor,Nat.unpair_pair,prog,Encodable.encodek,Option.getD_some,
    Code.evaln_complete,Option.isSome_iff_exists,Option.mem_def]
  push Not
  exact forall_comm

def Complete₂ (Q : ℕ → Prop) := SigmaTwo Q ∧
  ∀ P : ℕ → Prop, SigmaTwo P → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, P e ↔ Q (f e)

theorem lift_universal {Q : ℕ → Prop} (eq : ∀ j, universalSet j.unpair.2 ↔ Q j) :
    Complete₂ Q := by
  constructor
  · obtain ⟨R,r,h⟩ := universalLevel
    let f := fun x : (ℕ × ℕ) × ℕ => ((x.1.1.unpair.2,x.1.2),x.2)
    have hf : Primrec f := ((Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
    exact ⟨_,computablePred_iff_computable_decide.mpr
      (r.decide.comp hf.to_comp),fun x => (eq x).symm.trans (h _)⟩
  intro P h
  obtain ⟨f,hf,H⟩ := universalHard h
  have pp : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  refine ⟨fun x => Nat.pair 0 (f x),pp.comp (Primrec.const _) hf,fun e => ?_⟩
  exact (H e).trans (by simpa only [Nat.unpair_pair] using eq (Nat.pair 0 (f e)))

/-- A single finite template suffices. The input specifies only the length.
This statement allows a family of exact codes satisfying the template. -/
theorem universal_template :
    ∃ (B : Type) (_ : Fintype B) (A : Template B Slot),
      Complete₂ (fun e => Nonempty (Drawing A e Slice.Tri)) ∧
      Complete₂ (compliant A) ∧
      ∀ e, Nonempty (Drawing A e Slice.Tri) ↔ compliant A e := by
  obtain ⟨u⟩ := prepare universalLevel
  let _ := Fintype.ofFinite u.A
  obtain ⟨s⟩ := size_exists u.k (fun j => (prime j.val).one_le)
  obtain ⟨S,hr,ha⟩ := ((ready s).and (anchors s.m s.n)).exists
  have H := u.models s S hr ha
  exact ⟨_,inferInstance,u.fixedSpec s S,lift_universal (fun j => (H j).1),
    lift_universal (fun j => (H j).2),fun j => (H j).1.symm.trans (H j).2⟩

#print axioms universal_template
#print axioms Plan.colours
#print axioms Plan.projected
#print axioms Plan.board
end MultipleRows
end

