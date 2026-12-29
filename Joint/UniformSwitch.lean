import SeparateNames

/-! # Choosing a collision in a uniform self-referential construction

A control program needs to return a witness, since two indices will
be changed simultaneously if the same program reports a collision.
-/
open RealDec NeuralCode
namespace NameFamily
abbrev Program := Nat.Partrec.Code

def accepts {X : Type} [Primcodable X] (e : ℕ) (x : X) :=
  ((parseN e : Program).eval (packN x)).Dom

theorem accepts_re {X : Type} [Primcodable X] :
    REPred (fun z : ℕ × X => accepts z.1 z.2) :=
  (Nat.Partrec.Code.eval_part.comp (parseN_pr.comp Primrec.fst).to_comp
    (Primrec.encode.comp Primrec.snd).to_comp).dom_re

theorem index_of_re {X : Type} [Primcodable X] [Inhabited X]
    {A : X → Prop} (h : REPred A) : ∃ e, ∀ x, accepts e x ↔ A x := by
  have t := (show Partrec _ from h).comp (parseN_pr (A := X)).to_comp
  have g := t.map (g := fun _ _ => (0:ℕ)) (Computable.const _)
  obtain ⟨c,l⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp g)
  refine ⟨packN c,fun x => ?_⟩
  rw [accepts,parse_pack,l]
  simp [parse_pack,Part.assert,Part.map]

variable {X : Type} [Primcodable X]

def sample (e : ℕ) (x : X) (t : ℕ) :=
  bif (Nat.Partrec.Code.evaln t.unpair.2 (parseN e)
      (packN (x,t.unpair.1))).isSome then some t.unpair.1 else none

theorem sample_pr (e : ℕ) : Primrec₂ (sample (X := X) e) := by
  have w : Primrec (fun z : X × ℕ => z.2.unpair) := Primrec.unpair.comp .snd
  have v : Primrec (fun z : X × ℕ => packN (z.1,z.2.unpair.1)) :=
    Primrec.encode.comp ((Primrec.fst (α := X) (β := ℕ)).pair (Primrec.fst.comp w))
  exact Primrec.cond
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp w).pair (.const (parseN e : Program))).pair v)))
    (Primrec.option_some.comp (Primrec.fst.comp w)) (.const none)

theorem sample_iff (e : ℕ) (x : X) (n : ℕ) :
    (∃ t, n ∈ sample e x t) ↔ accepts e (x,n) := by
  constructor
  · rintro ⟨t,u⟩
    unfold sample at u
    simp only [Bool.cond_eq_ite] at u
    split at u
    next h =>
      have v := Option.mem_some_iff.mp u
      subst n
      obtain ⟨k,a⟩ := Option.isSome_iff_exists.mp h
      exact Part.dom_iff_mem.mpr ⟨k,Nat.Partrec.Code.evaln_sound a⟩
    simp at u
  intro h
  obtain ⟨k,u⟩ := Part.dom_iff_mem.mp h
  obtain ⟨s,w⟩ := Nat.Partrec.Code.evaln_complete.mp u
  exact ⟨Nat.pair n s,by simp [sample,Nat.unpair_pair,Option.mem_def.mp w]⟩

theorem pick [Inhabited X] {A : X × ℕ → Prop} (h : REPred A) :
    ∃ F : X →. ℕ, Partrec F ∧ (∀ x, (F x).Dom ↔ ∃ n, A (x,n)) ∧
      ∀ x n, n ∈ F x → A (x,n) := by
  obtain ⟨e,l⟩ := index_of_re h
  refine ⟨_,Partrec.rfindOpt (sample_pr (X := X) e).to_comp,fun x => ?_,fun x n a => ?_⟩
  · rw [Nat.rfindOpt_dom]
    exact ⟨fun ⟨t,n,a⟩ => ⟨n,(l _).mp ((sample_iff _ _ _).mp ⟨t,a⟩)⟩,
      fun ⟨n,a⟩ => by
        obtain ⟨t,v⟩ := (sample_iff _ _ _).mpr ((l _).mpr a)
        exact ⟨t,n,v⟩⟩
  exact (l _).mp ((sample_iff _ _ _).mp (Nat.rfindOpt_spec a))

end NameFamily
#print axioms NameFamily.index_of_re
#print axioms NameFamily.pick

/-! # One control can direct two presentations to opposite spectra -/
open NeuralCode RealDec PathSplice NeuralCode.SizeBound
namespace NameFamily
abbrev Request := (ℕ × ℕ) × ℕ

def winner (x t : ℕ) :=
  (Nat.Partrec.Code.evaln t (parseN x) 0).getD 0

theorem winner_pr : Primrec₂ winner :=
  Primrec.option_getD.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.snd.pair (parseN_pr.comp Primrec.fst)).pair (.const 0))) (.const 0)

theorem winner_eq {x m t : ℕ} (a : m ∈ (parseN x : Program).eval 0)
    (b : PathSplice.hit x t = true) : winner x t = m := by
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp b
  have u := Part.mem_unique (Nat.Partrec.Code.evaln_sound h) a
  simp [winner,h,u]

def assign (u v w n : ℕ) := bif decide (w = n) then u else v

def direct (u v : ℕ) (r : Request) (L : Bits) :=
  let x := r.1.2
  bif PathSplice.hit x L.length then
    (assign u v (winner x L.length) r.2, L.drop (offset x L.length))
  else (r.1.1,L)

theorem direct_pr (u v : ℕ) : Primrec₂ (direct u v) := by
  have i : Primrec (fun z : Request × Bits => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have x : Primrec (fun z : Request × Bits => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp .fst)
  have n : Primrec (fun z : Request × Bits => z.1.2) := Primrec.snd.comp .fst
  have t : Primrec (fun z : Request × Bits => z.2.length) := Primrec.list_length.comp .snd
  have a := Primrec.cond (Primrec.eq.decide.comp (winner_pr.comp x t) n)
    (Primrec.const u) (Primrec.const v)
  exact Primrec.cond (hit_pr.comp x t)
    (a.pair (Primrec.list_drop.comp (offset_pr.comp x t) .snd)) (i.pair .snd)

def proposed (u v : ℕ) (r : Request) (L : Bits) :=
  allowedAt (direct u v r L).1 (direct u v r L).2

theorem plans (u v : ℕ) : ∃ F : Request → ℕ, Primrec F ∧
    ∀ r, allowedAt (F r) = proposed u v r := by
  have p := (direct_pr u v).comp (parseN_pr.comp (Primrec.fst (α := ℕ) (β := Bits))) .snd
  have h := (Nat.Partrec.Code.eval_part.comp
    (parseN_pr.comp (Primrec.fst.comp p)).to_comp
    (Primrec.encode.comp (Primrec.snd.comp p)).to_comp).dom_re
  have e : REPred (fun z : ℕ × Bits => ¬proposed u v (parseN z.1) z.2) :=
    h.of_eq fun _ => by simp [proposed,allowedAt,packN]
  obtain ⟨f,t,w⟩ := indices_of_family (P := fun i => proposed u v (parseN i)) e
  exact ⟨fun r => f (packN r),t.comp Primrec.encode,fun r => by rw [w,parse_pack]⟩

theorem quiet (u v i x n : ℕ) (h : ¬halt x) :
    proposed u v ((i,x),n) = allowedAt i := by
  funext L
  simp [proposed,direct,inert h]

theorem reroute (u v i x n w : ℕ) (h : w ∈ (parseN x : Program).eval 0) :
    proposed u v ((i,x),n) = rules i (assign u v w n) x := by
  funext L
  cases a : PathSplice.hit x L.length with
  | false => simp [proposed,direct,PathSplice.rules,a]
  | true => simp [proposed,direct,PathSplice.rules,a,winner_eq h a]

end NameFamily
#print axioms NameFamily.plans
#print axioms NameFamily.reroute

/-! # A single fixed point for every comparison index and every input -/
open NeuralCode RealDec PathSplice NeuralCode.SizeBound
namespace NameFamily

def candidate (F : Request → ℕ) (c : Program) (b n : ℕ) :=
  F ((b.unpair.2,selfIndex c b),n)

def alert (F : Request → ℕ) (c : Program) (b n : ℕ) :=
  ∃ m < n, accepts b.unpair.1 (candidate F c b n,candidate F c b m)

theorem candidate_pr {F : Request → ℕ} (t : Primrec F)
    {X : Type} [Primcodable X] {c : X → Program} {b n : X → ℕ}
    (r : Primrec c) (s : Primrec b) (u : Primrec n) :
    Primrec (fun x => candidate F (c x) (b x) (n x)) :=
  t.comp (((Primrec.snd.comp (Primrec.unpair.comp s)).pair (self_pr.comp r s)).pair u)

theorem alert_re {F : Request → ℕ} (t : Primrec F) :
    REPred (fun z : (Program × ℕ) × ℕ => alert F z.1.1 z.1.2 z.2) := by
  let D := ((Program × ℕ) × ℕ) × ℕ
  have c : Primrec (fun z : D => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp .fst)
  have b : Primrec (fun z : D => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp .fst)
  have n : Primrec (fun z : D => z.1.2) := Primrec.snd.comp .fst
  have m : Primrec (fun z : D => z.2) := Primrec.snd
  have r := (Primrec.fst.comp (Primrec.unpair.comp b)).pair
    ((candidate_pr t c b n).pair (candidate_pr t c b m))
  have v := PositiveInfo.Pos.re (A := fun _ => True)
    (Primrec.nat_lt.comp m n).computablePred.to_re
  exact plain (v.and ((PositiveInfo.Pos.re accepts_re).pre r)).ex

theorem controller {F : Request → ℕ} (t : Primrec F) :
    ∃ c : Program, ∀ b,
      (halt (selfIndex c b) ↔ ∃ n, alert F c b n) ∧
      ∀ n, n ∈ (parseN (selfIndex c b) : Program).eval 0 → alert F c b n := by
  obtain ⟨f,r,l,d⟩ := pick (alert_re t)
  have p : Partrec₂ (fun (c : Program) (i : ℕ) => f (c,i.unpair.1)) :=
    r.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp .snd))).to_comp
  obtain ⟨c,g⟩ := Nat.Partrec.Code.fixed_point₂ p
  refine ⟨c,fun b => ?_⟩
  have h : (parseN (selfIndex c b) : Program).eval 0 = f (c,b) := by
    rw [selfIndex,parse_pack,Nat.Partrec.Code.eval_curry,g]
    simp
  rw [halt,h]
  exact ⟨l (c,b),d (c,b)⟩

end NameFamily
#print axioms NameFamily.controller

/-! # Uniform avoidance without deciding any property of the original path class -/
open NeuralCode RealDec PathSplice NeuralCode.SizeBound
namespace NameFamily

def Like (p u : ℕ) := PathSplice.Live p ∧
  ∀ Y, ComputesBranch Y (allowedAt p) ↔ ComputesBranch Y (allowedAt u)

def Excludes (e u v : ℕ) :=
  ∀ p q, Like p u → Like q v → ¬accepts e (p,q)

theorem directed {u v i x n w k : ℕ} (a : PathSplice.Live i)
    (b : PathSplice.Live (assign u v w n))
    (s : w ∈ (parseN x : Program).eval 0)
    (h : allowedAt k = proposed u v ((i,x),n)) : Like k (assign u v w n) := by
  have t : halt x := Part.dom_iff_mem.mpr ⟨w,s⟩
  obtain ⟨l,d⟩ := changed i (assign u v w n) t
  have g := h.trans ((reroute u v i x n w s).trans d)
  refine ⟨?_,fun Y => ?_⟩
  · unfold PathSplice.Live
    rw [g]
    obtain ⟨_,p⟩ := a
    obtain ⟨_,q⟩ := b
    exact ⟨_,merge_path p q _⟩
  rw [g]
  exact PathSplice.oracle a l Y

abbrev Family := ℕ → ℕ → ℕ → ℕ

def Uniform (z : Family) :=
  Primrec (fun a : (ℕ × ℕ) × ℕ => z a.1.1 a.1.2 a.2)

theorem universal {u v : ℕ} (s : PathSplice.Live u) (t : PathSplice.Live v) :
    ∃ z : Family, Uniform z ∧ ∀ e i, Excludes e u v → PathSplice.Live i →
      (∀ n, allowedAt (z e i n) = allowedAt i) ∧
      ∀ n m, m < n → ¬accepts e (z e i n,z e i m) := by
  obtain ⟨F,p,h⟩ := plans u v
  obtain ⟨c,r⟩ := controller p
  let z : Family := fun e i => candidate F c (Nat.pair e i)
  refine ⟨z,?_,fun e i d a => ?_⟩
  · have l : Primrec (fun b : (ℕ × ℕ) × ℕ => Nat.pair b.1.1 b.1.2) :=
      Primrec.encode.comp (Primrec.fst (α := ℕ × ℕ))
    exact candidate_pr p (.const c) l .snd
  let b := Nat.pair e i
  let x := selfIndex c b
  have y (n : ℕ) : allowedAt (z e i n) = proposed u v ((i,x),n) := by
    unfold z candidate
    rw [h,Nat.unpair_pair]
  have j (n : ℕ) : alert F c b n ↔ ∃ m < n, accepts e (z e i n,z e i m) := by
    unfold alert b
    rw [Nat.unpair_pair]
  have no : ¬halt x := by
    intro l
    obtain ⟨n,w⟩ := Part.dom_iff_mem.mp l
    obtain ⟨m,g,k⟩ := (j n).mp ((r b).2 _ w)
    have d₁ : assign u v n n = u := by simp [assign]
    have d₂ : assign u v n m = v := by simp [assign,ne_of_gt g]
    have v₁ := directed (w := n) a (by rw [d₁];exact s) w (y n)
    have v₂ := directed (w := n) a (by rw [d₂];exact t) w (y m)
    rw [d₁] at v₁
    rw [d₂] at v₂
    exact d _ _ v₁ v₂ k
  exact ⟨fun n => (y n).trans (quiet _ _ _ _ _ no),fun n m g l =>
    no ((r b).1.mpr ⟨n,(j n).mpr ⟨m,g,l⟩⟩)⟩

end NameFamily
#print axioms NameFamily.universal

