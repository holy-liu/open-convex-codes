import EffectiveBoard

/-! # Universal traces on quadratic projective curves

In every realization of one exact finite code a fixed union of labels
extends a universal partial binary specification along a sampled curve.
A separate lemma gives recovery from c.e. open labels and computable
approximations to the sampled orbit, with that hypothesis explicit.
-/

open Filter GridCode GridCode.Board GridCode.Pen Nat.Partrec
open scoped Classical
noncomputable section
namespace OrbitRead
open QuantCover.Lattice

/-- Computable approximations with a common rational denominator per vector. -/
def computablePoints {d : ℕ} (x : ℕ → Space d) :=
  ∃ f : ℕ × ℕ → (ℕ × RatTest.Vertex), Computable f ∧
    ∀ j n, dist (RatTest.point d (f (j,n)).1 (f (j,n)).2) (x j) ≤ CEBalls.rad n

theorem enumerate {q : ℕ → ℕ → Prop}
    (h : ComputablePred (fun p : ℕ × ℕ => q p.1 p.2)) :
    REPred (fun x => ∃ n, q x n) := by
  have r : Computable₂ (fun x n => decide (q x n)) := h.decide.to₂
  have u : Partrec₂ (fun x n => Part.some (decide (q x n))) := r
  apply (Partrec.rfind u).dom_re.of_eq
  intro x
  apply Nat.rfind_dom.trans
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨n,of_decide_eq_true (Part.mem_some_iff.mp h).symm⟩
  rintro ⟨n,h⟩
  exact ⟨n,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

open CEBalls in
theorem membership {d : ℕ} {x : ℕ → Space d} (h : computablePoints x)
    (c : Code) (i : ℕ) : REPred (fun n => x n ∈ region c d i) := by
  obtain ⟨f,hf,b⟩ := h
  let q := fun j n => hit c i n (RatTest.point d (f (j,n)).1 (f (j,n)).2) (rad n)
  have pr : ComputablePred (fun p : ℕ × ℕ => q p.1 p.2) := by
    have s := Primrec.fst (α := ℕ) (β := ℕ × RatTest.Vertex)
    have t := hit_pr (Primrec.const c) (Primrec.const i) s (Primrec.const d)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) (RatTest.rcInv s)
    exact computablePred_iff_computable_decide.mpr
      (t.decide.to_comp.comp (Computable.snd.pair hf))
  apply (enumerate (q := q) pr).of_eq
  intro j
  constructor
  · rintro ⟨n,hn⟩
    exact of_hit hn (by rw [dist_comm]; exact b j n)
  intro hj
  obtain ⟨s,r,hr,hit⟩ := thick hj
  have e := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop s).and
    (e.eventually (gt_mem_nhds (half_pos hr)))).exists
  change rad n < r / 2 at hl
  exact ⟨n,shift hit hn (by linarith [b j n])⟩

theorem unionRE {p q : ℕ → Prop} (h : REPred p) (g : REPred q) :
    REPred (fun n => p n ∨ q n) := by
  obtain ⟨a,ha,ea⟩ := Board.Check.approx h
  obtain ⟨b,hb,eb⟩ := Board.Check.approx g
  have t : PrimrecRel (fun j n => a j n ∨ b j n) := PrimrecPred.or ha hb
  exact (Board.Check.enumerate t).of_eq (by simp only [ea,eb,exists_or]; simp)

theorem uniqueRead {T : Type} [Finite T] (f : ℕ → T)
    (r : ∀ t, REPred (fun n => f n = t)) (bit : T → Prop) :
    ComputablePred (fun n => bit (f n)) := by
  let _ := Fintype.ofFinite T
  have any (p : T → Prop) : REPred (fun n => p (f n)) := by
    have ex (s : Finset T) : REPred (fun n => ∃ a ∈ s, f n = a ∧ p a) := by
      induction s using Finset.induction_on with
      | empty =>
        have c : ComputablePred (fun _ : ℕ => False) :=
          computablePred_iff_computable_decide.mpr (Computable.const false)
        exact c.to_re.of_eq (by simp)
      | insert a s _ ih =>
        by_cases eq : p a
        · exact (unionRE (r a) ih).of_eq (by simp; grind)
        exact ih.of_eq (by simp; grind)
    exact (ex Finset.univ).of_eq (by simp)
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨any bit,any (fun a => ¬bit a)⟩

open Board.Drawing
variable {J T : Type} {k : J → ℕ} {s : Size k} {S : TestSet} {r : Rules J T}
    {i : J} {e d : ℕ} {bad : T → Prop}

theorem extractParts (u : Drawing (tailSpec s S r i bad) e (Space d))
    (w : World s S r u.plain.dev u.plain.pane) (center : w.l.frame.vy ∈ u.zone) :
    r.goal (w.partialRun.val (k i ^ e)) ∧
      ∀ᶠ n in atTop, Reach k n → ¬bad (w.partialRun.val n) := by
  have R := w.R
  constructor
  · have n := Reach.pow (k := k) i e
    have hx := u.plain.present.inside _ _ (w.inside n)
    obtain ⟨p,b,j,h,g,g'⟩ := (u.plain.legal (down (w.a.X (↑(k i ^ e : ℕ))))).2.2
    have t := u.plain.reads hx h
    exact (w.clean n t).last i j b g' (w.tile _)
      ((u.plain.flags hx g none .base).mp (u.plain.hit w (Fin.last e))) ((t _ _).mp (w.carries n))
  · filter_upwards [w.a.tail u.openZone center] with n hn
    intro reach
    have hx := u.plain.present.inside _ _ (w.inside reach)
    obtain ⟨p,b,N,h,_,few⟩ := (u.legal (down (w.a.X n))).1
    have g : u.plain.b (down (w.a.X n)) = mainWord s S b p := by
      change strip (u.b _) = _
      rw [h]
      rfl
    have z := R.z.zero u.plain.profiles (u.plain.matchWord hx g) (w.a.zX n)
    have hot : u.b (down (w.a.X n)) none := hn.2
    rw [h] at hot
    have t := u.plain.reads hx g
    exact high (w.clean reach t) z hot ((t _ _).mp (w.carries reach)) few

theorem identifies (u : Drawing (tailSpec s S r i bad) e (Space d))
    (w : World s S r u.plain.dev u.plain.pane) (n : ℕ) (h : Reach k n) (t : T) :
    w.partialRun.val n = t ↔ u.plain.b (down (w.a.X n)) (.inr (color t,.base)) := by
  have hx := u.plain.present.inside _ _ (w.inside h)
  obtain ⟨p,b,_,g,_,_⟩ := (u.plain.legal (down (w.a.X n))).2.2
  have c := u.plain.reads hx g
  obtain ⟨t₀,unique⟩ := (w.clean h c).unique b.val
  have a := (unique _).mp ((c _ _).mp (w.carries h))
  rw [g]
  change w.tile n = t ↔ shade (Model.Hue s.d b.val t) .base p.1.1
  rw [unique,a,eq_comm]

/-- Only the colour labels need c.e. presentations for this direction. -/
def presented (u : Drawing (tailSpec s S r i bad) e (Space d)) :=
  ∀ t : T, ∃ c l, ∀ x, u.plain.b x (.inr (color t,.base)) ↔ x ∈ CEBalls.region c d l

theorem trace [Finite T] (u : Drawing (tailSpec s S r i bad) e (Space d))
    (w : World s S r u.plain.dev u.plain.pane)
    (ce : presented u) (f : ℕ → ℕ) (reach : ∀ j, Reach k (f j))
    (eff : computablePoints (fun j => down (w.a.X (f j)))) (bit : T → Prop) :
    ComputablePred fun j => bit (w.partialRun.val (f j)) := by
  refine uniqueRead (fun j => w.partialRun.val (f j)) (fun t => ?_) bit
  obtain ⟨c,l,hl⟩ := ce t
  exact (membership eff c l).of_eq (fun j => ((identifies u w _ (reach j) t).trans (hl _)).symm)

open EffectiveBoard

theorem recovery (b : Kit) {s : Size b.k}
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d))
    (w : World s S b.law u.plain.dev u.plain.pane)
    (center : w.l.frame.vy ∈ u.zone) (ce : presented u)
    (eff : ∀ t, computablePoints (fun j => down (w.a.X (Kit.index e j t)))) :
    BinaryExtension.solvable (program e) := by
  obtain ⟨goal,tail⟩ := extractParts u w center
  apply b.from_bits w.partialRun goal tail
  intro t
  exact trace u w ce (fun j => Kit.index e j t)
    (fun j => by rw [← b.coordinate]; exact Tape.addr_reach _ _) (eff t) b.bit

/-- Output 0 forces membership. Every other output forces nonmembership.
Divergent computations place no requirement on this sequence. -/
def Universal (p : ℕ → Prop) :=
  ∀ (c : Code) (j v : ℕ), v ∈ c.eval j →
    (p (Nat.pair (Encodable.encode c) j) ↔ v = 0)

theorem not_computable {p : ℕ → Prop} (h : Universal p) : ¬ComputablePred p := by
  intro comp
  have pp : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  let f := fun j => if p (Nat.pair j j) then 1 else 0
  have cf : Computable f := by
    apply (Computable.cond (comp.decide.comp (pp.comp Primrec.id Primrec.id).to_comp)
      (Computable.const (1:ℕ)) (Computable.const 0)).of_eq
    intro j
    by_cases u : p (Nat.pair j j) <;> simp [f,u]
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp cf.partrec)
  let n := Encodable.encode c
  have bad := h c n (f n) (by rw [hc]; exact Part.mem_some _)
  change p (Nat.pair n n) ↔ f n = 0 at bad
  by_cases u : p (Nat.pair n n) <;> simp [f,u] at bad

theorem reader : ∃ e, ∀ (c : Code) (j : ℕ),
    (program e).eval (Nat.pair (Encodable.encode c) j) = c.eval j := by
  have p := Code.eval_part.comp
    ((CEBalls.unpack_pr (α := Code)).comp (Primrec.fst.comp Primrec.unpair)).to_comp
    (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨a,ha⟩ := Code.exists_code.mp (Partrec.nat_iff.mp p)
  exact ⟨Encodable.encode a,fun c j => by simp only [program,CEBalls.full,ha,Nat.unpair_pair]⟩

/-- A homogeneous quadratic curve, sampled on a geometric progression. -/
def curve (v x y : Space d × ℝ) (m : ℕ) : Space d × ℝ :=
  v + ((m:ℝ)-1) • x + ((m:ℝ)^2-1) • y

def path (v x y : Space d × ℝ) (a b j : ℕ) :=
  down (curve v x y (b^j*a))

def ReadsUniversal (f : Space d → Prop) (b : ℕ) :=
  ∃ (v x y : Space d × ℝ) (a : ℕ), 0 < a ∧ 0 < y.2 ∧
    (∀ j : ℕ, 0 < (curve v x y (b^j*a)).2) ∧
    Universal (fun j => f (path v x y a b j))

def gate {T J : Type} {S : TestSet} (p : T → Prop)
    (z : Word (Option (Base J T S))) (m : Prop) :=
  z (some (.inr (carrier,.base))) → ¬z (some (.inr (exceptional,.base))) →
    (m ↔ ∃ t, p t ∧ z (some (.inr (color t,.base))))

theorem forcedGate (b : Kit) {s : Size b.k}
    (R : Ready s S) (A : Anchors S s.m s.n)
    (univ : ∀ (c : Code) j, (program e).eval (Nat.pair (Encodable.encode c) j) = c.eval j)
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d)) :
    ∀ M : Space d → Prop, (∀ x, gate b.bit (u.b x) (M x)) → ReadsUniversal M (Tape.factor 1) := by
  intro M hg
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S b.law u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  obtain ⟨goal,tail⟩ := extractParts u w center
  obtain ⟨t,ht⟩ := b.startLive w.partialRun goal tail
  have reach (j : ℕ) : Reach b.k (Kit.index e j t) := by
    rw [← b.coordinate]; exact Tape.addr_reach _ _
  refine ⟨w.a.p,w.l.frame.vx,w.l.frame.vy,Kit.rootAt e t,
    Nat.mul_pos (pow_pos (Tape.prime 2).pos _) (pow_pos (Tape.prime 0).pos _),
    center.1,fun j => (u.plain.present.inside _ _ (w.inside (reach j))).1,?_⟩
  intro c j v hv
  let m := Nat.pair (Encodable.encode c) j
  have h : v ∈ (program e).eval m := by unfold m; rwa [univ]
  obtain ⟨n,hn⟩ := Code.evaln_complete.mp h
  obtain ⟨lane,on,eq⟩ := b.persist w.partialRun (ht m) (le_max_left t n)
  have key := eq.trans (b.readBit w.partialRun e m _ v lane on
    (Code.evaln_mono (le_max_right t n) hn))
  have iden (z : b.T) := identifies u w _ (reach m) z
  have hx := u.plain.present.inside _ _ (w.inside (reach m))
  obtain ⟨p,r,_,g,_,_⟩ := (u.plain.legal (down (w.a.X (Kit.index e m t)))).2.2
  have hc := w.clean (reach m) (u.plain.reads hx g)
  have G : gate b.bit (u.b (down (w.a.X (Kit.index e m t))))
      (M (down (w.a.X (Kit.index e m t)))) := hg _
  have act : u.plain.b (down (w.a.X (Kit.index e m t))) (.inr (carrier,.base)) := by
    rw [g]; exact hc.active
  have off : ¬u.plain.b (down (w.a.X (Kit.index e m t))) (.inr (exceptional,.base)) := by
    rw [g]; exact hc.clear
  refine (G act off).trans ?_
  change (∃ z, b.bit z ∧ u.plain.b (down (w.a.X (Kit.index e m t))) (.inr (color z,.base))) ↔ _
  simp only [← iden]
  exact ⟨fun ⟨z,hz,hz'⟩ => key.mp (by subst z; exact hz),fun hv => ⟨_,key.mpr hv,rfl⟩⟩

theorem forced (b : Kit) {s : Size b.k}
    (R : Ready s S) (A : Anchors S s.m s.n)
    (univ : ∀ (c : Code) j, (program e).eval (Nat.pair (Encodable.encode c) j) = c.eval j)
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d)) :
    ReadsUniversal (fun x => ∃ t, b.bit t ∧ u.plain.b x (.inr (color t,.base))) (Tape.factor 1) :=
  forcedGate b R A univ u _ (fun _ _ _ => Iff.rfl)

open Set
theorem recoverDrawing {B H : Type} [Fintype B] [Fintype H] {A : Template B H}
    {L : Board.Lists} (ok : A.Valid e L) (f : Space d → Fin (width B H e) → Prop)
    (reg : ∀ t, Region (fun x => f x t)) (m : ListsMatch f L) :
    ∃ u : Drawing A e (Space d), ∀ x z, u.b x z = f x (ord B H e (.inl z)) := by
  obtain ⟨h,t⟩ := ok
  let b (x : Space d) (a : B) := f x (ord B H e (.inl a))
  let g (x : Space d) (j : Fin (e+1)) (a : H) := f x (ord B H e (.inr (j,a)))
  have rd {x l} (v : ∀ j, f x j ↔ j.val ∈ l) :
      b x = baseList B l ∧ g x = fun j => unitList B H j.val l :=
    ⟨funext fun a => propext (v _),funext fun j => funext fun a => propext (v _)⟩
  refine ⟨⟨b,g,fun _ => reg _,fun _ _ => reg _,?_,?_,?_⟩,fun _ _ => rfl⟩
  · obtain ⟨x,p⟩ := m.2 [] (List.mem_cons_self ..)
    obtain ⟨bx,gx⟩ := rd p
    refine ⟨x,?_,?_⟩
    · funext a; simp [bx,baseList,blank]
    · funext j a; simp [gx,unitList,blank]
  · intro x
    obtain ⟨l,hl,v⟩ := m.1 x
    rw [(rd v).1,(rd v).2]
    exact h l hl
  · suffices range b = {y | ∃ l ∈ ([] :: L), baseList B l = y} from this.symm ▸ t
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨l,hl,v⟩ := m.1 x
      exact ⟨l,hl,(rd v).1.symm⟩
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨x,v⟩ := m.2 l hl
      exact ⟨x,(rd v).1⟩


def family {n : ℕ} (L : List (List ℕ)) (U : Fin n → Set (Space d)) :=
  (∀ t, IsOpen (U t) ∧ Convex ℝ (U t)) ∧
  (∀ x, ∃ l ∈ []::L, ∀ i, x ∈ U i ↔ i.val ∈ l) ∧
  (∀ l ∈ []::L, ∃ x, ∀ i, x ∈ U i ↔ i.val ∈ l)

theorem same {n : ℕ} {L : Board.Lists} :
    Board.fixed d (n,L) ↔ ∃ U : Fin n → Set (Space d), family L U := by
  rw [RatTest.as_sets]
  constructor
  · rintro ⟨U,o,c,h⟩
    refine ⟨U,fun i => ⟨o i,c i⟩,?_,?_⟩
    · intro x
      obtain ⟨l,m,eq⟩ := (h {i | x ∈ U i}).mpr ⟨x,rfl⟩
      exact ⟨l,m,fun i => (Set.ext_iff.mp eq i).symm⟩
    intro l hl
    obtain ⟨x,hx⟩ := (h (RatTest.word n l)).mp ⟨l,hl,rfl⟩
    exact ⟨x,Set.ext_iff.mp hx⟩
  rintro ⟨U,h,go,back⟩
  refine ⟨U,fun i => (h i).1,fun i => (h i).2,fun W => ?_⟩
  constructor
  · rintro ⟨l,m,rfl⟩
    obtain ⟨x,hx⟩ := back _ m
    exact ⟨x,Set.ext hx⟩
  rintro ⟨x,rfl⟩
  obtain ⟨l,hl,a⟩ := go x
  exact ⟨l,hl,Set.ext (fun i => (a i).symm)⟩

theorem universal_code :
    ∃ (n : ℕ) (L : List (List ℕ)) (I : Set (Fin n)) (b : ℕ),
      b.Prime ∧ (∃ U : Fin n → Set (Space 3), family L U) ∧
      ∀ d (U : Fin n → Set (Space d)), family L U →
        ReadsUniversal (fun x => ∃ i ∈ I, x ∈ U i) b := by
  obtain ⟨b⟩ := kit
  let _ := Fintype.ofFinite b.T
  obtain ⟨e,he⟩ := reader
  obtain ⟨s⟩ := size_exists b.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨S,hr,ha⟩ := ((ready s).and (anchors s.m s.n)).exists
  obtain ⟨u⟩ := draw_tail (b.ordinary e) s S
  obtain ⟨L,valid,fixed⟩ := u.fixedOutput (by decide : 3 ≤ 3)
  let B := Option (Base b.J b.T S)
  let pick := fun t : b.T => ord B Slot e (.inl (some (.inr (color t,.base))))
  refine ⟨width B Slot e,L,pick '' {t | b.bit t},Tape.factor 1,Tape.prime 1,
    same.mp fixed,?_⟩
  intro d U h
  obtain ⟨v,hv⟩ := recoverDrawing valid (fun x i => x ∈ U i)
    (fun t => h.1 t) h.2
  have eq : (fun x => ∃ i ∈ pick '' {t | b.bit t}, x ∈ U i) =
      (fun x => ∃ t, b.bit t ∧ v.plain.b x (.inr (color t,.base))) := by
    funext x
    apply propext
    have a (t : b.T) : v.plain.b x (.inr (color t,.base)) = (x ∈ U (pick t)) :=
      hv x (some (.inr (color t,.base)))
    simp only [a]
    exact ⟨fun ⟨_,⟨t,h,rfl⟩,m⟩ => ⟨t,h,m⟩,fun ⟨t,h,m⟩ => ⟨_,⟨t,h,rfl⟩,m⟩⟩
  rw [eq]
  exact forced b hr ha he v

#print axioms recovery
#print axioms universal_code
#print axioms not_computable
#print axioms forcedGate
end OrbitRead
end

