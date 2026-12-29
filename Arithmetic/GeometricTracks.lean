import SingleLabel

/-! # Arithmetic progressions in a universal boundary trace

Use a prime valuation in place of the pairing function for distributing
the computations. Each program gets an entire arithmetic progression
of indices and therefore its own exact geometric sequence of parameters.
-/

open Filter GridCode GridCode.Board GridCode.Tape GridCode.Pen Nat.Partrec
open GridCode.Tape.Effective
open scoped Classical
noncomputable section
namespace GeometricTracks
open EffectiveBoard OrbitRead SingleLabel QuantCover.Lattice Set Topology

abbrev a := Tape.factor 0
def tag (m j : ℕ) := a^m * (a*j+1)
def row (n : ℕ) := Tape.point n 0
def col (n : ℕ) := n / a^(row n) / a

theorem row_tag (m j) : row (tag m j) = m := by
  induction m with
  | zero =>
    have no : ¬a ∣ (a*j+1) := fun h =>
      (Tape.prime 0).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right a j)).mpr h)
    simpa only [row,tag,pow_zero,one_mul,Tape.point_at] using
      Nat.factorization_eq_zero_of_not_dvd no
  | succ m ih =>
    have h : 0 < tag m j := Nat.mul_pos (pow_pos (Tape.prime 0).pos _) (Nat.succ_pos _)
    have eq : tag (m+1) j = factor 0 * tag m j := by simp [tag,pow_succ',mul_assoc,a]
    rw [eq,row,point_mul 0 _ h,here]
    exact congrArg Nat.succ ih

theorem col_tag (m j) : col (tag m j) = j := by
  rw [col,row_tag,tag,Nat.mul_div_cancel_left _ (pow_pos (Tape.prime 0).pos _),
    Nat.mul_add_div (Tape.prime 0).pos,Nat.div_eq_of_lt (Tape.prime 0).one_lt,add_zero]

def track (m : ℕ) := a^m
def stride (m : ℕ) := a^m * a

theorem affine (m j : ℕ) : tag m j = track m + stride m * j := by
  unfold tag track stride
  ring

def Interpreter (P : ℕ → Prop) :=
  ∀ (c : Code) (j v : ℕ), v ∈ c.eval j →
    (P (tag (Encodable.encode c) j) ↔ v = 0)

theorem readerA : ∃ e, ∀ (c : Code) (j : ℕ),
    (program e).eval (tag (Encodable.encode c) j) = c.eval j := by
  have pr : Primrec row := valuation 0
  have pc : Primrec col := Primrec.nat_div.comp
    (Primrec.nat_div.comp Primrec.id (power.comp (Primrec.const _) pr)) (Primrec.const _)
  have p := Code.eval_part.comp ((CEBalls.unpack_pr (α := Code)).comp pr).to_comp pc.to_comp
  obtain ⟨v,hv⟩ := Code.exists_code.mp (Partrec.nat_iff.mp p)
  exact ⟨Encodable.encode v,fun c j => by
    simp only [program,CEBalls.full,hv,row_tag,col_tag]⟩

theorem diagonal {P : ℕ → Prop} (h : Interpreter P) : ¬ComputablePred P := by
  intro comp
  have pp : Primrec (fun n => tag n n) :=
    Primrec.nat_mul.comp (power.comp (Primrec.const _) Primrec.id)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.id))
  let f := fun j => if P (tag j j) then 1 else 0
  have cf : Computable f := by
    apply (Computable.cond (comp.decide.comp pp.to_comp)
      (Computable.const (1:ℕ)) (Computable.const 0)).of_eq
    intro j
    by_cases u : P (tag j j) <;> simp [f,u]
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp cf.partrec)
  let n := Encodable.encode c
  have bad := h c n (f n) (by rw [hc]; exact Part.mem_some _)
  change P (tag n n) ↔ f n = 0 at bad
  by_cases u : P (tag n n) <;> simp [f,u] at bad

def Separates (P : ℕ → Prop) :=
  ∀ A B : ℕ → Prop, REPred A → REPred B → (∀ j, A j → ¬B j) →
    ∃ l k : ℕ, 0 < l ∧ 0 < k ∧
      ∀ j, (A j → P (l+k*j)) ∧ (B j → ¬P (l+k*j))

theorem separates {P : ℕ → Prop} (h : Interpreter P) : Separates P := by
  intro A B hA hB dis
  obtain ⟨p,hp,eq⟩ := Board.Check.approx hA
  obtain ⟨q,hq,eq'⟩ := Board.Check.approx hB
  let g := fun j t => if p j t then some 0 else if q j t then some 1 else (Option.none : Option ℕ)
  have cg : Primrec₂ g := Primrec.ite hp (Primrec.const _)
    (Primrec.ite hq (Primrec.const _) (Primrec.const _))
  obtain ⟨c,hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.rfindOpt (f := g) cg.to_comp))
  let m := Encodable.encode c
  refine ⟨track m,stride m,pow_pos (Tape.prime 0).pos _,
    Nat.mul_pos (pow_pos (Tape.prime 0).pos _) (Tape.prime 0).pos,fun j => ?_⟩
  rw [← affine]
  have read (t v) (hv : v ∈ g j t) : P (tag m j) ↔ v = 0 := by
    obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨t,v,hv⟩)
    obtain ⟨s,hs⟩ := Nat.rfindOpt_spec hu
    have classify (n w : ℕ) (hw : w ∈ g j n) : (w = 0 ∧ A j) ∨ (w = 1 ∧ B j) := by
      unfold g at hw
      split at hw
      · next y => exact Or.inl ⟨(Option.mem_some_iff.mp hw).symm,(eq j).mpr ⟨n,y⟩⟩
      split at hw
      · next y => exact Or.inr ⟨(Option.mem_some_iff.mp hw).symm,(eq' j).mpr ⟨n,y⟩⟩
      contradiction
    have same : u = v := by
      have h₁ := classify s u hs
      have h₂ := classify t v hv
      have h₃ := dis j
      grind
    exact h c j v (by rw [hc,← same]; exact hu)
  constructor
  · intro x
    obtain ⟨t,ht⟩ := (eq j).mp x
    exact (read t 0 (by simp [g,ht])).mpr rfl
  intro y z
  obtain ⟨t,ht⟩ := (eq' j).mp y
  have np : ¬p j t := fun x => dis j ((eq j).mpr ⟨t,x⟩) y
  exact Nat.one_ne_zero ((read t 1 (by simp [g,ht,np])).mp z)

open Board.Drawing
variable {d : ℕ} {e : ℕ} {S : TestSet}
def Arc (f : Space d → Prop) (b : ℕ) :=
  ∃ (v x y : Space d × ℝ) (a : ℕ), 0 < a ∧ 0 < y.2 ∧
    (∀ j : ℕ, 0 < (curve v x y (b^j*a)).2) ∧
    Interpreter (fun j => f (path v x y a b j))

theorem forceArc (b : Kit) {s : Size b.k}
    (R : Ready s S) (A : Anchors S s.m s.n)
    (univ : ∀ (c : Code) j, (program e).eval (tag (Encodable.encode c) j) = c.eval j)
    (u : Drawing (tailSpec s S b.law 0 b.bad) e (Space d)) :
    ∀ M : Space d → Prop, (∀ x, gate b.bit (u.b x) (M x)) → Arc M (Tape.factor 1) := by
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
  let m := tag (Encodable.encode c) j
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


theorem label :
    ∃ (n : ℕ) (L : List (List ℕ)) (i : Fin n) (b : ℕ),
      b.Prime ∧ (∃ U : Fin n → Set (Space 3), family L U) ∧
      ∀ d (U : Fin n → Set (Space d)), family L U →
        Arc (fun x => x ∈ U i) b := by
  obtain ⟨b⟩ := kit
  let _ := Fintype.ofFinite b.T
  obtain ⟨e,he⟩ := readerA
  obtain ⟨s⟩ := size_exists b.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨S,hr,ha⟩ := ((ready s).and (anchors s.m s.n)).exists
  obtain ⟨u⟩ := SingleLabel.source (b.ordinary e) s S b.bit
  obtain ⟨L,valid,fixed⟩ := u.fixedOutput (by decide : 3 ≤ 3)
  let C := Option (B b.J b.T S)
  let z := ord C Slot e (.inl none)
  refine ⟨width C Slot e,L,z,Tape.factor 1,Tape.prime 1,same.mp fixed,?_⟩
  intro d U h
  obtain ⟨v,hv⟩ := recoverDrawing valid (fun x i => x ∈ U i)
    (fun t => h.1 t) h.2
  apply forceArc b hr ha he (project v)
  intro x
  have eq : v.b x none = (x ∈ U z) := hv x none
  rw [← eq]
  exact (v.legal x).1.2

theorem normalizeArc {b : ℕ} (hb : b.Prime) {U : Set (Space d)}
    (h : Arc (fun x => x ∈ U) b) :
    ∃ p q r : Space d × ℝ,
      0 < p.2 ∧ (∀ j : ℕ, 0 < (poly p q r ((b:ℝ)⁻¹ ^ j)).2) ∧
      Interpreter (fun j => SingleLabel.sample b p q r j ∈ U) := by
  obtain ⟨v,x,y,a,ha,hy,den,read⟩ := h
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb.pos
  let p := (a:ℝ)^2 • y
  let q := (a:ℝ) • x
  let r := v-x-y
  have pos (j : ℕ) : 0 < ((b:ℝ)^j)⁻¹ ^ 2 := by positivity
  refine ⟨p,q,r,mul_pos (pow_pos ha' 2) hy,fun j => ?_,?_⟩
  · unfold p q r
    rw [rescale v x y a b hb]
    exact mul_pos (pos j) (den j)
  have same : SingleLabel.sample b p q r = path v x y a b := by
    funext j
    unfold SingleLabel.sample path p q r
    rw [rescale v x y a b hb]
    let w := curve v x y (b^j*a)
    let c := ((b:ℝ)^j)⁻¹ ^ 2
    change (c * w.2)⁻¹ • (c • w.1) = w.2⁻¹ • w.1
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (show c ≠ 0 from (pos j).ne'),mul_one]
  rwa [same]


theorem boundary {f : ℕ → Space d} {U : Set (Space d)} {z : Space d}
    (l : Tendsto f atTop (𝓝 z)) (h : Interpreter fun j => f j ∈ U) : z ∈ frontier U := by
  have read (n m) : f (tag (Encodable.encode (Code.const n)) m) ∈ U ↔ n = 0 :=
    h (Code.const n) m n (by rw [Code.eval_const]; exact Part.mem_some _)
  have le (n m : ℕ) : m ≤ tag n m := by
    rw [affine]
    have t : 0 < stride n :=
      Nat.mul_pos (pow_pos (Tape.prime 0).pos _) (Tape.prime 0).pos
    exact (Nat.le_mul_of_pos_left _ t).trans (Nat.le_add_left _ _)
  constructor
  · by_contra no
    obtain ⟨m,hm⟩ := eventually_atTop.mp (l.eventually
      (isClosed_closure.isOpen_compl.mem_nhds (show z ∈ (closure U)ᶜ from no)))
    exact hm _ (le _ m) (subset_closure ((read 0 m).mpr rfl))
  intro inside
  obtain ⟨m,hm⟩ := eventually_atTop.mp (l.eventually (mem_interior_iff_mem_nhds.mp inside))
  exact Nat.one_ne_zero ((read 1 m).mp (hm _ (le _ m)))

/-- Every disjoint pair of computably enumerable sets is separated on
a full arithmetic progression of the same trace. The point and the arc
are fixed before the pair is given. -/
theorem universal_progressions :
    ∃ (n : ℕ) (L : List (List ℕ)) (i : Fin n) (b : ℕ),
      b.Prime ∧ (∃ U : Fin n → Set (Space 3), family L U) ∧
      ∀ d (U : Fin n → Set (Space d)), family L U →
        ∃ p q r : Space d × ℝ,
          0 < p.2 ∧ (∀ j : ℕ, 0 < (poly p q r ((b:ℝ)⁻¹ ^ j)).2) ∧
          Tendsto (SingleLabel.sample b p q r) atTop (𝓝 (down p)) ∧
          down p ∈ frontier (U i) ∧
          Interpreter (fun j => SingleLabel.sample b p q r j ∈ U i) ∧
          Separates (fun j => SingleLabel.sample b p q r j ∈ U i) ∧
          ¬ComputablePred (fun j => SingleLabel.sample b p q r j ∈ U i) := by
  obtain ⟨n,L,i,b,hb,h,H⟩ := label
  refine ⟨n,L,i,b,hb,h,fun d U e => ?_⟩
  obtain ⟨p,q,r,hp,z,read⟩ := normalizeArc hb (H d U e)
  have l := SingleLabel.limit b hb p q r hp
  exact ⟨p,q,r,hp,z,l,boundary l read,read,separates read,diagonal read⟩

#print axioms universal_progressions
end GeometricTracks
end

