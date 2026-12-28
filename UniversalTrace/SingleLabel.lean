import OrbitRead

/-! # A universal trace on one predetermined convex label

A new label reads the bit of a tile where the carrier is present and
the exceptional region is absent. The extra test is imposed on words.
It holds at all sampled points of the extracted orbit in every realization.
-/

open Filter GridCode GridCode.Board GridCode.Pen Nat.Partrec
open scoped Classical
noncomputable section
namespace SingleLabel
open OrbitRead EffectiveBoard Set Slice
open QuantCover.Lattice

variable {T J : Type} {k : J → ℕ} {r : Rules J T} {i : J}
    {bad : T → Prop} {s : Size k} {S : TestSet} {e : ℕ}

abbrev B (J T : Type) (S : TestSet) := Option (Base J T S)

def augmented (s : Size k) (S : TestSet) (r : Rules J T) (i : J) (bad flag : T → Prop) :
    Template (Option (B J T S)) Slot where
  first b u := (tailSpec s S r i bad).first (strip b) u ∧ gate flag (strip b) (b none)
  follows b := (tailSpec s S r i bad).follows (strip b)
  last b := (tailSpec s S r i bad).last (strip b)
  cover bs := (tailSpec s S r i bad).cover (strip '' bs)

variable {flag : T → Prop}

def project {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (u : Drawing (augmented s S r i bad flag) e D) :
    Drawing (tailSpec s S r i bad) e D where
  b x := strip (u.b x)
  g := u.g
  reg _ := u.reg _
  reg' := u.reg'
  outside := by
    obtain ⟨x,h,g⟩ := u.outside
    exact ⟨x,by rw [h]; rfl,g⟩
  legal x := ⟨(u.legal x).1.1,(u.legal x).2⟩
  all := by
    have h := u.all
    change (tailSpec s S r i bad).cover (strip '' range u.b) at h
    rw [← range_comp] at h
    exact h

theorem agree (s : Size k) (S : TestSet) (a : Run k r) (N : ℕ)
    (v : Large) (flag : T → Prop) : gate flag (raised s S a N v)
      (shade (Model.Hue s.d (flag ∘ a.val) True) .base v.1.1) := by
  intro yes no
  have c : Clean s v.1.1 := ⟨yes,no⟩
  obtain ⟨n,hn,near,eq⟩ := Model.thin_color s.d a.val c.active.2 c.safe
  obtain ⟨m,hm,near',eq'⟩ := Model.thin_color s.d (flag ∘ a.val) c.active.2 c.safe
  have same : m = n := by
    obtain ⟨l,h⟩ := abs_lt.mp near
    obtain ⟨l',h'⟩ := abs_lt.mp near'
    by_contra ne
    rcases lt_or_gt_of_ne ne with t|t
    · have g : (m:ℝ)+1 ≤ n := by exact_mod_cast t
      linarith [s.d.small]
    have g : (n:ℝ)+1 ≤ m := by exact_mod_cast t
    linarith [s.d.small]
  subst m
  constructor
  · intro u
    exact ⟨a.val n,((eq' True).mp u.2).mp trivial,c.active.1,(eq _).mpr rfl⟩
  rintro ⟨t,f,h⟩
  have g : shade (Model.Hue s.d a.val t) .base v.1.1 := h
  exact ⟨c.active.1,(eq' _).mpr (propext (iff_of_true trivial
    (show flag (a.val n) by rwa [← (eq _).mp g.2])))⟩

/-- One fixed chart supports all runs, thresholds and input indices. -/
theorem clipped {J T : Type} [Finite J] {k : J → ℕ} {r : Rules J T}
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) :
    ∃ (D : Dirs) (R : ℝ), let f := clip D R
    ∀ (e : ℕ) (a : Run k r) (N : ℕ),
      r.goal (a.val (k i ^ e)) → (∀ n ≥ N, ¬bad (a.val n)) →
      ∃ b : Drawing (tailSpec s S r i bad) e Slice.Tri,
        b.b = raised s S a N ∘ f ∧
        b.g = fun x l => slotWord s i l.val (f x) := by
  obtain ⟨D,st,rich⟩ := generic S (stable s S)
  obtain ⟨R,j⟩ := cutoff (fun x => Active s S (Slice.plane D x))
  let f := clip D R
  refine ⟨D,R,fun e a N ok few => ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩,rfl,rfl⟩⟩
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


theorem source [Finite J] (ok : GoodTail k r i bad e)
    (s : Size k) (S : TestSet) (flag : T → Prop) :
    Nonempty (Drawing (augmented s S r i bad flag) e Tri) := by
  obtain ⟨a,goal,tail⟩ := ok
  obtain ⟨N,hN⟩ := eventually_atTop.mp tail
  obtain ⟨D,R,h⟩ := clipped (r := r) s S i bad
  obtain ⟨u,hb,hg⟩ := h e a N goal hN
  let M := Model.Hue s.d (flag ∘ a.val) True
  let v (x : Tri) : Word (Option (B J T S)) := fun l => match l with
    | Option.none => shade M .base (clip D R x).1.1
    | some b => u.b x b
  have strip_eq : strip ∘ v = u.b := rfl
  refine ⟨⟨v,u.g,?_,u.reg',?_,?_,?_⟩⟩
  · rintro (_|b)
    · exact Slice.region ((shade_geom (Model.twoHue s.d (flag ∘ a.val) True) .base).pull root)
        (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
    exact u.reg b
  · refine ⟨(R,0,0),?_,?_⟩
    · funext z
      rcases z with _|_|⟨t,b⟩|⟨l,y⟩
      · apply eq_false
        change ¬ shade M .base (clip D R (R,0,0)).1.1
        rw [show clip D R (R,0,0) = 0 by simp [clip]]
        exact shade_zero _ _
      · apply eq_false
        change ¬u.b (R,0,0) none
        simp [hb,clip,raised]
      · apply eq_false
        change ¬u.b (R,0,0) (some (.inl (t,b)))
        cases b <;> simp [hb,clip,raised,mainWord,Sign]
      apply eq_false
      change ¬u.b (R,0,0) (some (.inr (l,y)))
      rw [hb,Function.comp_apply,show clip D R (R,0,0) = 0 by simp [clip]]
      exact shade_zero _ _
    funext j l
    apply eq_false
    simp only [hg,show clip D R (R,0,0) = 0 by simp [clip]]
    exact shade_zero _ _
  · intro x
    refine ⟨⟨(u.legal x).1,?_⟩,(u.legal x).2⟩
    change gate flag (u.b x) (shade M .base (clip D R x).1.1)
    rw [hb,Function.comp_apply]
    exact agree _ _ _ _ _ _
  change (tailSpec s S r i bad).cover (strip '' range v)
  rw [← range_comp,strip_eq]
  exact u.all

/-- The number of labels, the exact code, a *single* label, and the
geometric sampling ratio are chosen before the ambient dimension and
the realizing family. -/
theorem universal_label :
    ∃ (n : ℕ) (L : List (List ℕ)) (i : Fin n) (b : ℕ),
      b.Prime ∧ (∃ U : Fin n → Set (Space 3), family L U) ∧
      ∀ d (U : Fin n → Set (Space d)), family L U →
        ReadsUniversal (fun x => x ∈ U i) b := by
  obtain ⟨b⟩ := kit
  let _ := Fintype.ofFinite b.T
  obtain ⟨e,he⟩ := reader
  obtain ⟨s⟩ := size_exists b.k (fun j => (Tape.prime j.val).one_le)
  obtain ⟨S,hr,ha⟩ := ((ready s).and (anchors s.m s.n)).exists
  obtain ⟨u⟩ := source (b.ordinary e) s S b.bit
  obtain ⟨L,valid,fixed⟩ := u.fixedOutput (by decide : 3 ≤ 3)
  let C := Option (B b.J b.T S)
  let z := ord C Slot e (.inl none)
  refine ⟨width C Slot e,L,z,Tape.factor 1,Tape.prime 1,same.mp fixed,?_⟩
  intro d U h
  obtain ⟨v,hv⟩ := recoverDrawing valid (fun x i => x ∈ U i)
    (fun t => h.1 t) h.2
  apply forcedGate b hr ha he (project v)
  intro x
  have eq : v.b x none = (x ∈ U z) := hv x none
  rw [← eq]
  exact (v.legal x).1.2

open Topology Board.Drawing

variable {d : ℕ}

def poly (p q r : Space d × ℝ) (t : ℝ) := p + t • q + t^2 • r

def sample (b : ℕ) (p q r : Space d × ℝ) (j : ℕ) :=
  down (poly p q r ((b:ℝ)⁻¹ ^ j))

theorem rescale (v x y : Space d × ℝ) (a b : ℕ) (hb : b.Prime) (j : ℕ) :
    poly ((a:ℝ)^2 • y) ((a:ℝ) • x) (v-x-y) ((b:ℝ)⁻¹ ^ j) =
      ((b:ℝ)^j)⁻¹ ^ 2 • curve v x y (b^j*a) := by
  have nz : (b:ℝ)^j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne_zero)
  rw [poly,curve,inv_pow,Nat.cast_mul,Nat.cast_pow]
  generalize (b:ℝ)^j = t at *
  have e : (t⁻¹)^2*(t*a-1) = t⁻¹*a-(t⁻¹)^2 := by field_simp
  have f : (t⁻¹)^2*((t*a)^2-1) = (a:ℝ)^2-(t⁻¹)^2 := by field_simp
  simp only [smul_add,smul_smul,e,f]
  module

theorem limit (b : ℕ) (hb : b.Prime) (p q r : Space d × ℝ) (hp : 0 < p.2) :
    Tendsto (sample b p q r) atTop (𝓝 (down p)) := by
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (b:ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hb.one_lt))
  have w : Tendsto (fun j : ℕ => poly p q r ((b:ℝ)⁻¹ ^ j)) atTop (𝓝 p) := by
    simpa only [poly,zero_smul,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      using ((tendsto_const_nhds (x := p)).add (z.smul (tendsto_const_nhds (x := q)))).add
        ((z.pow 2).smul (tendsto_const_nhds (x := r)))
  exact ((continuous_snd.continuousAt.tendsto.comp w).inv₀ hp.ne').smul
    (continuous_fst.continuousAt.tendsto.comp w)

theorem boundary {f : ℕ → Space d} {U : Set (Space d)} {z : Space d}
    (l : Tendsto f atTop (𝓝 z)) (h : Universal fun j => f j ∈ U) : z ∈ frontier U := by
  have read (n m) : f (Nat.pair (Encodable.encode (Code.const n)) m) ∈ U ↔ n = 0 :=
    h (Code.const n) m n (by rw [Code.eval_const]; exact Part.mem_some _)
  constructor
  · by_contra no
    obtain ⟨m,hm⟩ := eventually_atTop.mp (l.eventually
      (isClosed_closure.isOpen_compl.mem_nhds (show z ∈ (closure U)ᶜ from no)))
    exact hm _ (Nat.right_le_pair _ m) (subset_closure ((read 0 m).mpr rfl))
  intro inside
  obtain ⟨m,hm⟩ := eventually_atTop.mp (l.eventually (mem_interior_iff_mem_nhds.mp inside))
  exact Nat.one_ne_zero ((read 1 m).mp (hm _ (Nat.right_le_pair _ m)))

theorem normalize {b : ℕ} (hb : b.Prime) {U : Set (Space d)}
    (h : ReadsUniversal (fun x => x ∈ U) b) :
    ∃ p q r : Space d × ℝ,
      0 < p.2 ∧ (∀ j : ℕ, 0 < (poly p q r ((b:ℝ)⁻¹ ^ j)).2) ∧
      Universal (fun j => sample b p q r j ∈ U) := by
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
  have same : sample b p q r = path v x y a b := by
    funext j
    unfold sample path p q r
    rw [rescale v x y a b hb]
    let w := curve v x y (b^j*a)
    let c := ((b:ℝ)^j)⁻¹ ^ 2
    change (c * w.2)⁻¹ • (c • w.1) = w.2⁻¹ • w.1
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (show c ≠ 0 from (pos j).ne'),mul_one]
  rwa [same]

/-- A distinguished open convex set in a finite exact code reads every
halting binary test along one quadratic arc approaching its boundary. -/
theorem universal_boundary :
    ∃ (n : ℕ) (L : List (List ℕ)) (i : Fin n) (b : ℕ),
      b.Prime ∧ (∃ U : Fin n → Set (Space 3), family L U) ∧
      ∀ d (U : Fin n → Set (Space d)), family L U →
        ∃ p q r : Space d × ℝ,
          0 < p.2 ∧ (∀ j : ℕ, 0 < (poly p q r ((b:ℝ)⁻¹ ^ j)).2) ∧
          Tendsto (sample b p q r) atTop (𝓝 (down p)) ∧
          down p ∈ frontier (U i) ∧
          (∀ (c : Code) (j v : ℕ), v ∈ c.eval j →
            (sample b p q r (Nat.pair (Encodable.encode c) j) ∈ U i ↔ v = 0)) ∧
          ¬ComputablePred (fun j => sample b p q r j ∈ U i) := by
  obtain ⟨n,L,i,b,hb,h,H⟩ := universal_label
  refine ⟨n,L,i,b,hb,h,fun d U e => ?_⟩
  obtain ⟨p,q,r,hp,z,read⟩ := normalize hb (H d U e)
  have l := limit b hb p q r hp
  exact ⟨p,q,r,hp,z,l,boundary l read,read,not_computable read⟩

#print axioms universal_label
#print axioms universal_boundary
end SingleLabel
end

