import RawSpectrum

/-! # Uniform names along arbitrary primitive recursive reachable address sequences -/
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns SliceField
open EffectiveBoard TransferCE RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace OrbitSequence
open SheetReadout
variable {J T : Type} {k : J → ℕ} {law : Rules J T} {slot : J} {bad : T → Prop} {A : ℕ → Prop}

def sequence {m : ℕ} (N : ℕ → ℕ) (p a b : Vect m) (j : ℕ) :=
  let n := (N j : ℝ)
  p + (n-1) • a + (n^2-1) • b

theorem quadratic {N : ℕ → ℕ} (g : Primrec N) {x y z : ℝ} (a : x ∈ relativeField A)
    (b : y ∈ relativeField A) (c : z ∈ relativeField A) :
    Named A (fun j => x + ((N j:ℝ) - 1) * y +
      ((N j:ℝ)^2 - 1) * z) := by
  have v := Named.nat (A := A) g
  simpa only [sq] using ((scalar a).add ((v.sub Named.one).mul (scalar b))).add
    (((v.mul v).sub Named.one).mul (scalar c))

theorem evaluate (m : ℕ) {N : ℕ → ℕ} (g : Primrec N) (p : Vect m) (hp : p ∈ vectors (relativeField A) m)
    (a : Vect m) (ha : a ∈ vectors (relativeField A) m)
    (b : Vect m) (hb : b ∈ vectors (relativeField A) m)
    (pos : ∀ j, 0 < (sequence N p a b j).2) :
    Coordinates A (fun j => Drawing.down (sequence N p a b j)) := by
  have s : Named A (fun j => (sequence N p a b j).2) := quadratic g hp.2 ha.2 hb.2
  intro i
  have t : Named A (fun j => (sequence N p a b j).1 i) :=
    quadratic g (hp.1 i) (ha.1 i) (hb.1 i)
  exact (s.inv (fun j => (pos j).ne')).mul t


section
variable {d e : ℕ} {S : TestSet} {s : Size k}
variable (b : Drawing (tailSpec s S law slot bad) e (QuantCover.Lattice.Space d))

structure ChartData (A : ℕ → Prop) (Q : Set (Vect d)) : Prop where
  dense : ∀ i : Shift, DenseOn Q (fun y => i.qq s.n (project b.plain.dev y))
  closed : ∀ i : Shift, ClosedPair Q b.plain.dev (i.rr s.m) i.ww
  unit : ∀ i : Shift, ∀ x ∈ Q, 0 < i.tt (project b.plain.dev x) →
    (i.tt (project b.plain.dev x))⁻¹ • x ∈ Q
  seed : ∀ O : Set (Vect d), IsOpen O → ∀ x ∈ O, project b.plain.dev x = (1,1,1,0) →
    ∃ y ∈ O, y ∈ Q ∧ project b.plain.dev y = (1,1,1,0)
  evaluate : ∀ p ∈ Q, ∀ a ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, ∀ N : ℕ → ℕ, Primrec N →
    let v := fun j => let m := (N j : ℝ)
                      p + (m-1) • (a+x) + (m^2-1) • (a+y)
    (∀ j, 0 < (v j).2) → Coordinates A (fun j => Drawing.down (v j))

theorem access (R : Ready s S)
    (focus : ∀ i : Shift, Focused S i.tt i.ww (i.rr s.m) (i.qq s.n))
    {Q : Set (Vect d)} (a : ChartData b A Q) :
    ∃ w : World s S law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ N : ℕ → ℕ, Primrec N → (∀ j, Reach k (N j)) → Coordinates A (fun j => Drawing.down (w.a.X (N j))) := by
  obtain ⟨l,anch,v⟩ := dense_lifts focus a.dense a.closed b.plain.profiles b.plain.bright
  have mem (i : Shift) : l.site i ∈ Q := by
    obtain ⟨z,hz,p⟩ := v i
    have val : i.tt (project b.plain.dev (z • l.site i)) = z := by
      rw [show project b.plain.dev (z • l.site i) = z • project b.plain.dev (l.site i)
        by simp [Pen.project],l.exact_site,map_smul,smul_eq_mul]
      cases i <;> simp [Shift.tt,Shift.point]
    have h := a.unit i _ p (val.symm ▸ hz)
    rwa [val,inv_smul_smul₀ hz.ne'] at h
  have op := b.plain.present.cone carrier .base
  obtain ⟨x⟩ := Pen.seed b.plain.profiles R.xw R.yw R.z l op (b.plain.signs R)
  obtain ⟨y,hy,qy,z⟩ := a.seed _ op.op x.p x.start
    (show project b.plain.dev x.p = (1,1,1,0) from
      Prod.ext x.x (Prod.ext x.y (Prod.ext x.w x.z)))
  let start : GridCode.Seed l.frame (b.plain.pane carrier .base) :=
    ⟨y,hy,congrArg X z,congrArg Y z,congrArg W z,congrArg Z z⟩
  let w : World s S law b.plain.dev b.plain.pane := ⟨R,b.plain.present,l,start⟩
  have center : w.l.frame.vy ∈ b.zone := b.openZone.add
    (b.center_in (anch .base) (Or.inl rfl)) (b.center_in (anch .sy) (Or.inr rfl))
  refine ⟨w,center,fun N g accessN => a.evaluate y qy _ (mem .base) _ (mem .sx) _ (mem .sy) N g ?_⟩
  intro j
  have reach := accessN j
  exact (b.plain.present.inside _ _ (w.inside reach)).1

end

variable {m e : ℕ} {s : Size k} {S : TestSet}
  {b : Drawing (tailSpec s S law slot bad) e (RSpace m)}

theorem chartData {t : ℝ} (ht : 0 < t) (a : Axes (relativeField A) (scaled (relativeField A) m t) b.plain.dev)
     : ChartData b A (scaled (relativeField A) m t) := by
  have v := scaledStable (relativeField A) m ht.ne'
  have h := fun i => a.shifts i s.m s.n
  refine ⟨fun i => denseOn v (h i).2.2.1,
    fun i => pairClosed v (h i).1 (h i).2.1,
    fun i x hx _ => v.scale ((relativeField A).inv_mem ((h i).2.2.2 x hx)) hx,start v a,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨w,hw,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ N g
  let q := sequence N p (w+x) (w+y)
  let r := fun j => let n := (N j : ℝ)
                    t • p + (n-1) • (t • w+t • x) + (n^2-1) • (t • w+t • y)
  have eq (j) : r j = t • q j := by
    simp only [r,q,sequence,smul_add,smul_comm t]
  change (∀ j, 0 < (r j).2) → Coordinates A (fun j => Drawing.down (r j))
  intro pos
  have good (j) : 0 < (q j).2 := by
    have z := pos j
    rw [eq] at z
    exact pos_of_mul_pos_right (show 0 < t*(q j).2 from z) ht.le
  have h0 := stable (relativeField A) m
  have z := evaluate (A := A) m g p hp _ (h0.add hw hx) _ (h0.add hw hy) good
  have down : (fun j => Drawing.down (r j)) = (fun j => Drawing.down (q j)) :=
    funext fun j => by rw [eq,unscale ht.ne']
  rw [down]
  exact z

set_option maxHeartbeats 800000 in
theorem orbit (pr : RationalSetup.Prepared s S) (h : Presented A b) :
    ∃ w : World s S law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ N : ℕ → ℕ, Primrec N → (∀ j, Reach k (N j)) → Coordinates A (fun j => Drawing.down (w.a.X (N j))) := by
  have pf := b.plain.profiles
  obtain ⟨l⟩ := pr.ready.lifts _ _ pf b.plain.bright
  obtain ⟨p,rp,hp⟩ := rationalPoint pf pr.layout
  have uniq := Seven.seven pf pr.layout l hp
  obtain ⟨q,hq⟩ := uniq.exists
  have c := recover_table h rp uniq hq
  obtain ⟨t,pos,axes⟩ := coefficients pf pr.layout l hp hq c
  exact access b pr.ready pr.focus (chartData pos axes)

#print axioms orbit
end OrbitSequence
end

