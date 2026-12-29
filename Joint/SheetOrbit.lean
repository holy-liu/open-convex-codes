import IndexedReadout

/-! # Orbit readout for any board containing the three address axes

This generalizes the orbit argument from IndexedReadout to arbitrary
finite alphabets. The only reachability hypothesis is made explicit.
-/
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns SliceField
open EffectiveBoard TransferCE RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SheetReadout
variable {J T : Type} {k : J → ℕ} {law : Rules J T} {slot : J} {bad : T → Prop} {A : ℕ → Prop}
section
variable {m e : ℕ} {s : Size k} {S : TestSet}
  {b : Drawing (tailSpec s S law slot bad) e (RSpace m)}

def Presented (A : ℕ → Prop) (v : Drawing (tailSpec s S law slot bad) e (RSpace m)) :=
  ∀ l, OpenIn A {x | v.b x l}

theorem facts (h : Presented A b) (t : RealDec.Tag) :
    Pos A (fun n => seen b.plain.dev t n) := by
  let g := test (axis (key t.1))
  have matchU (n : ℕ) : seen b.plain.dev t n ↔ 0 < (sampleVec m n).2 ∧
      Drawing.down (sampleVec m n) ∈ b.plain.signSet g t.2 := Iff.rfl
  by_cases v : g ∈ S
  · have r := (h (some (.inl (⟨g,v⟩,t.2)))).trace (sample_names A m)
    apply ((Pos.prim (height_pos_pr m)).and r).congr
    intro n
    rw [matchU,Drawing.signSet,dif_pos v]
    rfl
  exact (Pos.const A False).congr (by intro n; simp [matchU,Drawing.signSet,v])

theorem facts_all (h : Presented A b) :
    ∃ valid : Evidence → Prop, Pos A valid ∧ ∀ t n, seen b.plain.dev t n ↔ ∃ k, valid (t,n,k) := by
  refine ⟨fun z => seen b.plain.dev z.1 z.2.1,?_,by simp⟩
  exact Pos.select (fun t => (facts h t).pre (Primrec.fst.comp Primrec.snd)) Primrec.fst

variable {p : Vect m}

theorem recover_table (h : Presented A b) (hp : p ∈ vectors ⊥ m)
    (uniq : ∃! z, Seven.constraints b.plain.dev p z)
    {r} (hr : Seven.constraints b.plain.dev p r) : table (relativeField A) r := by
  obtain ⟨v,pr,proof⟩ := facts_all h
  have z := recover_row (q := promote r) pr proof hp uniq hr
  exact ⟨z .x,z .y,z .z,z .w⟩

end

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
  evaluate : ∀ p ∈ Q, ∀ a ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, ∀ row t : ℕ,
    let v := fun j => let m := (Kit.index row j t : ℝ)
                      p + (m-1) • (a+x) + (m^2-1) • (a+y)
    (∀ j, 0 < (v j).2) → Coordinates A (fun j => Drawing.down (v j))

theorem access (alongKit : ∀ row j t, Reach k (Kit.index row j t)) (R : Ready s S)
    (focus : ∀ i : Shift, Focused S i.tt i.ww (i.rr s.m) (i.qq s.n))
    {Q : Set (Vect d)} (a : ChartData b A Q) :
    ∃ w : World s S law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ row t, Coordinates A (fun j => Drawing.down (w.a.X (Kit.index row j t))) := by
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
  refine ⟨w,center,fun row t => a.evaluate y qy _ (mem .base) _ (mem .sx) _ (mem .sy) row t ?_⟩
  intro j
  have reach := alongKit row j t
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
  rintro _ ⟨p,hp,rfl⟩ _ ⟨w,hw,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ row l
  let q := SliceField.curve row l p (w+x) (w+y)
  let r := fun j => let n := (Kit.index row j l : ℝ)
                    t • p + (n-1) • (t • w+t • x) + (n^2-1) • (t • w+t • y)
  have eq (j) : r j = t • q j := by
    simp only [r,q,SliceField.curve,smul_add,smul_comm t]
  change (∀ j, 0 < (r j).2) → Coordinates A (fun j => Drawing.down (r j))
  intro pos
  have good (j) : 0 < (q j).2 := by
    have z := pos j
    rw [eq] at z
    exact pos_of_mul_pos_right (show 0 < t*(q j).2 from z) ht.le
  have h0 := stable (relativeField A) m
  have z := evaluate (A := A) m row l p hp _ (h0.add hw hx) _ (h0.add hw hy) good
  have down : (fun j => Drawing.down (r j)) = (fun j => Drawing.down (q j)) :=
    funext fun j => by rw [eq,unscale ht.ne']
  rw [down]
  exact z

set_option maxHeartbeats 800000 in
theorem orbit (alongKit : ∀ row j t, Reach k (Kit.index row j t)) (pr : RationalSetup.Prepared s S) (h : Presented A b) :
    ∃ w : World s S law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ row t, Coordinates A (fun j => Drawing.down (w.a.X (Kit.index row j t))) := by
  have pf := b.plain.profiles
  obtain ⟨l⟩ := pr.ready.lifts _ _ pf b.plain.bright
  obtain ⟨p,rp,hp⟩ := rationalPoint pf pr.layout
  have uniq := Seven.seven pf pr.layout l hp
  obtain ⟨q,hq⟩ := uniq.exists
  have c := recover_table h rp uniq hq
  obtain ⟨t,pos,axes⟩ := coefficients pf pr.layout l hp hq c
  exact access b alongKit pr.ready pr.focus (chartData pos axes)

#print axioms orbit
end SheetReadout
end

