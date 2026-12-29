import GatedSquares

/-! # Requesting a specific layer by one marked initial cell

A signal on the requested row forces its finite header. The two
unbounded directions carry the pair test from PairBoard. The orbit
and geometric arguments below specialize PairOrbit and PairGeometry
to the strengthened edge rule. -/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes
open scoped Classical
noncomputable section
namespace PairBoard.Device
variable {U : Family} (u : Device (tests U))

def signal (t : u.T) := u.seed t ∧ ¬u.mark t

def indexed : Rules u.J u.T where
  start := u.law.start
  goal t := u.live t ∧ u.signal t
  edge i t z := u.law.edge i t z ∧
    (u.signal t → (u.left t).2.1 ∧ (i = u.col → (u.left t).1 → u.signal z))

def board (s : Size u.k) (S : TestSet) := tailSpec s S u.indexed 0 u.bad

def forget (a : PartialRun u.k u.indexed) : PartialRun u.k u.law :=
  ⟨a.val,a.init,fun i n h => (a.next i n h).1⟩

theorem selected {e : ℕ} (a : PartialRun u.k u.indexed) (h : u.indexed.goal (a.val (u.k 0 ^ e))) :
    ∀ j ≤ e, (u.readRow (u.forget a) e j).2.1 := by
  let b := u.forget a
  have valid := u.extract b (e := e) h.1
  have step (j) : u.signal (u.atCell b e j 0) →
      (u.readRow b e j).2.1 ∧ (j < e → u.signal (u.atCell b e (j+1) 0)) := by
    intro m
    have r := (a.next u.col _ (addr_reach u.k (Kit.xyz e j 0))).2
    rw [u.coordinate] at r
    exact ⟨(r m).1,fun t => by
      rw [atCell,Kit.idxJ]
      exact (r m).2 rfl ((valid j 0).2.1.mpr t)⟩
  have l : ∀ j ≤ e, u.signal (u.atCell b e j 0) := by
    intro j hj
    induction j with
    | zero =>
      rw [atCell,Kit.index,Kit.rootAt,pow_zero,pow_zero,one_mul,one_mul]
      exact h.2
    | succ j ih => exact (step j (ih (by omega))).2 hj
  exact fun j hj => (step j (l j hj)).1

end PairBoard.Device

namespace UniformCodes
open PairBoard.Device
open PathCodes.System

variable {U : Family} {e : ℕ}
abbrev Data := ℕ → ℕ → Record
def rows (Z : Data) (i j : ℕ) := line i (Z i) j
def Legal (U : Family) (Z : Data) := ∀ i, (U.Q i).Ideal (i+1) (Z i)

def lit (e m : ℕ) := point m 0 = e ∧ point m 1 ≤ e ∧ m = Kit.index e (point m 1) 0
variable (u : Device (tests U))

def cells (e : ℕ) (Z : Data) (m : ℕ) : u.T :=
  let x := point m
  (fun z => (u.p z).scan x,m = 1 ∨ lit e m,True,x 0 = 0,
    rows Z (x 0) (x 1),rows Z (x 0) (x 2))

theorem seed_eq {m : ℕ} {Z : Data} (p : 0 < e) : u.signal (cells u e Z m) ↔ lit e m := by
  change ((m = 1 ∨ lit e m) ∧ point m 0 ≠ 0) ↔ _
  constructor
  · rintro ⟨rfl|h,k⟩
    · simp at k
    exact h
  exact fun g => ⟨Or.inr g,g.1.symm ▸ p.ne'⟩

def Enabled (Z : Data) (e : ℕ) := ∀ j ≤ e, (rows Z e j).2.1

def make {Z : Data} (v : Legal U Z) (p : 0 < e) (a : Enabled Z e) : Run u.k u.indexed where
  val := cells u e Z
  init := by simp [Device.indexed,Device.law,cells,Device.seed,Device.mark]
  next i m hm := by
    have s : point (u.k i * m) = bump i.val (point m) := point_mul _ _ hm
    refine ⟨⟨fun z => ⟨_,rfl,congrArg (u.p z).scan s⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact fun _ b => (b.2 trivial).elim
    · rintro rfl
      simp [Device.mark,cells,s]
    · rintro rfl
      unfold tick at s
      simp [Device.mark,cells,s,tick,away (by decide : (0:ℕ) ≠ 2)]
    · rintro rfl
      unfold col at s
      simp only [live,right,cells,s,col,away (by decide : (0:ℕ) ≠ 1),away (by decide : (2:ℕ) ≠ 1)]
      exact fun _ => ⟨trivial,trivial⟩
    · rintro rfl
      unfold tick at s
      simp [live,left,cells,s,tick,away (by decide : (0:ℕ) ≠ 2),away (by decide : (1:ℕ) ≠ 2)]
    · intro _
      simp only [left,right,cells,Probe.exactBit,conflict,not_not]
      exact valid_line (v _) _ _
    rw [seed_eq u p]
    rintro ⟨g,b,t⟩
    have w : u.left (cells u e Z m) = rows Z e (point m 1) := by simp only [left,cells,g]
    rw [w]
    refine ⟨a _ b,?_⟩
    rintro rfl l
    change point m 1 < e at l
    rw [seed_eq u p,lit,s]
    simp only [col,here,away (by decide : (0:ℕ) ≠ 1)]
    exact ⟨g,l,by rw [Kit.idxJ,← t]; rfl⟩

theorem goal {Z : Data} (v : Legal U Z) (p : 0 < e) (a : Enabled Z e) :
    u.indexed.goal ((make u v p a).val (u.k 0 ^ e)) := by
  refine ⟨trivial,(seed_eq u p).mpr ?_⟩
  change lit e (factor 0 ^ e)
  simp [lit,point_pow,Kit.index,Kit.rootAt]

end UniformCodes
#print axioms PairBoard.Device.selected
#print axioms UniformCodes.make
end
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns SliceField
open EffectiveBoard TransferCE RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace PairBoard.Device
variable {U : PathCodes.Indexed.Family} {A : ℕ → Prop}
section
variable {m e : ℕ} {u : Device (Indexed.tests U)} {s : Size u.k} {S : TestSet}
  {b : Drawing (u.board s S) e (RSpace m)}

def indexPresented (A : ℕ → Prop) (v : Drawing (u.board s S) e (RSpace m)) :=
  ∀ l, OpenIn A {x | v.b x l}

theorem index_facts (h : indexPresented A b) (t : RealDec.Tag) :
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

theorem index_facts_all (h : indexPresented A b) :
    ∃ valid : Evidence → Prop, Pos A valid ∧ ∀ t n, seen b.plain.dev t n ↔ ∃ k, valid (t,n,k) := by
  refine ⟨fun z => seen b.plain.dev z.1 z.2.1,?_,by simp⟩
  exact Pos.select (fun t => (index_facts h t).pre (Primrec.fst.comp Primrec.snd)) Primrec.fst

variable {p : Vect m}

theorem index_recover_table (h : indexPresented A b) (hp : p ∈ vectors ⊥ m)
    (uniq : ∃! z, Seven.constraints b.plain.dev p z)
    {r} (hr : Seven.constraints b.plain.dev p r) : table (relativeField A) r := by
  obtain ⟨v,pr,proof⟩ := index_facts_all h
  have z := recover_row (q := promote r) pr proof hp uniq hr
  exact ⟨z .x,z .y,z .z,z .w⟩

end

section
variable {d e : ℕ} {S : TestSet} (u : Device (Indexed.tests U)) {s : Size u.k}
variable (b : Drawing (tailSpec s S u.indexed 0 u.bad) e (QuantCover.Lattice.Space d))

structure indexChartData (A : ℕ → Prop) (Q : Set (Vect d)) : Prop where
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

theorem indexaccess (R : Ready s S)
    (focus : ∀ i : Shift, Focused S i.tt i.ww (i.rr s.m) (i.qq s.n))
    {Q : Set (Vect d)} (a : indexChartData u b A Q) :
    ∃ w : World s S u.indexed b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ row t, Coordinates A (fun j => Drawing.down (w.a.X (Kit.index row j t))) := by
  obtain ⟨l,anch,v⟩ := dense_lifts focus a.dense a.closed b.plain.profiles b.plain.bright
  have mem (i : Shift) : l.site i ∈ Q := by
    obtain ⟨z,hz,p⟩ := v i
    have val : i.tt (project b.plain.dev (z • l.site i)) = z := by
      rw [show project b.plain.dev (z • l.site i) = z • project b.plain.dev (l.site i)
        by simp [project],l.exact_site,map_smul,smul_eq_mul]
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
  let w : World s S u.indexed b.plain.dev b.plain.pane := ⟨R,b.plain.present,l,start⟩
  have center : w.l.frame.vy ∈ b.zone := b.openZone.add
    (b.center_in (anch .base) (Or.inl rfl)) (b.center_in (anch .sy) (Or.inr rfl))
  refine ⟨w,center,fun row t => a.evaluate y qy _ (mem .base) _ (mem .sx) _ (mem .sy) row t ?_⟩
  intro j
  have reach : Reach u.k (Kit.index row j t) := by
    rw [← u.coordinate]
    exact Tape.addr_reach _ _
  exact (b.plain.present.inside _ _ (w.inside reach)).1

end

variable {m e : ℕ} {u : Device (Indexed.tests U)} {s : Size u.k} {S : TestSet}
  {b : Drawing (u.board s S) e (RSpace m)}

theorem indexchartData {t : ℝ} (ht : 0 < t) (a : Axes (relativeField A) (scaled (relativeField A) m t) b.plain.dev)
     : indexChartData u b A (scaled (relativeField A) m t) := by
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
theorem indexorbit (pr : RationalSetup.Prepared s S) (h : indexPresented A b) :
    ∃ w : World s S u.indexed b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ row t, Coordinates A (fun j => Drawing.down (w.a.X (Kit.index row j t))) := by
  have pf := b.plain.profiles
  obtain ⟨l⟩ := pr.ready.lifts _ _ pf b.plain.bright
  obtain ⟨p,rp,hp⟩ := rationalPoint pf pr.layout
  have uniq := Seven.seven pf pr.layout l hp
  obtain ⟨q,hq⟩ := uniq.exists
  have c := index_recover_table h rp uniq hq
  obtain ⟨t,pos,axes⟩ := coefficients pf pr.layout l hp hq c
  exact indexaccess u b pr.ready pr.focus (indexchartData pos axes)

#print axioms indexorbit
end PairBoard.Device
end


open Filter GridCode GridCode.Board GridCode.Pen EffectiveBoard OrbitRead
open QuantCover.Lattice Set CurveSplit
open scoped Classical
noncomputable section
namespace PairBoard.Device
variable {U : PathCodes.Indexed.Family} {d n e : ℕ} {S : TestSet}

theorem indexobstructions (b : Device (Indexed.tests U)) {s : Size b.k} (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (tailSpec s S b.indexed 0 b.bad) e (Space d))
    (U : Fin n → Set (Space d)) (pick : b.T → Shift → Fin n)
    (inj : Function.Injective (fun t => pick t .base))
    (read : ∀ x i l, u.plain.b x (.inr (color i,l)) = (x ∈ U (pick i l))) :
    Split U ∧ ManyPieces U := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S b.indexed u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  have center : w.l.frame.vy ∈ u.zone := u.openZone.add
    (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
  have sep := b.markers (b.forget w.partialRun)
  let o := b.mark
  let f := fun t => pick t .base
  let I : Set (Fin n) := f '' {i | o i}
  let J : Set (Fin n) := f '' {i | ¬o i}
  have site (m t : ℕ) : Reach b.k (Kit.rootAt m t) := by
    have h := Tape.addr_reach b.k (Kit.xyz m 0 t)
    rw [b.coordinate] at h
    simpa only [Kit.index,pow_zero,one_mul] using h
  let piece := fun m => Tape.factor 0 ^ m
  let z := fun m t => path w.a.p w.l.frame.vx w.l.frame.vy (piece m) (Tape.factor 2) t
  have iden (m t : ℕ) (i : b.T) : b.atCell (b.forget w.partialRun) m 0 t = i ↔ z m t ∈ U (f i) := by
    rw [atCell,forget,Kit.index,pow_zero,one_mul]
    exact (identifies u w _ (site m t) i).trans (Iff.of_eq (read _ _ _))
  have pos (m t : ℕ) := (u.plain.present.inside _ _ (w.inside (site m t))).1
  have j : Disjoint I J := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,r,rfl⟩ ⟨k,h,eq⟩
    exact h (inj eq ▸ r)
  constructor
  · refine ⟨w.a.p,w.l.frame.vx,w.l.frame.vy,piece 0,piece 1,Tape.factor 2,I,J,
      center.1,pow_pos (Tape.prime 0).pos _,pow_pos (Tape.prime 0).pos _,
      (Tape.prime 2).one_lt,j,?_⟩
    filter_upwards [sep] with t h
    refine ⟨⟨pos 0 t,pos 1 t⟩,⟨_,⟨_,h.1,rfl⟩,(iden 0 t _).mp rfl⟩,?_,
      ⟨_,⟨_,h.2,rfl⟩,(iden 1 t _).mp rfl⟩,?_⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,x⟩
      exact h.2 ((iden 1 t i).mpr x ▸ hi)
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden 0 t i).mpr x ▸ h.1)
  have near (m : ℕ) : Tendsto (Kit.rootAt m) atTop atTop :=
    progression (pow_pos (Tape.prime 0).pos _) (Tape.prime 2).one_lt
  have first : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨on,_⟩,r⟩ := (sep.and ((near 0).eventually q)).exists
    apply r
    refine ⟨pos 0 t,⟨_,⟨_,on,rfl⟩,(iden 0 t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact hi ((iden 0 t i).mpr x ▸ on)
  have second : ∃ᶠ n : ℕ in atTop, 0 < (w.a.X n).2 ∧
      (∃ i ∈ J, Drawing.down (w.a.X n) ∈ U i) ∧ (¬ ∃ i ∈ I, Drawing.down (w.a.X n) ∈ U i) := by
    intro q
    obtain ⟨t,⟨_,off⟩,r⟩ := (sep.and ((near 1).eventually q)).exists
    apply r
    refine ⟨pos 1 t,⟨_,⟨_,off,rfl⟩,(iden 1 t _).mp rfl⟩,?_⟩
    rintro ⟨_,⟨i,hi,rfl⟩,x⟩
    exact off ((iden 1 t i).mpr x ▸ hi)
  obtain ⟨W,v,⟨_,⟨i,hi,rfl⟩,iw⟩,no⟩ := recurrent_word w.a U I J first
  obtain ⟨Z,t,⟨_,⟨k,hk,rfl⟩,kz⟩,out⟩ := recurrent_word w.a U J I second
  have pair := on_board R u w U pick read
  exact certify w.a center.1 v t (pair i) (pair k) iw
    (out _ ⟨i,hi,rfl⟩) kz (no _ ⟨k,hk,rfl⟩)

theorem indexobstruction (u : Device (Indexed.tests U)) [Fintype u.T] {s : Size u.k}
    (R : Ready s S) (A : Anchors S s.m s.n) (C : Set (FullImage.Joint u.J u.T S e)) :
    let p := ExactRequest.emit (u.board s S) e C
    ∀ d (U : Fin p.1 → Set (Space d)), family p.2 U → Split U ∧ ManyPieces U := by
  dsimp only
  unfold ExactRequest.emit
  by_cases v : (u.board s S).Valid e (ExactRequest.serial C)
  · rw [if_pos v]
    intro d U h
    obtain ⟨b,hb⟩ := recoverDrawing v (fun x i => x ∈ U i) h.1 h.2
    let B := Option (Base u.J u.T S)
    let pick := fun t : u.T => fun l : Shift => ord B Slot e (.inl (some (.inr (color t,l))))
    apply indexobstructions u R A b U pick
    · intro i j eq
      have hi := (ord B Slot e).injective eq
      simpa [B,color] using hi
    exact fun x i l => hb x (some (.inr (color i,l)))
  rw [if_neg v]
  intro d U h
  exact (ExactRequest.reject.choose_spec ⟨d,same.mpr ⟨U,h⟩⟩).elim

theorem indexrigid (u : Device (Indexed.tests U)) [Fintype u.T] {s : Size u.k}
    (pr : RationalSetup.Prepared s S) (C : Set (FullImage.Joint u.J u.T S e)) :
    CurveSplit.Rigid (ExactRequest.emit (u.board s S) e C) := by
  have a := u.indexobstruction pr.ready pr.anchors C
  exact ⟨fun d U h => (a d U h).1,fun d U h => (a d U h).2⟩

#print axioms indexrigid
end PairBoard.Device
end


open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest OrbitRead RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set
open scoped Classical
noncomputable section
namespace UniformCodes

variable {U : Family} {A : ℕ → Prop} {u : Device (Indexed.tests U)} {s : Size u.k} {S : TestSet}
  {D : Dirs} {R : ℝ} {e d : ℕ}

def Solved (U : Family) (e : ℕ) (A : ℕ → Prop) :=
  ∃ x : PathCodes.Vector, x (idOf []) = 1 ∧ (U.Q e).Solves x ∧ Palette A x

theorem necessary {b : Drawing (u.board s S) e (RSpace d)}
    (pr : Prepared s S) (h : Device.indexPresented A b) : Solved U e A := by
  obtain ⟨w,center,v⟩ := Device.indexorbit pr h
  obtain ⟨a,_⟩ := extractParts b w center
  let q := u.forget w.partialRun
  have z : Palette A (fun j => u.atCell q e j 0) := by
    intro t
    apply ((h (some (.inr (color t,.base)))).trace (v e 0)).congr
    intro j
    exact (identifies b w _ (by rw [← u.coordinate]; exact Tape.addr_reach _ _) t).symm
  exact read_line (u.extract q (e := e) a.1) (u.selected _ a) (z.map u.left)

theorem read_model [Fintype u.T] (pr : Prepared s S) (C : Set (Joint u.J u.T S e))
    (h : ModelIn A d (emit (u.board s S) e C)) : Solved U e A := by
  unfold emit at h
  split at h
  · next ok =>
    obtain ⟨U,v,o⟩ := h
    have l := CurveSplit.as_lists (p := (_,serial C)) (U := U) v
    obtain ⟨b,hb⟩ := recoverDrawing ok (fun x i => x ∈ U i) l.1 l.2
    apply UniformCodes.necessary (b := b) pr
    intro j
    have eq : {x | b.b x j} = U ((ord (Option (Base u.J u.T S)) Slot e) (.inl j)) :=
      Set.ext fun x => Iff.of_eq (hb x j)
    rw [eq]
    exact o _
  exact (ExactRequest.reject.choose_spec ⟨d,by
    have a := h.ordinary
    rwa [ordinary_eq] at a⟩).elim


#print axioms read_model
end UniformCodes
end

