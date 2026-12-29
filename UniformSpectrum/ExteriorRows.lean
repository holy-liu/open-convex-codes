import IndexedReadout

/-! # A single exterior alphabet for all sufficiently padded indices

First stabilize the reachable alphabet and its forced row supports.
Then work beyond one fixed window, locking the rows of each witness.
A bounded observation of an activated solution can be duplicated by
a computable dormant solution, so no other exterior word appears. -/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}
variable (u : Device (tests U))

def off {Z : Data} (v : Legal U Z) : Run u.k u.indexed where
  val := cells u 0 Z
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

    rintro ⟨rfl|h,g⟩
    · exact (g (by simp [Device.mark,cells])).elim
    exact (g h.1).elim

abbrev Background (U : Family) := {Z : Data // Legal U Z ∧
    ∀ A : ℕ → Prop, ∀ i j : ℕ → ℕ, Primrec i → Primrec j → Palette A (fun n => rows Z (i n) (j n))}

def rest (U : Family) : Background U := by
  refine ⟨fun _ _ => blankR,fun e => U.blank_ideal _ _,fun A i j a b => ?_⟩
  have h := Palette.decides (A := A) (Primrec.nat_lt.comp b a).computablePred
  have k := Palette.decides (A := A) (Primrec.nat_le.comp b a).computablePred
  have t := Palette.decides (A := A) (Primrec.eq.comp b (Primrec.const 0)).computablePred
  apply (h.prod ((k.prod t).map (fun w => (w.1 ∧ ¬w.2,blankR)))).congr
  intro n
  by_cases l : j n = 0 <;> simp [rows,line,blankR,want,l]

def patch (Z : Data) (e : ℕ) (C : ℕ → Record) : Data :=
  fun i => if i = e then C else Z i

theorem patched {C : ℕ → Record} (v : Legal U Z) (h : (U.Q e).Ideal (e+1) C) :
    Legal U (patch Z e C) := by
  intro i
  unfold patch
  split
  · subst i; exact h
  exact v _

theorem usable (a : Background U) {C : ℕ → Record} (c : Palette A C) {i j : ℕ → ℕ}
    (p : Primrec i) (q : Primrec j) :
    Palette A (fun n => rows (patch a.val e C) (i n) (j n)) := by
  apply (Palette.select (Primrec.eq.comp p (Primrec.const e))
    ((palette_line e c).pre q) (a.property.2 A _ _ p q)).congr
  intro n
  by_cases l : i n = e <;> simp [rows,patch,l]

def substituted (a : Background U) {C : ℕ → Record}
    (h : (U.Q e).Ideal (e+1) C) (c : ∀ A, Palette A C) : Background U :=
  ⟨_,patched a.property.1 h,fun _ _ _ p q => usable a (c _) p q⟩

theorem lit_bound (m : ℕ) (h : lit e m) : m ≤ Indexed.reach e := by
  rw [h.2.2,Kit.index,Kit.rootAt,pow_zero,one_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (prime 1).pos h.2.1)

theorem outside_seed (m : ℕ) (h : Indexed.reach e < m) :
    cells u e Z m = cells u 0 Z m := by
  have j : ¬lit e m := fun w => h.not_ge (lit_bound _ w)
  have k : ¬lit 0 m := by
    intro w
    have y : 1 ≤ Indexed.reach e := Nat.mul_pos (pow_pos (prime 0).pos _) (pow_pos (prime 1).pos _)
    exact h.not_ge ((lit_bound m w).trans (by simpa [Indexed.reach] using y))
  simp only [cells,j,k]

theorem lit_pr {D : Type} [Primcodable D] {i j : D → ℕ} (p : Primrec i) (q : Primrec j) :
    PrimrecPred (fun n => lit (i n) (j n)) :=
  (Primrec.eq.comp ((valuation 0).comp q) p).and
    ((Primrec.nat_le.comp ((valuation 1).comp q) p).and (Primrec.eq.comp q
      (Primrec.nat_mul.comp (power.comp (Primrec.const _) ((valuation 1).comp q))
        (Primrec.nat_mul.comp (Primrec.const _) (power.comp (Primrec.const _) p)))))

theorem visible_patch (a : Background U) {C : ℕ → Record} (c : Palette A C) (e : ℕ) :
    Palette A (cells u e (patch a.val e C)) := by
  have probe : Palette A (fun m z => (u.p z).scan (point m)) := by
    intro t
    have z (w : Letter × Letter) : Pos A (fun m => (u.p w).scan (point m) = t w) :=
      Pos.prim ((u.p w).fast _ valuation (t w))
    exact (Pos.all z).congr fun _ => funext_iff.symm
  have w := (Primrec.eq.comp Primrec.id (Primrec.const (1:ℕ))).or
    (lit_pr (Primrec.const e) Primrec.id)
  have b := Primrec.eq.comp (valuation 0) (Primrec.const 0)
  exact probe.prod ((Palette.decides w.computablePred).prod ((Palette.const A True).prod
    ((Palette.decides b.computablePred).prod ((usable a c (valuation 0) (valuation 1)).prod
      (usable a c (valuation 0) (valuation 2))))))

open CrossReadout GridCode.Model FullImage
theorem seed_window (m : ℕ) (h : cells u e Z m ≠ cells u 0 Z m) :
    e ≤ m ∧ m ≤ Indexed.reach e := by
  have a : lit e m := by
    by_contra p
    have q : lit 0 m → m = 1 := by
      intro k
      have d := Nat.eq_zero_of_le_zero k.2.1
      simpa [d,Kit.index,Kit.rootAt] using k.2.2
    apply h
    simp only [cells,p,or_false,or_iff_left_of_imp q]
  exact ⟨a.1 ▸ Graft.low m,lit_bound _ a⟩

theorem away_test {p : Pen.Space} (o : ¬Box (Indexed.radius e) p) (i : Shift)
    (d : Width) (t : u.T) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (e:ℝ)^2) :
    shade (test d a b (cells u e Z) t) i p ↔ shade (test d a b (cells u 0 Z) t) i p := by
  refine and_congr_right fun w => and_congr_right fun h => forall_congr' fun m => ?_
  by_cases eq : cells u e Z m = cells u 0 Z m
  · rw [eq]
  obtain ⟨l,r⟩ := seed_window u m eq
  have bnd : span m 1 ≤ Indexed.radius e := by
    have q : m ≤ Indexed.size e := r.trans (Nat.le_add_left _ _)
    unfold Indexed.radius span
    gcongr
  have b' : b ≤ (m:ℝ)^2 := hb.trans (by gcongr)
  have y : tangent m (i.xx p / i.ww p / a) < i.yy p / i.ww p / b - 1/100 + d.e := by
    by_contra! v
    exact o (grows bnd (capture (e := 1) w ha hab b' h (by simpa using v)))
  exact ⟨fun _ _ _ => y,fun _ _ _ => y⟩

theorem away_word {s : Size u.k} (S : TestSet) (p : 0 < e)
    (v : Legal U Z) (a : Enabled Z e) (le : ∀ i, u.k i ≤ e)
    {x : Large} (o : ¬Box (Indexed.radius e) x.1.1) :
    raised s S (make u v p a) 0 x = raised s S (UniformCodes.off u v) 0 x := by
  have b : (1:ℝ) ≤ (e:ℝ)^2 := (square p).2.2
  have c (i) : (u.k i:ℝ)^2 ≤ (e:ℝ)^2 := by gcongr; exact le _
  have k (i : u.J) := square (show 1 ≤ u.k i from (prime _).one_le)
  funext w
  rcases w with _|⟨_,_⟩|⟨((_|_)|(_|_))|⟨t,_|⟨i,_|_⟩⟩,l⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · apply propext
    simpa only [shade,CrossReadout.test,div_one] using! away_test (Z := Z) u o l s.d t le_rfl le_rfl b
  · apply propext
    simpa only [shade,CrossReadout.test,div_one] using! away_test (Z := Z) u o l s.d t le_rfl (k i).2.2 (c i)
  exact propext (away_test (Z := Z) u o l s.d t (k i).1 (k i).2.1 (c i))

open RowAvoidance Set LocalReadout
open GridCode.Board.Slice
structure Hist (U : Family) where
  B : Background U
  cut : ℕ
  low : ℕ

instance : Nonempty (Hist U) := ⟨⟨rest U,0,0⟩⟩
instance : Preorder (Hist U) where
  le a b := a.cut ≤ b.cut ∧ a.low ≤ b.low ∧ ∀ i ≤ a.cut, b.B.val i = a.B.val i
  le_refl _ := ⟨le_rfl,le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ g h := ⟨g.1.trans h.1,g.2.1.trans h.2.1,
    fun i hi => (h.2.2 i (hi.trans g.1)).trans (g.2.2 i hi)⟩

variable (s : Size u.k) (S : TestSet) (f : Tri → Large)

def count := Nat.card (B u.J u.T S)

def outsideAt {Z : Data} (v : Legal U Z) (x : Tri) :=
  small s S 0 f (UniformCodes.off u v) 0 x

def observe (p : Hist U) (w : Outer u.J u.T S) (l : supports (count u S)) :=
  ∃ x ∉ box f p.low, ∀ {Z : Data} (v : Legal U Z),
    (∀ i ∈ l.val, Z i = p.B.val i) → outsideAt u s S f v x = w

def alphabet (p : Hist U) := reachable (observe u s S f) p

theorem support_at (p : Hist U) {x : Tri} (o : x ∉ box f p.low) :
    outsideAt u s S f p.B.property.1 x ∈ alphabet u s S f p := by
  obtain ⟨V,b,t⟩ := LocalSamples.point (r := u.indexed) s S 0 (f x)
  refine ⟨p,le_rfl,⟨V.image (fun n => point n 0),Finset.card_image_le.trans b⟩,x,o,?_⟩
  intro Z v h
  refine Prod.ext (t _ _ ?_) rfl
  intro n hn
  change cells u 0 Z n = cells u 0 p.B.val n
  have k : Z (point n 0) = p.B.val (point n 0) := h _ (Finset.mem_image_of_mem _ hn)
  simp only [cells,rows,k]

def quietSet (e n : ℕ) (Z : Data) (w : Outer u.J u.T S) :=
  ∃ x ∉ box f n, ∀ {Y : Data} (v : Legal U Y),
    (∀ i, i ≠ e → Y i = Z i) → outsideAt u s S f v x = w

theorem choose_background :
    ∃ p : Hist U, ∃ N, ∀ e > N, ∀ n ≥ p.low, ∃ q : Hist U, p ≤ q ∧
      (∀ i ≤ budget n, q.B.val i = p.B.val i) ∧
      ∀ w ∈ alphabet u s S f p, quietSet u s S f e n q.B.val w := by
  obtain ⟨p,N,k⟩ := stabilize (observe u s S f)
  refine ⟨p,N,fun e he n hn => ?_⟩
  let q : Hist U := ⟨p.B,max p.cut (budget n),n⟩
  have pq : p ≤ q := ⟨le_max_left _ _,hn,fun _ _ => rfl⟩
  have go (A : Set (Outer u.J u.T S)) (a : A ⊆ alphabet u s S f p) :
      ∃ r, q ≤ r ∧ ∀ z, r ≤ z → ∀ w ∈ A, quietSet u s S f e n z.B.val w := by
    induction A, Set.toFinite A using Set.Finite.induction_on with
    | empty => exact ⟨q,le_rfl,by simp⟩
    | @insert w W _ _ ih =>
      obtain ⟨r,qr,t⟩ := ih ((subset_insert _ _).trans a)
      obtain ⟨v,rv,l,⟨x,hx,b⟩,avoid⟩ := (k r (pq.trans qr)).2 e he w (a (mem_insert _ _))
      let y : Hist U := {v with cut := max v.cut (l.val.sup id)}
      have vy : v ≤ y := ⟨le_max_left _ _,le_rfl,fun _ _ => rfl⟩
      refine ⟨y,qr.trans (rv.trans vy),fun z yz j m => ?_⟩
      rcases m with rfl|m
      · refine ⟨x,fun h => hx (FullImage.mono f (show n ≤ v.low from (qr.trans rv).2.1) h),
          fun h a => b h ?_⟩
        intro i hi
        have le : i ≤ y.cut := (show i ≤ l.val.sup id from Finset.le_sup (f := id) hi).trans
          (le_max_right _ _)
        exact (a i (fun eq => avoid (eq ▸ hi))).trans (yz.2.2 i le)
      exact t z (rv.trans (vy.trans yz)) j m
  obtain ⟨r,qr,t⟩ := go _ Subset.rfl
  exact ⟨r,pq.trans qr,fun i hi => qr.2.2 i (hi.trans (le_max_right _ _)),t _ le_rfl⟩

theorem copy_word {p q : Hist U} (pq : p ≤ q) (fresh : p.cut < e)
    (cap : 12*count u S ≤ e) (high : p.low ≤ Indexed.radius e)
    {C : ℕ → Record} (c : (U.Q e).Ideal (e+1) C)
    {x : Tri} (hx : x ∉ box f (Indexed.radius e)) :
    outsideAt u s S f (patched q.B.property.1 c) x ∈ alphabet u s S f p := by
  obtain ⟨V,b,t⟩ := LocalSamples.point (r := u.indexed) s S 0 (f x)
  have card := Device.samples_card V
  change V.card ≤ count u S at b
  obtain ⟨D,v,a,h⟩ := repair_line (A := fun _ => True) (U := U) c (Device.samples V) (by omega)
  let B := substituted (U := U) q.B v (fun A w => (a w).trans (Pos.const A True))
  let r : Hist U := ⟨B,p.cut,p.low⟩
  have pr : p ≤ r := by
    refine ⟨le_rfl,le_rfl,fun i hi => ?_⟩
    change patch q.B.val e D i = _
    rw [patch,if_neg (hi.trans_lt fresh).ne]
    exact pq.2.2 _ hi
  have g := support_at u s S f r (x := x) (fun j => hx (FullImage.mono f high j))
  have eq : outsideAt u s S f (patched q.B.property.1 c) x = outsideAt u s S f r.B.property.1 x := by
    refine Prod.ext (t _ _ ?_) rfl
    intro n hn
    change cells u 0 (patch q.B.val e C) n = cells u 0 (patch q.B.val e D) n
    have i := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun n => point n 1) hn))
    have j := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun n => point n 2) hn))
    by_cases m : point n 0 = e
    · simp only [cells,rows,patch,m,if_true,i,j]
    simp only [cells,rows,patch,m,if_false]
  rw [eq]
  obtain ⟨z,rz,k⟩ := g
  exact ⟨z,pr.trans rz,k⟩

def GoodLayer (p : Hist U) (N e : ℕ) :=
  N < e ∧ p.cut < e ∧ p.low ≤ Indexed.radius e ∧ 12*count u S ≤ e ∧
  (∀ i, u.k i ≤ e) ∧ span (u.k 0) e ≤ Indexed.radius e

theorem exact_outer {p q : Hist U} {N : ℕ} (ok : GoodLayer u S p N e)
    (pq : p ≤ q)
    (save : ∀ w ∈ alphabet u s S f p, quietSet u s S f e (Indexed.radius e) q.B.val w)
    {C : ℕ → Record} (c : (U.Q e).Ideal (e+1) C) (a : Enabled (patch q.B.val e C) e) :
    let b := make u (patched q.B.property.1 c) (Nat.zero_lt_of_lt ok.1) a
    small s S 0 f b 0 '' (box f (Indexed.radius e))ᶜ = alphabet u s S f p := by
  have pos := Nat.zero_lt_of_lt ok.1
  have eq (x : Tri) (hx : x ∉ box f (Indexed.radius e)) :
      small s S 0 f (make u (patched q.B.property.1 c) pos a) 0 x =
      outsideAt u s S f (patched q.B.property.1 c) x :=
    Prod.ext (away_word u S pos _ a ok.2.2.2.2.1 hx) rfl
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [eq x hx]
    exact copy_word u s S f pq ok.2.1 ok.2.2.2.1 ok.2.2.1 c hx
  intro h
  obtain ⟨x,hx,v⟩ := save w h
  exact ⟨x,hx,(eq x hx).trans (v _ (fun i hi => if_neg hi))⟩

#print axioms choose_background
#print axioms exact_outer
end UniformCodes
end

