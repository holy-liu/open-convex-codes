import CrossReadout
import MultipleRows

/-! # One prescribed joint code, including all variable slots -/
open Filter GridCode GridCode.Board GridCode.Pen LocalReadout Set
open MultipleRows.Plan
open scoped Classical
noncomputable section
namespace FullImage
variable {J T H : Type} {k : J → ℕ} {r : Rules J T}
variable (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large)

abbrev B (J T : Type) (S : TestSet) := Option (Base J T S)
abbrev Joint (J T : Type) (S : TestSet) (e : ℕ) :=
  Word (B J T S) × (Fin (e+1) → Word Slot)
abbrev Outer (J T : Type) (S : TestSet) := Word (B J T S) × Word Slot

def box (f : Slice.Tri → Large) (n : ℕ) : Set Slice.Tri :=
  {x | CrossReadout.Box n (f x).1.1}

theorem mono : Monotone (box f) := fun _ _ le _ hx => CrossReadout.grows le hx

def slots (e : ℕ) (x : Slice.Tri) : Fin (e+1) → Word Slot :=
  fun l => slotWord s i l.val (f x)

def whole (e : ℕ) (a : Run k r) (t : ℕ) (x : Slice.Tri) : Joint J T S e :=
  (raised s S a t (f x),slots s i f e x)

def small (a : Run k r) (t : ℕ) (x : Slice.Tri) : Outer J T S :=
  (raised s S a t (f x),CrossReadout.dark s i (f x))

def lift (e : ℕ) (z : Outer J T S) : Joint J T S e := (z.1,fun _ => z.2)

theorem lift_eq (hi : 1 ≤ k i) {e n : ℕ} (b : CrossReadout.span (k i) e ≤ n)
    (a : Run k r) (t : ℕ) {x} (o : x ∉ box f n) :
    whole s S i f e a t x = lift S e (small s S i f a t x) := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact CrossReadout.outside s i hi ((CrossReadout.increase _ hi
    (Nat.le_of_lt_succ j.isLt)).trans b) o

theorem freeze (sc : ∀ j, 1 ≤ k j) {a b : Run k r} {n : ℕ}
    (same : ∀ m ≤ budget n, a.val m = b.val m) {x} (h : x ∈ box f n) :
    mainWord s S a (f x) = mainWord s S b (f x) := by
  funext t
  rcases t with ⟨_,_⟩|⟨l,u⟩
  · rfl
  exact propext (CrossReadout.panel sc s a b same h u l)

def display {V : Type} (a : Run k r) (g : Slice.Tri → V) (x : Slice.Tri) :=
  ((mainWord s S a (f x),0 ≤ W (f x).1.1),g x)

def decode {V : Type} (z : ((Word (Base J T S) × Prop) × V) × Prop) : Word (B J T S) × V :=
  (fun l => match l with
    | some b => z.1.1.1 b
    | none => (z.1.1.2 ↔ z.2),z.1.2)

theorem restore {V : Type} (a : Run k r) (g : Slice.Tri → V) (t : ℕ) :
    (fun x => (raised s S a t (f x),g x)) =
    decode S ∘ (fun x => (display s S f a g x,x ∈ threshold f t)) := by
  funext x
  refine Prod.ext ?_ rfl
  funext l
  cases l with
  | some => rfl
  | none =>
    change (0 < roof t (f x).1.1) = (0 ≤ W (f x).1.1 ↔
      (0 ≤ W (f x).1.1 ↔ 0 < roof t (f x).1.1))
    exact propext (by tauto)

variable [Finite J] [Finite T]

theorem select [Preorder H] [Nonempty H] (sc : ∀ j, 1 ≤ k j) (a : H → Run k r)
    (lock : ∀ h n, ∃ q, h ≤ q ∧ ∀ l, q ≤ l → ∀ m ≤ n, (a l).val m = (a h).val m) :
    ∃ p : H, ∃ N A, ∀ q, p ≤ q → ∀ n : ℕ, N ≤ n →
      ∃ v, q ≤ v ∧ ∀ᶠ t in atTop, small s S i f (a v) t '' (box f n)ᶜ = A := by
  let g := fun x => CrossReadout.dark s i (f x)
  let base := fun h => display s S f (a h) g
  let obs := fun h t x => (base h x,x ∈ threshold f t)
  have frozen (h : H) (n : ℕ) : ∃ q, h ≤ q ∧ ∀ l, q ≤ l →
      ∀ᶠ t in atTop, ∀ x ∈ box f n, obs l t x = obs h t x := by
    obtain ⟨q,u,z⟩ := lock h (budget n)
    exact ⟨q,u,fun l hl => Eventually.of_forall fun _ x hx =>
      Prod.ext (Prod.ext (Prod.ext (freeze s S f sc (z l hl) hx) rfl) rfl) rfl⟩
  obtain ⟨p,N,A,sel⟩ := ExactWindows.window_selection (box f) (mono f) obs frozen
    (ExactWindows.exterior (box f) obs)
    (ExactWindows.eventual_exterior (box f) base (threshold f) (falls f))
  refine ⟨p,N,decode S '' A,fun q hq n hn => ?_⟩
  obtain ⟨v,hv,agree⟩ := sel q hq n hn
  refine ⟨v,hv,agree.mono fun t he => ?_⟩
  rw [← he,← Set.image_comp]
  exact congrArg (fun w => w '' (box f n)ᶜ) (restore s S f (a v) g t)

def interiorCode (e n : ℕ) (a : Run k r) : Set (Joint J T S e) :=
  {w | ∀ᶠ t in atTop, w ∈ whole s S i f e a t '' box f n}

theorem steady (e n : ℕ) (a : Run k r) :
    ∀ᶠ t in atTop, interiorCode s S i f e n a = whole s S i f e a t '' box f n := by
  let g := slots s i f e
  obtain ⟨A,ha⟩ := ExactWindows.last_bit (display s S f a g) (box f n) (threshold f) (falls f)
  have ev : ∀ᶠ t in atTop, decode S '' A = whole s S i f e a t '' box f n := by
    filter_upwards [ha] with t ht
    rw [ht,← Set.image_comp]
    exact congrArg (fun w => w '' box f n) (restore s S f a g t).symm
  have eq : interiorCode s S i f e n a = decode S '' A := by
    ext w
    constructor
    · intro h
      obtain ⟨t,et,ht⟩ := (ev.and (show ∀ᶠ t in atTop, w ∈ whole s S i f e a t '' box f n from h)).exists
      rwa [et]
    exact fun h => ev.mono fun _ e => e ▸ h
  rwa [eq]

def candidate (A : Set (Outer J T S)) (e n : ℕ) (a : Run k r) :=
  interiorCode s S i f e n a ∪ lift S e '' A

theorem realize (sc : ∀ j, 1 ≤ k j) {a b : Run k r} {n e : ℕ}
    (bnd : CrossReadout.span (k i) e ≤ n)
    (eq : ∀ m ≤ budget n, b.val m = a.val m)
    {A : Set (Outer J T S)}
    (outside : ∀ᶠ t in atTop, small s S i f b t '' (box f n)ᶜ = A) :
    ∀ᶠ t in atTop, range (whole s S i f e b t) = candidate s S i f A e n a := by
  filter_upwards [steady s S i f e n a,outside] with t h u
  have same (x) (hx : x ∈ box f n) : whole s S i f e b t x = whole s S i f e a t x := by
    refine Prod.ext ?_ rfl
    funext l
    cases l with
    | none => rfl
    | some z => exact congrFun (freeze s S f sc eq hx) z
  unfold candidate
  rw [h,← u]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : x ∈ box f n
    · exact Or.inl ⟨x,hx,(same x hx).symm⟩
    exact Or.inr ⟨_,⟨x,hx,rfl⟩,(lift_eq s S i f (sc i) bnd b t hx).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,same x hx⟩
  exact ⟨x,lift_eq s S i f (sc i) bnd b t hx⟩
open Slice
/-- One fixed chart supports all runs, thresholds and input indices. -/
theorem clipped {J T : Type} [Finite J] {k : J → ℕ} {r : Rules J T}
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) :
    ∃ (D : Dirs) (R : ℝ), let f := clip D R; ∀ (e : ℕ) (a : Run k r) (N : ℕ),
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

/-- The prescribed joint word set has no dependence on the success
witness, its eventual bound, or the successful continuation. -/
theorem prescribed [Preorder H] [Nonempty H] (sc : ∀ j, 1 ≤ k j)
    (bad : T → Prop) (a : H → Run k r)
    (lock : ∀ h n, ∃ q, h ≤ q ∧ ∀ l, q ≤ l → ∀ m ≤ n, (a l).val m = (a h).val m)
    (quiet : ∀ h, ∀ᶠ m in atTop, ¬bad ((a h).val m)) :
    ∃ (D : Dirs) (R : ℝ) (p : H) (N : ℕ) (A : Set (Outer J T S)),
    ∀ e n, N ≤ n → CrossReadout.span (k i) e ≤ n →
    ∀ sim : Run k r, (∃ q, p ≤ q ∧ ∀ v, q ≤ v →
      r.goal ((a v).val (k i ^ e)) ∧ ∀ m ≤ budget n, (a v).val m = sim.val m) →
    ∃ (v : H) (t : ℕ) (b : Drawing (tailSpec s S r i bad) e Slice.Tri),
      (fun x => (b.b x,b.g x)) = whole s S i (clip D R) e (a v) t ∧
      range (fun x => (b.b x,b.g x)) = candidate s S i (clip D R) A e n sim := by
  obtain ⟨D,R,draw⟩ := clipped (r := r) s S i bad
  let g := clip D R
  obtain ⟨p,N,A,pick⟩ := select s S i g sc a lock
  refine ⟨D,R,p,N,A,?_⟩
  rintro e n hn bn sim ⟨q,pq,goal⟩
  obtain ⟨v,hv,ext⟩ := pick q pq n hn
  obtain ⟨ok,eq⟩ := goal v hv
  obtain ⟨M,last⟩ := eventually_atTop.mp (quiet v)
  obtain ⟨t,ht,mt⟩ := ((realize s S i g sc bn eq ext).and (eventually_ge_atTop M)).exists
  obtain ⟨b,hb,hg⟩ := draw e (a v) t ok (fun j hj => last j (mt.trans hj))
  have same : (fun x => (b.b x,b.g x)) = whole s S i g e (a v) t := by rw [hb,hg]; rfl
  exact ⟨v,t,b,same,by rw [same]; exact ht⟩
#print axioms prescribed
end FullImage
end

