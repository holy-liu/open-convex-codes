import Statements

/-! # Effective open convex codes lie uniformly in Sigma^0_3

The domain of a partial recursive program enumerates tagged open balls.
Both positive and negative tests include a mesh correction. A positive test
uses a fixed finite prefix with a strictly positive buffer. A negative test
ranges over longer prefixes and uses a vanishing buffer.
-/
open Filter Topology Set Metric QuantCover QuantCover.Lattice RatTest
open scoped Classical
noncomputable section
namespace CEBalls
open Nat.Partrec

abbrev B := ℕ × Vertex × ℕ
def unpack {α : Type} [Encodable α] [Inhabited α] (j : ℕ) : α :=
  (Encodable.decode j).getD default
theorem full {α : Type} [Encodable α] [Inhabited α] (x : α) :
    unpack (Encodable.encode x) = x := by simp [unpack]

def rad (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def region (c : Code) (d i : ℕ) : Set (Space d) :=
  {x | ∃ b : B, (c.eval (Encodable.encode (i,b))).Dom ∧
    dist x (point d b.1 b.2.1) < rad b.2.2}

def hit (c : Code) (i s : ℕ) {d : ℕ} (x : Space d) (r : ℝ) :=
  ∃ j ∈ List.range s, let b : B := unpack j
    (Code.evaln s c (Encodable.encode (i,b))).isSome = true ∧
    dist x (point d b.1 b.2.1) + r < rad b.2.2

variable {c : Code} {d i s k : ℕ} {x y : Space d} {r t : ℝ}

theorem shift (h : hit c i s x r) (a : s ≤ k) (e : dist y x + t ≤ r) :
    hit c i k y t := by
  obtain ⟨j,hj,hb⟩ := h
  dsimp only at hb
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hb.1
  refine ⟨j, List.mem_range.mpr ((List.mem_range.mp hj).trans_le a), ?_⟩
  dsimp only
  exact ⟨Option.isSome_iff_exists.mpr ⟨v, Code.evaln_mono a hv⟩,
    by linarith [hb.2,dist_triangle y x (point d (unpack j : B).1 (unpack j : B).2.1)]⟩

theorem of_hit (h : hit c i s x r) (a : dist y x ≤ r) : y ∈ region c d i := by
  obtain ⟨j,_,hb⟩ := shift h le_rfl (t := 0) (by simpa using a)
  dsimp only at hb
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hb.1
  exact ⟨unpack j, (Code.evaln_sound hv).1, by simpa only [add_zero] using hb.2⟩

theorem thick (h : x ∈ region c d i) : ∃ s r, 0 < r ∧ hit c i s x r := by
  obtain ⟨b,hb,lt⟩ := h
  obtain ⟨m,hm⟩ := Code.evaln_complete.mp (Part.get_mem hb)
  refine ⟨max m (Encodable.encode b + 1),
    (rad b.2.2 - dist x (point d b.1 b.2.1))/2,by linarith,
    Encodable.encode b,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [full]
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,Code.evaln_mono (le_max_left _ _) hm⟩,by linarith⟩

theorem opened (c : Code) (d i : ℕ) : IsOpen (region c d i) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨s,r,hr,h⟩ := thick hx
  exact ⟨r,hr, fun _ hy => of_hit h (Metric.mem_ball.mp hy).le⟩

theorem buffered (h : x ∈ region c d i) :
    ∀ᶠ n : ℕ in atTop, hit c i n x (rad n) := by
  obtain ⟨s,r,hr,h⟩ := thick h
  filter_upwards [eventually_ge_atTop s,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hr)]
    with n hn hn'
  exact shift h hn (by rw [dist_self,zero_add]; exact le_of_lt hn')

theorem reach (x : Space d) : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

/-- Midpoints preserve a common open margin, so bisection fills the segment. -/
theorem by_mid {U : Set (Space d)} (ho : IsOpen U)
    (hm : ∀ x ∈ U, ∀ y ∈ U, midpoint ℝ x y ∈ U) : Convex ℝ U := by
  intro x hx y hy
  obtain ⟨r,hr,hx'⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨s,hs,hy'⟩ := Metric.isOpen_iff.mp ho y hy
  let δ := min r s
  have hp : 0 < δ := lt_min hr hs
  have claim (n : ℕ) (u v : Space d)
      (hu : Metric.ball u δ ⊆ U) (hv : Metric.ball v δ ⊆ U)
      (len : dist u v < (n+1:ℝ)*δ) :
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b=1 → a • u + b • v ∈ U := by
    induction n generalizing u v with
    | zero =>
      apply fun a b ha hb hab => hu ((convex_ball u δ) (mem_ball_self hp)
        (show v ∈ Metric.ball u δ from by simpa [dist_comm] using len) ha hb hab)
    | succ n ih =>
      let z := midpoint ℝ u v
      have hz : Metric.ball z δ ⊆ U := by
        intro w hw
        have h : ‖w - z‖ < δ := by rwa [← dist_eq_norm]
        have f : midpoint ℝ (w-z+u) (w-z+v) = w := by
          unfold z
          simp only [midpoint_eq_smul_add,invOf_eq_inv]
          module
        rw [← f]
        exact hm _ (hu (by simpa [Metric.mem_ball,dist_eq_norm] using h))
          _ (hv (by simpa [Metric.mem_ball,dist_eq_norm] using h))
      have hl : dist u z < (n+1:ℝ)*δ ∧ dist z v < (n+1:ℝ)*δ := by
        simp only [z,dist_left_midpoint,dist_midpoint_right,Real.norm_ofNat]
        push_cast at len
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
      intro a b ha hb hab
      rcases le_total b a with h|h
      · have e : a • u + b • v = (a-b) • u + (b+b) • z := by
          simp only [z,midpoint_eq_smul_add,invOf_eq_inv]
          module
        rw [e]
        exact ih u z hu hz hl.1 (by linarith) (by linarith) (by linarith)
      have e : a • u + b • v = (a+a) • z + (b-a) • v := by
        simp only [z,midpoint_eq_smul_add,invOf_eq_inv]
        module
      rw [e]
      exact ih z v hz hv hl.2 (by linarith) (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x y / δ)
  exact claim n x y ((Metric.ball_subset_ball (min_le_left _ _)).trans hx')
    ((Metric.ball_subset_ball (min_le_right _ _)).trans hy')
    (by linarith [(div_lt_iff₀ hp).mp hn])

theorem shrinking (d : ℕ) : Tendsto (err d) seqF (𝓝 0) := by
  simpa only [← funext (err_eq d 0)] using van (mesh d 0)

theorem keep {v : ℕ → Space d} (h : Tendsto v seqF (𝓝 x))
    (a : ∀ k, hit c i s (v k) (rad s - err d k)) : x ∈ region c d i := by
  have b := (tendsto_const_nhds (x := x)).dist h
  rw [dist_self] at b
  have e := b.add (shrinking d)
  rw [add_zero] at e
  obtain ⟨n,hn⟩ := (e.eventually (gt_mem_nhds (show 0 < rad s by unfold rad; positivity))).exists
  exact of_hit (a n) (le_sub_iff_add_le.mpr (le_of_lt hn))

theorem avoid {v : ℕ → Space d} (h : Tendsto v seqF (𝓝 x))
    (a : ∀ k, ¬hit c i k (v k) (err d k)) : x ∉ region c d i := by
  intro hx
  obtain ⟨s,r,hr,hb⟩ := thick hx
  have b := h.dist (tendsto_const_nhds (x := x))
  rw [dist_self] at b
  have e := b.add (shrinking d)
  rw [add_zero] at e
  obtain ⟨n,hn,ht⟩ := ((e.eventually (gt_mem_nhds hr)).and
    ((eventually_ge_atTop s).filter_mono (show seqF ≤ atTop from Ultrafilter.of_le _))).exists
  exact a n (shift hb ht (le_of_lt hn))

def testPt (c : Code) (d s k : ℕ) (v : Vertex) (i : ℕ) :=
  hit c i s (point d k v) (rad s - err d k)

def taken (c : Code) (d l : ℕ) (w : List ℕ) (s k : ℕ) :=
  ∃ v ∈ sites d s k, sqDist d k v [] ≤ (s:ℝ)^2 ∧
    ∀ i ∈ List.range l, (i ∈ w → testPt c d s k v i) ∧
      (i ∉ w → ¬ hit c i k (point d k v) (err d k))

def splitMid (c : Code) (d i s k : ℕ) :=
  ∃ v ∈ sites d s k, ∃ u ∈ sites d s k,
    sqDist d k v [] ≤ (s:ℝ)^2 ∧ sqDist d k u [] ≤ (s:ℝ)^2 ∧
    testPt c d s k v i ∧ testPt c d s k u i ∧
    ¬hit c i k (midpoint ℝ (point d k v) (point d k u)) (err d k)

theorem sample (hx : ‖x‖ ≤ (s:ℝ)) (k : ℕ) :
    ∃ v ∈ sites d s k, sqDist d k v [] ≤ (s:ℝ)^2 ∧ dist (point d k v) x ≤ err d k := by
  let G := mesh d s
  obtain ⟨v,hv,e⟩ := grid_pt.mp (G.member k x)
  exact ⟨v,hv,(smallPoint _).mpr (e.symm ▸ (G.shorter k x).trans hx),
    by rw [e,err_eq d s]; exact G.close k x hx⟩

theorem limits {v : ℕ → Vertex} (h : ∀ k, sqDist d k (v k) [] ≤ (s:ℝ)^2) :
    ∃ x : Space d, Tendsto (fun k => point d k (v k)) seqF (𝓝 x) := by
  obtain ⟨x,_,t⟩ := compact_limit (isCompact_closedBall (0:Space d) (s:ℝ))
    (v := fun k => point d k (v k)) (fun k => by
      rw [mem_closedBall,dist_zero_right]
      exact (smallPoint _).mp (h k))
  exact ⟨x,t⟩

theorem convex_iff :
    Convex ℝ (region c d i) ↔ ∀ s, ∃ k, ¬splitMid c d i s k := by
  constructor
  · intro h s
    by_contra! bad
    unfold splitMid at bad
    choose v _ u _ hv hu vyes uyes no using bad
    obtain ⟨x,hx⟩ := limits hv
    obtain ⟨y,hy⟩ := limits hu
    exact avoid (hx.midpoint (R := ℝ) hy) no
      (h.midpoint_mem (keep hx vyes) (keep hy uyes))
  intro h
  apply by_mid (opened _ _ _)
  intro x hx y hy
  obtain ⟨s,⟨⟨px,py⟩,a⟩,b⟩ :=
    ((((reach x).and (reach y)).and (buffered hx)).and (buffered hy)).exists
  obtain ⟨k,hk⟩ := h s
  obtain ⟨v,hv,lv,dv⟩ := sample px k
  obtain ⟨u,hu,lu,du⟩ := sample py k
  by_contra hn
  apply hk
  refine ⟨v,hv,u,hu,lv,lu,shift a le_rfl (by linarith),shift b le_rfl (by linarith),
    fun ht => hn (of_hit ht ?_)⟩
  rw [dist_comm]
  exact (dist_midpoint_midpoint_le _ _ _ _).trans (by linarith)

def occurs (c : Code) (d l : ℕ) (w : List ℕ) :=
  ∃ x : Space d, ∀ i ∈ List.range l, i ∈ w ↔ x ∈ region c d i

variable {l : ℕ} {L : Words} {w : List ℕ}

theorem positive (h : occurs c d l w) :
    ∀ᶠ s : ℕ in atTop, ∀ k, taken c d l w s k := by
  obtain ⟨x,hx⟩ := h
  have e : ∀ᶠ s : ℕ in atTop, ∀ i ∈ (List.range l : List ℕ).toFinset,
      i ∈ w → hit c i s x (rad s) := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    intro i hi
    by_cases hw : i ∈ w
    · exact (buffered ((hx i (List.mem_toFinset.mp hi)).mp hw)).mono (fun _ h _ => h)
    exact Eventually.of_forall (fun _ t => (hw t).elim)
  filter_upwards [reach x,e] with s hs he
  intro k
  obtain ⟨v,hv,lv,dv⟩ := sample hs k
  refine ⟨v,hv,lv,fun i hi => ⟨fun hw =>
    shift (he i (List.mem_toFinset.mpr hi) hw) le_rfl (by linarith),?_⟩⟩
  exact fun hw t => hw ((hx i hi).mpr (of_hit t (by rwa [dist_comm])))

theorem restore (h : ∀ k, taken c d l w s k) : occurs c d l w := by
  unfold taken at h
  choose v _ hv H using h
  obtain ⟨x,hx⟩ := limits hv
  refine ⟨x,fun i hi => ⟨fun hw => keep hx (fun k => (H k i hi).1 hw),?_⟩⟩
  intro hm
  by_contra hn
  exact avoid hx (fun k => (H k i hi).2 hn) hm

/-- One partial recursive index enumerates tagged rational balls, using its domain.
The empty word is implicit and labels outside the input alphabet are ignored. -/
def realizes (c : Code) (d l : ℕ) (L : Words) :=
  (∀ i : Fin l, Convex ℝ (region c d i.val)) ∧
  ∀ W : Set (Fin l), W ∈ code l L ↔
    ∃ x : Space d, ∀ i : Fin l, i ∈ W ↔ x ∈ region c d i.val

theorem occ_iff : occurs c d l w ↔
    ∃ x : Space d, ∀ i : Fin l, i ∈ word l w ↔ x ∈ region c d i.val :=
  ⟨fun ⟨x,hx⟩ => ⟨x,fun i => hx _ (List.mem_range.mpr i.isLt)⟩,
   fun ⟨x,hx⟩ => ⟨x,fun i hi => hx ⟨i,List.mem_range.mp hi⟩⟩⟩

abbrev Ask := ℕ × List ℕ × ℕ
abbrev Answer := ℕ × ℕ

def trial (c : Code) (d l : ℕ) (L : Words) (N : ℕ) (q : Ask) (a : Answer) :=
  (∀ w ∈ []::L, taken c d l w N q.1) ∧
  (found l L q.2.1 ∨ ¬taken c d l q.2.1 q.1 a.1) ∧
  (q.2.2 ∈ List.range l → ¬splitMid c d q.2.2 q.1 a.2)

theorem certificate : realizes c d l L ↔ ∃ N, ∀ q, ∃ a, trial c d l L N q a := by
  constructor
  · rintro ⟨cv,eq⟩
    have e : ∀ᶠ N : ℕ in atTop, ∀ w ∈ ([]::L).toFinset, ∀ k, taken c d l w N k := by
      apply (eventually_all_finite (Set.toFinite _)).mpr
      intro w hw
      exact positive (occ_iff.mpr ((eq _).mp ⟨w,List.mem_toFinset.mp hw,rfl⟩))
    obtain ⟨N,hN⟩ := e.exists
    refine ⟨N,?_⟩
    rintro ⟨s,w,i⟩
    have a : ∃ k, found l L w ∨ ¬taken c d l w s k := by
      by_contra! h
      exact (h 0).1 ((listed_iff _).mpr ((eq _).mpr (occ_iff.mp
        (restore (fun k => (h k).2)))))
    have b : ∃ k, i ∈ List.range l → ¬splitMid c d i s k := by
      by_cases hi : i ∈ List.range l
      · obtain ⟨k,hk⟩ := convex_iff.mp (cv ⟨i,List.mem_range.mp hi⟩) s
        exact ⟨k,fun _ => hk⟩
      exact ⟨0,fun t => (hi t).elim⟩
    obtain ⟨k,hk⟩ := a
    obtain ⟨m,hm⟩ := b
    exact ⟨(k,m),fun w hw => hN _ (List.mem_toFinset.mpr hw) s,hk,hm⟩
  rintro ⟨N,h⟩
  constructor
  · intro i
    apply convex_iff.mpr
    intro s
    obtain ⟨a,_,_,ha⟩ := h (s,[],i.val)
    exact ⟨a.2,ha (List.mem_range.mpr i.isLt)⟩
  intro W
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply occ_iff.mp
    apply restore (s := N)
    intro k
    obtain ⟨a,ha⟩ := h (k,[],0)
    exact ha.1 w hw
  obtain ⟨w,_,rfl⟩ := repr_word W
  intro hg
  obtain ⟨s,hs⟩ := (positive (occ_iff.mpr hg)).exists
  obtain ⟨a,_,ha,_⟩ := h (s,w,0)
  exact (listed_iff _).mp (ha.resolve_right (fun f => f (hs a.1)))


section Recursion
variable {A : Type} [Primcodable A]

theorem unpack_pr {α : Type} [Primcodable α] [Inhabited α] :
    Primrec (unpack : ℕ → α) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def msq (d k : ℕ) (v u : Vertex) (b : B) :=
  ∑ j ∈ Finset.range d, ((1/2:ℝ) * (axisQ k v j + axisQ k u j) - axisQ b.1 b.2.1 j)^2

theorem dsq (d k : ℕ) (v u : Vertex) (b : B) :
    msq d k v u b =
      dist (midpoint ℝ (point d k v) (point d k u)) (point d b.1 b.2.1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,msq,Finset.sum_range]
  simp [midpoint_eq_smul_add,point,Real.norm_eq_abs,invOf_eq_inv,mul_add]

variable {D K I S : A → ℕ} {V U : A → Vertex} {C : A → Code} {T : A → ℝ}

theorem msq_pr (hd : Primrec D) (hk : Primrec K) (hv : Primrec V) (hu : Primrec U)
    {f : A → B} (hf : Primrec f) : RC (fun x => msq (D x) (K x) (V x) (U x) (f x)) := by
  have half : RC (fun _ : A × ℕ => (1/2:ℝ)) := by
    convert rcInv (A := A × ℕ) (Primrec.const 1) using 1
    norm_num
  unfold msq
  refine sumRange hd ?_
  exact ((half.mul ((axisQ_pr (takeF hk) (takeF hv) Primrec.snd).add
    (axisQ_pr (takeF hk) (takeF hu) Primrec.snd))).sub
    (axisQ_pr (takeF (Primrec.fst.comp hf)) (takeF (Primrec.fst.comp
      (Primrec.snd.comp hf))) Primrec.snd)).sq

theorem hitMid_pr (hc : Primrec C) (hi : Primrec I) (hs : Primrec S) (hd : Primrec D)
    (hk : Primrec K) (hv : Primrec V) (hu : Primrec U) (ht : RC T) :
    PrimrecPred (fun x => hit (C x) (I x) (S x)
      (midpoint ℝ (point (D x) (K x) (V x)) (point (D x) (K x) (U x))) (T x)) := by
  unfold hit
  refine bex (rangeP hs) ?_
  have b := (unpack_pr (α := B)).comp (Primrec.snd (α := A) (β := ℕ))
  have check := Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (((takeF hs).pair (takeF hc)).pair (Primrec.encode.comp ((takeF hi).pair b))))
  refine (Primrec.eq.comp check (Primrec.const true)).and ?_
  have a := (rcInv (Primrec.snd.comp (Primrec.snd.comp b))).sub (ht.comp Primrec.fst)
  refine ((rcZero.lt a).and ((msq_pr (takeF hd) (takeF hk) (takeF hv) (takeF hu) b).lt
    a.sq)).of_eq ?_
  intro x
  rw [dsq]
  exact ⟨fun ⟨h,g⟩ => lt_sub_iff_add_lt.mp ((sq_lt_sq₀ dist_nonneg h.le).mp g),
    fun h => by
      have e := lt_sub_iff_add_lt.mpr h
      exact ⟨lt_of_le_of_lt dist_nonneg e,(sq_lt_sq₀ dist_nonneg
        (dist_nonneg.trans e.le)).mpr e⟩⟩

theorem hit_pr (hc : Primrec C) (hi : Primrec I) (hs : Primrec S) (hd : Primrec D)
    (hk : Primrec K) (hv : Primrec V) (ht : RC T) :
    PrimrecPred (fun x => hit (C x) (I x) (S x) (point (D x) (K x) (V x)) (T x)) := by
  simpa only [midpoint_self] using hitMid_pr hc hi hs hd hk hv hv ht

theorem test_pr (hc : Primrec C) (hd : Primrec D) (hs : Primrec S) (hk : Primrec K)
    (hv : Primrec V) (hi : Primrec I) :
    PrimrecPred (fun x => testPt (C x) (D x) (S x) (K x) (V x) (I x)) :=
  hit_pr hc hi hs hd hk hv ((rcInv hs).sub (err_pr hd hk))

theorem split_pr (hc : Primrec C) (hd : Primrec D) (hi : Primrec I)
    (hs : Primrec S) (hk : Primrec K) :
    PrimrecPred (fun x => splitMid (C x) (D x) (I x) (S x) (K x)) := by
  unfold splitMid
  refine bex (sites_pr hd hs hk) ?_
  refine bex (takeF (sites_pr hd hs hk)) ?_
  have first := Primrec.fst (α := A × Vertex) (β := Vertex)
  have p := Primrec.fst.comp first
  have v := Primrec.snd.comp first
  have u := Primrec.snd (α := A × Vertex) (β := Vertex)
  have norm := fun {w} (q : Primrec w) => (sqDist_pr (hd.comp p) (hk.comp p) q
    (Primrec.const [])).le (rcCast (hs.comp p)).sq
  have pred := fun {w} (q : Primrec w) => test_pr (hc.comp p) (hd.comp p) (hs.comp p)
    (hk.comp p) q (hi.comp p)
  exact (norm v).and ((norm u).and ((pred v).and ((pred u).and
    (hitMid_pr (hc.comp p) (hi.comp p) (hk.comp p) (hd.comp p)
      (hk.comp p) v u ((err_pr hd hk).comp p)).not)))

variable {M : A → ℕ} {W : A → List ℕ}

theorem taken_pr (hc : Primrec C) (hd : Primrec D) (hl : Primrec M) (hw : Primrec W)
    (hs : Primrec S) (hk : Primrec K) :
    PrimrecPred (fun x => taken (C x) (D x) (M x) (W x) (S x) (K x)) := by
  unfold taken
  refine bex (sites_pr hd hs hk) ?_
  refine ((sqDist_pr (takeF hd) (takeF hk) Primrec.snd (Primrec.const [])).le
    (rcCast (takeF hs)).sq).and ?_
  refine RatTest.ball (takeF (rangeP hl)) ?_
  have first := Primrec.fst (α := A × Vertex) (β := ℕ)
  have p := Primrec.fst.comp first
  have v := Primrec.snd.comp first
  have i := Primrec.snd (α := A × Vertex) (β := ℕ)
  have t := memNat i (hw.comp p)
  exact (imp t (test_pr (hc.comp p) (hd.comp p) (hs.comp p) (hk.comp p) v i)).and
    (imp t.not (hit_pr (hc.comp p) i (hk.comp p) (hd.comp p) (hk.comp p)
      v ((err_pr hd hk).comp p)).not)

theorem trial_pr {F : A → Words} {Q : A → Ask} {Z : A → Answer}
    (hc : Primrec C) (hd : Primrec D) (hl : Primrec M) (hf : Primrec F) (hs : Primrec S)
    (hq : Primrec Q) (hz : Primrec Z) :
    PrimrecPred (fun x => trial (C x) (D x) (M x) (F x) (S x) (Q x) (Z x)) := by
  have s := Primrec.fst.comp hq
  have w := Primrec.fst.comp (Primrec.snd.comp hq)
  have i := Primrec.snd.comp (Primrec.snd.comp hq)
  unfold trial
  refine PrimrecPred.and ?_ (((found_pr hl hf w).or
    (taken_pr hc hd hl w s (Primrec.fst.comp hz)).not).and
    (imp (memNat i (rangeP hl)) (split_pr hc hd i s (Primrec.snd.comp hz)).not))
  refine RatTest.ball (consP hf) ?_
  exact taken_pr (takeF hc) (takeF hd) (takeF hl) Primrec.snd (takeF hs) (takeF s)
end Recursion

open OpenConvexCodes

def effective (d : ℕ) (p : Input) := ∃ c : Code, realizes c d p.1 p.2

theorem forget {p : Input} (h : effective d p) : realizable d p := by
  obtain ⟨l,L⟩ := p
  obtain ⟨c,cv,eq⟩ := h
  apply (as_sets d l L).mpr
  refine ⟨fun i => region c d i.val,fun _ => opened _ _ _,cv,?_⟩
  intro w
  rw [eq]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,Set.ext (fun i => (hx i).symm)⟩,
    fun ⟨x,hx⟩ => ⟨x,fun i => (Set.ext_iff.mp hx i).symm⟩⟩

def SigmaThree {A : Type} [Primcodable A] (P : A → Prop) :=
  ∃ R : ((A × ℕ) × ℕ) × ℕ → Prop, PrimrecPred R ∧
    ∀ x, P x ↔ ∃ a, ∀ b, ∃ t, R (((x,a),b),t)

def matrix (d : ℕ) (p : Input) (u v w : ℕ) :=
  let z : Code × ℕ := unpack u
  trial z.1 d p.1 p.2 z.2 (unpack v) (unpack w)

theorem spec (d : ℕ) (p : Input) :
    effective d p ↔ ∃ u, ∀ v, ∃ w, matrix d p u v w := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨N,h⟩ := certificate.mp hc
    refine ⟨Encodable.encode (c,N),fun v => ?_⟩
    obtain ⟨a,ha⟩ := h (unpack v)
    exact ⟨Encodable.encode a,by simpa only [matrix,full] using ha⟩
  rintro ⟨u,h⟩
  let z : Code × ℕ := unpack u
  refine ⟨z.1,certificate.mpr ⟨z.2,fun q => ?_⟩⟩
  obtain ⟨w,hw⟩ := h (Encodable.encode q)
  exact ⟨unpack w,by simpa only [matrix,full] using hw⟩

theorem matrix_pr' {A : Type} [Primcodable A] {D U V W : A → ℕ} {P : A → Input}
    (hd : Primrec D) (hp : Primrec P) (hu : Primrec U) (hv : Primrec V) (hw : Primrec W) :
    PrimrecPred fun x => matrix (D x) (P x) (U x) (V x) (W x) := by
  have z := (unpack_pr (α := Code × ℕ)).comp hu
  exact trial_pr (Primrec.fst.comp z) hd (Primrec.fst.comp hp) (Primrec.snd.comp hp)
    (Primrec.snd.comp z) (unpack_pr.comp hv) (unpack_pr.comp hw)

theorem uniform : SigmaThree (fun a : ℕ × Input => effective a.1 a.2) := by
  have f := Primrec.fst (α := ((ℕ × Input) × ℕ) × ℕ) (β := ℕ)
  have g := Primrec.fst.comp f
  have h := Primrec.fst.comp g
  exact ⟨_,matrix_pr' (Primrec.fst.comp h) (Primrec.snd.comp h)
    (Primrec.snd.comp g) (Primrec.snd.comp f) Primrec.snd,fun _ => spec _ _⟩

theorem fixed (d : ℕ) : SigmaThree (effective d) := by
  have f := Primrec.fst (α := (Input × ℕ) × ℕ) (β := ℕ)
  have g := Primrec.fst.comp f
  exact ⟨_,matrix_pr' (Primrec.const d) (Primrec.fst.comp g)
    (Primrec.snd.comp g) (Primrec.snd.comp f) Primrec.snd,spec d⟩

theorem unrestricted : SigmaThree (fun p => ∃ d, effective d p) := by
  have f := Primrec.fst (α := (Input × ℕ) × ℕ) (β := ℕ)
  have g := Primrec.fst.comp f
  have z := Primrec.unpair.comp (Primrec.snd.comp g)
  refine ⟨_,matrix_pr' (Primrec.fst.comp z) (Primrec.fst.comp g)
    (Primrec.snd.comp z) (Primrec.snd.comp f) Primrec.snd,?_⟩
  intro p
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨u,hu⟩ := (spec _ _).mp h
    exact ⟨Nat.pair d u,by simpa using hu⟩
  rintro ⟨u,hu⟩
  exact ⟨u.unpair.1,(spec _ _).mpr ⟨u.unpair.2,hu⟩⟩

#print axioms uniform
#print axioms fixed
#print axioms unrestricted
#print axioms forget
end CEBalls
end

