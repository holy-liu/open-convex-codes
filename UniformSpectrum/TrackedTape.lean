import Complete

/-! # Primitive recursive reference colourings

Strengthening of the Tape construction from Three.lean. The source must
remain primitive recursive even when the truth of the input is unknown.
Arbitrary projections would destroy this property. Batch projection
stores only its final bit and requires an effective definition of that bit.
-/
open Filter
open scoped Classical
namespace GridCode.Tape
namespace Effective

def Fast {A : Type} (r : Point → A) :=
  ∀ u : ℕ → Point, (∀ i, Primrec (fun n => u n i)) → ∀ a, PrimrecPred (fun n => r (u n) = a)

variable {A B : Type} {r : Point → A} {w : Point → B}

theorem Fast.prod (h : Fast r) (g : Fast w) : Fast (fun x => (r x,w x)) := by
  intro u hu a
  exact ((h u hu a.1).and (g u hu a.2)).of_eq (by simp [Prod.ext_iff])

theorem Fast.step (h : Fast r) (i : ℕ) : Fast (fun x => r (bump i x)) := by
  intro u hu
  apply h (fun n => bump i (u n))
  intro j
  by_cases e : j = i
  · subst j; simp only [here]; exact Primrec.succ.comp (hu i)
  simp only [away e]
  exact hu j

theorem fastProp {P : Event} (h : ∀ u : ℕ → Point, (∀ i, Primrec (fun n => u n i)) →
    PrimrecPred fun n => P (u n)) : Fast P := by
  intro u hu a
  by_cases b : a
  · exact (h u hu).of_eq (by simp [b])
  exact (h u hu).not.of_eq (by simp [b])

theorem Fast.map [Finite A] (h : Fast r) (f : A → B) : Fast (fun x => f (r x)) := by
  intro u hu b
  let _ := Fintype.ofFinite A
  have ex (s : Finset A) : PrimrecPred (fun n => ∃ a ∈ s, r (u n) = a ∧ f a = b) := by
    induction s using Finset.induction_on with
    | empty => exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)).of_eq (by simp)
    | insert a s _ ih =>
      by_cases eq : f a = b
      · exact ((h u hu a).or ih).of_eq (by simp; grind)
      exact ih.of_eq (by simp; grind)
  exact (ex Finset.univ).of_eq (by simp)

def Tracked (P : Event) : Prop :=
  ∃ (A : Type) (_ : Finite A) (r : Point → A) (o : A → Prop), Small r ∧
    Fast r ∧ (∀ x, o (r x) ↔ P x) ∧ (∀ a, Copy r a → ∀ x, P x → o (a x))

namespace Tracked
variable {P Q : Event}

theorem of_iff (h : Tracked P) (eq : ∀ x, P x ↔ Q x) : Tracked Q :=
  (show P = Q from funext fun x => propext (eq x)) ▸ h

theorem trivial : Tracked (fun _ => True) :=
  ⟨Unit,inferInstance,fun _ => (),fun _ => True,Eventually.of_forall fun _ _ => rfl,
    (fun _ _ _ => (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (by simp)),
    fun _ => Iff.rfl,fun _ _ _ _ => True.intro⟩

theorem small (h : Tracked P) : Small P := by
  obtain ⟨A,_,r,o,s,_,q,_⟩ := h
  rw [show P = fun x => o (r x) from funext fun x => propext (q x).symm]
  exact s.map o

theorem and (p : Tracked P) (q : Tracked Q) : Tracked (fun x => P x ∧ Q x) := by
  obtain ⟨A,_,r,o,h,rh,e,u⟩ := p
  obtain ⟨B,_,t,l,g,tg,d,v⟩ := q
  exact ⟨A × B,inferInstance,fun x => (r x,t x),fun a => o a.1 ∧ l a.2,
    h.prod g,rh.prod tg,fun x => and_congr (e x) (d x),fun a c x k =>
    ⟨u _ (c.map Prod.fst) x k.1,v _ (c.map Prod.snd) x k.2⟩⟩

theorem all {I : Type} [Finite I] (P : I → Event) (h : ∀ i, Tracked (P i)) :
    Tracked (fun x => ∀ i, P i x) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Tracked (fun x => ∀ i ∈ s, P i x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using trivial
  | insert a s _ ih => simpa using (h a).and ih

theorem zero (i : ℕ) : Tracked (fun x => x i = 0) := by
  let r : Point → Prop := fun x => x i = 0
  refine ⟨Prop,inferInstance,r,id,(Small.coord i).map (· = 0),
    fastProp (fun _ h => Primrec.eq.comp (h i) (Primrec.const 0)),fun _ => Iff.rfl,?_⟩
  intro a c x
  apply walk (fun y => y i = 0 → a y) _ _ x
  · rw [c.start]
    exact id
  intro j y ih eq
  by_cases e : i = j
  · subst j; simp at eq
  have g := ih ((away e y).symm.trans eq)
  obtain ⟨z,h,k⟩ := c.pair j y
  rwa [k,show r (bump j z) = r z by simp [r,away e],← h]

theorem equal (i j : ℕ) : Tracked (fun x => x i = x j) := by
  by_cases ne : i = j
  · subst j; simpa using trivial
  let r := fun x : Point => (x i = x j,x i = x j + 1)
  have hs : Small r := ((Small.coord i).prod (Small.coord j)).map
    (fun p => (p.1 = p.2,p.1 = p.2+1))
  refine ⟨Prop × Prop,inferInstance,r,Prod.fst,hs,
    (fastProp (P := fun x => x i = x j) (fun _ h => Primrec.eq.comp (h i) (h j))).prod
      (fastProp (fun _ h => Primrec.eq.comp (h i) (Primrec.succ.comp (h j)))),fun _ => Iff.rfl,?_⟩
  intro a c
  have base (x : Point) : x i = 0 → x j = 0 → (a x).1 := by
    apply walk (fun y => y i = 0 → y j = 0 → (a y).1) _ _ x
    · rw [c.start]
      simp [r]
    intro k y ih u v
    by_cases p : i = k
    · subst k; simp at u
    by_cases q : j = k
    · subst k; simp at v
    have g := ih ((away p y).symm.trans u) ((away q y).symm.trans v)
    obtain ⟨z,h,l⟩ := c.pair k y
    rwa [l,show r (bump k z) = r z by simp [r,away p,away q],← h]
  have step (x : Point) (v : (a x).1) : (a (bump j (bump i x))).1 := by
    obtain ⟨y,ey,hy⟩ := c.pair i x
    have q : (a (bump i x)).2 := by
      rw [hy]
      rw [ey] at v
      simpa [r,away (Ne.symm ne)] using v
    obtain ⟨z,ez,hz⟩ := c.pair j (bump i x)
    rw [hz]
    rw [ez] at q
    simpa [r,away ne] using q
  have diag (n : ℕ) : ∀ x : Point, x i = n → x j = n → (a x).1 := by
    induction n with
    | zero => exact base
    | succ n ih =>
      intro x u v
      let y := (x.update i n).update j n
      have eq : bump j (bump i y) = x := by
        ext k
        by_cases z : k = i
        · subst k; simp [y,away ne,update_at ne,u]
        by_cases l : k = j
        · subst k; simp [y,away (Ne.symm ne),v]
        simp [y,away z,away l,update_at z,update_at l]
      rw [← eq]
      exact step y (ih y (by simp [y,update_at ne]) (by simp [y]))
  exact fun x h => diag (x i) x rfl h.symm

theorem next (h : Tracked P) (i : ℕ) : Tracked (fun x => P (bump i x)) := by
  obtain ⟨A,_,r,o,s,f,e,v⟩ := h
  let g := fun x => (r x,r (bump i x))
  refine ⟨A × A,inferInstance,g,fun t => o t.2,s.prod (s.step i),f.prod (f.step i),fun x => e _,?_⟩
  intro a c x hx
  have w := v _ (c.map Prod.fst) _ hx
  obtain ⟨y,h1,h2⟩ := c.pair i x
  rw [h1]
  rw [h2] at w
  exact w

theorem succ (i j : ℕ) : Tracked (fun x => x i + 1 = x j) := by
  by_cases n : j = i
  · subst j
    have h := (equal i (i+1)).and ((equal i (i+1)).next i)
    apply h.of_iff
    intro x
    rw [here,away (show i+1 ≠ i by omega)]
    constructor
    · rintro ⟨p,q⟩; exact q.trans p.symm
    · intro p; omega
  apply ((equal i j).next i).of_iff
  intro x
  rw [here,away n]

theorem fast (h : Tracked P) : Fast P := by
  obtain ⟨A,_,r,o,_,f,q,_⟩ := h
  rw [show P = fun x => o (r x) from funext fun x => propext (q x).symm]
  exact f.map o

theorem flat {u : Point → A} (c : Copy r u) (f : A → B) (S : Finset ℕ)
    (e : ∀ i ∈ S, ∀ x, f (r (bump i x)) = f (r x)) (x y : Point)
    (z : Outside S x y) : f (u y) = f (u x) := by
  induction S using Finset.induction_on generalizing x with
  | empty => rw [show y = x from Finsupp.ext fun j => z j (by simp)]
  | insert i S _ ih =>
    refine (ih (fun j hj => e j (by simp [hj])) (x.update i (y i)) ?_).trans
      (c.independent f (e i (by simp)) _ _)
    intro j hj
    by_cases b : j = i
    · subst j; simp
    rw [update_at b,z j (by simp [hj,b])]

/-- Project all auxiliary coordinates at once. No partially quantified
relation is stored as a colour. -/
theorem batch (h : Tracked P) (S : Finset ℕ) (speed : Fast Q)
    (eq : ∀ x, (∃ y, Outside S x y ∧ P y) ↔ Q x) : Tracked Q := by
  have st (i : ℕ) (hi : i ∈ S) (x : Point) : Q (bump i x) = Q x := by
    apply propext
    rw [← eq,← eq]
    have e : ∀ y, Outside S (bump i x) y ↔ Outside S x y := by
      intro y
      unfold Outside
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [away (show j ≠ i from fun h => hj (h.symm ▸ hi))]
    simp only [e]
  have sm : Small Q := by
    filter_upwards [h.small,eventually_gt_atTop (S.sup id)] with i he hi x
    have off : i ∉ S := fun u => hi.not_ge (Finset.le_sup (f := id) u)
    apply propext
    rw [← eq,← eq]
    constructor
    · rintro ⟨y,z,t⟩
      have g : bump i (y.update i (x i)) = y := by
        have l := z _ off
        rw [here] at l
        exact recover i y l
      refine ⟨y.update i (x i),?_,by rwa [← he,g]⟩
      intro j hj
      by_cases b : j = i
      · subst j; simp
      rw [update_at b,z j hj,away b]
    · rintro ⟨y,z,t⟩
      refine ⟨bump i y,?_,by rwa [he]⟩
      intro j hj
      by_cases b : j = i
      · subst j; rw [here,here,z _ hj]
      rw [away b,away b,z _ hj]
  obtain ⟨A,_,r,o,s,f,g,v⟩ := h
  refine ⟨A × Prop,inferInstance,fun x => (r x,Q x),Prod.snd,s.prod sm,f.prod speed,
    fun _ => Iff.rfl,?_⟩
  intro a c x hx
  obtain ⟨y,hy,hp⟩ := (eq x).mpr hx
  rw [← flat c Prod.snd S st x y hy]
  have b := v _ (c.map Prod.fst) _ hp
  obtain ⟨z,hz⟩ := c.at y
  rw [hz] at b ⊢
  exact (eq z).mp ⟨z,fun _ _ => rfl,(g _).mp b⟩

theorem subst (h : Tracked P) {i j : ℕ} (ne : j ≠ i) :
    Tracked (fun x => P (x.update i (x j))) := by
  apply (h.and (equal i j)).batch {i}
  · intro u hu
    apply h.fast (fun n => (u n).update i (u n j))
    intro k
    by_cases l : k = i
    · subst k; simp only [Finsupp.update_apply]; exact hu j
    simp only [update_at l]
    exact hu k
  intro x
  constructor
  · rintro ⟨y,z,b,e⟩
    have g : x.update i (x j) = y := by
      ext k
      by_cases l : k = i
      · subst k; rw [e,z _ (by simp [ne]),Finsupp.update_apply,if_pos rfl]
      rw [update_at l,z _ (by simp [l])]
    rwa [g]
  exact fun t => ⟨_,fun k h => update_at (by simpa using h) _ _,t,by simp [update_at ne]⟩

theorem iterate (i j k : ℕ) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (F G : Point → ℕ) (s : Small F)
    (speed : ∀ u : ℕ → Point, (∀ i, Primrec (fun n => u n i)) → Primrec (fun n => F (u n)))
    (fj : ∀ x n, F (x.update j n) = F x) (fk : ∀ x n, F (x.update k n) = F x)
    (start : Tracked (fun x => x i = 0 ∧ F x = x j))
    (step : Tracked (fun x => G x = x j))
    (rule : ∀ x, F x = x k → F (bump i x) = G x) :
    Tracked (fun x => F x = x j) := by
  obtain ⟨A,_,r,o,h,fr,e,u⟩ := start
  obtain ⟨B,_,t,p,g,ft,d,v⟩ := step
  obtain ⟨C,_,w,l,f,fw,a,m⟩ := equal j k
  let P (x : Point) := F x = x j
  let Q (x : Point) := F x = x k
  let gold (x : Point) := (r x,t x,w x,P x,Q x)
  have hp : Small P := (s.prod (Small.coord j)).map (fun q => q.1 = q.2)
  have hq : Small Q := (s.prod (Small.coord k)).map (fun q => q.1 = q.2)
  have HB (i : ℕ) (x : Point) : bump i x = x.update i (x i + 1) := by
    ext b
    by_cases z : b = i
    · subst b; simp
    rw [away z,update_at z]
  have indP (x : Point) : P (bump k x) = P x := by
    unfold P
    rw [away jk,HB,fk]
  have indQ (x : Point) : Q (bump j x) = Q x := by
    unfold Q
    rw [away jk.symm,HB,fj]
  refine ⟨A × B × C × Prop × Prop,inferInstance,gold,fun b => b.2.2.2.1,
    h.prod (g.prod (f.prod (hp.prod hq))),
    fr.prod (ft.prod (fw.prod ((fastProp (P := P) (fun u h => Primrec.eq.comp (speed u h) (h j))).prod
      (fastProp (P := Q) (fun u h => Primrec.eq.comp (speed u h) (h k)))))),fun _ => Iff.rfl,?_⟩
  intro b c
  let out := fun x => (b x).2.2.2.1
  let aux := fun x => (b x).2.2.2.2
  have prev (x : Point) (z : x i = 0) (hx : P x) : out x := by
    have y := u _ (c.map Prod.fst) x ⟨z,hx⟩
    obtain ⟨t,eq⟩ := c.at x
    rw [eq] at y
    unfold out
    rw [eq]
    exact ((e t).mp y).2
  have copy (x : Point) (eq : x j = x k) (hx : out x) : aux x := by
    have y := m _ (c.map (fun z => z.2.2.1)) x eq
    obtain ⟨t,et⟩ := c.at x
    unfold out at hx
    unfold aux
    rw [et] at y hx ⊢
    exact Eq.trans (show F t = t j from hx) ((a t).mp y)
  have tick (x : Point) (eq : G x = x j) (hx : aux x) : out (bump i x) := by
    have y := v _ (c.map (fun z => z.2.1)) x eq
    obtain ⟨t,et,ez⟩ := c.pair i x
    unfold aux at hx
    unfold out
    rw [et] at y hx
    rw [ez]
    exact (rule t hx).trans (((d t).mp y).trans (away ji t).symm)
  have prog (n : ℕ) : ∀ x : Point, x i = n → P x → out x := by
    induction n with
    | zero => exact prev
    | succ n ih =>
      intro x ht hx
      let y := x.update i n
      let z := y.update k (F y)
      have hz : F z = z k := by simp [z,fk]
      have atZ : bump i z = x.update k (F y) := by
        rw [show z = y.update k (F y) from rfl,← bump_update ki.symm,
          show bump i y = x from recover i x ht]
      have q : aux z := by
        have eq := c.independent (fun b => b.2.2.2.2) indQ z (z k)
        change aux _ = aux _ at eq
        rw [← eq]
        apply copy
        · simp [update_at jk.symm]
        apply ih
        · simp [z,y,update_at ji.symm,update_at ki.symm]
        · simpa [P,fj] using hz
      have stepOK : G z = z j := by
        rw [← rule z hz,atZ,fk]
        exact (show F x = x j from hx).trans
          ((update_at ji x n).symm.trans (update_at jk y (F y)).symm)
      have r := tick z stepOK q
      rw [atZ] at r
      exact Eq.mp (c.independent (fun b => b.2.2.2.1) indP x (F y)) r
  exact fun x => prog (x i) x rfl

end Tracked
open List.Vector
variable {n m : ℕ}

theorem data_fast (a : Axes n) (u : ℕ → Point) (hu : ∀ i, Primrec (fun j => u j i)) :
    Primrec (fun j => dataAt a (u j)) := Primrec.vector_ofFn (fun i => hu (a i))

def TrackedGraph (f : Vec n → ℕ) : Prop :=
  ∀ (a : Axes n) (j : ℕ), Tracked (fun x => f (dataAt a x) = x j)

namespace TrackedGraph

theorem comp {f : Vec n → ℕ} {g : Fin n → Vec m → ℕ}
    (af : Primrec f) (ag : ∀ i, Primrec (g i))
    (hf : TrackedGraph f) (hg : ∀ i, TrackedGraph (g i)) :
    TrackedGraph (fun v => f (ofFn fun i => g i v)) := by
  intro a j
  let M := Finset.univ.sup a + j + 1
  let t := fun i : Fin n => M + i.val
  have inj : Function.Injective t := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  let S := Finset.univ.image t
  have fresh : ∀ u < M, u ∉ S := by
    intro u hu e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    unfold t at hu
    omega
  have newA (i : Fin m) : a i ∉ S := by
    apply fresh
    have h := Finset.le_sup (f := a) (Finset.mem_univ i)
    unfold M
    omega
  have newJ := fresh j (by unfold M; omega)
  have agree {x y} (p : Outside S x y) : dataAt a y = dataAt a x := by
    apply List.Vector.ext
    intro i
    rw [data_get,data_get,p _ (newA i)]
  have h := (hf t j).and (Tracked.all _ (fun i => hg i a (t i)))
  apply h.batch S
  · apply fastProp
    intro u hu
    exact Primrec.eq.comp (af.comp (Primrec.vector_ofFn
      (fun i => (ag i).comp (data_fast a u hu)))) (hu j)
  intro x
  constructor
  · rintro ⟨y,eq,v,r⟩
    have w : dataAt t y = ofFn (fun i => g i (dataAt a x)) := by
      apply List.Vector.ext
      intro i
      rw [data_get,get_ofFn,← r i,agree eq]
    rwa [w,eq j newJ] at v
  · intro v
    let values := fun i => g i (dataAt a x)
    obtain ⟨y,eq,vy⟩ := paste S x (Function.extend t values (fun _ => 0))
    have aux (i : Fin n) : y (t i) = values i :=
      (vy (t i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (inj.extend_apply _ _ i)
    have w : dataAt t y = ofFn values := List.Vector.ext fun i => by
      rw [data_get,get_ofFn,aux]
    refine ⟨y,eq,?_,?_⟩
    · rw [w,eq j newJ]; exact v
    · intro i; rw [agree eq,aux]
variable {n : ℕ} {f : Vec n → ℕ} {g : Vec (n+2) → ℕ}

theorem prec_core (af : Nat.Primrec' f) (ag : Nat.Primrec' g)
    (hf : TrackedGraph f) (hg : TrackedGraph g) (a : Axes n) (u v : ℕ) :
    Tracked (fun x => Nat.rec (f (dataAt a x))
      (fun y z => g (y ::ᵥ z ::ᵥ dataAt a x)) (x u) = x v) := by
  let i := Finset.univ.sup a + u + v + 1
  let j := i+1
  let k := i+2
  have lt (t : Fin n) : a t < i := by
    have h := Finset.le_sup (f := a) (Finset.mem_univ t)
    unfold i
    omega
  have ai (t : Fin n) : a t ≠ i := (lt t).ne
  have aj (t : Fin n) : a t ≠ j := by have := lt t; unfold j; omega
  have ak (t : Fin n) : a t ≠ k := by have := lt t; unfold k; omega
  have ji : j ≠ i := by unfold j; omega
  have ki : k ≠ i := by unfold k; omega
  have jk : j ≠ k := by unfold j k; omega
  let V (t : ℕ) (z : Vec n) : ℕ := Nat.rec (f z) (fun y w => g (y ::ᵥ w ::ᵥ z)) t
  let F (x : Point) := V (x i) (dataAt a x)
  let G (x : Point) := g (x i ::ᵥ x k ::ᵥ dataAt a x)
  have hs : Small F := ((Small.coord i).prod (small_data a)).map (fun p => V p.1 p.2)
  have fj (x : Point) (m : ℕ) : F (x.update j m) = F x := by
    simp only [F,data_update a aj,update_at ji.symm]
  have fk (x : Point) (m : ℕ) : F (x.update k m) = F x := by
    simp only [F,data_update a ak,update_at ki.symm]
  have z : Tracked (fun x => x i = 0 ∧ F x = x j) := by
    apply ((Tracked.zero i).and (hf a j)).of_iff
    intro x
    refine and_congr_right fun h => ?_
    rw [show F x = f (dataAt a x) by simp [F,h,V]]
  have t : Tracked (fun x => G x = x j) := by
    apply (hg (extend i (extend k a)) j).of_iff
    intro x
    rw [data_cons,data_cons]
  have rule (x : Point) (eq : F x = x k) : F (bump i x) = G x := by
    have data : dataAt a (bump i x) = dataAt a x := by
      apply List.Vector.ext
      intro l
      rw [data_get,data_get,away (ai l)]
    unfold F G
    rw [data,here,← eq]
  have speed (u : ℕ → Point) (hu : ∀ l, Primrec (fun j => u j l)) :
      Primrec (fun j => F (u j)) := by
    have e := (Nat.Primrec'.prec af ag).to_prim.comp (data_fast (extend i a) u hu)
    simpa only [data_cons,List.Vector.head_cons,List.Vector.tail_cons] using e
  have h := Tracked.iterate i j k ji ki jk F G hs speed fj fk z t rule
  have ui : u ≠ i := by unfold i; omega
  have vj : v ≠ j := by unfold j i; omega
  apply ((h.subst ui).subst vj).of_iff
  intro x
  simp only [F,update_at ji,update_at (show u ≠ j by unfold j i; omega),
    data_update a ai,data_update a aj,Finsupp.update_apply]
  simp [V]

theorem prec (af : Nat.Primrec' f) (ag : Nat.Primrec' g)
    (hf : TrackedGraph f) (hg : TrackedGraph g) :
    TrackedGraph (fun v : Vec (n+1) =>
      Nat.rec (f v.tail) (fun y z => g (y ::ᵥ z ::ᵥ v.tail)) v.head) := by
  intro a j
  apply (prec_core af ag hf hg (fun t => a t.succ) (a 0) j).of_iff
  intro x
  simp only [data_head,data_tail]

theorem of_prim (h : Nat.Primrec' f) : TrackedGraph f := by
  induction h with
  | zero =>
    intro _ j
    exact (Tracked.zero j).of_iff fun _ => eq_comm
  | succ =>
    intro a j
    apply (Tracked.succ (a 0) j).of_iff
    intro x
    simp only [data_head]
  | get t =>
    intro a j
    apply (Tracked.equal (a t) j).of_iff
    intro x
    simp only [data_get]
  | comp h af ag u v => exact comp af.to_prim (fun i => (ag i).to_prim) u v
  | prec af ag u v => exact prec af ag u v

end TrackedGraph
theorem graph_pair {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    Tracked (fun x => f (x 0) (x 1) = x 2) := by
  have v := TrackedGraph.of_prim (Nat.Primrec'.prim_iff₂.mpr h)
    (fun i => i.val) 2
  apply v.of_iff
  intro x
  simp

theorem plane {p : ℕ × ℕ → Prop} (h : PrimrecPred p) :
    Tracked (fun x => p (x 0,x 1)) := by
  let f := fun i j => if p (i,j) then 0 else 1
  have hp : Primrec₂ f := Primrec.ite h (Primrec.const 0) (Primrec.const 1)
  apply ((graph_pair hp).and (Tracked.zero 2)).batch {2}
  · exact fastProp fun _ hu => h.comp ((hu 0).pair (hu 1))
  intro x
  constructor
  · rintro ⟨y,z,b,g⟩
    simpa [f,z 0 (by decide),z 1 (by decide),g] using b
  intro hx
  refine ⟨x.update 2 0,fun j h => update_at (by simpa using h) _ _,?_,by simp⟩
  simp [f,Finsupp.update_apply,hx]

theorem power : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have t := Primrec.nat_rec (α := ℕ) (β := ℕ) (g := fun a v => v.2 * a)
    (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  apply t.of_eq
  intro a b
  induction b with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

theorem valuation (i : ℕ) : Primrec fun m => point m i := by
  let D := fun m k => factor i ^ k ∣ m
  have dp : PrimrecRel D :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (power.comp
      (Primrec.const (factor i)) Primrec.snd)) (Primrec.const 0)).of_eq
        (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  apply (Primrec.nat_findGreatest Primrec.id dp).of_eq
  intro m
  rw [Nat.findGreatest_eq_iff,point_at]
  by_cases z : m = 0
  · subst m; simp; grind
  have iff (k) : D m k ↔ k ≤ m.factorization (factor i) :=
    (prime i).pow_dvd_iff_le_factorization z
  exact ⟨(Nat.lt_pow_self (prime i).one_lt).le.trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero z) ((iff _).mpr le_rfl)),
    fun _ => (iff _).mpr le_rfl,fun _ h _ a => h.not_ge ((iff _).mp a)⟩

/-- Keep only the first stage witnessing a finite exhaustion. -/
theorem alarms {P : ℕ → Prop} (h : SigmaTwo P) :
    ∃ q : ℕ × ℕ → Prop, PrimrecPred q ∧ ∀ e, P e ↔ ∀ᶠ j in atTop, ¬q (e,j) := by
  obtain ⟨p,hp,g⟩ := normal h
  obtain ⟨r,hr,eq⟩ := Board.Check.approx (exhaust_re hp)
  let q := fun x : ℕ × ℕ => r (x.1,x.2.unpair.1) x.2.unpair.2 ∧
    ∀ u ∈ List.range x.2.unpair.2, ¬r (x.1,x.2.unpair.1) u
  refine ⟨q,?_,fun e => ?_⟩
  · have v := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
    have t := Primrec.snd.comp v
    have m := (Primrec.fst (α := ℕ) (β := ℕ)).pair (Primrec.fst.comp v)
    unfold q
    refine (hr.comp m t).and ?_
    refine RatTest.ball (RatTest.rangeP t) ?_
    exact (hr.comp (RatTest.takeF m) Primrec.snd).not
  rw [g]
  constructor
  · rintro ⟨a,ha⟩
    let t (b : ℕ) : ℕ := if h : ∃ t, r (e,b) t then Nat.find h else 0
    obtain ⟨M,hM⟩ := ((Set.finite_Iio a).image (fun b => Nat.pair b (t b))).bddAbove
    filter_upwards [eventually_gt_atTop M] with j hj bad
    apply hj.not_ge
    apply hM
    have w : ∃ u, r (e,j.unpair.1) u := ⟨_,bad.1⟩
    have l : j.unpair.1 < a := by
      by_contra! le
      exact ha ((eq _).mpr w a (by dsimp; omega))
    have f : t j.unpair.1 = j.unpair.2 := by
      rw [show t j.unpair.1 = Nat.find w by simp [t,w]]
      exact le_antisymm (Nat.find_min' w bad.1) (le_of_not_gt fun z =>
        bad.2 _ (List.mem_range.mpr z) (Nat.find_spec w))
    exact ⟨j.unpair.1,l,by dsimp; rw [f,Nat.pair_unpair]⟩
  intro ev
  obtain ⟨M,hM⟩ := eventually_atTop.mp ev
  by_contra! all
  have ex := (eq (e,M)).mp (fun a _ => all a)
  apply hM (Nat.pair M (Nat.find ex)) (Nat.left_le_pair _ _)
  simp only [q,Nat.unpair_pair]
  exact ⟨Nat.find_spec ex,fun u hu => Nat.find_min ex (List.mem_range.mp hu)⟩

#print axioms TrackedGraph.of_prim
#print axioms plane
#print axioms valuation
#print axioms alarms
end Effective
end GridCode.Tape

