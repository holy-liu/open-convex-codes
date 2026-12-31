import PlaneField

/-! # Uniform real elimination with an input-dependent number of parameters -/
open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

abbrev Row := Table Expr
abbrev Matrix := List Row
variable {A : Type} [Primcodable A]

def Sat (m : Matrix) (w : Env) :=
  ∃ r ∈ m, ∀ z ∈ r, sg (ringData.ev w z.1) = z.2

theorem reify {P : A → Env → Prop} (h : Q ringData P) :
    ∃ m : A → Matrix, Primrec m ∧ ∀ a w, Sat (m a) w ↔ P a w := by
  obtain ⟨q,c,b,k,e⟩ := h
  let keep := fun a r => if b a r = true then [r] else []
  have t : Primrec₂ keep := Primrec₂.mk (Primrec.ite
    (Primrec.eq.comp (k.comp .fst .snd) (.const true))
    (Primrec.list_cons.comp .snd (.const [])) (.const []))
  refine ⟨_,Primrec.list_flatMap (tables_pr.comp c) t,fun a w => ?_⟩
  have f (r : Row) : r ∈ (tables (q a)).flatMap (keep a) ↔
      r ∈ tables (q a) ∧ b a r = true := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨v,u,g⟩
      unfold keep at g
      split at g
      · simp only [List.mem_singleton] at g
        subst r
        exact ⟨u,by assumption⟩
      simp at g
    rintro ⟨v,u⟩
    exact ⟨r,v,by simp [keep,u]⟩
  have d := e a w (q a) (List.Subset.refl _)
  constructor
  · rintro ⟨r,u,g⟩
    obtain ⟨v,k'⟩ := (f r).mp u
    rw [faithful ringData w v g,k'] at d
    exact of_decide_eq_true d.symm
  intro u
  refine ⟨_,(f _).mpr ⟨reports ringData w _,d.trans (decide_eq_true u)⟩,?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  rfl

theorem varying : Q ringData.up (fun a : ℕ × Matrix => fun z =>
    Sat a.2 (Function.update z.1 a.1 z.2)) := by
  have s := Primrec.snd (α := ℕ) (β := Matrix)
  have u := Primrec.fst (α := (ℕ × Matrix) × Row) (β := Expr × ℤ)
  have v := Primrec.snd (α := (ℕ × Matrix) × Row) (β := Expr × ℤ)
  have l := put_pr.comp (Primrec.fst.comp (Primrec.fst.comp u)) (Primrec.fst.comp v)
  have r : Q ringData.up (fun a : ((ℕ × Matrix) × Row) × (Expr × ℤ) => fun z =>
      sg (ringData.up.ev z (put a.1.1.1 a.2.1)) = a.2.2) :=
    (((Access.read ringData.up).pre l).eq (Access.pure _ (Primrec.snd.comp v))).congr
      (by intros; exact decide_eq_decide.mpr Iff.rfl)
  have b := Q.allList (Primrec.snd (α := ℕ × Matrix) (β := Row)) r
  apply (Q.allList s b.not).not.congr
  rintro a ⟨w,x⟩
  simp only [Sat,put_ev]
  push Not
  rfl

theorem one_step :
    ∃ e : ℕ × Matrix → Matrix, Primrec e ∧ ∀ i m w,
      Sat (e (i,m)) w ↔ ∃ x, Sat m (Function.update w i x) := by
  obtain ⟨e,p,h⟩ := reify (P := fun a : ℕ × Matrix => fun w =>
    ∃ x, Sat a.2 (Function.update w a.1 x)) (Access.exists_real varying)
  exact ⟨e,p,fun i m => h (i,m)⟩

end PlaneField
end


open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

def vars (m : Matrix) : List ℕ := m.flatMap fun r =>
  r.flatMap fun z => z.1.flatMap Prod.snd

theorem vars_pr : Primrec vars := by
  unfold vars
  apply Primrec.list_flatMap .id
  apply Primrec₂.mk
  apply Primrec.list_flatMap .snd
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.fst.comp .snd)
  exact Primrec₂.mk (Primrec.snd.comp .snd)

theorem transfer {w v : Env} {m : Matrix} (h : Sat m w)
    (a : ∀ i ∈ vars m, v i = w i) : Sat m v := by
  obtain ⟨r,b,c⟩ := h
  refine ⟨r,b,fun z t => ?_⟩
  have g : ringData.ev v z.1 = ringData.ev w z.1 := by
    change (z.1.map (val v)).sum = (z.1.map (val w)).sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have e : p.2.map v = p.2.map w := List.map_congr_left fun i hi =>
      a i (List.mem_flatMap.mpr ⟨r,b,List.mem_flatMap.mpr
        ⟨z,t,List.mem_flatMap.mpr ⟨p,hp,hi⟩⟩⟩)
    unfold val
    rw [e]
  rw [g]
  exact c z t

def Free (l : List ℕ) (m : Matrix) (w : Env) :=
  ∃ v, (∀ j, j ∉ l → v j = w j) ∧ Sat m v

theorem free_nil (m w) : Free [] m w ↔ Sat m w := by
  constructor
  · rintro ⟨v,h,t⟩
    rwa [← show v = w from funext fun i => h i (by simp)]
  intro h
  exact ⟨w,fun _ _ => rfl,h⟩

theorem free_cons (i l m w) : Free (i::l) m w ↔
    ∃ x, Free l m (Function.update w i x) := by
  constructor
  · rintro ⟨v,h,t⟩
    refine ⟨v i,v,fun j n => ?_,t⟩
    by_cases b : j = i
    · simp [b]
    rw [Function.update_of_ne b]
    exact h j (by simp [b,n])
  rintro ⟨x,v,h,t⟩
  refine ⟨v,fun j n => ?_,t⟩
  simp only [List.mem_cons,not_or] at n
  rw [h j n.2,Function.update_of_ne n.1]

theorem satisfy : Q ringData Sat := by
  have t := Primrec.snd (α := Matrix × Row) (β := Expr × ℤ)
  have h : Q ringData (fun a : (Matrix × Row) × (Expr × ℤ) => fun w =>
      sg (ringData.ev w a.2.1) = a.2.2) :=
    (((Access.read ringData).pre (Primrec.fst.comp t)).eq (Access.pure _ (Primrec.snd.comp t))).congr
      (by intros; exact decide_eq_decide.mpr Iff.rfl)
  have r := Q.allList (Primrec.snd (α := Matrix) (β := Row)) h
  apply (Q.allList Primrec.id r.not).not.congr
  intro m w
  simp [Sat]

theorem eliminate : Q ringData (fun z : List ℕ × Matrix => Free z.1 z.2) := by
  obtain ⟨e,p,h⟩ := one_step
  let f := fun z : List ℕ × Matrix => z.1.foldr (fun i a => e (i,a)) z.2
  have r : Primrec f := Primrec.list_foldr (h := fun _ z => e z) .fst .snd
    (Primrec₂.mk (p.comp .snd))
  apply (satisfy.pre r).congr
  rintro ⟨l,m⟩ w
  change Sat (l.foldr (fun i a => e (i,a)) m) w ↔ Free l m w
  induction l generalizing w with
  | nil => exact (free_nil m w).symm
  | cons i l ih =>
    rw [List.foldr_cons,h,free_cons]
    exact exists_congr fun x => ih _

theorem free_vars (m w) : Free (vars m) m w ↔ ∃ v, Sat m v := by
  constructor
  · rintro ⟨v,_,t⟩
    exact ⟨v,t⟩
  rintro ⟨v,t⟩
  exact ⟨fun j => if j ∈ vars m then v j else w j,fun j n => if_neg n,
    transfer t (fun j n => if_pos n)⟩

variable {A : Type} [Primcodable A] {P : A → Env → Prop}

theorem decide_at {w : Env} (h : Good w) (p : Q ringData P) :
    PrimrecPred (fun a => P a w) := by
  exact PrimrecPred.of_eq (Primrec.eq.comp
    (Access.discharge p w h) (Primrec.const true)) (by intro a; simp)

theorem decision (p : Q ringData P) : PrimrecPred (fun a => ∃ w, P a w) := by
  obtain ⟨m,k,e⟩ := reify p
  apply (decide_at good_start (eliminate.pre ((vars_pr.comp k).pair k))).of_eq
  intro a
  exact (free_vars _ _).trans (exists_congr (e a))

end PlaneField
end
#print axioms PlaneField.reify
#print axioms PlaneField.eliminate
#print axioms PlaneField.decision

open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

open Set Filter Topology

/-- The defining test may depend on the selected point. -/
def Named (w : Env) (x : ℝ) :=
  ∃ P : Env × ℝ → Prop, Q ringData.up (fun _ : Expr => P) ∧ ∀ y, P (w,y) ↔ y = x

theorem coord : V ringData.up (fun _ : Expr => fun z => z.2) :=
  (V.var _ ringData.variableX).congr fun _ _ => ringData.eval_new _ _

theorem named_rat (w : Env) (r : ℚ) : Named w r := by
  obtain ⟨q,h⟩ := rational r
  exact ⟨_,coord.eq (V.rat _ (.const q)),fun _ => by simp [h]⟩

theorem named_root {w : Env} {x : ℝ} {p : List Expr}
    (e : x ∈ zeros (ringData.pol w p)) : Named w x := by
  let l := zeros (ringData.pol w p)
  have g : x ∈ (↑(l.erase x) : Set ℝ)ᶜ := by simp
  obtain ⟨a,b,⟨ax,xb⟩,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((l.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds g)
  obtain ⟨r,ar,rx⟩ := exists_rat_btwn ax
  obtain ⟨s,xs,sb⟩ := exists_rat_btwn xb
  obtain ⟨u,hu⟩ := rational r
  obtain ⟨v,hv⟩ := rational s
  have a' := (V.rat _ (.const u)).lt coord
  have b' := coord.lt (V.rat _ (.const v))
  have k := (V.var (α := Expr) ringData.up p).eq (V.zero _)
  refine ⟨fun z => (valQ u < z.2 ∧ z.2 < valQ v) ∧ ringData.up.ev z p = 0,(a'.and b').and k,fun y => ?_⟩
  simp only [hu,hv,RingData.up_ev]
  constructor
  · rintro ⟨⟨i,j⟩,t⟩
    by_contra n
    exact d (show y ∈ Ioo a b from ⟨ar.trans i,j.trans sb⟩) (Finset.mem_erase.mpr
      ⟨n,mem_zeros.mpr ⟨(mem_zeros.mp e).1,t⟩⟩)
  rintro rfl
  exact ⟨⟨rx,xs⟩,(mem_zeros.mp e).2⟩

theorem sample_name (w : Env) (x : ℝ) (q : List (List Expr)) :
    ∃ y, Named w y ∧ report ringData.up (w,y) q = report ringData.up (w,x) q := by
  let t := q.toFinset.biUnion (fun p => zeros (ringData.pol w p))
  by_cases b : x ∈ t
  · obtain ⟨p,_,e⟩ := Finset.mem_biUnion.mp b
    exact ⟨x,named_root e,rfl⟩
  obtain ⟨a,c,⟨ax,xc⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (t.finite_toSet.isClosed.isOpen_compl.mem_nhds (show x ∈ (↑t : Set ℝ)ᶜ from b))
  obtain ⟨r,xr,rc⟩ := exists_rat_btwn xc
  refine ⟨r,named_rat w r,List.map_congr_left ?_⟩
  intro p hp
  have e := constant_interval (p := ringData.pol w p) xr.le (fun z j k =>
    h (show z ∈ Ioo a c from ⟨ax.trans_le j.1,j.2.trans_lt rc⟩)
      (Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,k⟩))
  simp only [RingData.up_ev]
  exact congrArg (Prod.mk p) e.symm

end PlaneField
end


open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

variable {w : Env} {x : ℝ} {A : Type} [Primcodable A] {P : A → Env → Prop}

theorem Named.decide (n : Named w x) (g : Good w)
    {R : Expr → Env × ℝ → Prop} (t : Q ringData.up R) :
    PrimrecPred (fun a => R a (w,x)) := by
  obtain ⟨u,k,e⟩ := n
  apply (decide_at g ((k.imp t).bindReal)).of_eq
  intro a
  simp only [e,forall_eq]

theorem Named.extend (n : Named w x) (g : Good w) (i : ℕ) :
    Good (Function.update w i x) := by
  have a := V.name ringData.up (put_pr.comp (Primrec.const i) Primrec.id)
  have t := n.decide g ((V.zero _).lt a)
  have l := n.decide g (a.lt (V.zero _))
  apply (Primrec.ite t (Primrec.const (1:ℤ))
    (Primrec.ite l (Primrec.const (-1:ℤ)) (Primrec.const 0))).of_eq
  intro p
  simp [put_ev,sg]

theorem free_good {m : Matrix} {l : List ℕ} (g : Good w) (a : Free l m w) :
    ∃ v, Good v ∧ Sat m v := by
  induction l generalizing w with
  | nil => exact ⟨w,g,(free_nil _ _).mp a⟩
  | cons i l ih =>
    obtain ⟨x,k⟩ := (free_cons i l m w).mp a
    obtain ⟨j,_,f⟩ := reify eliminate
    let z := (i,j (l,m))
    have t (y : ℝ) : Sat z.2 (Function.update w z.1 y) ↔
        Free l m (Function.update w i y) := f (l,m) _
    obtain ⟨q,_,r,_,c⟩ := varying
    obtain ⟨y,n,b⟩ := sample_name w x (q z)
    have d := c z (w,y) (q z) (List.Subset.refl _)
    rw [b,c z (w,x) _ (List.Subset.refl _)] at d
    exact ih (n.extend g i) ((t y).mp ((decide_eq_decide.mp d).mp ((t x).mpr k)))

theorem witness (p : Q ringData P) {a : A} (h : ∃ w, P a w) :
    ∃ v, Good v ∧ P a v := by
  obtain ⟨m,_,e⟩ := reify p
  obtain ⟨w,b⟩ := h
  obtain ⟨v,g,s⟩ := free_good good_start ((free_vars (m a) _).mpr ⟨w,(e a w).mpr b⟩)
  exact ⟨v,g,(e a v).mp s⟩

end PlaneField
end
#print axioms PlaneField.sample_name
#print axioms PlaneField.witness
