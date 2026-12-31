import SweepPlane

/-! # Counting all words of a polygonal presentation, including boundary words -/
open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

abbrev Mark (n : ℕ) := Option (Fin n × Bool)

def starts (J : ℝ → Prop) (D : Finset ℝ) (x : ℝ) :=
  J x ∧ ∀ z ∈ D, J z → x ≤ z

def event (V : Fin n → ℝ → Prop) (w : Mark n) : ℝ → Prop :=
  match w with
  | none => fun _ => True
  | some (i,true) => V i
  | some (i,false) => fun x => ¬V i x ∧ ∃ z, z < x ∧ V i z

def lineWords (V : Fin n → ℝ → Prop) :=
  Finset.univ.filter fun A : Set (Fin n) => ∃ x, ∀ i, i ∈ A ↔ V i x

theorem line_count (V : Fin n → ℝ → Prop)
    (h : ∀ i a b x, a ≤ x → x ≤ b → V i a → V i b → V i x) :
    (lineWords V).card ≤ 2*n+1 := by
  let M := lineWords V
  have ex (A : Set (Fin n)) : ∃ x, A ∈ M → ∀ i, i ∈ A ↔ V i x := by
    by_cases m : A ∈ M
    · obtain ⟨x,v⟩ := (Finset.mem_filter.mp m).2
      exact ⟨x,fun _ => v⟩
    exact ⟨0,fun a => (m a).elim⟩
  choose X b using ex
  let D := M.image X
  have mem {A} (a : A ∈ M) : X A ∈ D := Finset.mem_image_of_mem _ a
  have mark (A : Set (Fin n)) : ∃ w, A ∈ M → starts (event V w) D (X A) := by
    by_cases ma : A ∈ M
    · by_cases e : ∃ z ∈ D, z < X A
      · obtain ⟨z,d,g⟩ := e
        obtain ⟨y,f,r⟩ := Finset.exists_max_image (D.filter (· < X A)) id
          ⟨z,Finset.mem_filter.mpr ⟨d,g⟩⟩
        obtain ⟨yd,l⟩ := Finset.mem_filter.mp f
        have p (t) (dt : t ∈ D) (lt : t < X A) : t ≤ y :=
          r _ (Finset.mem_filter.mpr ⟨dt,lt⟩)
        obtain ⟨B,mb,eq⟩ := Finset.mem_image.mp yd
        have diff : ∃ i, ¬(V i (X A) ↔ V i y) := by
          by_contra! same
          have ab : A = B := Set.ext fun i =>
            (b A ma i).trans ((same i).trans (by rw [←eq]; exact (b B mb i).symm))
          exact l.ne (eq.symm.trans (congrArg X ab.symm))
        obtain ⟨i,k⟩ := diff
        by_cases v : V i (X A)
        · have m : ¬V i y := fun t => k (iff_of_true v t)
          exact ⟨some (i,true),fun _ => ⟨v,fun t dt vt => le_of_not_gt fun lt =>
            m (h i t (X A) y (p t dt lt) l.le vt v)⟩⟩
        have m : V i y := by by_contra t; exact k (iff_of_false v t)
        refine ⟨some (i,false),fun _ => ⟨⟨v,y,l,m⟩,?_⟩⟩
        rintro t dt ⟨vt,u,ut,vu⟩
        exact le_of_not_gt fun lt => vt (h i u y t ut.le (p t dt lt) vu m)
      exact ⟨none,fun _ => ⟨trivial,fun z dz _ => le_of_not_gt fun lt => e ⟨z,dz,lt⟩⟩⟩
    exact ⟨none,fun a => (ma a).elim⟩
  choose W t using mark
  have inj : Set.InjOn W (M : Set (Set (Fin n))) := by
    intro A a B c o
    have u := t A a
    rw [o] at u
    have v := t B c
    have j := le_antisymm (u.2 _ (mem c) v.1) (v.2 _ (mem a) u.1)
    exact Set.ext fun i => (b A a i).trans (by rw [j]; exact (b B c i).symm)
  exact (Finset.card_le_card_of_injOn (t := Finset.univ) W
    (fun x _ => Finset.mem_univ _) inj).trans (by simp [Mark,mul_comm])
end ExpLower
end


open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

abbrev Walls (n k : ℕ) := Fin n → Fin k → Wall
abbrev Mode (n k : ℕ) := Option ((Fin n × Fin k) × Bool)

def level (w : Wall) (x : ℝ) := (w.c - w.a*x)/w.b

def test (w : Wall) (x y : ℝ) (above : Bool) : Prop :=
  if above ∧ w.b < 0 then w.a*x + w.b*y ≤ w.c else w.ok x y

def scan (W : Walls n k) (m : Mode n k) (i : Fin n) (x : ℝ) :=
  ∀ j, match m with
    | none => 0 < (W i j).b ∨ ((W i j).b = 0 ∧ (W i j).ok x 0)
    | some ((q,r),a) => test (W i j) x (level (W q r) x) a

theorem affine (w u : Wall) :
    ∃ A B : ℝ, ∀ x, w.a*x + w.b * level u x = A*x + B := by
  refine ⟨w.a - w.b*u.a/u.b,w.b*u.c/u.b,fun x => ?_⟩
  unfold level
  simp only [div_eq_mul_inv]
  ring

theorem range_bound {a b x : ℝ} (l : a ≤ x) (r : x ≤ b)
    (A B : ℝ) : A*x+B ≤ max (A*a+B) (A*b+B) := by
  rcases le_total 0 A with t|t
  · exact le_max_of_le_right (add_le_add_left (mul_le_mul_of_nonneg_left r t) _)
  exact le_max_of_le_left (add_le_add_left (mul_le_mul_of_nonpos_left l t) _)

theorem along (W : Walls n k) (m : Mode n k) (i) (a b x : ℝ) (l : a ≤ x) (r : x ≤ b)
    (h : scan W m i a) (g : scan W m i b) : scan W m i x := by
  intro j
  specialize h j
  specialize g j
  cases m with
  | none =>
    simp only [Wall.ok,mul_zero,add_zero] at h g ⊢
    rcases h with t|⟨e,p⟩
    · exact .inl t
    rcases g with t|⟨_,q⟩
    · exact .inl t
    refine .inr ⟨e,?_⟩
    have k := range_bound l r (W i j).a 0
    simp only [add_zero] at k
    exact k.trans_lt (max_lt p q)
  | some w =>
    obtain ⟨⟨q,z⟩,c⟩ := w
    obtain ⟨A,B,f⟩ := affine (W i j) (W q z)
    simp only [test,Wall.ok,f] at h g ⊢
    by_cases d : c = true ∧ (W i j).b < 0 <;> simp only [d,if_false] at h g ⊢
    · exact (range_bound l r A B).trans (max_le h g)
    exact (range_bound l r A B).trans_lt (max_lt h g)
end ExpLower
end


open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

theorem test_rules (w : Wall) (x y : ℝ) :
    w.ok x y ↔ (0 < w.b ∧ y < level w x) ∨ (w.b < 0 ∧ level w x < y) ∨
      (w.b = 0 ∧ w.ok x 0) := by
  unfold Wall.ok level
  rcases lt_trichotomy (0 : ℝ) w.b with h|h|h
  · simp only [h,h.not_gt,h.ne',true_and,false_and,or_false,lt_div_iff₀ h]
    constructor <;> intro k <;> linarith
  · simp [←h]
  simp only [h,h.not_gt,h.ne,true_and,false_and,false_or,or_false,div_lt_iff_of_neg h]
  constructor <;> intro k <;> linarith

theorem above_rules (w : Wall) (x y : ℝ) :
    test w x y true ↔ (0 < w.b ∧ y < level w x) ∨ (w.b < 0 ∧ level w x ≤ y) ∨
      (w.b = 0 ∧ w.ok x 0) := by
  by_cases h : w.b < 0
  · simp only [test,h,h.not_gt,h.ne,true_and,false_and,false_or,or_false,if_true,level,
      div_le_iff_of_neg h]
    constructor <;> intro k <;> linarith
  simpa only [test,h,and_false,false_and,false_or,if_false] using test_rules w x y

theorem coverage (W : Walls n k) (x y : ℝ) :
    ∃ m, ∀ i, (∀ j, (W i j).ok x y) ↔ scan W m i x := by
  let h := fun t : Fin n × Fin k => level (W t.1 t.2) x
  let D := Finset.univ.filter fun t => h t ≤ y
  by_cases d : D.Nonempty
  · obtain ⟨⟨q,r⟩,e,s⟩ := Finset.exists_max_image D h d
    let z := level (W q r) x
    have l : z ≤ y := (Finset.mem_filter.mp e).2
    rcases l.eq_or_lt with l|l
    · subst y
      exact ⟨some ((q,r),false),fun i => forall_congr' fun j => by simp [test,z]⟩
    refine ⟨some ((q,r),true),fun i => forall_congr' fun j => ?_⟩
    have k : level (W i j) x ≤ y → level (W i j) x ≤ z :=
      fun t => s (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
    have a : y < level (W i j) x ↔ z < level (W i j) x :=
      ⟨l.trans,fun p => lt_of_not_ge fun t => p.not_ge (k t)⟩
    have b : level (W i j) x < y ↔ level (W i j) x ≤ z :=
      ⟨fun p => k p.le,fun p => p.trans_lt l⟩
    change (W i j).ok x y ↔ test (W i j) x z true
    rw [test_rules,above_rules,a,b]
  refine ⟨none,fun i => forall_congr' fun j => ?_⟩
  have t : y < level (W i j) x := lt_of_not_ge fun b =>
    d ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  rw [test_rules]
  simp only [t,t.not_gt,and_true,and_false,false_or]
end ExpLower
end


open Set PlaneCode NeuralCode SweepAxis
open scoped Classical
noncomputable section
namespace ExpLower

variable {n k : ℕ}

def patterns (W : Walls n k) :=
  Finset.univ.filter fun A : Set (Fin n) =>
    ∃ x y, ∀ i, i ∈ A ↔ ∀ j, (W i j).ok x y

theorem count_patterns (W : Walls n k) :
    (patterns W).card ≤ (2*n*k+1)*(2*n+1) := by
  let S := fun m => lineWords (scan W m)
  have sub : patterns W ⊆ Finset.univ.biUnion S := by
    intro A a
    obtain ⟨x,y,t⟩ := (Finset.mem_filter.mp a).2
    obtain ⟨m,b⟩ := coverage W x y
    exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,x,fun i => (t i).trans (b i)⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun m _ => line_count _ (along W m))).trans ?_))
  simp [Mode,mul_assoc,mul_left_comm,mul_comm]

open RealDec PlaneField

def unpack (n k : ℕ) (w : Env) : Walls n k := fun i j =>
  ⟨w (packN (i.val,j.val,(0:ℕ))),w (packN (i.val,j.val,(1:ℕ))),w (packN (i.val,j.val,(2:ℕ)))⟩

theorem cap {p : Instance} (h : TableModel k p) :
    (Finset.univ.filter (Occurs p)).card ≤ (2*p.1*k+1)*(2*p.1+1) := by
  obtain ⟨w,_,_,t⟩ := h
  apply le_trans _ (count_patterns (unpack p.1 k w))
  apply Finset.card_le_card
  intro A a
  obtain ⟨z,g⟩ := (t A).mp (Finset.mem_filter.mp a).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,z 0,z 1,fun i => (g i).trans ?_⟩
  exact ⟨fun f j => f j.val (List.mem_range.mpr j.isLt),
    fun f j e => f ⟨j,List.mem_range.mp e⟩⟩
end ExpLower
end
#print axioms ExpLower.line_count
#print axioms ExpLower.count_patterns
#print axioms ExpLower.cap
