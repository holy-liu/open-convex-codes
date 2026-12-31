import SweepPlane

/-! # Preserving full vertical sections and all vertical codes

For a bounded input family, protect any prescribed finite set of
abscissae. The new polyhedral regions lie inside the old ones. The
collection of whole vertical codes, including ties, stays unchanged.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

abbrev RankState (n : ℕ) := (Fin n → Bool × Bool) × (Tip n → Fin (n*2+1))

def types (n : ℕ) := 4^n * (n*2+1)^(n*2)

variable {n : ℕ} (P : Fin n → Strip)

def prior (x : ℝ) (i : Tip n) :=
  Finset.univ.filter (fun j => height P x j < height P x i)

def rank (x : ℝ) (i : Tip n) : Fin (n*2+1) :=
  ⟨(prior P x i).card,Nat.lt_succ_of_le ((Finset.card_le_univ _).trans
    (by simp [Tip]))⟩

def sign (x : ℝ) : RankState n := ((state P x).1, rank P x)

theorem types_eq : Fintype.card (RankState n) = types n := by
  simp [RankState,types,Tip]

theorem rank_lt (x : ℝ) (i j : Tip n) :
    rank P x i < rank P x j ↔ height P x i < height P x j := by
  have m (u v) (h : height P x u ≤ height P x v) : prior P x u ⊆ prior P x v := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hk).2.trans_le h)⟩
  constructor
  · intro l
    exact lt_of_not_ge fun g => l.not_ge (show rank P x j ≤ rank P x i from
      Finset.card_le_card (m j i g))
  intro e
  change (prior P x i).card < (prior P x j).card
  exact Finset.card_lt_card ⟨m _ _ e.le,fun k => (lt_irrefl (height P x i))
    (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))).2⟩

theorem state_of_sign {x y : ℝ} (h : sign P x = sign P y) : state P x = state P y := by
  have a : rank P x = rank P y := congrArg Prod.snd h
  refine Prod.ext (congrArg (fun z : RankState n => z.1) h) ?_
  funext i j
  exact decide_eq_decide.mpr ((rank_lt P x i j).symm.trans
    (by rw [a]; exact rank_lt P y i j))

theorem representatives :
    ∃ S : Finset ℝ, S.card ≤ types n ∧ ∀ x, ∃ y ∈ S, state P x = state P y := by
  have v (s : RankState n) : ∃ x : ℝ, (∃ y, s = sign P y) → s = sign P x := by
    by_cases k : ∃ y, s = sign P y
    · obtain ⟨x,e⟩ := k
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun t => (k t).elim⟩
  choose f t using v
  exact ⟨Finset.univ.image f,Finset.card_image_le.trans (by rw [Finset.card_univ,types_eq]),
    fun x => ⟨_,Finset.mem_image_of_mem f (Finset.mem_univ (sign P x)),
      state_of_sign P (t _ ⟨x,rfl⟩)⟩⟩

theorem compact_walk (s : Finset ℝ) :
    ∃ r, s ⊆ r ∧ r.card ≤ types n * (s.card + 1) + 1 ∧
      ∀ x y, Gap r x y → edge P s x y := by
  obtain ⟨u,a⟩ := s.finite_toSet.bddBelow
  obtain ⟨v,b⟩ := s.finite_toSet.bddAbove
  obtain ⟨r,t,k⟩ := bounded_walk (fun x => (sign P x,count s x)) (local_edge P s)
    (le_max_left u v) (fun x y l e => slide P s x y l
      (Prod.ext (state_of_sign P (congrArg Prod.fst e)) (congrArg (fun z : RankState n × Fin (s.card+1) => z.2) e)))
  refine ⟨r,?_,?_,t.2.2.2⟩
  · intro x hx
    by_contra m
    have g := (b hx).trans (le_max_right u v)
    obtain ⟨p,q,w,i,j⟩ := neighbours t.1 t.2.1
      (lt_of_le_of_ne (a hx) (by rintro rfl; exact m t.1))
      (lt_of_le_of_ne g (by intro l; exact m (l.symm ▸ t.2.1))) m
    exact j.not_ge ((t.2.2.2 p q w).1 x hx i)
  rw [Fintype.card_prod,types_eq,Fintype.card_fin] at k
  exact k

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {n : ℕ}

def slice (V : ℝ → Fin n → Prop) := {A : Set (Fin n) | ∃ y, ∀ i, i ∈ A ↔ V y i}

def sectionAt (P : Fin n → Strip) (x : ℝ) (y : ℝ) (i : Fin n) := (P i).inside x y
def newAt (P : Fin n → Strip) (r : Finset ℝ) (x y : ℝ) (i : Fin n) :=
  polygon r (P i) x y

def band (s : Set (Fin n)) (f : Tip n → ℝ) (y : ℝ) (i : Fin n) :=
  i ∈ s ∧ f (i,false) < y ∧ y < f (i,true)

theorem band_eq (s : Set (Fin n)) (f g : Tip n → ℝ)
    (h : ∀ i ∈ {i : Tip n | i.1 ∈ s}, ∀ j ∈ {i : Tip n | i.1 ∈ s},
       f i < f j ↔ g i < g j) :
    slice (band s f) = slice (band s g) := by
  have t (v w : Tip n → ℝ)
      (k : ∀ i ∈ {i : Tip n | i.1 ∈ s}, ∀ j ∈ {i : Tip n | i.1 ∈ s},
        v i < v j ↔ w i < w j) : slice (band s v) ⊆ slice (band s w) := by
    rintro A ⟨y,u⟩
    obtain ⟨z,e⟩ := transport _ _ _ k y
    refine ⟨z,fun i => (u i).trans ?_⟩
    exact and_congr_right fun m => and_congr (e (i,false) m).1 (e (i,true) m).2
  exact Subset.antisymm (t f g h) (t g f (fun i a j b => (h i a j b).symm))

variable (P : Fin n → Strip) {r : Finset ℝ} {a b x y : ℝ}

theorem equal_states (e : state P x = state P y) :
    slice (sectionAt P x) = slice (sectionAt P y) := by
  have m : {i | (P i).active x} = {i | (P i).active y} := by
    ext i
    exact and_congr (decide_eq_decide.mp (congrArg (fun t : State n => (t.1 i).1) e))
      (decide_eq_decide.mp (congrArg (fun t : State n => (t.1 i).2) e))
  change slice (band {i | (P i).active x} (height P x)) =
    slice (band {i | (P i).active y} (height P y))
  rw [m]
  exact band_eq _ _ _ fun i _ j _ => decide_eq_decide.mp
    (congrArg (fun t : State n => t.2 i j) e)

theorem whole_slice (u : ∀ i, (P i).l ∈ r) (v : ∀ i, (P i).r ∈ r)
    {s : Finset ℝ} (h : ∀ i j, Gap r i j → edge P s i j) (x : ℝ) :
    ∃ d, slice (newAt P r x) = slice (sectionAt P d) := by
  by_cases k : x ∈ r
  · exact ⟨x,congrArg slice (funext fun _ => funext fun i => propext (knot (v i) k))⟩
  by_cases p : ∃ i, (P i).active x
  swap
  · exact ⟨x,congrArg slice (funext fun _ => funext fun i => propext
      (iff_of_false (fun t => p ⟨i,t.1⟩) (fun t => p ⟨i,t.1⟩)))⟩
  obtain ⟨i,t⟩ := p
  obtain ⟨a,b,g,l,j⟩ := neighbours (u i) (v i) t.1 t.2 k
  obtain ⟨c,d,o,w⟩ : ∃ c d, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧ fine P a b c d :=
    (h a b g).2.elim (fun t => ⟨a,b,.inl ⟨rfl,rfl⟩,t⟩) (fun t => ⟨b,a,.inr ⟨rfl,rfl⟩,t⟩)
  have m : {i | (P i).active d} = {i | live P a b i} := by
    ext i
    refine ⟨fun (q : (P i).active d) => ?_,w.1 i⟩
    rcases o with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨q.1,(l.trans j).trans q.2⟩
    exact ⟨q.1.trans (l.trans j),q.2⟩
  have z : newAt P r x = band {i | live P a b i} (levels P a b x) :=
    funext fun _ => funext fun i => propext (polygon_between P i g l j (u i) (v i))
  refine ⟨d,?_⟩
  change slice (newAt P r x) = slice (band {i | (P i).active d} (height P d))
  rw [z,m]
  exact band_eq _ _ _ (finer l j o w)

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {n : ℕ} (P : Fin n → Strip) {r : Finset ℝ}

theorem inner (u : ∀ i, (P i).l ∈ r) (v : ∀ i, (P i).r ∈ r)
    (x y : ℝ) (i : Fin n) : newAt P r x y i → sectionAt P x y i := by
  intro h
  by_cases t : x ∈ r
  · exact (knot (v i) t).mp h
  obtain ⟨o,k,g⟩ := h
  obtain ⟨a,b,e,l,j⟩ := neighbours (u i) (v i) o.1 o.2 t
  have A : (P i).l ≤ a := le_of_not_gt fun q =>
    (o.1.trans j).not_ge (e.2.2.2 _ (u i) q)
  have B := e.2.2.2 _ (v i) (l.trans o.2)
  have m {f : ℝ → ℝ} (c : ConvexOn ℝ (Icc (P i).l (P i).r) f) :
      f x ≤ chord f a b x := by
    apply (le_div_iff₀ (sub_pos.mpr (l.trans j))).mpr
    rw [mul_comm]
    exact c.secant_mono_aux1 ⟨A,(l.trans j).le.trans B⟩
      ⟨A.trans (l.trans j).le,B⟩ l j
  have b' := (m (P i).gg).trans_lt (g a b e A B)
  exact ⟨o,(m (P i).fg).trans_lt (k a b e A B),by linarith⟩

def fineBudget (n m : ℕ) :=
  2 + 2 * (types n * (m + types n + n + n + 1) + 1)

theorem preserve (D : Finset ℝ) :
    ∃ r : Finset ℝ, 2 + 2*r.card ≤ fineBudget n D.card ∧
      (∀ x y i, newAt P r x y i → sectionAt P x y i) ∧
      (∀ x ∈ D, newAt P r x = sectionAt P x) ∧
      range (fun x => slice (newAt P r x)) = range (fun x => slice (sectionAt P x)) := by
  obtain ⟨T,b,e⟩ := representatives P
  let L := Finset.univ.image (fun i => (P i).l)
  let R := Finset.univ.image (fun i => (P i).r)
  let s := D ∪ T ∪ L ∪ R
  have k : s.card ≤ D.card + types n + n + n := by
    have i : L.card ≤ n := Finset.card_image_le.trans (by simp)
    have j : R.card ≤ n := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl b)) i)) j)
  obtain ⟨r,t,c,h⟩ := compact_walk P s
  have u (i) : (P i).l ∈ r := t (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have v (i) : (P i).r ∈ r := t (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have a (x) (q : x ∈ D ∪ T) : newAt P r x = sectionAt P x :=
    funext fun _ => funext fun i => propext (knot (v i)
      (t (Finset.mem_union_left _ (Finset.mem_union_left _ q))))
  refine ⟨r,Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right k 1)) 1))) 2,
    inner P u v,fun x g => a x (Finset.mem_union_left _ g),Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨d,f⟩ := whole_slice P u v h x
    exact ⟨d,f.symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,w,g⟩ := e x
  exact ⟨y,(congrArg slice (a y (Finset.mem_union_right _ w))).trans (equal_states P g).symm⟩

end SweepAxis
end


open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SweepAxis Set
variable {n : ℕ}

/-- The entire code on one vertical line, with its true labels. -/
def fibre (U : Fin n → Set Pt) (x : ℝ) :=
  {A : Set (Fin n) | ∃ y, ∀ i, i ∈ A ↔ pt x y ∈ U i}

theorem vertical_preservation (U : Fin n → Set Pt) (D : Finset ℝ)
    (o : ∀ i, IsOpen (U i)) (h : ∀ i, Convex ℝ (U i)) (b : ∀ i, IsCompact (closure (U i))) :
    ∃ w : Env, let V := fun i : Fin n => patch (fineBudget n D.card) w i.val
               (∀ i, V i ⊆ U i) ∧
               (∀ x ∈ D, ∀ y i, pt x y ∈ V i ↔ pt x y ∈ U i) ∧
               range (fibre V) = range (fibre U) := by
  choose P e using fun i => describe (o i) (b i) (h i)
  obtain ⟨r,g,k,m,t⟩ := preserve P D
  obtain ⟨w,a⟩ := pack_walls P r g
  let V := fun i : Fin n => patch (fineBudget n D.card) w i.val
  have old (x y : ℝ) (i : Fin n) : pt x y ∈ U i ↔ sectionAt P x y i := e i (pt x y)
  have new (x y : ℝ) (i : Fin n) : pt x y ∈ V i ↔ newAt P r x y i := a i (pt x y)
  have vf : fibre V = fun x => slice (newAt P r x) := by
    funext x
    ext A
    exact exists_congr fun y => forall_congr' fun i => iff_congr Iff.rfl (new x y i)
  have uf : fibre U = fun x => slice (sectionAt P x) := by
    funext x
    ext A
    exact exists_congr fun y => forall_congr' fun i => iff_congr Iff.rfl (old x y i)
  refine ⟨w,fun i p hp => (e i p).mpr (k (X p) (Y p) i ((a i p).mp hp)),?_,?_⟩
  · intro x hx y i
    rw [new,old,m x hx]
  change range (fibre V) = range (fibre U)
  rw [vf,uf]
  exact t

end PlaneCode
end
#print axioms SweepAxis.compact_walk
#print axioms SweepAxis.whole_slice
#print axioms SweepAxis.preserve
#print axioms PlaneCode.vertical_preservation

open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SweepAxis Set
variable {p : Instance}

theorem occurs_fibre (U : Fin p.1 → Set Pt) (A : Set (Fin p.1)) :
    (∃ z : Pt, ∀ i, i ∈ A ↔ z ∈ U i) ↔ ∃ F ∈ range (fibre U), A ∈ F := by
  constructor
  · rintro ⟨z,t⟩
    refine ⟨_,mem_range_self (X z),Y z,?_⟩
    rwa [show pt (X z) (Y z) = z from unique_pt rfl rfl]
  rintro ⟨_,⟨x,rfl⟩,y,t⟩
  exact ⟨pt x y,t⟩

theorem smaller (p : Instance) : Ordinary 2 p ↔ TableModel (fineBudget p.1 0) p := by
  refine ⟨?_,fun h => ordinary ⟨_,h⟩⟩
  intro h
  obtain ⟨U,t,b⟩ := clip h
  obtain ⟨w,_,_,r⟩ := vertical_preservation U ∅ t.1 t.2.1 b
  let V := fun i : Fin p.1 => patch (fineBudget p.1 0) w i.val
  change range (fibre V) = range (fibre U) at r
  refine ⟨w,fun i => (geometry _ _ _).1,fun i => (geometry _ _ _).2,fun A => ?_⟩
  change Occurs p A ↔ ∃ z : Pt, ∀ i, i ∈ A ↔ z ∈ V i
  rw [occurs_fibre V A,r,← occurs_fibre U A]
  exact t.2.2 A

end PlaneCode
end
#print axioms PlaneCode.smaller
