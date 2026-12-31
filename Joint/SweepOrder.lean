import SweepAxis
import SweepStrip

/-! # Synchronizing the endpoint orders of finitely many vertical slices -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

abbrev Tip (n : ℕ) := Fin n × Bool
abbrev State (n : ℕ) := (Fin n → Bool × Bool) × (Tip n → Tip n → Bool)

variable {n : ℕ} (P : Fin n → Strip)

def height (x : ℝ) (k : Tip n) := if k.2 then -(P k.1).g x else (P k.1).f x

def state (x : ℝ) : State n :=
  (fun i => (decide ((P i).l < x),decide (x < (P i).r)),
    fun i j => decide (height P x i < height P x j))

def refines (x y : ℝ) := ∀ i j : Tip n, (P i.1).active y → (P j.1).active y →
  height P x i < height P x j → height P y i < height P y j

def live (a b : ℝ) (i : Fin n) := (P i).l < b ∧ a < (P i).r
def fine (a b x y : ℝ) :=
  (∀ i, live P a b i → (P i).active y) ∧ refines P x y

def clear (s : Finset ℝ) (a b : ℝ) := ∀ z ∈ s, a < z → b ≤ z

def edge (s : Finset ℝ) (a b : ℝ) :=
  clear s a b ∧ (fine P a b a b ∨ fine P a b b a)

theorem steady (x : ℝ) (i : Tip n) {u : Set ℝ} (h : u ∈ 𝓝 (height P x i)) :
    ∀ᶠ y in 𝓝 x, (P i.1).active y → height P y i ∈ u := by
  let s := P i.1
  by_cases a : x ∈ Icc s.l s.r
  · have b : ContinuousOn (fun y => height P y i) (Icc s.l s.r) := by
      unfold height
      cases e : i.2
      · exact s.fc
      exact s.gc.neg
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (b x a h)] with y k t
    exact k ⟨t.1.le,t.2.le⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds a] with y k t
  exact (k ⟨t.1.le,t.2.le⟩).elim

theorem refine_near (x : ℝ) : ∀ᶠ y in 𝓝 x, refines P x y := by
  unfold refines
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : height P x i < height P x j
  · obtain ⟨m,h,k⟩ := exists_between e
    filter_upwards [steady P x i (gt_mem_nhds h),steady P x j (lt_mem_nhds k)]
      with y u v a b _
    exact lt_trans (u a) (v b)
  exact Eventually.of_forall fun _ _ _ t => (e t).elim

theorem local_edge (s : Finset ℝ) : Local (edge P s) := by
  intro x
  have t : ∀ᶠ y in 𝓝 x, ∀ i, ((P i).l < x → (P i).l < y) ∧
      (x < (P i).r → y < (P i).r) := by
    refine eventually_all.mpr fun i => Eventually.and ?_ ?_
    · by_cases a : (P i).l < x
      · filter_upwards [lt_mem_nhds a] with _ h _ using h
      exact Eventually.of_forall fun _ v => (a v).elim
    by_cases a : x < (P i).r
    · filter_upwards [gt_mem_nhds a] with _ h _ using h
    exact Eventually.of_forall fun _ v => (a v).elim
  have u : ∀ᶠ y in 𝓝 x, ∀ z ∈ s, (x < z → y ≤ z) ∧ (y < z → x ≤ z) := by
    refine (eventually_all_finite s.finite_toSet).mpr fun z _ => ?_
    rcases lt_trichotomy x z with h|h|h
    · filter_upwards [gt_mem_nhds h] with y t
      exact ⟨fun _ => le_of_lt t,fun _ => h.le⟩
    · subst z
      exact Eventually.of_forall fun _ => ⟨fun g => (g.false).elim,fun _ => le_rfl⟩
    filter_upwards [lt_mem_nhds h] with y t
    exact ⟨fun g => (h.not_gt g).elim,fun g => (g.not_ge (le_of_lt t)).elim⟩
  filter_upwards [refine_near P x,t,u] with y e v w
  exact ⟨fun _ => ⟨fun z h => (w z h).1,.inl
    ⟨fun i h => ⟨h.1,(v i).2 h.2⟩,e⟩⟩,fun _ => ⟨fun z h => (w z h).2,.inr
    ⟨fun i h => ⟨(v i).1 h.1,h.2⟩,e⟩⟩⟩

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {n : ℕ} (P : Fin n → Strip)

def count (s : Finset ℝ) (x : ℝ) : Fin (s.card + 1) :=
  ⟨(s.filter (· ≤ x)).card,Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

theorem slide (s : Finset ℝ) (x y : ℝ) (l : x < y)
    (h : (state P x,count s x) = (state P y,count s y)) :
    ∀ z, y < z → edge P s y z → edge P s x z := by
  have e := congrArg Prod.fst h
  have left (i) : (P i).l < x ↔ (P i).l < y :=
    decide_eq_decide.mp (congrArg (fun t : State n => (t.1 i).1) e)
  have right (i) : x < (P i).r ↔ y < (P i).r :=
    decide_eq_decide.mp (congrArg (fun t : State n => (t.1 i).2) e)
  have active (i) : (P i).active x ↔ (P i).active y := and_congr (left i) (right i)
  have t (i j) : height P x i < height P x j ↔ height P y i < height P y j :=
    decide_eq_decide.mp (congrArg (fun t : State n => t.2 i j) e)
  have gap : ∀ p ∈ s, x < p → y < p := by
    intro p hp xp
    have b := congrArg Prod.snd h
    by_contra! py
    have k : s.filter (· ≤ x) ⊂ s.filter (· ≤ y) := by
      refine ⟨fun i hi => ?_,fun g => xp.not_ge (Finset.mem_filter.mp
        (g (Finset.mem_filter.mpr ⟨hp,py⟩))).2⟩
      obtain ⟨m,u⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨m,u.trans l.le⟩
    exact (Finset.card_lt_card k).ne (congrArg Fin.val b)
  rintro z _ ⟨c,d⟩
  refine ⟨fun p hp xp => c p hp (gap p hp xp),?_⟩
  have v (i) : live P x z i → live P y z i := fun u => ⟨u.1,(right i).mp u.2⟩
  rcases d with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨fun i u => a i (v i u),fun i j m k r => b i j m k ((t i j).mp r)⟩
  exact .inr ⟨fun i u => (active i).mpr (a i (v i u)),fun i j m k r =>
    (t i j).mpr (b i j ((active _).mp m) ((active _).mp k) r)⟩

def states (n : ℕ) := (2 * 2)^n * (2^(n*2))^(n*2)
def size (n m : ℕ) := states n * (m+1) + 1

theorem subdivision (s : Finset ℝ) (u v : ℝ) (a : u ≤ v)
    (b : ∀ z ∈ s, u ≤ z ∧ z ≤ v) :
    ∃ r, s ⊆ r ∧ r.card ≤ size n s.card ∧ ∀ x y, Gap r x y → edge P s x y := by
  obtain ⟨r,t,k⟩ := bounded_walk (fun x => (state P x,count s x))
    (local_edge P s) a (slide P s)
  refine ⟨r,?_,?_,t.2.2.2⟩
  · intro x hx
    by_contra m
    obtain ⟨p,q,g,i,j⟩ := neighbours t.1 t.2.1
      (lt_of_le_of_ne (b x hx).1 (by rintro rfl; exact m t.1))
      (lt_of_le_of_ne (b x hx).2 (by rintro rfl; exact m t.2.1)) m
    exact j.not_ge ((t.2.2.2 p q g).1 x hx i)
  simpa only [Fintype.card_prod,Fintype.card_fin,State,Tip,Fintype.card_fun,
    Fintype.card_bool,size,states] using k

end SweepAxis
end
#print axioms SweepAxis.local_edge
#print axioms SweepAxis.subdivision

open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

/-- Strict comparisons of every pair determine all cuts by a real number,
including a cut through a block of equal endpoints. -/
theorem transport {A : Type} [Finite A] (s : Set A) (f g : A → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i < f j ↔ g i < g j) (y : ℝ) :
    ∃ z, ∀ i ∈ s, (f i < y ↔ g i < z) ∧ (y < f i ↔ z < g i) := by
  by_cases k : ∃ i ∈ s, f i = y
  · obtain ⟨j,b,rfl⟩ := k
    exact ⟨g j,fun i a => ⟨h i a j b,h j b i a⟩⟩
  let L := {i | i ∈ s ∧ f i < y}
  let R := {i | i ∈ s ∧ y < f i}
  have d : ∃ z, (∀ i ∈ L, g i < z) ∧ (∀ j ∈ R, z < g j) := by
    by_cases l : L.Nonempty
    · obtain ⟨a,b,c⟩ := (Set.toFinite L).exists_maximalFor g L l
      by_cases r : R.Nonempty
      · obtain ⟨j,t,m⟩ := (Set.toFinite R).exists_minimalFor g R r
        obtain ⟨z,u,v⟩ := exists_between ((h a b.1 j t.1).mp (b.2.trans t.2))
        exact ⟨z,fun i w => (le_of_not_gt fun e => e.not_ge (c w e.le)).trans_lt u,
          fun i w => v.trans_le (le_of_not_gt fun e => e.not_ge (m w e.le))⟩
      exact ⟨g a + 1,fun i w => (le_of_not_gt fun e => e.not_ge (c w e.le)).trans_lt
        (lt_add_one _),fun i w => (r ⟨i,w⟩).elim⟩
    by_cases r : R.Nonempty
    · obtain ⟨j,t,m⟩ := (Set.toFinite R).exists_minimalFor g R r
      exact ⟨g j - 1,fun i w => (l ⟨i,w⟩).elim,fun i w =>
        (sub_one_lt _).trans_le (le_of_not_gt fun e => e.not_ge (m w e.le))⟩
    exact ⟨0,fun i w => (l ⟨i,w⟩).elim,fun i w => (r ⟨i,w⟩).elim⟩
  obtain ⟨z,l,r⟩ := d
  refine ⟨z,fun i w => ?_⟩
  rcases lt_trichotomy (f i) y with e|e|e
  · have v := l i ⟨w,e⟩
    exact ⟨iff_of_true e v,iff_of_false e.not_gt v.not_gt⟩
  · exact (k ⟨i,w,e⟩).elim
  have v := r i ⟨w,e⟩
  exact ⟨iff_of_false e.not_gt v.not_gt,iff_of_true e v⟩

def mix (a b x u v : ℝ) := ((b-x)*u + (x-a)*v) / (b-a)

variable {a b x : ℝ} {n : ℕ} {P : Fin n → Strip}

theorem mix_order (l : a < x) (r : x < b) (u v s t : ℝ) (i : u ≤ s) (j : v ≤ t)
    (e : u < s ∨ v < t) : mix a b x u v < mix a b x s t := by
  apply (div_lt_div_iff_of_pos_right (sub_pos.mpr (l.trans r))).mpr
  rcases e with d|d
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left d (sub_pos.mpr r))
      (mul_le_mul_of_nonneg_left j (sub_nonneg.mpr l.le))
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr r.le))
    (mul_lt_mul_of_pos_left d (sub_pos.mpr l))

def levels (P : Fin n → Strip) (a b x : ℝ) (i : Tip n) :=
  mix a b x (height P a i) (height P b i)

theorem finer (l : a < x) (r : x < b) {c d : ℝ}
    (p : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) (h : fine P a b c d) :
    ∀ i ∈ {i : Tip n | live P a b i.1}, ∀ j ∈ {j : Tip n | live P a b j.1},
      levels P a b x i < levels P a b x j ↔ height P d i < height P d j := by
  have k (i j : Tip n) (u : live P a b i.1) (v : live P a b j.1)
      (e : height P d i < height P d j) : levels P a b x i < levels P a b x j := by
    have g := le_of_not_gt (fun t => e.not_gt (h.2 j i (h.1 _ v) (h.1 _ u) t))
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mix_order l r _ _ _ _ g e.le (.inr e)
    exact mix_order l r _ _ _ _ e.le g (.inl e)
  intro i u j v
  refine ⟨fun e => ?_,k i j u v⟩
  rcases lt_trichotomy (height P d i) (height P d j) with m|m|m
  · exact m
  · have o : height P c i = height P c j := le_antisymm
      (le_of_not_gt fun t => m.not_gt (h.2 _ _ (h.1 _ v) (h.1 _ u) t))
      (le_of_not_gt fun t => m.not_lt (h.2 _ _ (h.1 _ u) (h.1 _ v) t))
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [levels,m,o] at e
  exact (e.not_gt (k j i v u m)).elim

end SweepAxis
end


open Set Filter Topology
open scoped Classical
noncomputable section
namespace SweepAxis

variable {a b x : ℝ} {n : ℕ} {P : Fin n → Strip}

def Between (P : Fin n → Strip) (a b x y : ℝ) (i : Fin n) :=
  live P a b i ∧ levels P a b x (i,false) < y ∧ y < levels P a b x (i,true)

theorem match_slice (l : a < x) (r : x < b) (y : ℝ) {s : Finset ℝ}
    (e : edge P s a b) : ∃ d z, ∀ i, Between P a b x y i ↔ (P i).inside d z := by
  obtain ⟨c,d,u,h⟩ : ∃ c d, ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧ fine P a b c d :=
    e.2.elim (fun t => ⟨a,b,.inl ⟨rfl,rfl⟩,t⟩) (fun t => ⟨b,a,.inr ⟨rfl,rfl⟩,t⟩)
  obtain ⟨z,t⟩ := transport _ _ _ (finer l r u h) y
  refine ⟨d,z,fun i => ?_⟩
  have v : live P a b i ↔ (P i).active d := by
    refine ⟨h.1 i,fun k => ?_⟩
    rcases u with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨k.1,(l.trans r).trans k.2⟩
    exact ⟨k.1.trans (l.trans r),k.2⟩
  unfold Between Strip.inside
  rw [← v]
  exact and_congr_right fun m => and_congr (t (i,false) m).1 (t (i,true) m).2

end SweepAxis
end
#print axioms SweepAxis.transport
#print axioms SweepAxis.match_slice
