import OutletBound

/-! # Recording extra directions only for labels in the selected set -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {A B : Finset I}

/-- A single obstruction is allowed away from marked sites when its
label belongs to the set on which old comparisons are enforced. -/
def alternatives (F : Family I) (s D T : Finset ℝ) (E : Finset I) :=
  Pinned F s D ∧ ∀ (A : Set I) x p i, x ∉ D → x ∉ T → regular F s p →
    Wins F s A x p i →
      (∃ j ∈ E, escape F s x p i j) ∨
      ∃ j k, j ≠ k ∧ escape F s x p i j ∧ escape F s x p i k

abbrev Site (I : Type) := (Finset I × ℝ) × Finset I
abbrev Message (I : Type) := Site I × Bool

def marked (F : Family I) (s : Finset ℝ) (E : Finset I) :=
  (bare F s ×ˢ E.powerset).filter fun v => v.2 ⊆ v.1.1

def one (v : Site I) := ∃ k, v.1.1 = {k}

def stopAt (D T : Finset ℝ) (v : Site I) := v.1.2 ∈ T ∨ v.1.2 ∈ D

def saveBit (E : Finset I) (j : I) (b : Bool) (B : Finset I) :=
  if j ∈ E ∧ b = true then insert j B else B

def send (F : Family I) (s : Finset ℝ) (E : Finset I)
    (w : Site I) (j : I) (b : Bool) (q : Message I) :=
  j ∉ w.1.1 ∧ j ∈ q.1.1.1 ∧
    Outlet.edge F s w.1.1 w.1.2 j (q.1.1,q.2) ∧ q.1.2 = saveBit E j b w.2

omit [Fintype I] in
theorem bit_recover {l r : Bool} (a : j ∉ A) (b : j ∉ B)
    (e : saveBit E j l A = saveBit E j r B) : A = B ∧ (j ∈ E → l = r) := by
  by_cases n : j ∈ E
  · cases l <;> cases r
    · exact ⟨by simpa [saveBit] using e,fun _ => rfl⟩
    · have h : A = insert j B := by simpa [saveBit,n] using e
      exact (a (h.symm ▸ Finset.mem_insert_self _ B)).elim
    · have h : insert j A = B := by simpa [saveBit,n] using e
      exact (b (h ▸ Finset.mem_insert_self _ A)).elim
    refine ⟨?_,fun _ => rfl⟩
    have h : insert j A = insert j B := by simpa [saveBit,n] using e
    simpa [a,b] using congrArg (fun s => Finset.erase s j) h
  exact ⟨by simpa [saveBit,n] using e,fun h => (n h).elim⟩

theorem recover {u v : Site I} {l r : Bool} {q : Message I}
    (m : u ∈ marked F s E) (n : v ∈ marked F s E)
    (h : send F s E u j l q) (k : send F s E v i r q) :
    u = v ∧ j = i ∧ (j ∈ E → l = r) := by
  obtain ⟨a,w⟩ := edge_unique h.2.1 k.2.1 h.2.2.1 k.2.2.1
  subst i
  have b := (Finset.mem_filter.mp m).2
  have c := (Finset.mem_filter.mp n).2
  obtain ⟨t,e⟩ := bit_recover (fun z => h.1 (b z)) (fun z => k.1 (c z))
    (h.2.2.2.symm.trans k.2.2.2)
  exact ⟨Prod.ext a t,rfl,e⟩

theorem emit_plus (u : regular F s p) (w : Wins F s A x p i) (e : escape F s x p i j) :
    ∃ q : (Finset I × ℝ) × Bool, q.1 ∈ bare F s ∧ A ⊆ q.1.1 ∧ j ∉ A ∧
      (¬∃ k, q.1.1 = {k}) ∧ j ∈ q.1.1 ∧ Outlet.edge F s A x j q := by
  obtain ⟨e,d,z,g,o⟩ := e
  have v : value F p j x = value F p i x := by simp [value,d]
  have non : j ∉ A := fun l => o.not_ge (v.trans_le (w.2.2 j l z g))
  obtain ⟨y,t,b⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (b z (Finset.mem_filter.mpr g)).trans_lt o
  let c := tag (insert j A) j (decide (x < y))
  have eq : used c = ↑(insert j A) := by unfold c; rw [tag_self, tag_used]
  have r : ∀ k ∈ A, ∀ z, F.atK s k z → value F p j x ≤ value F p k z :=
    fun k a y g => v.trans_le (w.2.2 k a y g)
  have h : Origin F s c y j := by
    rw [Origin,eq]
    refine ⟨Finset.mem_insert_self _ _,yt,fun k hk n ky => ?_⟩
    exact (sub_lt_sub_iff_right _).mp (l.trans_le
      (r _ ((Finset.mem_insert.mp hk).resolve_left n) _ ky))
  have m : Link F s (flat A) x c y := by
    refine ⟨j,p,h,by simp [flat,non],tag_self _,?_,e,l,?_⟩
    · rw [flat_used]
      exact ⟨i,w.1,w.2.1,d.symm⟩
    rw [flat_used]
    exact r
  refine ⟨((insert j A,y),decide (x < y)),bare_iff.mpr ⟨p,j,u,
    Finset.mem_insert_self _ _,yt,?_⟩,Finset.subset_insert _ _,non,?_,Finset.mem_insert_self _ _,h,m⟩
  · intro k hk t ht
    rcases Finset.mem_insert.mp hk with rr|rr
    · subst k
      exact b _ (Finset.mem_filter.mpr ht)
    exact l.le.trans (r _ rr _ ht)
  rintro ⟨k,hk⟩
  exact link_multiple m k (by rw [eq]; simpa using congrArg (fun A : Finset I => (A : Set I)) hk)

theorem port {w : Site I} (m : w ∈ marked F s E)
    (r : regular F s p) (h : Wins F s w.1.1 w.1.2 p i)
    (e : escape F s w.1.2 p i j) (b : Bool) :
    ∃ q : Message I, q.1 ∈ marked F s E ∧ ¬ one q.1 ∧ send F s E w j b q := by
  obtain ⟨⟨⟨B,y⟩,z⟩,k,c,n,o,i₀,f⟩ := emit_plus r h e
  refine ⟨(((B,y),saveBit E j b w.2),z),?_,o,n,i₀,f,rfl⟩
  obtain ⟨v,s⟩ := Finset.mem_filter.mp m
  have t := Finset.mem_powerset.mp (Finset.mem_product.mp v).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨k,Finset.mem_powerset.mpr ?_⟩,?_⟩
  · change saveBit E j b w.2 ⊆ E
    unfold saveBit
    split
    next h => exact Finset.insert_subset h.1 t
    exact t
  change saveBit E j b w.2 ⊆ B
  unfold saveBit
  split
  · exact Finset.insert_subset i₀ (s.trans c)
  exact s.trans c

theorem offer (h : alternatives F s D T E) {v : Site I} (m : v ∈ marked F s E)
    (k : ¬stopAt D T v) :
    ∃ f : Bool → I, (∀ b c, f b = f c → f b ∉ E → b = c) ∧
      ∀ b, ∃ q : Message I, q.1 ∈ marked F s E ∧ ¬ one q.1 ∧ send F s E v (f b) b q := by
  have t := (Finset.mem_product.mp (Finset.mem_filter.mp m).1).1
  obtain ⟨p,i,u,w⟩ := bare_iff.mp t
  rcases h.2 _ _ _ _ (fun z => k (.inr z)) (fun z => k (.inl z)) u w with
    ⟨j,l,a⟩|⟨j,l,n,a,d⟩
  · exact ⟨fun _ => j,fun _ _ _ v => (v l).elim,port m u w a⟩
  refine ⟨fun z => if z then j else l,?_,?_⟩
  · intro b c e _
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,↓reduceIte,Ne.symm n]
  rintro (_|_)
  · exact port m u w d _
  exact port m u w a _
end TraceCut
end

#print axioms TraceCut.recover
#print axioms TraceCut.offer
