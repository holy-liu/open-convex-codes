import ReachCount

/-! # Bounding the codebook by local overlap in each planar model -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Reach

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {i j : Fin n}

def probes (D : Finset ℝ) := D ∪ (gaps D).image (fun z => (z.1+z.2)/2)

theorem n_probes (D : Finset ℝ) : (probes D).card ≤ 2*D.card := by
  apply (Finset.card_union_le ..).trans
  rw [two_mul]
  exact Nat.add_le_add le_rfl (Finset.card_image_le.trans (gap_count D))

omit [Fintype I] in
theorem retarget {i : I} (e : endsIn F D) (k : x ∈ F.dom i) :
    ∃ z ∈ probes D, room D x z := by
  by_cases h : x ∈ D
  · exact ⟨x,Finset.mem_union_left _ h,.refl _ _⟩
  obtain ⟨a,b,g,l,r⟩ := neighbours (e i).1 (e i).2
    (k.1.lt_of_ne fun w => h (w ▸ (e i).1)) (k.2.lt_of_ne fun w => h (w.symm ▸ (e i).2)) h
  have w : (a,b) ∈ gaps D :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨g.1,g.2.1⟩,g⟩
  have lt := g.2.2.1
  have p : a < (a+b)/2 := by linarith
  have t : (a+b)/2 < b := by linarith
  exact ⟨(a+b)/2,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,w,rfl⟩),
    room_gap g (Finset.Subset.refl _) ⟨l,r⟩ ⟨p.le,t.le⟩
      (fun m => t.not_ge (g.2.2.2 _ m p))⟩

def ready (q : Bool) (S : Strip) (x : ℝ) :=
  x ∈ Icc S.l S.r ∧ (q = true → S.active x)

theorem details {S : Strip} :
    hit q S x y ↔ ready q S x ∧ signTest q (S.f x - y) ∧ signTest q (S.g x + y) := by
  cases q
  · simp only [hit, Bool.false_eq_true,↓reduceIte,CompactSweep.inside,ready,
      false_implies, and_true,signTest,sub_nonpos]
    constructor
    · exact fun m => ⟨m.1,m.2.1,by linarith [m.2.2]⟩
    exact fun m => ⟨m.1,m.2.1,by linarith [m.2.2]⟩
  simp only [hit,↓reduceIte,ready,forall_const,signTest,sub_neg]
  constructor
  · rintro ⟨m,l,r⟩
    exact ⟨⟨⟨m.1.le,m.2.le⟩,m⟩,l,by linarith⟩
  exact fun m => ⟨m.1.2,m.2.1,by linarith [m.2.2]⟩

def packetAt (q : Bool) (P : Fin n → Strip) (x : ℝ) (i : Fin n) :=
  {j | ready q (P j) x ∧ j ∈ pool q (botF P) (topF P) x i}

theorem packet_word (q : Bool) (P : Fin n → Strip) (x : ℝ) (i : Fin n) :
    ∃ y, packetAt q P x i ⊆ {j | hit q (P j) x y} := by
  obtain ⟨y,k⟩ := pool_cut q (botF P) (topF P) x i
  exact ⟨y,fun _ h => details.mpr ⟨h.1,k _ h.2⟩⟩

theorem packet_change (e : endsIn (botF P) D) (z : pins (botF P) (topF P) D)
    (ix : x ∈ (botF P).dom i) (r : room D x y) :
    packetAt q P x i ⊆ packetAt q P y i := by
  rintro j ⟨⟨a,l⟩,w,v⟩
  have same : Same (botF P) (topF P) := fun _ => rfl
  refine ⟨⟨(r.same_dom e j).mp a,?_⟩,?_⟩
  · intro h
    exact ⟨(r _ (e j).1).1.mp (l h).1,(r _ (e j).2).2.mp (l h).2⟩
  change j ∈ row q (botF P) (topF P) y i ∧
    row q (botF P) (topF P) y i ⊆ row q (botF P) (topF P) y j
  rw [← z.row_keep same e r ix,← z.row_keep same e r a]
  exact ⟨w,v⟩

theorem pack (e : endsIn (botF P) D) (z : pins (botF P) (topF P) D)
    {W : Set (Fin n)} (w : W.Nonempty) (h : ∀ i ∈ W, hit q (P i) x y) :
    ∃ r ∈ probes D, ∃ i, W ⊆ packetAt q P r i := by
  obtain ⟨j,m⟩ := w
  obtain ⟨i,b,c⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ W))
    (fun k => (P k).f x) ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  have k := details.mp (h i (Finset.mem_filter.mp b).2)
  obtain ⟨r,a,v⟩ := retarget (i := i) e k.1.1
  refine ⟨r,a,i,Subset.trans ?_ (packet_change e z k.1.1 v)⟩
  intro l s
  have f := details.mp (h l s)
  have g := c l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)
  refine ⟨f.1,⟨f.1.1,same_sign k.2.1 (by rw [sub_neg_eq_add]; exact f.2.2)⟩,?_⟩
  exact fun _ a => ⟨a.1,Width.monotone (add_le_add_left g _) a.2⟩

def wordsIn (A : Set I) : Finset (Set I) :=
  (Finset.univ : Finset (Set A)).image fun B => Subtype.val '' B

theorem packet_in {B : Set I} (u : B ⊆ A) : B ∈ wordsIn A := by
  refine Finset.mem_image.mpr ⟨Subtype.val ⁻¹' B,Finset.mem_univ _,?_⟩
  exact Set.image_preimage_eq_of_subset (by simpa using u)

theorem packet_size (A : Set I) : (wordsIn A).card ≤ 2^Fintype.card A :=
  Finset.card_image_le.trans (by simp)

def nameCost (n k d : ℕ) := 1+(2*k*n)*2^d

theorem name_bound (q : Bool) (P : Fin n → Strip)
    (C : Set (Fin n) → Prop) (ok : safe q P C)
    (rep : ∀ W, C W → ∃ x y, ∀ i ∈ W, hit q (P i) x y)
    (d : ℕ) (size : ∀ W, C W → Fintype.card W ≤ d) :
    (Finset.univ.filter C).card ≤ nameCost n (guardCost n) d := by
  obtain ⟨D,e,z,b⟩ := anchors P
  let J := probes D ×ˢ (Finset.univ : Finset (Fin n))
  let L := fun v : ℝ × Fin n => wordsIn (packetAt q P v.1 v.2)
  have inc : Finset.univ.filter C ⊆ insert ∅ (J.biUnion L) := by
    intro W m
    obtain ⟨_,a⟩ := Finset.mem_filter.mp m
    rcases W.eq_empty_or_nonempty with p|p
    · exact Finset.mem_insert.mpr (.inl p)
    obtain ⟨x,y,t⟩ := rep W a
    obtain ⟨r,l,i,k⟩ := pack e z p t
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr ⟨(r,i),
      Finset.mem_product.mpr ⟨l,Finset.mem_univ _⟩,packet_in k⟩))
  have price (v : ℝ × Fin n) (_ : v ∈ J) : (L v).card ≤ 2^d := by
    obtain ⟨y,u⟩ := packet_word q P v.1 v.2
    apply (packet_size _).trans
    exact Nat.pow_le_pow_right (by decide)
      ((Fintype.card_le_of_injective _ (Set.inclusion_injective u)).trans (size _ (ok _ _)))
  apply (Finset.card_le_card inc).trans
  apply (Finset.card_insert_le ..).trans
  unfold nameCost
  rw [add_comm _ 1]
  apply Nat.add_le_add_left
  apply le_trans Finset.card_biUnion_le
  apply (Finset.sum_le_sum price).trans
  simp only [J,Finset.sum_const,smul_eq_mul,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (n_probes D).trans (Nat.mul_le_mul_left _ b)
end Reach
end

#print axioms Reach.n_probes
#print axioms Reach.packet_word
#print axioms Reach.packet_change
#print axioms Reach.pack
#print axioms Reach.name_bound
