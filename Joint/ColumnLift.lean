import ColumnWords

/-! # Distinct local functions as obstructions to a lift -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}
variable {Q : ℝ → Set I → Prop}
variable {B : Set I}

omit [Fintype I] in
theorem recut {B : Set I} {L : ℝ → ℝ} (M : closeAt F u x y)
    (U : ∀ k, x ∈ F.dom k → t < u k x → L y < u k y)
    (b : B ⊆ packet F u x t) (r : cut F (raiseSet u B L) y A) (n : ¬cut F u y A) :
    ∃ i ∈ packet F u x t, i ∉ B ∧ ((∀ c ∈ packet F u x t, c ∉ B → u c y = u i y) → ∀ z, closeAt F u x z →
      (∀ c ∈ packet F u x t, c ∉ B → u c z = u i z) →
      (∀ j ∈ B, u i z < u j z) → cut F u z A) := by
  obtain ⟨i,j,ia,ja,ic,jc,ib,jb,le,k,e⟩ := violation r n
  have ix := (M.dom _).mpr ic
  have jx := (M.dom _).mpr jc
  have hj := (b jb).2
  have tz : u i x = t := by
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · exact fun v => (U i ix v).not_ge ((raiseSet_ge _ _ _ _ _).trans k.le)
    exact fun v => le.not_gt (M.lt i j ix jx (v.trans_eq hj.symm))
  refine ⟨i,⟨ix,tz⟩,ib,?_⟩
  intro G z V H T c ac d ad cz dz
  have cx := (V.dom _).mpr cz
  have dx := (V.dom _).mpr dz
  have cy := (M.dom _).mp cx
  have dy := (M.dom _).mp dx
  have w := r c ac j ja cy jc
  rw [e] at w
  have bc : c ∉ B := fun l => w.not_ge (by rw [raiseSet,if_pos l]; exact le_max_right _ _)
  have ct : u c x ≤ t := le_of_not_gt fun m =>
    (U c cx m).not_ge ((raiseSet_ge _ _ _ _ _).trans w.le)
  have td : t ≤ u d x := by
    by_contra! m
    have bd : d ∉ B := fun v => m.ne (b v).2
    have g := r i ia d ad ic dy
    rw [raiseSet,if_neg ib,raiseSet,if_neg bd] at g
    exact g.not_ge (M.lt _ _ dx ix (m.trans_eq tz.symm)).le
  rcases (ct.trans td).eq_or_lt with eq|z'
  · have pc : c ∈ packet F u x t := ⟨cx,ct.antisymm (td.trans eq.ge)⟩
    have pd : d ∈ packet F u x t := ⟨dx,(eq.ge.trans ct).antisymm td⟩
    have bd : d ∈ B := by
      by_contra m
      have lt := r i ia d ad ic dy
      rw [raiseSet,if_neg ib,raiseSet,if_neg m,G d pd m] at lt
      exact lt_irrefl _ lt
    exact (H c pc bc).trans_lt (T d bd)
  exact V.lt _ _ cx dx z'

/-- The extra alternatives must differ on every neighborhood. -/
def strong (F : Family I) (s D R : Finset ℝ) (E : Finset I) :=
  Pinned F s D ∧ ∀ (A : Set I) x p i, x ∉ D → x ∉ R → regular F s p →
    Wins F s A x p i → (∃ j ∈ E, escape F s x p i j) ∨
      ∃ j k, (¬∀ᶠ y in 𝓝 x, F.f j y = F.f k y) ∧ escape F s x p i j ∧ escape F s x p i k

theorem common_near (B : Set I)
    (h : ∀ j ∉ B, ∀ k ∉ B, j ∈ packet F u x t → k ∈ packet F u x t →
        ∀ᶠ y in 𝓝 x, u j y = u k y) :
    ∀ᶠ y in 𝓝 x, ∀ j ∈ packet F u x t, j ∉ B →
      ∀ k ∈ packet F u x t, k ∉ B → u j y = u k y := by
  suffices a : ∀ᶠ y in 𝓝 x, ∀ j k, j ∈ packet F u x t → k ∈ packet F u x t →
      j ∉ B → k ∉ B → u j y = u k y from
    a.mono fun _ d _ j b _ k c => d _ _ j k b c
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  by_cases z : j ∈ packet F u x t ∧ k ∈ packet F u x t ∧ j ∉ B ∧ k ∉ B
  · exact (h j z.2.2.1 k z.2.2.2 z.1 z.2.1).mono fun _ e _ _ _ _ => e
  exact Eventually.of_forall fun _ l m n v => (z ⟨l,m,n,v⟩).elim

theorem stalled (h : high F T D (policy E F Q) u) (ed : endsIn F D)
    (ds : D ⊆ s) (ts : T ⊆ s) (d : x ∉ D) (g : i ∈ climbs F u x (u i x) p)
    (fail : ∀ j ∈ packet F u x (u i x), j ∉ climbs F u x (u i x) p →
      x ∉ T ∧ locally Q x ∧ j ∉ E ∧ escape (change h.1.ok) s x p i j ∧
        ∀ k ∈ packet F u x (u i x), k ∉ climbs F u x (u i x) p → ∀ᶠ y in 𝓝 x, u k y = u j y) : False := by
  let t := u i x
  let B := climbs F u x t p
  have c := close_near ed d h.1.ok
  obtain ⟨δ,r,cap⟩ := shield ed d h.1.ok t p
  have cq : ∀ᶠ y in 𝓝 x, locally Q x → ∀ Z, Q x Z ↔ Q y Z := by
    by_cases k : locally Q x
    · exact k.mono fun _ e _ => e
    exact Eventually.of_forall fun _ m => (k m).elim
  have gap : ∀ᶠ y in 𝓝 x, y ∈ s → y = x := by
    have b := (s.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show x ∈ (↑(s.erase x) : Set ℝ)ᶜ from mem_compl (Finset.notMem_erase _ _))
    filter_upwards [b] with y k
    exact fun m => by_contra fun n => k (Finset.mem_erase.mpr ⟨n,m⟩)
  have sim := common_near (F := F) (u := u) (x := x) (t := t) B
    (fun j a k b l r => (fail k r b).2.2.2.2 j l a)
  obtain ⟨N,y0,o,m⟩ := mem_nhds_iff.mp ((((c.and cap).and cq).and gap).and sim)
  have z := fun {x' : ℝ} (h' : x' ∈ N) => (y0 h').1
  obtain ⟨a,f,l,b⟩ := ((thin h.1.ok t p o m).and
    ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and
      (show ∀ᶠ y : ℝ in 𝓝[>] 0, y < δ from
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r)))).exists
  let L := fun y => plank x t p y + a
  let v := raiseSet u B L
  have cap' (y) (k : y ∈ N) (j) (w : x ∈ F.dom j) (n : t < u j x) : L y < u j y :=
    (add_lt_add_right b _).trans ((z k).1.1.2 _ w n)
  have rel : Allowed F T D v := by
    apply raise_ok h.1.ok ds ts d _ (cap' x m)
    · intro j q y w l n
      exact f j q y w fun r => n ((z r).2 l)
    intro e j a
    exact of_not_not fun n => (fail _ a n).1 e
  have cuts : agrees F (policy E F Q) v := by
    intro y A k
    by_cases w : cut F u y A
    · exact h.1.cuts _ _ w
    have yn : y ∈ N := by
      by_contra n
      apply w
      have eq (j) (q : y ∈ F.dom j) : v j y = u j y := by
        unfold v raiseSet
        split
        next r => exact max_eq_left (f _ r _ q n)
        rfl
      intro a x b y c d
      rw [←eq _ c,←eq _ d]
      exact k _ x _ y c d
    refine ⟨?_,protected_test h.1 (z yn).1.1.1 (cap' _ yn) (fun _ m => m.1)
      (fun _ q n => (fail _ q n).2.2.1) k⟩
    obtain ⟨j,r,g',read⟩ := recut (B := B) (z yn).1.1.1 (cap' _ yn)
      (fun _ e => e.1) k w
    obtain ⟨_,l,_,e,_⟩ := fail _ r g'
    obtain ⟨w,n,ne,dip⟩ := cross_near h.1.ok r e (M := (· ∈ N)) (o.mem_nhds m)
    have old := read (fun k a b => (y0 yn).2 k a b j r g') w (z n).1.1.1
      (fun k a b => (y0 n).2 k a b j r g')
      (fun k q => dip.trans (q.2 _ (((z n).1.1.1.dom k).mp q.1.1) ne))
    exact ((z yn).1.2 l _).mp (((z n).1.2 l _).mpr (h.1.cuts w A old).1)
  have le : less F u v := fun _ _ _ => raiseSet_ge _ B L _ _
  have k := h.2 _ ⟨rel,cuts⟩ le i x g.1.1
  have r' : L x ≤ v i x := by
    unfold v raiseSet
    rw [if_pos (show i ∈ B from g)]
    exact le_max_right _ _
  have e : u i x < L x := by simpa [L,plank,t] using l
  exact e.not_ge (r'.trans k)



theorem fork (h : high F T D (policy E F Q) u) (ed : endsIn F D) (ds : D ⊆ s)
    (ts : T ⊆ s) (ff : straight F s u) {R : Finset ℝ} (tr : T ⊆ R)
    (lc : ∀ x, x ∉ D → x ∉ R → locally Q x) :
    strong (change h.1.ok) s D R E := by
  have k (A : Set I) (x p i) (g : regular (change h.1.ok) s p)
      (z : Wins (change h.1.ok) s A x p i) : i ∈ climbs F u x (u i x) p := by
    apply recognize h.1.ok (fun j => ⟨ds (ed j).1,ds (ed j).2⟩) ff z.2.1.1 g ⟨z.2.1.2,rfl⟩
    rintro ⟨_,_,w,t,e⟩
    exact e.not_ge (z.2.2 _ z.1 _ t)
  have ensure : Pinned (change h.1.ok) s D := by
    intro A x p i d g z
    by_contra v
    apply stalled h ed ds ts d (k _ _ _ _ g z)
    intro j q n
    apply (n (recognize h.1.ok (fun j => ⟨ds (ed j).1,ds (ed j).2⟩)
      ff z.2.1.1 g q ?_)).elim
    rintro ⟨a,b,y,r,w⟩
    exact v ⟨j,y,a,b,r,w⟩
  refine ⟨ensure,?_⟩
  intro A x p i d r g z
  by_contra v
  have escape' (j) (q : j ∈ packet F u x (u i x)) (n : j ∉ climbs F u x (u i x) p) :
      escape (change h.1.ok) s x p i j := by
    by_contra e
    exact n (recognize h.1.ok (fun j => ⟨ds (ed j).1,ds (ed j).2⟩) ff z.2.1.1 g q e)
  apply stalled h ed ds ts d (k _ _ _ _ g z)
  intro j q n
  refine ⟨fun h => r (tr h),lc x d r,fun y => v (.inl ⟨j,y,escape' _ q n⟩),escape' _ q n,?_⟩
  intro m g f
  by_contra u
  exact v (.inr ⟨m,j,u,escape' _ g f,escape' _ q n⟩)

end Columns
end

#print axioms Columns.recut
#print axioms Columns.common_near
#print axioms Columns.stalled
#print axioms Columns.fork
