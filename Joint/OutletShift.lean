import OutletLocal

/-! # Two distinct escaping labels at an unmarked exposed point -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}

def raiseSet (u : I → ℝ → ℝ) (B : Set I) (L : ℝ → ℝ) :=
  fun i y => if i ∈ B then max (u i y) (L y) else u i y

omit [Fintype I] in
theorem raiseSet_ge (u : I → ℝ → ℝ) (B : Set I) (L : ℝ → ℝ) (i : I) (y : ℝ) :
    u i y ≤ raiseSet u B L i y := by
  unfold raiseSet
  split
  · exact le_max_left _ _
  exact le_rfl

omit [Fintype I] in
theorem raise_extra {B : Set I} {L : ℝ → ℝ} (h : u i y < raiseSet u B L i y) :
    i ∈ B ∧ raiseSet u B L i y = L y := by
  unfold raiseSet at *
  split at h
  next k =>
    rw [if_pos k]
    exact ⟨k,max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le⟩
  exact (lt_irrefl _ h).elim

omit [Fintype I] in
theorem violation {B : Set I} {L : ℝ → ℝ}
    (q : cut F (raiseSet u B L) y A) (n : ¬cut F u y A) :
    ∃ i j, i ∈ A ∧ j ∉ A ∧ y ∈ F.dom i ∧ y ∈ F.dom j ∧ i ∉ B ∧
      j ∈ B ∧ u j y ≤ u i y ∧ raiseSet u B L i y < L y ∧
      raiseSet u B L j y = L y := by
  unfold cut at n
  push Not at n
  obtain ⟨i,p,j,r,g,f,m⟩ := n
  have z := q i p j r g f
  obtain ⟨h,e⟩ := raise_extra (m.trans_lt ((raiseSet_ge u B L i y).trans_lt z))
  rw [e] at z
  have w : i ∉ B := fun k => z.not_ge (by rw [raiseSet,if_pos k]; exact le_max_right _ _)
  exact ⟨i,j,p,r,g,f,w,h,m,z,e⟩



omit [Fintype I] in
theorem recut {B : Set I} {L : ℝ → ℝ} (M : closeAt F u x y)
    (U : ∀ k, x ∈ F.dom k → t < u k x → L y < u k y)
    (b : B ⊆ packet F u x t) (r : cut F (raiseSet u B L) y A) (n : ¬cut F u y A) :
    ∃ i ∈ packet F u x t, i ∉ B ∧ ((∀ c ∈ packet F u x t, c ∉ B → c = i) → ∀ z, closeAt F u x z →
      (∀ j ∈ packet F u x t, j ≠ i → u i z < u j z) → cut F u z A) := by
  obtain ⟨i,j,ia,ja,ic,jc,ib,jb,le,k,e⟩ := violation r n
  have ix := (M.dom _).mpr ic
  have jx := (M.dom _).mpr jc
  have hj := (b jb).2
  have tz : u i x = t := by
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · exact fun v => (U i ix v).not_ge ((raiseSet_ge _ _ _ _ _).trans k.le)
    exact fun v => le.not_gt (M.lt i j ix jx (v.trans_eq hj.symm))
  refine ⟨i,⟨ix,tz⟩,ib,?_⟩
  intro G z V T c ac d ad cz dz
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
    have ce := G c pc bc
    subst c
    exact T d pd (fun h => ad (h.symm ▸ ia))
  exact V.lt _ _ cx dx z'



omit [Fintype I] in
theorem raise_ok {δ : ℝ} (h : Allowed F T D u) (ds : D ⊆ s) (ts : T ⊆ s)
    (d : x ∉ D) (r : x ∈ T → packet F u x t ⊆ climbs F u x t p)
    (hi : ∀ j, x ∈ F.dom j → t < u j x → plank x t p x + δ < u j x)
    (off : ∀ j ∈ climbs F u x t p, ∀ z ∈ F.dom j, z ∈ s → z ≠ x →
      plank x t p z + δ ≤ u j z) :
    Allowed F T D (raiseSet u (climbs F u x t p) (fun z => plank x t p z + δ)) := by
  let B := climbs F u x t p
  let L := fun z => plank x t p z + δ
  let v := raiseSet u B L
  have eq (j z) (f : z ∈ F.dom j) (k : z ∈ s) (n : z ≠ x) : v j z = u j z := by
    unfold v raiseSet
    split
    next a => exact max_eq_left (off j a z f k n)
    rfl
  have pos (j) (a : j ∈ B) : v j = u j ⊔ L := by
    funext y
    exact if_pos a
  have neg (j) (a : j ∉ B) : v j = u j := by
    funext y
    exact if_neg a
  change Allowed F T D v
  constructor
  · intro j
    by_cases a : j ∈ B
    · rw [pos _ a]
      apply (h.cv j).sup
      refine ⟨(h.cv j).1,?_⟩
      intro y _ z _ b c _ _ e
      simp only [L,plank,smul_eq_mul]
      apply le_of_eq
      linear_combination -(t - p*x + δ) * e
    simpa only [neg _ a] using h.cv j
  · intro j
    by_cases a : j ∈ B
    · rw [pos _ a]
      exact (h.ct j).sup (by unfold L plank; fun_prop)
    simpa only [neg _ a] using h.ct j
  · exact fun j y b => (h.ge j y b).trans (raiseSet_ge _ _ _ _ _)
  · intro j y b c
    exact (eq j y c (ds b) (by rintro rfl; contradiction)).trans (h.fix _ _ b c)
  intro j k y b c o
  have le := h.ord _ _ _ b c o
  by_cases n : y = x
  · subst y
    have g : u k x ≤ v k x := raiseSet_ge _ _ _ _ _
    by_cases a : j ∈ B
    · rw [show v j x = max (u j x) (L x) from if_pos a]
      refine max_le (le.trans g) ?_
      rcases le.eq_or_lt with e|e
      · have f : k ∈ B := r b.1 ⟨c.2,e.symm.trans a.1.2⟩
        exact (le_max_right _ _).trans_eq (if_pos f).symm
      exact (hi _ c.2 (a.1.2.symm.trans_lt e)).le.trans g
    exact (show v j x = u j x from if_neg a).le.trans (le.trans g)
  rwa [eq _ _ b.2 (ts b.1) n,eq _ _ c.2 (ts c.1) n]



/-- If only one label resists the lift, an extra cut can be read
where that label has already passed all the rising labels. -/
theorem stalled (h : high F T D Q u) (ed : endsIn F D)
    (ds : D ⊆ s) (ts : T ⊆ s) (d : x ∉ D) (g : i ∈ climbs F u x (u i x) p)
    (fail : ∀ j ∈ packet F u x (u i x), j ∉ climbs F u x (u i x) p →
      x ∉ T ∧ locally Q x ∧ escape (change h.1.ok) s x p i j ∧
        ∀ k ∈ packet F u x (u i x), k ∉ climbs F u x (u i x) p → k = j) : False := by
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
  obtain ⟨N,z,o,m⟩ := mem_nhds_iff.mp (((c.and cap).and cq).and gap)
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
  have cuts : agrees F Q v := by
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
    obtain ⟨j,r,g',read⟩ := recut (B := B) (z yn).1.1.1 (cap' _ yn)
      (fun _ e => e.1) k w
    obtain ⟨_,l,e,t'⟩ := fail _ r g'
    obtain ⟨w,n,ne,dip⟩ := cross_near h.1.ok r e (M := (· ∈ N)) (o.mem_nhds m)
    have old := read t' w (z n).1.1.1 (fun k q ne' =>
      dip.trans ((of_not_not fun m => ne' (t' k q m) :
        k ∈ climbs F u x (u i x) p).2 _ (((z n).1.1.1.dom k).mp q.1) ne))
    exact ((z yn).1.2 l _).mp (((z n).1.2 l _).mpr (h.1.cuts w A old))
  have le : less F u v := fun _ _ _ => raiseSet_ge _ B L _ _
  have k := h.2 _ ⟨rel,cuts⟩ le i x g.1.1
  have r' : L x ≤ v i x := by
    unfold v raiseSet
    rw [if_pos (show i ∈ B from g)]
    exact le_max_right _ _
  have e : u i x < L x := by simpa [L,plank,t] using l
  exact e.not_ge (r'.trans k)



theorem fork (h : high F T D Q u) (ed : endsIn F D) (ds : D ⊆ s)
    (ts : T ⊆ s) (ff : straight F s u) {R : Finset ℝ} (tr : T ⊆ R)
    (lc : ∀ x, x ∉ D → x ∉ R → locally Q x) :
    branching (change h.1.ok) s D R := by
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
  refine ⟨fun h => r (tr h),lc x d r,escape' _ q n,?_⟩
  intro m g f
  by_contra u
  exact v ⟨m,j,u,escape' _ g f,escape' _ q n⟩

end Outlet
end

#print axioms Outlet.violation
#print axioms Outlet.recut
#print axioms Outlet.raise_ok
#print axioms Outlet.stalled
#print axioms Outlet.fork
