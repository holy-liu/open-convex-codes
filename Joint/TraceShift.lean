import TraceMeet

/-! # When a single obstruction forces a comparison on the selected labels -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {u v w : I → ℝ → ℝ} {Q : ℝ → Set I → Prop} {A B : Set I}
variable {C : Set I → Prop} {q : Bool}

omit [Fintype I] in
theorem protected_test {U : Set I} {L : ℝ → ℝ}
    (h : Good F T D (policy E F Q) u)
    (M : closeAt F u x y) (cap : ∀ k, x ∈ F.dom k → t < u k x → L y < u k y)
    (b : U ⊆ packet F u x t) (ok : ∀ j ∈ packet F u x t, j ∉ U → j ∉ E)
    (k : cut F (raiseSet u U L) y A) : tests F E y A := by
  intro i ie j je l n a c
  have e : u i y < u j y := by
    by_contra! z
    have w := k i l j n a c
    have imp := raise_extra (z.trans_lt ((raiseSet_ge u U L i y).trans_lt w))
    rw [imp.2] at w
    have outside : i ∉ U := fun v => w.not_ge (by
      rw [raiseSet,if_pos v]; exact le_max_right _ _)
    have ix := (M.dom _).mpr a
    have jx := (M.dom _).mpr c
    apply ok _ ⟨ix,?_⟩ outside ie
    apply le_antisymm
    · exact le_of_not_gt fun m => (cap _ ix m).not_ge
        ((raiseSet_ge _ _ _ _ _).trans w.le)
    exact le_of_not_gt fun m => z.not_gt (M.lt i j ix jx (m.trans_eq (b imp.1).2.symm))
  let Z := {l | u l y < u j y}
  have f : cut F u y Z := fun _ a _ b _ _ => lt_of_lt_of_le a (le_of_not_gt b)
  exact (h.cuts y Z f).2 i ie j je e (lt_irrefl (u j y)) a c

/-- If only one label resists the lift, an extra cut can be read
where that label has already passed all the rising labels. -/
theorem stalled (h : high F T D (policy E F Q) u) (ed : endsIn F D)
    (ds : D ⊆ s) (ts : T ⊆ s) (d : x ∉ D) (g : i ∈ climbs F u x (u i x) p)
    (fail : ∀ j ∈ packet F u x (u i x), j ∉ climbs F u x (u i x) p →
      x ∉ T ∧ locally Q x ∧ j ∉ E ∧ escape (change h.1.ok) s x p i j ∧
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
    obtain ⟨_,l,_,e,t'⟩ := fail _ r g'
    obtain ⟨w,n,ne,dip⟩ := cross_near h.1.ok r e (M := (· ∈ N)) (o.mem_nhds m)
    have old := read t' w (z n).1.1.1 (fun k q ne' =>
      dip.trans ((of_not_not fun m => ne' (t' k q m) :
        k ∈ climbs F u x (u i x) p).2 _ (((z n).1.1.1.dom k).mp q.1) ne))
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
    alternatives (change h.1.ok) s D R E := by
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

end TraceCut
end

#print axioms TraceCut.protected_test
#print axioms TraceCut.stalled
#print axioms TraceCut.fork
