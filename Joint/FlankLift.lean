import FlankCuts

/-! # Maximality forces an obstruction on each side -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}

omit [Fintype I] in
theorem move (same : Same F G) (ed : endsIn F D) (k : pins F G D)
    (r : room D z y) (a : separated q F G z A) : separated q F G y A := by
  intro i j hi hj x y'
  have h := (r.same_dom ed _).mpr hi
  have g := (r.same_dom ed _).mpr hj
  rw [←k.row_keep same ed r h,←k.row_keep same ed r g]
  exact a _ _ h g x y'

omit [Fintype I] in
theorem trace_move {H : Set I} (m : H ∩ ↑E = A ∩ ↑E) (a : tests F E y A) :
    tests F E y H := by
  intro i p j q v r
  have h : i ∈ H ∩ ↑E := ⟨v,p⟩
  rw [m] at h
  exact a i p j q h.1 (fun w => r (m.symm.subset (show j ∈ A ∩ ↑E from ⟨w,q⟩)).1)

/-- Only the rule for permitted cuts must transfer between sites. The
comparisons on selected labels are tested at the destination itself. -/
theorem approved (same : Same F G) (ed : endsIn F D) (k : pins F G D)
    (me : meets E C) (read : ∀ x, clean F x → reads q F G C x)
    (c : consistent F R T)
    (h : Good F T D (policy E F (permit q F G C D R T)) u)
    (o : Allowed G T D v)
    (a : room (D ∪ R) x y) (b : room (D ∪ R) x z)
    (t : tests F E y A)
    (e : ∃ W H, cut F u y W ∧ cut F u z H ∧ W ∩ H = A ∧ H ∩ ↑E = A ∩ ↑E) :
    permit q F G C D R T y A := by
  intro n
  obtain ⟨W,H,l,f,m,g⟩ := e
  have r : room (D ∪ R) z y :=
    fun j w => ⟨(b j w).1.symm.trans (a j w).1,(b j w).2.symm.trans (a j w).2⟩
  have clean' : clean F y := by
    intro i m
    exact ⟨m.1.lt_of_ne (fun d => n (d ▸ (ed i).1)),m.2.lt_of_ne
      (fun d => n (d.symm ▸ (ed i).2))⟩
  have sep := move same ed k (r.restrict Finset.subset_union_left)
    (splits_row (q := q) (k.kept same h.ok o z) f)
  have w := h.cuts _ _ l
  have j := permit_rooms k same ed c r H (h.cuts z H f).1 n
  rw [←m]
  refine ⟨combine_cuts same (read _ clean') me w.2 (trace_move g t)
    (splits_row (k.kept same h.ok o y) l) sep (w.1 n).1 j.1,?_⟩
  intro v i q' j' l' iy jy
  by_cases e' : j' ∈ W
  · exact j.2 v i q'.2 j' (fun p => l' ⟨e',p⟩) iy jy
  exact (w.1 n).2 v i q'.1 j' e' iy jy
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}

theorem stalled {r : Bool} (same : Same F G) (ed : endsIn F D) (k : pins F G D)
    (me : meets E C) (read : ∀ x, clean F x → reads q F G C x)
    (c : consistent F R T)
    (h : high F T D (policy E F (permit q F G C D R T)) u)
    (o : Allowed G T D v)
    (ds : D ⊆ s) (ts : T ⊆ s) (tr : T ⊆ R) (d : x ∉ D) (w : x ∉ R)
    (g : i ∈ climbs F u x (u i x) p)
    (fail : ∀ j ∈ packet F u x (u i x), j ∉ climbs F u x (u i x) p →
      j ∉ E ∧ dip (change h.1.ok) s x p i j r) : False := by
  let t := u i x
  let B := climbs F u x t p
  have close := close_near ed d h.1.ok
  obtain ⟨δ,r₁,cap⟩ := shield ed d h.1.ok t p
  have near := room_near (show x ∉ D ∪ R from fun l => (Finset.mem_union.mp l).elim d w)
  have gap : ∀ᶠ y in 𝓝 x, y ∈ s → y = x := by
    have b := (s.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show x ∈ (↑(s.erase x) : Set ℝ)ᶜ from mem_compl (Finset.notMem_erase _ _))
    filter_upwards [b] with y k
    exact fun m => by_contra fun n => k (Finset.mem_erase.mpr ⟨n,m⟩)
  obtain ⟨N,y0,op,m⟩ := mem_nhds_iff.mp (((close.and cap).and near).and gap)
  have Z := fun {x' : ℝ} (h' : x' ∈ N) => y0 h'
  obtain ⟨z,nz,ne,dip⟩ := sample h.1.ok N (op.mem_nhds m) (B := B)
    (fun j a b => (fail j a b).2)
  obtain ⟨a,f,l,b⟩ := ((thin h.1.ok t p op m).and
    ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and
      (show ∀ᶠ y : ℝ in 𝓝[>] 0, y < δ from
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r₁)))).exists
  let L := fun y => plank x t p y + a
  let v := raiseSet u B L
  have cap' (y) (k : y ∈ N) (j) (w : x ∈ F.dom j) (n : t < u j x) : L y < u j y :=
    (add_lt_add_right b _).trans ((Z k).1.1.2 _ w n)
  have rel : Allowed F T D v := by
    apply raise_ok h.1.ok ds ts d _ (cap' x m)
    · intro j q y w l n
      exact f j q y w fun r => n ((Z r).2 l)
    intro e
    exact (w (tr e)).elim
  have cuts : agrees F (policy E F (permit q F G C D R T)) v := by
    intro y A ky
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
      exact ky _ x _ y c d
    have test := protected_test h.1 (Z yn).1.1.1 (cap' _ yn) (fun _ m => m.1)
      (fun _ q n => (fail _ q n).1) ky
    refine ⟨approved same ed k me read c h.1 o (Z yn).1.2 (Z nz).1.2 test ?_,test⟩
    apply Flank.recut (B := B) (Z yn).1.1.1 (cap' _ yn)
      (fun _ e => e.1) ky w (Z nz).1.1.1
    · intro j a b l q
      exact (dip j a b).trans (q.2 _ (((Z nz).1.1.1.dom l).mp q.1.1) ne)
    exact fun _ a b => (fail _ a b).1
  have le : less F u v := fun _ _ _ => raiseSet_ge _ B L _ _
  have k := h.2 _ ⟨rel,cuts⟩ le i x g.1.1
  have r' : L x ≤ v i x := by
    unfold v raiseSet
    rw [if_pos (show i ∈ B from g)]
    exact le_max_right _ _
  have e : u i x < L x := by simpa [L,plank,t] using l
  exact e.not_ge (r'.trans k)

theorem fork (same : Same F G) (ed : endsIn F D) (k : pins F G D)
    (me : meets E C) (read : ∀ x, clean F x → reads q F G C x)
    (c : consistent F R T)
    (h : high F T D (policy E F (permit q F G C D R T)) u)
    (o : Allowed G T D v)
    (ds : D ⊆ s) (ts : T ⊆ s) (ff : straight F s u) (tr : T ⊆ R) :
    two (change h.1.ok) s D R E := by
  have a := Columns.fork h ed ds ts ff tr
    (fun _ d w => inRooms.local (permit_rooms k same ed c) (fun m => (Finset.mem_union.mp m).elim d w))
  refine ⟨a.1,?_⟩
  intro A x p i d w g z
  have u₀ : i ∈ climbs F u x (u i x) p := by
    apply recognize h.1.ok (ends_mono ed ds) ff z.2.1.1 g ⟨z.2.1.2,rfl⟩
    rintro ⟨_,_,w,t,e⟩
    exact e.not_ge (z.2.2 _ z.1 _ t)
  apply or_iff_not_imp_left.mpr
  intro n r
  by_contra v
  apply Flank.stalled (r := !r) same ed k me read c h o ds ts tr d w u₀
  intro j q b
  have e : escape (change h.1.ok) s x p i j := by
    by_contra a
    exact b (recognize h.1.ok (ends_mono ed ds) ff z.2.1.1 g q a)
  refine ⟨fun m => n ⟨j,m,e⟩,?_⟩
  cases r
  · exact (Flank.split e).resolve_left fun l => v ⟨j,l⟩
  exact (Flank.split e).resolve_right fun l => v ⟨j,l⟩
end Flank
end

#print axioms Flank.move
#print axioms Flank.trace_move
#print axioms Flank.approved
#print axioms Flank.stalled
#print axioms Flank.fork
