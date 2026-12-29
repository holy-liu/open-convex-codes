import Thresholds

/-! # A finite table with additional rational tests -/
open QuantCover QuantCover.Lattice RatTest Filter Topology Set
open CEBalls RealDec
open scoped Classical
noncomputable section
namespace Threshold
variable {l d R M K n : ℕ} {C : Set (Set (Fin l))} {F : Fin l → Space d → ℝ}

def square (d n : ℕ) (b : CEBalls.B) (v : Vertex) :=
  ∑ i ∈ Finset.range d, (axisQ b.1 b.2.1 i - axisQ n v i)^2

theorem square_eq (d n : ℕ) (b : CEBalls.B) (v : Vertex) :
    square d n b v = dist (NeuralCode.center d b) (point d n v)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,square,Finset.sum_range]
  simp [NeuralCode.center,point,Real.norm_eq_abs,axisQ,scaleQ]

def permits (l d R n : ℕ) (v : ℕ → Vertex → ℝ) (j : ℕ) (b : Bool) :=
  let w := request j
  w.1 < l → ∀ y ∈ sites d R n,
    RatTest.fits (discrepancy b (rad w.2.2.2) (v w.1 y) - err d n) (square d n w.2 y)

theorem permits_iff {v : ℕ → Vertex → ℝ} {u : Fin l → Space d → ℝ}
    (h : ∀ i : Fin l, ∀ x ∈ sites d R n, v i.val x = u i (point d n x)) (j : ℕ) (b : Bool) :
    permits l d R n v j b ↔ Agrees d R n u j b := by
  constructor
  · intro p i e y a
    obtain ⟨x,hx,rfl⟩ := grid_pt.mp a
    have m := p (e ▸ i.isLt) x hx
    rw [square_eq,fits_sq _ _ dist_nonneg,← e,h i x hx,err_eq d R] at m
    linarith
  intro p a x hx
  let i : Fin l := ⟨(request j).1,a⟩
  have m := p i rfl (point d n x) (grid_pt.mpr ⟨x,hx,rfl⟩)
  rw [square_eq,fits_sq _ _ dist_nonneg,h i x hx,err_eq d R]
  linarith

def expanded (l d R M K n : ℕ) (L : Words) (H : List Bool) :=
  ∃ t ∈ tuples (List.range (n+2)) (keys l d R n).length,
    let v := RatTest.read n (keys l d R n) t
    Smooth l d R n v ∧ Shape l d R n v ∧ Present l d R M n L v ∧ Absent l d R K n L v ∧
      ∀ j ∈ List.range H.length, permits l d R n v j (H.getD j false)

theorem expanded_iff {L : Words} {H : List Bool} :
    expanded l d R M K n L H ↔ at_stage d R (M+1) (K+1) (code l L) H n := by
  constructor
  · rintro ⟨t,h,a,b,c,e,r⟩
    obtain ⟨v,g⟩ := decode_table a
    exact ⟨v,decode_conditions g (fun i _ hx => read_finite h i hx) a b c e,
      fun j hj => (permits_iff g _ _).mp (r j hj)⟩
  rintro ⟨v,h,r⟩
  obtain ⟨t,m,g⟩ := encode_table h.finite
  obtain ⟨a,b,c,e⟩ := encode_conditions g h
  exact ⟨t,m,a,b,c,e,fun j hj => (permits_iff g _ _).mpr (r j hj)⟩

variable {D : Type} [Primcodable D] {x y z : D → ℕ} {u : D → Vertex} {p : D → CEBalls.B}
  {t : D → List ℕ} {j : D → ℕ} {b : D → Bool}

theorem square_pr (a : Primrec x) (c : Primrec y) (h : Primrec p) (k : Primrec u) :
    RC (fun q => square (x q) (y q) (p q) (u q)) := by
  have i := Primrec.fst.comp h
  have v := Primrec.fst.comp (Primrec.snd.comp h)
  exact sumRange a (F := fun q l => (axisQ (p q).1 (p q).2.1 l - axisQ (y q) (u q) l)^2)
    (((axisQ_pr (takeF i) (takeF v) Primrec.snd).sub
      (axisQ_pr (takeF c) (takeF k) Primrec.snd)).sq)

theorem permits_pr {l : D → ℕ} (a : Primrec l) (d : Primrec x) (r : Primrec y)
    (n : Primrec z) (w : Primrec t) (c : Primrec j) (g : Primrec b) :
    PrimrecPred (fun q => permits (l q) (x q) (y q) (z q)
      (RatTest.read (z q) (keys (l q) (x q) (y q) (z q)) (t q)) (j q) (b q)) := by
  have v := (parseN_pr (A := Probe)).comp c
  have l' := Primrec.fst.comp v
  have p := Primrec.snd.comp v
  have rd := Primrec.snd.comp (Primrec.snd.comp p)
  have k := keys_pr a d r n
  unfold permits
  apply RatTest.imp (Primrec.nat_lt.comp l' a)
  apply RatTest.ball (sites_pr d r n)
  have val := read_pr (takeF n) (takeF k) (takeF w) (takeF l') (Primrec.snd (β := Vertex))
  have bound := rcInv (takeF rd (B := Vertex))
  have h := RC.ite (Primrec.eq.comp (takeF g) (Primrec.const true))
    (bound.sub val) (val.sub bound)
  exact fits_pr (h.sub (err_pr (takeF d) (takeF n)))
    (square_pr (takeF d) (takeF n) (takeF p) Primrec.snd)

theorem expanded_pr (l d R M K : ℕ) (L : Words) :
    PrimrecPred (fun q : List Bool × ℕ => expanded l d R M K q.2 L q.1) := by
  have a := Primrec.const (α := List Bool × ℕ) l
  have b := Primrec.const (α := List Bool × ℕ) d
  have c := Primrec.const (α := List Bool × ℕ) R
  have g := Primrec.snd (α := List Bool) (β := ℕ)
  have h := Primrec.fst (α := List Bool) (β := ℕ)
  unfold expanded
  refine RatTest.bex (tuples_pr (rangeP (twice g)) (listP (keys_pr a b c g))) ?_
  refine (smooth_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd).and
    ((shape_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd).and
     ((pres_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd
       (Primrec.const M) (Primrec.const L)).and
      ((abs_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd
       (Primrec.const K) (Primrec.const L)).and ?_)))
  apply RatTest.ball (Primrec.list_range.comp (Primrec.list_length.comp (takeF h)))
  exact permits_pr (takeF (takeF a)) (takeF (takeF b)) (takeF (takeF c)) (takeF (takeF g))
    (takeF Primrec.snd) Primrec.snd
    ((Primrec.list_getD false).comp (takeF (takeF h)) Primrec.snd)

theorem dead (l d R M K : ℕ) (L : Words) :
    REPred (fun H => ¬possible d R (M+1) (K+1) (code l L) H) := by
  have emp : ∅ ∈ code l L := ⟨[],List.mem_cons_self ..,by ext; simp [word]⟩
  have u : PrimrecRel (fun H n => ¬expanded l d R M K n L H) := (expanded_pr l d R M K L).not
  apply (GridCode.Board.Check.enumerate u).of_eq
  intro H
  rw [possible_iff emp (Nat.succ_pos M) (Nat.succ_pos K)]
  simp only [expanded_iff,not_forall]

#print axioms dead
#print axioms expanded_iff
end Threshold
end
