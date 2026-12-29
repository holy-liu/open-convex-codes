import RationalSetup

/-! # Rational test vectors and a computable stencil of six rows -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

abbrev Four := ℚ × ℚ × ℚ × ℚ
abbrev Five := Four × ℚ
abbrev Six := Five × ℚ

def a : Four := (1,0,0,0)
def b : Four := (0,1,0,0)
def c : Four := (0,0,1,0)
def d : Four := (0,0,0,1)
def fifth : Five := (0,1)
def sixth : Six := (0,1)
def first (x : Four) : Five := (x,0)
def last (x : Five) : Six := (x,0)
def lift (x : Four) := last (first x)

def pencil (u v : Six) : List Six :=
  List.ofFn (fun i : I => if i = 0 then u else v + (2 - (i.val:ℚ)) • u)

noncomputable section

def lo (x : Four) : Coord :=
  (x.1:ℝ) • Pen.X + (x.2.1:ℝ) • Y + (x.2.2.1:ℝ) • W + (x.2.2.2:ℝ) • Z
def mid (x : Five) : Dual (Space × ℝ) := up (lo x.1) + (x.2:ℝ) • axis Space
def hi (x : Six) : Dual Large := up (mid x.1) + (x.2:ℝ) • axis (Space × ℝ)
def real (x : Six) : Large :=
  ((((x.1.1.1:ℝ),(x.1.1.2.1:ℝ),(x.1.1.2.2.1:ℝ),(x.1.1.2.2.2:ℝ)),x.1.2),x.2)

@[simp] theorem lo_a : lo a = Pen.X := by simp [a,lo]
@[simp] theorem lo_b : lo b = Y := by simp [b,lo]
@[simp] theorem lo_c : lo c = W := by simp [c,lo]
@[simp] theorem lo_d : lo d = Z := by simp [d,lo]
@[simp] theorem lo_zero : lo 0 = 0 := by simp [lo]
@[simp] theorem lo_add (x y : Four) : lo (x+y) = lo x + lo y := by
  simp [lo,add_smul]
  abel
@[simp] theorem lo_neg (x : Four) : lo (-x) = -lo x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lo_add,neg_add_cancel,lo_zero]
@[simp] theorem lo_smul (r : ℚ) (x : Four) : lo (r • x) = (r:ℝ) • lo x := by
  simp [lo,smul_add,smul_smul]

@[simp] theorem mid_zero : mid 0 = 0 := by simp [mid,up]
@[simp] theorem mid_first (x : Four) : mid (first x) = up (lo x) := by simp [mid,first]
@[simp] theorem mid_fifth : mid fifth = axis Space := by simp [mid,fifth,up]
@[simp] theorem mid_add (x y : Five) : mid (x+y) = mid x + mid y := by
  simp [mid,up_add,add_smul]
  abel
@[simp] theorem mid_smul (r : ℚ) (x : Five) : mid (r • x) = (r:ℝ) • mid x := by
  apply LinearMap.ext
  intro y
  simp [mid,up,smul_add,smul_smul,mul_assoc]

@[simp] theorem hi_last (x : Five) : hi (last x) = up (mid x) := by simp [hi,last]
@[simp] theorem hi_lift (x : Four) : hi (lift x) = test (lo x) := by simp [lift,test]
@[simp] theorem hi_sixth : hi sixth = axis (Space × ℝ) := by simp [hi,sixth,up]
@[simp] theorem hi_add (x y : Six) : hi (x+y) = hi x + hi y := by
  simp [hi,up_add,add_smul]
  abel
@[simp] theorem hi_smul (r : ℚ) (x : Six) : hi (r • x) = (r:ℝ) • hi x := by
  apply LinearMap.ext
  intro y
  simp [hi,up,smul_add,smul_smul,mul_assoc]

theorem rational_real (x : Six) : real x ∈ pts :=
  ⟨⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩

theorem from_real {x : Large} (r : x ∈ pts) : ∃ v : Six, real v = x := by
  rcases x with ⟨⟨⟨x,y,w,z⟩,s⟩,t⟩
  rcases r with ⟨⟨⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨w,rfl⟩,⟨z,rfl⟩⟩,⟨s,rfl⟩⟩,⟨t,rfl⟩⟩
  exact ⟨(((x,y,w,z),s),t),rfl⟩

end

def dot (x y : Six) : ℚ :=
  x.1.1.1*y.1.1.1 + x.1.1.2.1*y.1.1.2.1 + x.1.1.2.2.1*y.1.1.2.2.1 +
  x.1.1.2.2.2*y.1.1.2.2.2 + x.1.2*y.1.2 + x.2*y.2

noncomputable section
theorem hi_real (x y : Six) : hi x (real y) = dot x y := by
  unfold dot
  push_cast
  rfl

theorem rational_hi (v : Six) : form (hi v) := by
  intro x h
  obtain ⟨y,rfl⟩ := from_real h
  exact ⟨_,(hi_real v y).symm⟩

def Has (S : TestSet) (l : List Six) := ∀ v ∈ l, hi v ∈ S
variable {S : TestSet}

@[simp] theorem has_app {l r : List Six} : Has S (l ++ r) ↔ Has S l ∧ Has S r := by
  simp [Has,or_imp,forall_and]

@[simp] theorem has_one {v : Six} : Has S [v] ↔ hi v ∈ S := by simp [Has]

theorem has_pencil {u v : Six} (p : Has S (pencil u v)) (i : I) :
    Pen.row (hi u) (hi v) i ∈ S := by
  have t := p _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  by_cases g : i = 0
  · simpa only [Pen.row,g,if_true] using t
  simpa [Pen.row,g] using t

end
end Stencil
#print axioms Stencil.has_pencil

/-! # An explicit finite family forcing addition, including dependent pairs -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

def couple (x y : Five) : List Six :=
  pencil (last x) sixth ++ pencil (last y) sixth ++ pencil (last (x+y)) sixth ++
  pencil (last x + sixth) (last y) ++ pencil (last y + sixth) (last x) ++
  pencil (last x) (last y)

def splice (x y : Four) : List Six :=
  couple (first x) (first y + fifth) ++ couple (first y) fifth ++
    couple (first (x+y)) fifth

noncomputable section
variable {S : TestSet}

theorem couple_ok {x y : Five} (p : Has S (couple x y)) (hk : Pair (mid x) (mid y)) :
    Addition S (mid x) (mid y) := by
  simp only [couple,has_app] at p
  rcases p with ⟨⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩
  have a1 := has_pencil p1
  have b1 := has_pencil p2
  have a2 := has_pencil p3
  have a3 := has_pencil p4
  have b3 := has_pencil p5
  have c1 := has_pencil p6
  simp only [hi_add,hi_last,hi_sixth,mid_add] at a1 b1 a2 a3 b3 c1
  intro E _ _ _ dev pr
  obtain ⟨r,s,e⟩ := dev.add_shape hk.lift pr c1 (dev.image_pos hk.left)
    (dev.image_pos hk.symm.left)
    (show Parallel (dev.image (mid x+mid y)) (dev.f (up (mid x) + up (mid y))) from
      dev.image_pos hk.plus)
  have hx := dev.compare_left hk pr a1 a2 a3 e
  have hy := dev.compare_left hk.symm pr b1 (by rw [add_comm]; exact a2) b3
    (show dev.image (mid y+mid x) = s • dev.image (mid y) + r • dev.image (mid x) by
      rw [add_comm (mid y) _,e,add_comm])
  simpa [hx,hy] using e

theorem splice_ok {x y : Four} (p : Has S (splice x y)) :
    Addition S (up (lo x)) (up (lo y)) := by
  simp only [splice,has_app] at p
  rcases p with ⟨⟨p1,p2⟩,p3⟩
  by_cases gh : lo x = 0
  · rw [gh]
    intro E _ _ _ dev pr
    change dev.image (0+up (lo y)) = dev.image 0 + dev.image (up (lo y))
    simp
  by_cases gk : lo y = 0
  · rw [gk]
    intro E _ _ _ dev pr
    change dev.image (up (lo x)+0) = dev.image (up (lo x)) + dev.image 0
    simp
  have comp : Pair (up (lo x)) (up (lo y) + axis Space) := by
    intro r s
    obtain ⟨u,hx⟩ := probe gh r
    exact ⟨(u,s-lo y u),hx,by simp⟩
  have j := couple_ok p1
  have k := couple_ok p2
  have l := couple_ok p3
  simp only [mid_first,mid_add,mid_fifth,lo_add] at j k l
  have rest : Addition S (up (lo x+lo y)) (axis Space) := by
    by_cases g : lo x+lo y = 0
    · rw [g]
      intro E _ _ _ dev pr
      change dev.image (0+axis Space) = dev.image 0 + dev.image (axis Space)
      simp
    exact l (pair_axis g)
  intro E _ _ _ dev pr
  have v := j comp E dev pr
  rw [k (pair_axis gk) E dev pr,← add_assoc,← up_add,rest E dev pr,up_add,← add_assoc] at v
  exact add_right_cancel v

theorem cal_add {x y : Four} (h : Cal S (lo x)) (k : Cal S (lo y))
    (g : Has S (splice x y)) (l : hi (lift (x+y)) ∈ S) :
    Cal S (lo x + lo y) := by
  refine ⟨by simpa only [hi_lift,lo_add] using l,?_⟩
  intro E _ _ _ dev pr v
  have t : dev.read (lo x+lo y) = dev.read (lo x) + dev.read (lo y) := splice_ok g E dev pr
  rw [t,LinearMap.add_apply,h.2 E dev pr,k.2 E dev pr]
  rfl

theorem cal_neg {x : Four} (h : Cal S (lo x)) (g : Has S (splice (-x) x))
    (l : hi (lift (-x)) ∈ S) : Cal S (-lo x) := by
  refine ⟨by simpa only [hi_lift,lo_neg] using l,?_⟩
  intro E _ _ _ dev pr v
  have s := splice_ok g
  rw [lo_neg] at s
  have t : dev.read (-lo x+lo x) = dev.read (-lo x) + dev.read (lo x) := s E dev pr
  rw [neg_add_cancel,Device.read_zero] at t
  rw [eq_neg_of_add_eq_zero_left t.symm,LinearMap.neg_apply,h.2 E dev pr]
  rfl

end
end Stencil
#print axioms Stencil.splice_ok
#print axioms Stencil.cal_neg

/-! # Calibration certificates with binary scaling

A kit records a rational coordinate and sufficient tests. Doubling
reuses the certificate of the half and adds one new addition test.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

structure Kit where
  value : Four
  tests : List Six

namespace Kit
def unit (v : Four) : Kit := ⟨v,[lift v]⟩
def sum (u v : Kit) : Kit :=
  ⟨u.value+v.value,u.tests ++ v.tests ++ splice u.value v.value ++ [lift (u.value+v.value)]⟩
def double (u : Kit) : Kit :=
  ⟨u.value+u.value,u.tests ++ splice u.value u.value ++ [lift (u.value+u.value)]⟩
def opp (u : Kit) : Kit :=
  ⟨-u.value,u.tests ++ splice (-u.value) u.value ++ [lift (-u.value)]⟩
def diff (u v : Kit) := u.sum v.opp

def times (u : Kit) : ℕ → Kit
  | 0 => unit 0
  | n+1 =>
    let x := (times u ((n+1)/2)).double
    if (n+1)%2 = 0 then x else x.sum u
termination_by n => n
decreasing_by omega

noncomputable section
variable {u v : Kit} {x y : Coord}

def Shows (u : Kit) (x : Coord) :=
  lo u.value = x ∧ ∀ {S : TestSet}, Has S u.tests → Cal S x

theorem start {r : Four} (l : lo r = x)
    (k : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (dev : Instrument F) (p : F), dev.read x p = x (project dev p)) : (unit r).Shows x := by
  refine ⟨l,fun {S} t => ⟨?_,fun F _ _ _ dev _ => k F dev⟩⟩
  simpa only [unit,has_one,hi_lift,l] using t

theorem zero_ok : (unit 0).Shows 0 := start lo_zero fun _ _ _ _ _ _ => by simp
theorem x_ok : (unit a).Shows Pen.X := start lo_a fun _ _ _ _ _ _ => rfl
theorem y_ok : (unit b).Shows Y := start lo_b fun _ _ _ _ _ _ => rfl
theorem w_ok : (unit c).Shows W := start lo_c fun _ _ _ _ _ _ => rfl
theorem z_ok : (unit d).Shows Z := start lo_d fun _ _ _ _ _ _ => rfl

theorem Shows.sum (p : u.Shows x) (q : v.Shows y) : (u.sum v).Shows (x+y) := by
  refine ⟨by simp only [Kit.sum,lo_add,p.1,q.1],fun {S} t => ?_⟩
  simp only [Kit.sum,has_app,has_one] at t
  obtain ⟨⟨⟨i,j⟩,k⟩,l⟩ := t
  rw [← p.1,← q.1]
  exact cal_add (by rw [p.1]; exact p.2 i) (by rw [q.1]; exact q.2 j) k l

theorem Shows.double (p : u.Shows x) : u.double.Shows (x+x) := by
  refine ⟨by simp only [Kit.double,lo_add,p.1],fun {S} t => ?_⟩
  simp only [Kit.double,has_app,has_one] at t
  obtain ⟨⟨i,k⟩,l⟩ := t
  rw [← p.1]
  have h : Cal S (lo u.value) := p.1.symm ▸ p.2 i
  exact cal_add h h k l

theorem Shows.opp (p : u.Shows x) : u.opp.Shows (-x) := by
  refine ⟨by simp only [Kit.opp,lo_neg,p.1],fun {S} t => ?_⟩
  simp only [Kit.opp,has_app,has_one] at t
  obtain ⟨⟨i,k⟩,l⟩ := t
  rw [← p.1]
  exact cal_neg (by rw [p.1]; exact p.2 i) k l

theorem Shows.diff (p : u.Shows x) (q : v.Shows y) : (u.diff v).Shows (x-y) := by
  rw [sub_eq_add_neg]
  exact p.sum q.opp

theorem Shows.times (p : u.Shows x) (n : ℕ) : (u.times n).Shows ((n:ℝ) • x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [Kit.times,Nat.cast_zero,zero_smul] using zero_ok
    | succ n =>
      have r := (ih ((n+1)/2) (by omega)).double
      rw [Kit.times]
      split
      · have e : (((n+1)/2:ℕ):ℝ) + (((n+1)/2:ℕ):ℝ) = ((n+1:ℕ):ℝ) := by
          exact_mod_cast (show (n+1)/2+(n+1)/2 = n+1 by omega)
        rw [← add_smul,e] at r
        exact r
      have e : (((n+1)/2:ℕ):ℝ) + (((n+1)/2:ℕ):ℝ) + 1 = ((n+1:ℕ):ℝ) := by
        exact_mod_cast (show (n+1)/2+(n+1)/2+1 = n+1 by omega)
      have s := r.sum p
      rw [← add_smul,← one_smul ℝ x] at s
      simpa only [smul_smul,mul_one,← add_smul,e] using s

end
end Kit
end Stencil
#print axioms Stencil.Kit.Shows.times

/-! # The four shifted frames and the seven-point calibration -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open Kit
def frame (t s r q : Kit) :=
  t.tests ++ s.tests ++ r.tests ++ q.tests ++ pencil (lift r.value) (lift s.value)

def horizontal : Shift → Kit
  | .sx => (unit a).sum (unit d)
  | _ => unit a
def vertical : Shift → Kit
  | .sy => (unit b).sum (unit d)
  | _ => unit b
def weight : Shift → Kit
  | .sw => (unit c).sum (unit d)
  | _ => unit c
def height : Shift → Kit
  | .base => unit d
  | _ => (unit d).opp

def align (i : Shift) (m n : ℕ) :=
  frame (height i) (weight i) ((horizontal i).diff ((weight i).times m))
    ((vertical i).diff ((weight i).times n))

def shifts : List Shift := [.base,.sx,.sy,.sw]
def frames (m n : ℕ) := shifts.flatMap (fun i => align i m n)

def pins (x : Four) := [lift x] ++ splice x x
def link (x : Four) := pins x ++ pins (x+c) ++ splice x c
def seven := pins c ++ link a ++ link b ++ link d

noncomputable section
variable {S : TestSet}

theorem frame_ok {t s r q : Kit} {t' s' r' q' : Coord} (pt : t.Shows t') (ps : s.Shows s')
    (pr : r.Shows r') (pq : q.Shows q') (h : Has S (frame t s r q)) :
    Focused S t' s' r' q' := by
  simp only [frame,has_app] at h
  obtain ⟨⟨⟨⟨i,j⟩,k⟩,l⟩,g⟩ := h
  refine ⟨pt.2 i,ps.2 j,pr.2 k,pq.2 l,?_⟩
  simpa only [hi_lift,pr.1,ps.1] using has_pencil g

theorem align_ok {i : Shift} {m n : ℕ} (h : Has S (align i m n)) :
    Focused S i.tt i.ww (i.rr m) (i.qq n) := by
  have ht : (height i).Shows i.tt := by cases i <;> first | exact z_ok | exact z_ok.opp
  have hx : (horizontal i).Shows i.xx := by cases i <;> first | exact x_ok | exact x_ok.sum z_ok
  have hy : (vertical i).Shows i.yy := by cases i <;> first | exact y_ok | exact y_ok.sum z_ok
  have hw : (weight i).Shows i.ww := by cases i <;> first | exact w_ok | exact w_ok.sum z_ok
  exact frame_ok ht hw (hx.diff (hw.times m)) (hy.diff (hw.times n)) h

theorem has_flat {α : Type} {l : List α} {f : α → List Six} (t : Has S (l.flatMap f))
    {i : α} (h : i ∈ l) : Has S (f i) :=
  fun v hv => t v (List.mem_flatMap.mpr ⟨i,h,hv⟩)

theorem shifts_all (i : Shift) : i ∈ shifts := by cases i <;> simp [shifts]

theorem frames_ok {m n : ℕ} (h : Has S (frames m n)) : AllFocus S m n :=
  fun i => align_ok (i := i) (m := m) (n := n) (has_flat h (shifts_all i))

theorem pins_ok {x : Four} (h : Has S (pins x)) : Seven.Pins S (lo x) := by
  simp only [pins,has_app,has_one,hi_lift] at h
  exact ⟨h.1,splice_ok h.2⟩

theorem link_ok {x : Four} (h : Has S (link x)) : Seven.Link S (lo x) := by
  simp only [link,has_app] at h
  exact ⟨pins_ok h.1.1,by simpa only [lo_add,lo_c] using pins_ok h.1.2,
    by simpa only [lo_c] using splice_ok h.2⟩

theorem seven_ok (h : Has S seven) : Seven.Layout S := by
  unfold seven at h
  rw [has_app,has_app,has_app] at h
  exact ⟨by simpa only [lo_c] using pins_ok h.1.1.1,by simpa only [lo_a] using link_ok h.1.1.2,
    by simpa only [lo_b] using link_ok h.1.2,by simpa only [lo_d] using link_ok h.2⟩

end
end Stencil
#print axioms Stencil.seven_ok
#print axioms Stencil.frames_ok

/-! # A concrete finite list enforcing all board tests -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open Kit
def fixed :=
  (unit d).tests ++ ((unit a).diff (unit c)).tests ++ ((unit b).diff (unit c)).tests ++
  (unit c).tests ++ (((unit b).sum (unit c)).diff ((unit a).times 2)).tests ++
  ((unit d).diff (((unit a).times 2).sum (unit c))).tests ++ ((unit d).diff (unit c)).tests

def offset (x : Kit) (n : ℕ) := (unit d).diff ((x.times n).diff x)
def moves (n : ℕ) := (offset (unit a) n).tests ++ (offset (unit b) (n^2)).tests ++
  (offset (unit c) (n^2)).tests

def stencil (m n : ℕ) (l : List ℕ) :=
  frames m n ++ seven ++ fixed ++ l.flatMap moves

noncomputable section
variable {S : TestSet}

theorem offset_ok {x : Kit} {v : Coord} (p : x.Shows v) (n : ℕ) :
    (offset x n).Shows (Z-((n:ℝ)-1) • v) := by
  rw [sub_smul (n:ℝ) 1 v,one_smul]
  exact z_ok.diff ((p.times n).diff p)

theorem moves_ok {n : ℕ} (h : Has S (moves n)) :
    Cal S (Z-moveX n) ∧ Cal S (Z-moveY n) ∧ Cal S (Z-moveW n) := by
  simp only [moves,has_app] at h
  refine ⟨(offset_ok x_ok n).2 h.1.1,?_,?_⟩
  · simpa only [Nat.cast_pow,moveY] using (offset_ok y_ok (n^2)).2 h.1.2
  simpa only [Nat.cast_pow,moveW] using (offset_ok w_ok (n^2)).2 h.2

variable {J : Type} {k : J → ℕ} {l : List ℕ}

theorem fixed_ok (s : Size k) (p : AllFocus S s.m s.n) (g : Has S fixed)
    (u : ∀ j, Has S (moves (k j))) : Ready s S := by
  simp only [fixed,has_app] at g
  obtain ⟨⟨⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,g7⟩ := g
  refine ⟨?_,z_ok.2 g1,(x_ok.diff w_ok).2 g2,(y_ok.diff w_ok).2 g3,w_ok.2 g4,?_,?_,
    (z_ok.diff w_ok).2 g7,fun j => (moves_ok (u j)).1,fun j => (moves_ok (u j)).2.1,
    fun j => (moves_ok (u j)).2.2⟩
  · intro F _ _ _ dev pr br
    exact ⟨(anchorsQ p F dev pr br).choose⟩
  · simpa only [bound,Nat.cast_ofNat] using ((y_ok.sum w_ok).diff (x_ok.times 2)).2 g5
  simpa only [plus,Nat.cast_ofNat] using (z_ok.diff ((x_ok.times 2).sum w_ok)).2 g6

open scoped Classical
def tests (v : List Six) : TestSet := (v.map hi).toFinset

theorem has_tests (v : List Six) : Has (tests v) v := by
  intro t h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,h,rfl⟩)

theorem member {h : Dual Large} {v : List Six} :
    h ∈ tests v ↔ ∃ x ∈ v, hi x = h := by simp [tests]

theorem prepared (s : Size k) (width : s.d.e ∈ pts) (cover : ∀ j, k j ∈ l)
    {v : List Six} (h : Has (tests v) (stencil s.m s.n l)) : Prepared s (tests v) := by
  simp only [stencil,has_app] at h
  obtain ⟨⟨⟨f,g⟩,r⟩,u⟩ := h
  have a := frames_ok f
  refine ⟨width,?_,fixed_ok s a r (fun j => has_flat u (cover j)),a,seven_ok g⟩
  intro t ht
  obtain ⟨x,_,rfl⟩ := member.mp ht
  exact rational_hi x

end
end Stencil
#print axioms Stencil.prepared

