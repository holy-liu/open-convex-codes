import Tables
import Hierarchy


/-! # Primitive recursive rational expressions over changing finite inputs -/
namespace RatTest
open scoped Classical

abbrev Frac := ℕ × ℕ × ℕ
noncomputable def val (a : Frac) : ℝ := ((a.1:ℝ)-a.2.1)/(a.2.2+1)
def plus (a b : Frac) : Frac :=
  (a.1*(b.2.2+1)+b.1*(a.2.2+1),a.2.1*(b.2.2+1)+b.2.1*(a.2.2+1),
    a.2.2*b.2.2+a.2.2+b.2.2)
def times (a b : Frac) : Frac :=
  (a.1*b.1+a.2.1*b.2.1,a.1*b.2.1+a.2.1*b.1,a.2.2*b.2.2+a.2.2+b.2.2)
def opp (a : Frac) : Frac := (a.2.1,a.1,a.2.2)

theorem ev_add (a b : Frac) : val (plus a b) = val a + val b := by
  unfold val plus
  push_cast
  rw [show (a.2.2:ℝ)*b.2.2+a.2.2+b.2.2+1=(a.2.2+1)*(b.2.2+1:ℝ) by ring]
  field_simp
  ring

theorem ev_mul (a b : Frac) : val (times a b) = val a * val b := by
  unfold val times
  push_cast
  rw [show (a.2.2:ℝ)*b.2.2+a.2.2+b.2.2+1=(a.2.2+1)*(b.2.2+1:ℝ) by ring]
  field_simp
  ring

variable {A B : Type} [Primcodable A] [Primcodable B]

def RC (f : A → ℝ) := ∃ v : A → Frac, Primrec v ∧ ∀ x, val (v x) = f x

theorem RC.comp {f : B → ℝ} (h : RC f) {g : A → B} (u : Primrec g) :
    RC (fun x => f (g x)) := by
  obtain ⟨v,p,t⟩ := h
  exact ⟨_,p.comp u,fun x => t _⟩

theorem plus_pr : Primrec₂ plus := by
  have a := Primrec.fst (α := Frac) (β := Frac)
  have b := Primrec.snd (α := Frac) (β := Frac)
  have m := Primrec.snd.comp (Primrec.snd.comp a)
  have n := Primrec.snd.comp (Primrec.snd.comp b)
  have e := Primrec.nat_add
  have t := Primrec.nat_mul
  exact Primrec₂.mk ((e.comp (t.comp (Primrec.fst.comp a) (Primrec.succ.comp n))
    (t.comp (Primrec.fst.comp b) (Primrec.succ.comp m))).pair
    ((e.comp (t.comp (Primrec.fst.comp (Primrec.snd.comp a)) (Primrec.succ.comp n))
      (t.comp (Primrec.fst.comp (Primrec.snd.comp b)) (Primrec.succ.comp m))).pair
    (e.comp (e.comp (t.comp m n) m) n)))

variable {f g : A → ℝ}

theorem RC.add (h : RC f) (k : RC g) : RC (fun x => f x + g x) := by
  obtain ⟨u,a,s⟩ := h
  obtain ⟨v,b,t⟩ := k
  exact ⟨_,plus_pr.comp a b,fun x => by simp only [ev_add,s,t]⟩

theorem RC.sub (h : RC f) (k : RC g) : RC (fun x => f x - g x) := by
  rw [show (fun x => f x - g x) = (fun x => f x + -g x) from funext fun _ => sub_eq_add_neg ..]
  apply h.add
  obtain ⟨v,b,t⟩ := k
  exact ⟨fun x => opp (v x),(Primrec.fst.comp (Primrec.snd.comp b)).pair
    ((Primrec.fst.comp b).pair (Primrec.snd.comp (Primrec.snd.comp b))),
    fun x => by dsimp only; rw [← t]; simp [val,opp,← neg_div]⟩

theorem RC.mul (h : RC f) (k : RC g) : RC (fun x => f x * g x) := by
  obtain ⟨u,a,s⟩ := h
  obtain ⟨v,b,t⟩ := k
  have x := Primrec.fst.comp a
  have y := Primrec.fst.comp (Primrec.snd.comp a)
  have i := Primrec.fst.comp b
  have j := Primrec.fst.comp (Primrec.snd.comp b)
  have m := Primrec.snd.comp (Primrec.snd.comp a)
  have n := Primrec.snd.comp (Primrec.snd.comp b)
  have e := Primrec.nat_add
  have z := Primrec.nat_mul
  exact ⟨fun w => times (u w) (v w),
    (e.comp (z.comp x i) (z.comp y j)).pair
      ((e.comp (z.comp x j) (z.comp y i)).pair (e.comp (e.comp (z.comp m n) m) n)),
    fun w => by simp only [ev_mul,s,t]⟩

theorem RC.le (h : RC f) (k : RC g) : PrimrecPred (fun x => f x ≤ g x) := by
  obtain ⟨v,p,t⟩ := k.sub h
  apply (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.snd.comp p)) (Primrec.fst.comp p)).of_eq
  intro x
  dsimp only at t
  rw [← sub_nonneg (a := g x) (b := f x),← t,val,le_div_iff₀ (by positivity),zero_mul,sub_nonneg]
  exact Nat.cast_le.symm

theorem RC.lt (h : RC f) (k : RC g) : PrimrecPred (fun x => f x < g x) :=
  (k.le h).not.of_eq fun _ => not_le

theorem RC.ite {P : A → Prop} [DecidablePred P] (d : PrimrecPred P) (h : RC f) (k : RC g) :
    RC (fun x => if P x then f x else g x) := by
  obtain ⟨u,a,s⟩ := h
  obtain ⟨v,b,t⟩ := k
  refine ⟨_,Primrec.ite d a b,?_⟩
  intro x
  split <;> simp_all

theorem RC.min (h : RC f) (k : RC g) : RC (fun x => Min.min (f x) (g x)) := by
  simp_rw [min_def]
  exact RC.ite (h.le k) h k

theorem RC.abs (h : RC f) : RC (fun x => |f x|) := by
  have z : RC (fun _ : A => (0:ℝ)) := ⟨_,Primrec.const (0,0,0),by simp [val]⟩
  have t := RC.ite (z.le h) h (z.sub h)
  have e : (fun x => |f x|) = (fun x => if 0 ≤ f x then f x else 0 - f x) := by
    funext x
    split
    · exact abs_of_nonneg (by assumption)
    · rw [zero_sub,abs_of_neg (by linarith)]
  rw [e]; exact t

theorem RC.sq (h : RC f) : RC (fun x => (f x)^2) := by simpa [pow_two] using h.mul h

theorem rcCast {a : A → ℕ} (h : Primrec a) : RC (fun x => (a x:ℝ)) :=
  ⟨_,h.pair (Primrec.const (0,0)),by simp [val]⟩

theorem rcInv {a : A → ℕ} (h : Primrec a) : RC (fun x => (1:ℝ)/(a x+1)) :=
  ⟨_,(Primrec.const 1).pair ((Primrec.const 0).pair h),by simp [val]⟩

theorem rcZero : RC (fun _ : A => (0:ℝ)) := by simpa using rcCast (A := A) (Primrec.const 0)
theorem rcOne : RC (fun _ : A => (1:ℝ)) := by simpa using rcCast (A := A) (Primrec.const 1)
theorem rcTwo : RC (fun _ : A => (2:ℝ)) := by simpa using rcCast (A := A) (Primrec.const 2)

theorem sumRange {a : A → ℕ} (m : Primrec a) {F : A → ℕ → ℝ}
    (h : RC (fun x : A × ℕ => F x.1 x.2)) :
    RC (fun x => ∑ j ∈ Finset.range (a x), F x j) := by
  obtain ⟨u,p,t⟩ := h
  have start : Primrec (fun x : A => ((0,0,0):Frac)) := Primrec.const _
  let step := fun (x : A) (z : ℕ × Frac) => plus (u (x,z.1)) z.2
  have g : Primrec₂ step := Primrec₂.mk (plus_pr.comp
    (p.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd))
  refine ⟨_,Primrec.nat_rec' m start g,?_⟩
  intro x
  dsimp only
  generalize a x = n
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change val (plus (u (x,n)) _) = _
    rw [ev_add,t,ih,add_comm]

end RatTest
namespace RatTest
open scoped Classical
variable {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]

def tuples (l : List B) : ℕ → List (List B)
  | 0 => [[]]
  | n+1 => (tuples l n).flatMap fun t => l.map (fun x => x::t)

omit [Primcodable B] in
theorem tuples_iff {l : List B} {n : ℕ} {v : List B} :
    v ∈ tuples l n ↔ v.length = n ∧ ∀ x ∈ v, x ∈ l := by
  induction n generalizing v with
  | zero => simp [tuples]; aesop
  | succ n ih =>
    cases v with
    | nil => simp [tuples]
    | cons a v => simp [tuples,ih]; tauto

theorem tuples_pr {l : A → List B} {n : A → ℕ} (a : Primrec l) (b : Primrec n) :
    Primrec fun x => tuples (l x) (n x) := by
  let h := fun (x : A) (z : ℕ × List (List B)) => z.2.flatMap fun t => (l x).map fun c => c::t
  have hh : Primrec₂ h := by
    have p := Primrec.fst (α := A) (β := ℕ × List (List B))
    exact Primrec₂.mk (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec₂.mk (Primrec.list_map (a.comp (p.comp Primrec.fst)) (Primrec₂.mk
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))))
  apply (Primrec.nat_rec' b (Primrec.const [[]]) hh).of_eq
  intro x
  generalize n x = k
  induction k with
  | zero => rfl
  | succ _ ih => simp only [tuples,h,ih]

def cross (s : List A) (t : List B) : List (A × B) :=
  s.flatMap fun x => t.map (fun y => (x,y))

omit [Primcodable A] [Primcodable B] in
theorem cross_mem {s : List A} {t : List B} {a : A} {b : B} :
    (a,b) ∈ cross s t ↔ a ∈ s ∧ b ∈ t := by simp [cross]

theorem cross_pr {s : D → List A} {t : D → List B} (hs : Primrec s) (ht : Primrec t) :
    Primrec fun x => cross (s x) (t x) :=
  Primrec.list_flatMap hs (Primrec₂.mk (Primrec.list_map (ht.comp Primrec.fst)
    (Primrec₂.mk ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))

theorem ball {s : D → List A} {p : D → A → Prop} (a : Primrec s)
    (b : PrimrecPred (fun z : D × A => p z.1 z.2)) : PrimrecPred (fun x => ∀ i ∈ s x, p x i) := by
  have h : PrimrecRel (fun (i : A) (x : D) => p x i) :=
    b.comp (Primrec.snd.pair Primrec.fst)
  exact h.forall_mem_list.comp a Primrec.id

theorem bex {s : D → List A} {p : D → A → Prop} (a : Primrec s)
    (b : PrimrecPred (fun z : D × A => p z.1 z.2)) : PrimrecPred (fun x => ∃ i ∈ s x, p x i) := by
  have h : PrimrecRel (fun (i : A) (x : D) => p x i) :=
    b.comp (Primrec.snd.pair Primrec.fst)
  exact h.exists_mem_list.comp a Primrec.id

theorem imp {p q : D → Prop} (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred (fun x => p x → q x) := (h.not.or g).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem iffP {p q : D → Prop} (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred (fun x => p x ↔ q x) := ((imp h g).and (imp g h)).of_eq fun _ => iff_iff_implies_and_implies.symm

theorem memNat {a : D → ℕ} {l : D → List ℕ} (ha : Primrec a) (hl : Primrec l) :
    PrimrecPred (fun x => a x ∈ l x) :=
  (Primrec.eq.exists_mem_list.comp hl ha).of_eq (by simp)

abbrev Vertex := List (ℕ × ℕ)
abbrev Address := ℕ × Vertex
abbrev Words := List (List ℕ)

def sites (d R n : ℕ) : List Vertex :=
  let s := List.range ((R+n)*(n+1)+1)
  tuples (cross s s) d

def keys (l d R n : ℕ) : List Address := cross (List.range l) (sites d R n)

noncomputable def scaleQ (n b : ℕ) : ℝ := (b:ℝ) * (1 / ((n:ℝ)+1))

noncomputable def axisQ (n : ℕ) (v : Vertex) (i : ℕ) :=
  scaleQ n (v.getD i (0,0)).1 - scaleQ n (v.getD i (0,0)).2

noncomputable def read (n : ℕ) (s : List Address) (t : List ℕ) (i : ℕ) (x : Vertex) :=
  scaleQ n (t.getD (@List.idxOf Address instBEqOfDecidableEq (i,x) s) 0)

noncomputable def sqDist (d n : ℕ) (x y : Vertex) : ℝ :=
  ∑ j ∈ Finset.range d, (axisQ n x j - axisQ n y j)^2
noncomputable def sqMix (d n : ℕ) (x y z : Vertex) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, (axisQ n z j - (a * axisQ n x j + (1-a)*axisQ n y j))^2

def fits (t q : ℝ) := t ≤ 0 ∨ t^2 ≤ q
noncomputable def err (d n : ℕ) : ℝ := ((d:ℝ)+1)*(1/((n:ℝ)+1))

theorem sites_pr {d R n : A → ℕ} (a : Primrec d) (b : Primrec R) (c : Primrec n) :
    Primrec (fun x => sites (d x) (R x) (n x)) := by
  have s := Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp b c) (Primrec.succ.comp c)))
  exact tuples_pr (cross_pr s s) a

theorem scaleQ_pr {n b : A → ℕ} (a : Primrec n) (c : Primrec b) :
    RC (fun x => scaleQ (n x) (b x)) := (rcCast c).mul (rcInv a)

theorem axisQ_pr {n i : A → ℕ} {v : A → Vertex} (a : Primrec n) (b : Primrec v) (c : Primrec i) :
    RC (fun x => axisQ (n x) (v x) (i x)) := by
  have get := (Primrec.list_getD (0,0)).comp b c
  exact (scaleQ_pr a (Primrec.fst.comp get)).sub (scaleQ_pr a (Primrec.snd.comp get))

theorem read_pr {n i : A → ℕ} {v : A → Vertex} {s : A → List Address} {t : A → List ℕ}
    (a : Primrec n) (b : Primrec s) (c : Primrec t) (g : Primrec i) (j : Primrec v) :
    RC (fun x => read (n x) (s x) (t x) (i x) (v x)) :=
  scaleQ_pr a ((Primrec.list_getD 0).comp c (Primrec.list_idxOf.comp (g.pair j) b))

theorem sqDist_pr {d n : A → ℕ} {v w : A → Vertex} (a : Primrec d) (b : Primrec n)
    (c : Primrec v) (g : Primrec w) : RC (fun x => sqDist (d x) (n x) (v x) (w x)) :=
  sumRange a (F := fun x j => (axisQ (n x) (v x) j - axisQ (n x) (w x) j)^2)
    (((axisQ_pr (b.comp Primrec.fst) (c.comp Primrec.fst) Primrec.snd).sub
      (axisQ_pr (b.comp Primrec.fst) (g.comp Primrec.fst) Primrec.snd)).sq)

theorem sqMix_pr {d n : A → ℕ} {v w u : A → Vertex} {t : A → ℝ} (a : Primrec d) (b : Primrec n)
    (c : Primrec v) (g : Primrec w) (k : Primrec u) (r : RC t) :
    RC (fun x => sqMix (d x) (n x) (v x) (w x) (u x) (t x)) := by
  have z := Primrec.fst (α := A) (β := ℕ)
  have q := r.comp z
  exact sumRange a (F := fun x j => (axisQ (n x) (u x) j -
      (t x * axisQ (n x) (v x) j + (1-t x)*axisQ (n x) (w x) j))^2)
    (((axisQ_pr (b.comp z) (k.comp z) Primrec.snd).sub
      ((q.mul (axisQ_pr (b.comp z) (c.comp z) Primrec.snd)).add
        ((rcOne.sub q).mul (axisQ_pr (b.comp z) (g.comp z) Primrec.snd)))).sq)

end RatTest

namespace RatTest
open scoped Classical

def equivalent (l : ℕ) (a b : List ℕ) :=
  ∀ i ∈ List.range l, (i ∈ a ↔ i ∈ b)
def found (l : ℕ) (L : Words) (w : List ℕ) :=
  ∃ a ∈ ([]::L), equivalent l a w

def Smooth (l d R n : ℕ) (v : ℕ → Vertex → ℝ) :=
  ∀ i ∈ List.range l, ∀ x ∈ sites d R n, ∀ y ∈ sites d R n,
    (sqDist d n x y ≤ 0 → v i x ≤ v i y) ∧
    fits (|v i x - v i y| - 2 * err d n) (sqDist d n x y)

def Shape (l d R n : ℕ) (v : ℕ → Vertex → ℝ) :=
  ∀ i ∈ List.range l, ∀ x ∈ sites d R n, ∀ y ∈ sites d R n, ∀ z ∈ sites d R n,
    ∀ j ∈ List.range (n+2), fits (min (v i x) (v i y) - v i z - 2*err d n)
      (sqMix d n x y z (scaleQ n j))

def Present (l d R M n : ℕ) (L : Words) (v : ℕ → Vertex → ℝ) :=
  ∀ w ∈ ([]::L), ∃ x ∈ sites d R n, sqDist d n x [] ≤ (R:ℝ)^2 ∧
    ∀ i ∈ List.range l,
      (i ∈ w → (1:ℝ)/(M+1) ≤ v i x + 2*err d n) ∧ (i ∉ w → v i x ≤ 2*err d n)

def Absent (l d R K n : ℕ) (L : Words) (v : ℕ → Vertex → ℝ) :=
  ∀ w ∈ (List.range l).sublists', ¬ found l L w →
    ∀ x ∈ sites d R n, sqDist d n x [] ≤ ((R:ℝ)+1)^2 →
      ∀ j ∈ List.range (n+2), 0 < scaleQ n j →
        (∀ i ∈ List.range l, i ∈ w → scaleQ n j + err d n < v i x) →
          ∃ i ∈ List.range l, i ∉ w ∧ scaleQ n j ≤ ((K:ℝ)+1) * (v i x + err d n)

def Matrix (l d R M K n : ℕ) (L : Words) :=
  ∃ t ∈ tuples (List.range (n+2)) (keys l d R n).length,
    let v := read n (keys l d R n) t
    Smooth l d R n v ∧ Shape l d R n v ∧ Present l d R M n L v ∧ Absent l d R K n L v

variable {A : Type} [Primcodable A] {l d R M K n : A → ℕ} {t : A → List ℕ} {L : A → Words}

theorem fits_pr {p q : A → ℝ} (h : RC p) (g : RC q) :
    PrimrecPred (fun x => fits (p x) (q x)) := (h.le rcZero).or (h.sq.le g)

theorem err_pr (h : Primrec d) (g : Primrec n) :
    RC (fun x => err (d x) (n x)) := ((rcCast h).add rcOne).mul (rcInv g)

theorem keys_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n) :
    Primrec (fun x => keys (l x) (d x) (R x) (n x)) :=
  cross_pr (Primrec.list_range.comp a) (sites_pr b c g)

theorem subs {D : Type} [Primcodable D] : Primrec (List.sublists' : List D → List (List D)) := by
  let step := fun (_ : List D) (w : D × List (List D)) => w.2 ++ w.2.map (List.cons w.1)
  have pr : Primrec₂ step := by
    apply Primrec₂.mk
    have sec := Primrec.snd (α := List D) (β := D × List (List D))
    exact Primrec.list_append.comp (Primrec.snd.comp sec) (Primrec.list_map
      (g := fun x l => x.2.1 :: l) (Primrec.snd.comp sec)
      (Primrec₂.mk (Primrec.list_cons.comp ((Primrec.fst.comp sec).comp Primrec.fst) Primrec.snd)))
  apply (Primrec.list_foldr Primrec.id (Primrec.const [[]]) pr).of_eq
  intro L
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq,List.foldr_cons,step,List.sublists'_cons] at *
    rw [ih]

theorem twice (h : Primrec n) : Primrec (fun x => n x + 2) := Primrec.succ.comp (Primrec.succ.comp h)

theorem takeF {B D : Type} [Primcodable B] [Primcodable D] {g : A → D} (q : Primrec g) :
    Primrec (fun x : A × B => g x.1) := q.comp Primrec.fst

theorem listP {D : Type} [Primcodable D] {x : A → List D} (h : Primrec x) :
    Primrec (fun a => (x a).length) := Primrec.list_length.comp h

theorem rangeP (h : Primrec n) : Primrec (fun a => List.range (n a)) := Primrec.list_range.comp h
theorem subP (h : Primrec n) : Primrec (fun a => (List.range (n a)).sublists') := subs.comp (rangeP h)
theorem consP (h : Primrec L) : Primrec (fun a => []::L a) := Primrec.list_cons.comp (Primrec.const []) h

theorem smooth_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n)
    (j : Primrec t) :
    PrimrecPred (fun x => Smooth (l x) (d x) (R x) (n x)
      (read (n x) (keys (l x) (d x) (R x) (n x)) (t x))) := by
  have site := sites_pr b c g
  unfold Smooth
  refine ball (rangeP a) ?_
  refine ball (takeF site) ?_
  refine ball (takeF (takeF site)) ?_
  have p := Primrec.fst (α := (A × ℕ) × Vertex) (β := Vertex)
  have f := Primrec.fst.comp (Primrec.fst.comp p)
  have i := Primrec.snd.comp (Primrec.fst.comp p)
  have x := Primrec.snd.comp p
  have y := Primrec.snd (α := (A × ℕ) × Vertex) (β := Vertex)
  have valP := fun {z} (hz : Primrec z) => read_pr (g.comp f) ((keys_pr a b c g).comp f) (j.comp f) i hz
  have dis := sqDist_pr (b.comp f) (g.comp f) x y
  exact (imp (dis.le rcZero) ((valP x).le (valP y))).and
    (fits_pr (((valP x).sub (valP y)).abs.sub (rcTwo.mul ((err_pr b g).comp f))) dis)
theorem shape_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n)
    (j : Primrec t) :
    PrimrecPred (fun x => Shape (l x) (d x) (R x) (n x)
      (read (n x) (keys (l x) (d x) (R x) (n x)) (t x))) := by
  have site := sites_pr b c g
  unfold Shape
  refine ball (rangeP a) ?_
  refine ball (takeF site) ?_
  refine ball (takeF (takeF site)) ?_
  refine ball (takeF (takeF (takeF site))) ?_
  refine ball (takeF (takeF (takeF (takeF (rangeP (twice g)))))) ?_
  have p := Primrec.fst (α := (((A × ℕ) × Vertex) × Vertex) × Vertex) (β := ℕ)
  have s := Primrec.snd (α := (((A × ℕ) × Vertex) × Vertex) × Vertex) (β := ℕ)
  have z := Primrec.snd.comp p
  have y := Primrec.snd.comp (Primrec.fst.comp p)
  have q := Primrec.fst.comp (Primrec.fst.comp p)
  have x := Primrec.snd.comp q
  have f := Primrec.fst.comp (Primrec.fst.comp q)
  have i := Primrec.snd.comp (Primrec.fst.comp q)
  have valP := fun {z} (hz : Primrec z) => read_pr (g.comp f) ((keys_pr a b c g).comp f) (j.comp f) i hz
  exact fits_pr ((((valP x).min (valP y)).sub (valP z)).sub (rcTwo.mul ((err_pr b g).comp f)))
    (sqMix_pr (b.comp f) (g.comp f) x y z (scaleQ_pr (g.comp f) s))

theorem pres_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n)
    (j : Primrec t) (m : Primrec M) (w : Primrec L) :
    PrimrecPred (fun x => Present (l x) (d x) (R x) (M x) (n x) (L x)
      (read (n x) (keys (l x) (d x) (R x) (n x)) (t x))) := by
  unfold Present
  refine ball (consP w) ?_
  refine bex (takeF (sites_pr b c g)) ?_
  refine PrimrecPred.and ((sqDist_pr (takeF (takeF b)) (takeF (takeF g)) Primrec.snd
    (Primrec.const [])).le (rcCast (takeF (takeF c))).sq) ?_
  refine ball (takeF (takeF (rangeP a))) ?_
  have p := Primrec.fst (α := (A × List ℕ) × Vertex) (β := ℕ)
  have i := Primrec.snd (α := (A × List ℕ) × Vertex) (β := ℕ)
  have f := Primrec.fst.comp (Primrec.fst.comp p)
  have h := memNat i (Primrec.snd.comp (Primrec.fst.comp p))
  have v := read_pr (g.comp f) ((keys_pr a b c g).comp f) (j.comp f) i (Primrec.snd.comp p)
  have e := rcTwo.mul ((err_pr b g).comp f)
  exact (imp h ((rcInv (m.comp f)).le (v.add e))).and (imp h.not (v.le e))

theorem found_pr (a : Primrec l) (w : Primrec L) (h : Primrec t) :
    PrimrecPred (fun x => found (l x) (L x) (t x)) := by
  unfold found equivalent
  refine bex (consP w) ?_
  refine ball (takeF (rangeP a)) ?_
  exact iffP (memNat Primrec.snd (takeF Primrec.snd)) (memNat Primrec.snd (takeF (takeF h)))

theorem abs_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n)
    (j : Primrec t) (k : Primrec K) (w : Primrec L) :
    PrimrecPred (fun x => Absent (l x) (d x) (R x) (K x) (n x) (L x)
      (read (n x) (keys (l x) (d x) (R x) (n x)) (t x))) := by
  unfold Absent
  refine ball (subP a) ?_
  refine imp (found_pr (takeF a) (takeF w) Primrec.snd).not ?_
  refine ball (takeF (sites_pr b c g)) ?_
  refine imp ((sqDist_pr (takeF (takeF b)) (takeF (takeF g)) Primrec.snd
    (Primrec.const [])).le ((rcCast (takeF (takeF c))).add rcOne).sq) ?_
  refine ball (takeF (takeF (rangeP (twice g)))) ?_
  refine imp (rcZero.lt (scaleQ_pr (takeF (takeF (takeF g))) Primrec.snd)) ?_
  have p := Primrec.fst (α := ((A × List ℕ) × Vertex) × ℕ) (β := ℕ)
  have i := Primrec.snd (α := ((A × List ℕ) × Vertex) × ℕ) (β := ℕ)
  have s := Primrec.fst.comp p
  have f := Primrec.fst.comp (Primrec.fst.comp s)
  have h := memNat i (Primrec.snd.comp (Primrec.fst.comp s))
  have v := read_pr (g.comp f) ((keys_pr a b c g).comp f) (j.comp f) i (Primrec.snd.comp s)
  have e := (err_pr b g).comp f
  have q := scaleQ_pr (g.comp f) (Primrec.snd.comp p)
  have u := takeF (B := ℕ) (takeF (B := Vertex) (takeF (B := List ℕ) (rangeP a)))
  refine imp (ball u ?_) (bex u ?_)
  · exact imp h ((q.add e).lt v)
  exact h.not.and (q.le (((rcCast (k.comp f)).add rcOne).mul (v.add e)))

theorem matrix_pr (a : Primrec l) (b : Primrec d) (c : Primrec R) (g : Primrec n)
    (m : Primrec M) (k : Primrec K) (w : Primrec L) :
    PrimrecPred (fun x => Matrix (l x) (d x) (R x) (M x) (K x) (n x) (L x)) := by
  unfold Matrix
  refine bex (tuples_pr (rangeP (twice g)) (listP (keys_pr a b c g))) ?_
  exact (smooth_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd).and
    ((shape_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd).and
     ((pres_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd (takeF m) (takeF w)).and
      (abs_pr (takeF a) (takeF b) (takeF c) (takeF g) Primrec.snd (takeF k) (takeF w))))

#print axioms matrix_pr
end RatTest

namespace RatTest
open QuantCover QuantCover.Lattice Set
open scoped Classical
noncomputable section

variable {l d R M K n : ℕ} {L : Words} {x y z : Vertex}

def point (d n : ℕ) (x : Vertex) : Space d :=
  WithLp.toLp 2 fun i => axisQ n x i.val

theorem pt0 (d n : ℕ) : point d n [] = 0 := by
  ext i
  simp [point,axisQ,scaleQ,List.getD_eq_getElem?_getD]

theorem sqD (d n : ℕ) (x y : Vertex) :
    sqDist d n x y = dist (point d n x) (point d n y)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,sqDist,Finset.sum_range]
  simp [point,Real.norm_eq_abs]

theorem sqM (d n : ℕ) (x y z : Vertex) (a : ℝ) :
    sqMix d n x y z a =
      dist (point d n z) (a • point d n x + (1-a) • point d n y)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,sqMix,Finset.sum_range]
  simp [point,Real.norm_eq_abs]

theorem fits_sq (t u : ℝ) (hu : 0 ≤ u) : fits t (u^2) ↔ t ≤ u := by
  unfold fits
  constructor
  · rintro (h|h)
    · exact h.trans hu
    exact le_of_sq_le_sq h hu
  intro h
  rcases le_total t 0 with v|v
  · exact Or.inl v
  exact Or.inr (pow_le_pow_left₀ v h _)

theorem err_eq (d R n : ℕ) : err d n = (mesh d R).ε n := by
  change err d n = eps d n
  rw [err,eps,size,mul_one_div]

theorem grid_pt {p : Space d} : p ∈ (mesh d R).grid n ↔
    ∃ x ∈ sites d R n, point d n x = p := by
  change p ∈ grid d R n ↔ _
  rw [grid,Finset.mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    let v := fun i : Fin d => ((u i).1.val,(u i).2.val)
    refine ⟨List.ofFn v,tuples_iff.mpr ⟨List.length_ofFn,?_⟩,?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact cross_mem.mpr ⟨List.mem_range.mpr (u i).1.isLt,List.mem_range.mpr (u i).2.isLt⟩
    ext i
    simp [point,axisQ,v,scaleQ,pt,size,div_eq_mul_inv]
  rintro ⟨x,h,rfl⟩
  obtain ⟨len,mem⟩ := tuples_iff.mp h
  have bd (i : Fin d) : (x.getD i.val (0,0)).1 < bound R n+1 ∧
      (x.getD i.val (0,0)).2 < bound R n+1 := by
    rw [List.getD_eq_getElem _ _ (show i.val < x.length by rw [len]; exact i.isLt)]
    have t := mem _ (List.getElem_mem (l := x) (n := i.val) (by rw [len]; exact i.isLt))
    obtain ⟨a,b⟩ := cross_mem.mp t
    exact ⟨List.mem_range.mp a,List.mem_range.mp b⟩
  refine ⟨fun i => (⟨_,(bd i).1⟩,⟨_,(bd i).2⟩),Finset.mem_univ _,?_⟩
  ext i
  simp [point,axisQ,pt,size,scaleQ,div_eq_mul_inv]

theorem grid_val {p : ℝ} : p ∈ (mesh d R).unit n ↔
    ∃ j ∈ List.range (n+2), scaleQ n j = p := by
  change p ∈ Lattice.unit n ↔ _
  simp [Lattice.unit,scaleQ,size,div_eq_mul_inv]

def word (l : ℕ) (w : List ℕ) : Set (Fin l) := {i | i.val ∈ w}
def code (l : ℕ) (L : Words) : Set (Set (Fin l)) := {w | ∃ a ∈ ([]::L), word l a = w}

theorem listed_iff (w : List ℕ) : found l L w ↔ word l w ∈ code l L := by
  have same (a : List ℕ) : equivalent l a w ↔ word l a = word l w := by
    constructor
    · intro h
      exact Set.ext fun i => h i.val (List.mem_range.mpr i.isLt)
    intro h i hi
    let j : Fin l := ⟨i,List.mem_range.mp hi⟩
    change j ∈ word l a ↔ j ∈ word l w
    rw [h]
  simp [found,same,code]

theorem repr_word (w : Set (Fin l)) :
    ∃ b ∈ (List.range l).sublists', word l b = w := by
  let b := (List.range l).filter (fun j => decide (∃ i ∈ w, i.val = j))
  refine ⟨b,List.mem_sublists'.mpr List.filter_sublist,?_⟩
  ext i
  simp [b,word,Fin.ext_iff.symm]


theorem read_map (s : List Address) (f : Address → ℕ) (n i : ℕ) (x : Vertex)
    (m : (i,x) ∈ s) :
    read n s (s.map f) i x = scaleQ n (f (i,x)) := by
  let _ : BEq Address := instBEqOfDecidableEq
  have h : s.idxOf (i,x) < s.length := List.idxOf_lt_length_iff.mpr m
  have t : s.idxOf (i,x) < (s.map f).length := by simpa using h
  unfold read
  rw [List.getD_eq_getElem _ _ t,List.getElem_map,List.getElem_idxOf h]

theorem read_finite {t : List ℕ} (m : t ∈ tuples (List.range (n+2)) (keys l d R n).length)
    (i : Fin l) {x} (hx : x ∈ sites d R n) :
    read n (keys l d R n) t i.val x ∈ (mesh d R).unit n := by
  let _ : BEq Address := instBEqOfDecidableEq
  obtain ⟨len,u⟩ := tuples_iff.mp m
  have mem : (i.val,x) ∈ keys l d R n := cross_mem.mpr ⟨List.mem_range.mpr i.isLt,hx⟩
  have h : (keys l d R n).idxOf (i.val,x) < t.length := by
    rw [len]
    exact List.idxOf_lt_length_iff.mpr mem
  unfold read
  rw [List.getD_eq_getElem _ _ h]
  exact grid_val.mpr ⟨_,u _ (List.getElem_mem h),rfl⟩

theorem encode_table {v : Fin l → Space d → ℝ}
    (h : ∀ i, ∀ x ∈ (mesh d R).grid n, v i x ∈ (mesh d R).unit n) :
    ∃ t ∈ tuples (List.range (n+2)) (keys l d R n).length,
      ∀ i : Fin l, ∀ x ∈ sites d R n,
        read n (keys l d R n) t i.val x = v i (point d n x) := by
  have p (a : Address) : ∃ j ∈ List.range (n+2), ∀ i : Fin l, ∀ x ∈ sites d R n,
      (i.val,x) = a → scaleQ n j = v i (point d n x) := by
    rcases a with ⟨b,y⟩
    by_cases g : b < l ∧ y ∈ sites d R n
    · obtain ⟨j,hj,w⟩ := grid_val.mp (h ⟨b,g.1⟩ _ (grid_pt.mpr ⟨y,g.2,rfl⟩))
      refine ⟨j,hj,?_⟩
      rintro ⟨_,_⟩ x _ e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact w
    refine ⟨0,List.mem_range.mpr (by omega),?_⟩
    intro i x hx e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (g ⟨i.isLt,hx⟩).elim
  choose f u v' using p
  refine ⟨(keys l d R n).map f,tuples_iff.mpr ⟨List.length_map f,?_⟩,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact u b
  intro i x hx
  rw [read_map (keys l d R n) f n i.val x (cross_mem.mpr ⟨List.mem_range.mpr i.isLt,hx⟩)]
  exact v' _ i x hx rfl

theorem decode_table {v : ℕ → Vertex → ℝ} (s : Smooth l d R n v) :
    ∃ u : Fin l → Space d → ℝ, ∀ i : Fin l, ∀ x ∈ sites d R n,
      v i.val x = u i (point d n x) := by
  have p (z : Space d) : ∃ x, z ∈ (mesh d R).grid n → x ∈ sites d R n ∧ point d n x = z := by
    by_cases h : z ∈ (mesh d R).grid n
    · obtain ⟨x,hx,e⟩ := grid_pt.mp h
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    exact ⟨[],fun a => (h a).elim⟩
  choose f a using p
  refine ⟨fun i z => v i.val (f z),?_⟩
  intro i x hx
  obtain ⟨m,e⟩ := a _ (grid_pt.mpr ⟨x,hx,rfl⟩)
  exact le_antisymm
    ((s _ (List.mem_range.mpr i.isLt) _ hx _ m).1 (by simp [sqD,e]))
    ((s _ (List.mem_range.mpr i.isLt) _ m _ hx).1 (by simp [sqD,e]))

end
end RatTest

namespace RatTest
open QuantCover QuantCover.Lattice Set
open scoped Classical

variable {l d R M K n : ℕ} {L : Words} {x y z : Vertex}
variable {v : ℕ → Vertex → ℝ} {u : Fin l → Space d → ℝ}

theorem smallPoint (x : Vertex) :
    sqDist d n x [] ≤ (R:ℝ)^2 ↔ ‖point d n x‖ ≤ (R:ℝ) := by
  rw [sqD,pt0,dist_zero_right,sq_le_sq₀ (norm_nonneg _) (by positivity)]

theorem largePoint (x : Vertex) :
    sqDist d n x [] ≤ ((R:ℝ)+1)^2 ↔ ‖point d n x‖ ≤ (R:ℝ)+1 := by
  rw [sqD,pt0,dist_zero_right,sq_le_sq₀ (norm_nonneg _) (by positivity)]

theorem encode_conditions
    (g : ∀ i : Fin l, ∀ x ∈ sites d R n, v i.val x = u i (point d n x))
    (h : Stage (mesh d R) (code l L) (M+1) (K+1) n u) :
    Smooth l d R n v ∧ Shape l d R n v ∧ Present l d R M n L v ∧ Absent l d R K n L v := by
  have p {x} (m : x ∈ sites d R n) : point d n x ∈ (mesh d R).grid n :=
    grid_pt.mpr ⟨x,m,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi x hx y hy
    let j : Fin l := ⟨i,List.mem_range.mp hi⟩
    rw [g j x hx,g j y hy,sqD,fits_sq _ _ dist_nonneg,err_eq d R]
    constructor
    · intro z
      have e : point d n x = point d n y := dist_eq_zero.mp (by nlinarith)
      rw [e]
    rw [← Real.dist_eq,sub_le_iff_le_add]
    exact h.lip j _ (p hx) _ (p hy)
  · intro i hi x hx y hy z hz a ha
    let j : Fin l := ⟨i,List.mem_range.mp hi⟩
    rw [g j x hx,g j y hy,g j z hz,sqM,fits_sq _ _ dist_nonneg,err_eq d R]
    have t := h.shape j _ (p hx) _ (p hy) _ (p hz) _ (grid_val.mpr ⟨a,ha,rfl⟩)
    linarith
  · intro w hw
    obtain ⟨p,hp,le,yes,no⟩ := h.present (word l w) ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := grid_pt.mp hp
    refine ⟨x,hx,(smallPoint _).mpr le,?_⟩
    intro i hi
    let j : Fin l := ⟨i,List.mem_range.mp hi⟩
    rw [g j x hx,err_eq d R]
    constructor
    · intro m
      simpa only [Nat.cast_add,Nat.cast_one] using yes j m
    exact fun m => no j m
  intro w _ hw x hx size a ha ht hit
  have m := h.absent (word l w) (fun u => hw ((listed_iff _).mpr u))
    _ (p hx) ((largePoint x).mp size) _ (grid_val.mpr ⟨a,ha,rfl⟩) ht
  obtain ⟨j,hj,t⟩ := m (fun j hj => by
    have e := hit _ (List.mem_range.mpr j.isLt) hj
    rwa [g j x hx,err_eq d R] at e)
  refine ⟨j.val,List.mem_range.mpr j.isLt,hj,?_⟩
  rw [g j x hx,err_eq d R]
  simpa only [Nat.cast_add,Nat.cast_one] using t

theorem decode_conditions
    (g : ∀ i : Fin l, ∀ x ∈ sites d R n, v i.val x = u i (point d n x))
    (h : ∀ i : Fin l, ∀ x ∈ sites d R n, v i.val x ∈ (mesh d R).unit n)
    (a : Smooth l d R n v) (b : Shape l d R n v)
    (c : Present l d R M n L v) (e : Absent l d R K n L v) :
    Stage (mesh d R) (code l L) (M+1) (K+1) n u := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨x,hx,rfl⟩ := grid_pt.mp hp
    rw [← g i _ hx]
    exact h _ _ hx
  · intro i p hp q hq
    obtain ⟨x,hx,rfl⟩ := grid_pt.mp hp
    obtain ⟨y,hy,rfl⟩ := grid_pt.mp hq
    have t := (a _ (List.mem_range.mpr i.isLt) _ hx _ hy).2
    rwa [g i x hx,g i y hy,sqD,fits_sq _ _ dist_nonneg,err_eq d R,
      ← Real.dist_eq,sub_le_iff_le_add] at t
  · intro i p hp q hq s hs t ht
    obtain ⟨x,hx,rfl⟩ := grid_pt.mp hp
    obtain ⟨y,hy,rfl⟩ := grid_pt.mp hq
    obtain ⟨z,hz,rfl⟩ := grid_pt.mp hs
    obtain ⟨j,hj,rfl⟩ := grid_val.mp ht
    have f := b _ (List.mem_range.mpr i.isLt) _ hx _ hy _ hz _ hj
    rw [g i x hx,g i y hy,g i z hz,sqM,fits_sq _ _ dist_nonneg,err_eq d R] at f
    linarith
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx,size,u⟩ := c w hw
    refine ⟨_,grid_pt.mpr ⟨x,hx,rfl⟩,(smallPoint _).mp size,?_,?_⟩
    · intro i hi
      have t := (u _ (List.mem_range.mpr i.isLt)).1 hi
      rw [g i x hx,err_eq d R] at t
      simpa only [Nat.cast_add,Nat.cast_one] using t
    intro i hi
    have t := (u _ (List.mem_range.mpr i.isLt)).2 hi
    rwa [g i x hx,err_eq d R] at t
  intro w hw p hp size t ht pos hit
  obtain ⟨b,hb,rfl⟩ := repr_word w
  obtain ⟨x,hx,rfl⟩ := grid_pt.mp hp
  obtain ⟨j,hj,rfl⟩ := grid_val.mp ht
  have z := e _ hb (fun v => hw ((listed_iff _).mp v)) _ hx ((largePoint _).mpr size) _ hj pos
  obtain ⟨i,hi,miss,u⟩ := z (fun i hi m => by
    let l' : Fin l := ⟨i,List.mem_range.mp hi⟩
    rw [g l' x hx,err_eq d R]
    exact hit l' m)
  let l' : Fin l := ⟨i,List.mem_range.mp hi⟩
  refine ⟨l',miss,?_⟩
  rw [g l' x hx,err_eq d R] at u
  simpa only [Nat.cast_add,Nat.cast_one] using u

theorem matrix_iff : Matrix l d R M K n L ↔ Feasible (mesh d R) (code l L) (M+1) (K+1) n := by
  constructor
  · rintro ⟨t,h,a,b,c,e⟩
    obtain ⟨v,g⟩ := decode_table a
    exact ⟨v,decode_conditions g (fun i _ hx => read_finite h i hx) a b c e⟩
  rintro ⟨v,h⟩
  obtain ⟨t,m,g⟩ := encode_table h.finite
  exact ⟨t,m,encode_conditions g h⟩

#print axioms matrix_iff
end RatTest

/-! # The upper bound on exactly the inputs of the decision problem -/
namespace RatTest
open GridCode.Board OMA.S_neural_code_convexity_decidable QuantCover QuantCover.Lattice
open scoped Classical

theorem as_sets (d l : ℕ) (L : Words) : fixed d (l,L) ↔ ExactOpen (Space d) (code l L) := by
  have same (w : Set (Fin l)) (σ : Finset (Fin l)) (g : ∀ i, i ∈ w ↔ i ∈ σ) :
      w ∈ code l L ↔ σ ∈ codeOf l L := by
    rw [of_lists]
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a,h,Finset.ext fun i => (g i).symm.trans mem_decode.symm⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨a,h,Set.ext fun i => mem_decode.symm.trans (g i).symm⟩
  constructor
  · rintro ⟨U,⟨op,eq⟩,cv⟩
    refine ⟨U,op,cv,?_⟩
    intro w
    let σ := Finset.univ.filter fun i => i ∈ w
    have g (i : Fin l) : i ∈ w ↔ i ∈ σ := by simp [σ]
    rw [same w σ g,eq]
    constructor
    · rintro ⟨x,p⟩
      exact ⟨x,Set.ext fun i => (p i).trans (g i).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨x,g⟩
  rintro ⟨U,op,cv,eq⟩
  refine ⟨U,⟨op,?_⟩,cv⟩
  intro σ
  change σ ∈ codeOf l L ↔ _
  rw [← same (↑σ) σ (fun i => Iff.rfl),eq]
  constructor
  · rintro ⟨x,g⟩
    exact ⟨x,fun i => Set.ext_iff.mp g i⟩
  rintro ⟨x,g⟩
  exact ⟨x,Set.ext g⟩

theorem matrices (d : ℕ) (p : Input) : fixed d p ↔
    ∃ R M K : ℕ, ∀ n : ℕ, Matrix p.1 d R M K n p.2 := by
  rcases p with ⟨l,L⟩
  have emp : ∅ ∈ code l L := ⟨[],List.mem_cons_self ..,by ext; simp [word]⟩
  rw [as_sets,tests d _ emp]
  constructor
  · rintro ⟨R,M,K,a,b,h⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    exact ⟨R,m,k,fun n => matrix_iff.mpr (h n)⟩
  rintro ⟨R,M,K,g⟩
  exact ⟨R,M+1,K+1,Nat.succ_pos _,Nat.succ_pos _,fun n => matrix_iff.mp (g n)⟩

def LevelTwo (Q : Input → Prop) : Prop :=
  ∃ P : (Input × ℕ) × ℕ → Prop, ComputablePred P ∧
    ∀ x, Q x ↔ ∃ u, ∀ v, P ((x,u),v)

def DComplete (Q : Input → Prop) : Prop := LevelTwo Q ∧ DHard Q

abbrev Args := (Input × ℕ) × ℕ

def run (d : ℕ) (p : Input) (u v : ℕ) :=
  Matrix p.1 d u.unpair.1 u.unpair.2.unpair.1 u.unpair.2.unpair.2 v p.2

theorem run_pr {d u : Args → ℕ} (a : Primrec d) (b : Primrec u) :
    PrimrecPred (fun x : Args => run (d x) x.1.1 (u x) x.2) := by
  have p := Primrec.fst (α := Input × ℕ) (β := ℕ)
  have s := Primrec.fst.comp p
  have c := Primrec.unpair.comp b
  have t := Primrec.unpair.comp (Primrec.snd.comp c)
  exact matrix_pr (Primrec.fst.comp s) a (Primrec.fst.comp c) Primrec.snd
    (Primrec.fst.comp t) (Primrec.snd.comp t) (Primrec.snd.comp s)

theorem as_run (d : ℕ) (x : Input) : fixed d x ↔ ∃ u : ℕ, ∀ v, run d x u v := by
  rw [matrices]
  constructor
  · rintro ⟨R,M,K,h⟩
    exact ⟨Nat.pair R (Nat.pair M K),by simpa [run] using h⟩
  rintro ⟨u,h⟩
  exact ⟨_,_,_,h⟩

theorem upper_fixed (d : ℕ) : LevelTwo (fixed d) := by
  have t := run_pr (Primrec.const d) (Primrec.snd.comp Primrec.fst)
  exact ⟨_,computablePred_iff_computable_decide.mpr (t.decide.to_comp),as_run d⟩

theorem upper_unrestricted : LevelTwo target := by
  have q := Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst (α := Input × ℕ) (β := ℕ)))
  have t := run_pr (Primrec.fst.comp q) (Primrec.snd.comp q)
  refine ⟨_,computablePred_iff_computable_decide.mpr (t.decide.to_comp),?_⟩
  intro x
  change (∃ d, fixed d x) ↔ ∃ z : ℕ, ∀ v, run z.unpair.1 x z.unpair.2 v
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨u,b⟩ := (as_run d x).mp h
    exact ⟨Nat.pair d u,by simpa using b⟩
  rintro ⟨z,h⟩
  exact ⟨_,(as_run _ x).mpr ⟨_,h⟩⟩

end RatTest

namespace OMA.S_neural_code_convexity_decidable
open GridCode.Board RatTest

theorem fixed_sigma_two_complete {d : ℕ} (hd : 3 ≤ d) : DComplete (fixed d) :=
  ⟨upper_fixed _,fixed_sigma_two_hard hd⟩

theorem three_sigma_two_complete : DComplete (fixed 3) :=
  fixed_sigma_two_complete (by decide)

theorem unrestricted_sigma_two_complete : DComplete target :=
  ⟨upper_unrestricted,unrestricted_sigma_two_hard⟩

#print axioms RatTest.upper_fixed
#print axioms RatTest.upper_unrestricted
#print axioms fixed_sigma_two_complete
#print axioms three_sigma_two_complete
#print axioms unrestricted_sigma_two_complete
end OMA.S_neural_code_convexity_decidable



