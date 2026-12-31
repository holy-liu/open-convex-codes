import FiniteElim

/-! # A common presentation for finite lists of real variables

Only finitely many coordinates of an assignment occur in any certificate.
Keeping the coordinate type fixed allows primitive recursion on the
list of variables to be eliminated.
-/
open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

abbrev Mon := ℤ × List ℕ
abbrev Expr := List Mon
abbrev Env := ℕ → ℝ

def val (w : Env) (z : Mon) : ℝ := z.1 * (z.2.map w).prod
def eval (w : Env) (l : Expr) := (l.map (val w)).sum
def opposite (l : Expr) : Expr := l.map fun z => (-z.1,z.2)
def times (p q : Expr) : Expr :=
  p.flatMap fun z => q.map fun t => (z.1 * t.1,z.2 ++ t.2)

theorem opposite_eval (w : Env) (p : Expr) : eval w (opposite p) = -eval w p := by
  induction p with
  | nil => simp [opposite,eval]
  | cons z p ih =>
    change val w (-z.1,z.2) + eval w (opposite p) = -(val w z + eval w p)
    rw [ih]
    simp [val,add_comm]

theorem times_eval (w : Env) (p q : Expr) : eval w (times p q) = eval w p * eval w q := by
  induction p with
  | nil => simp [times,eval]
  | cons z p ih =>
    have v (t : Mon) : val w (z.1*t.1,z.2 ++ t.2) = val w z * val w t := by
      simp only [val,List.map_append,List.prod_append,Int.cast_mul]
      ring
    change eval w ((q.map fun t => (z.1*t.1,z.2 ++ t.2)) ++ times p q) =
      (val w z + eval w p) * eval w q
    rw [add_mul,← ih]
    simp only [eval,List.map_append,List.sum_append,List.map_map,Function.comp_def,v,
      List.sum_map_mul_left]

def ringData : RingData Expr Env where
  ev := eval
  z := []
  o := [(1,[])]
  add := List.append
  neg := opposite
  mul := times
  pa := Primrec.list_append
  pn := Primrec.list_map Primrec.id (Primrec₂.mk
    ((intNeg.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)))
  pm := by
    apply Primrec₂.mk
    apply Primrec.list_flatMap Primrec.fst
    apply Primrec₂.mk
    apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
    apply Primrec₂.mk
    have a := Primrec.snd.comp (Primrec.fst (α := (Expr × Expr) × Mon) (β := Mon))
    have b := Primrec.snd (α := (Expr × Expr) × Mon) (β := Mon)
    exact (intMul.comp (Primrec.fst.comp a) (Primrec.fst.comp b)).pair
      (Primrec.list_append.comp (Primrec.snd.comp a) (Primrec.snd.comp b))
  ez := by simp [eval]
  eo := by simp [eval,val]
  ea := by simp [eval]
  en := opposite_eval
  em := times_eval

def varX (n : ℕ) : Expr := [(1,[n])]

theorem var_pr : Primrec varX := Primrec.list_cons.comp
  ((Primrec.const 1).pair (Primrec.list_cons.comp .id (.const []))) (.const [])

@[simp] theorem var_ev (n : ℕ) (w : Env) : ringData.ev w (varX n) = w n := by
  simp [ringData,eval,val,varX]

end PlaneField
end


open RealDec
open scoped Classical
noncomputable section
namespace PlaneField

def Good (w : Env) := Primrec (fun p => sg (ringData.ev w p))

theorem good_start : Good (fun _ => 1) := by
  have b : Primrec (fun l : Expr => l.foldr (fun z t => z.1 + t) (0:ℤ)) :=
    Primrec.list_foldr (h := fun (_ : Expr) (z : Mon × ℤ) => z.1.1 + z.2) Primrec.id (.const (0:ℤ))
      (Primrec₂.mk (intAdd.comp (Primrec.fst.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)))
  apply (ground_sign.comp b).of_eq
  intro p
  change sg (↑(p.foldr (fun z t => z.1 + t) (0:ℤ))) = sg (eval (fun _ => 1) p)
  congr 1
  induction p with
  | nil => simp [eval]
  | cons z p ih =>
    rw [List.foldr_cons,Int.cast_add,ih]
    simp [eval,val]

def atIndex (i n : ℕ) :=
  if n = i then ringData.variableX else [varX n]

def power (i : ℕ) (l : List ℕ) :=
  l.foldr (fun n t => ringData.up.mul (atIndex i n) t) ringData.up.o

def put (i : ℕ) (p : Expr) :=
  p.foldr (fun z t => ringData.up.add
    (ringData.up.mul [[(z.1,[])]] (power i z.2)) t) ringData.up.z

theorem power_pr : Primrec₂ power := by
  have a : Primrec₂ atIndex := Primrec₂.mk (Primrec.ite (Primrec.eq.comp .snd .fst)
    (.const _) (Primrec.list_cons.comp (var_pr.comp .snd) (.const [])))
  apply Primrec₂.mk
  exact Primrec.list_foldr (h := fun (a : ℕ × List ℕ) (z : ℕ × List Expr) => ringData.up.mul (atIndex a.1 z.1) z.2)
    Primrec.snd (.const ringData.up.o) (Primrec₂.mk
    (ringData.up.pm.comp (a.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)))

theorem put_pr : Primrec₂ put := by
  have k : Primrec (fun n : ℤ => ([[ (n,[]) ]] : List Expr)) :=
    Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.id.pair (.const [])) (.const [])) (.const [])
  apply Primrec₂.mk
  exact Primrec.list_foldr (h := fun (a : ℕ × Expr) (z : Mon × List Expr) =>
    ringData.up.add (ringData.up.mul [[(z.1.1,[])]] (power a.1 z.1.2)) z.2)
    Primrec.snd (.const ringData.up.z) (Primrec₂.mk
    (ringData.up.pa.comp (ringData.up.pm.comp
      (k.comp (Primrec.fst.comp (Primrec.fst.comp .snd))) (power_pr.comp
        (Primrec.fst.comp .fst) (Primrec.snd.comp (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd)))

theorem put_ev (i : ℕ) (p : Expr) (w : Env) (x : ℝ) :
    ringData.up.ev (w,x) (put i p) = ringData.ev (Function.update w i x) p := by
  have a (n) : ringData.up.ev (w,x) (atIndex i n) = Function.update w i x n := by
    by_cases t : n = i <;> simp [atIndex,t]
  have b (l) : ringData.up.ev (w,x) (power i l) =
      (l.map (Function.update w i x)).prod := by
    induction l with
    | nil => exact ringData.up.eo _
    | cons n l ih =>
      change ringData.up.ev _ (ringData.up.mul (atIndex i n) (power i l)) = _
      rw [ringData.up.em,ih,a,List.map_cons,List.prod_cons]
  induction p with
  | nil => exact ringData.up.ez _
  | cons z p ih =>
    change ringData.up.ev (w,x) (ringData.up.add
      (ringData.up.mul [[(z.1,[])]] (power i z.2)) (put i p)) = _
    rw [ringData.up.ea,ringData.up.em,RingData.eval_old,b,ih]
    simp [ringData,eval,val]

end PlaneField
end
#print axioms PlaneField.good_start
#print axioms PlaneField.put_pr
#print axioms PlaneField.put_ev
