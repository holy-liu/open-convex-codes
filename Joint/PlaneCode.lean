import PlaneDecision
import OracleModels
import OracleThreshold

/-! # Exact finite presentations by open half-planes

The facet budget and the code are both inputs. Inequalities can be
redundant or inconsistent. Even a pattern attained only at a boundary
point must occur in the table.
-/
open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

def cell (k : ℕ) (w : Env) (i : ℕ) (x y : ℝ) : Prop :=
  ∀ j ∈ List.range k, w (packN (i,j,(0:ℕ))) * x +
    w (packN (i,j,(1:ℕ))) * y < w (packN (i,j,(2:ℕ)))

def patch (k : ℕ) (w : Env) (i : ℕ) : Set (Point 2) :=
  {z | cell k w i (z 0) (z 1)}

def rows (p : Instance) := ([] : List ℕ) :: p.2

def reads (k n : ℕ) (r : List ℕ) (w : Env) (x y : ℝ) :=
  ∀ i ∈ List.range n, i ∈ r ↔ cell k w i x y

def exactTable (k : ℕ) (p : Instance) (w : Env) :=
  (∀ r ∈ rows p, ∃ x y, reads k p.1 r w x y) ∧
    ∀ x y, ∃ r ∈ rows p, reads k p.1 r w x y

def TableModel (k : ℕ) (p : Instance) :=
  ∃ w : Env, Realizes p (fun i => patch k w i.val)

def Polyhedral (p : Instance) := ∃ k, TableModel k p

theorem geometry (k : ℕ) (w : Env) (i : ℕ) :
    IsOpen (patch k w i) ∧ Convex ℝ (patch k w i) := by
  let f := fun j : Fin k => fun z : Point 2 =>
    w (packN (i,j.val,(0:ℕ))) * z 0 + w (packN (i,j.val,(1:ℕ))) * z 1
  have e : patch k w i = ⋂ j : Fin k, {z | f j z < w (packN (i,j.val,(2:ℕ)))} := by
    ext z
    simp only [patch,Set.mem_ofPred_eq,cell,List.mem_range,Set.mem_iInter,f]
    exact ⟨fun h j => h _ j.isLt,fun h j hj => h ⟨j,hj⟩⟩
  rw [e]
  constructor
  · apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt _ continuous_const
    exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  apply convex_iInter
  intro j
  apply convex_halfSpace_lt
  constructor
  · intro x y
    simp only [f,PiLp.add_apply]
    ring
  intro c x
  simp only [f,PiLp.smul_apply,smul_eq_mul]
  ring

theorem exact_iff (k : ℕ) (p : Instance) (w : Env) :
    exactTable k p w ↔ Realizes p (fun i => patch k w i.val) := by
  let z := fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Point 2)
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => (geometry _ _ _).1,fun i => (geometry _ _ _).2,fun W => ?_⟩
    constructor
    · rintro ⟨r,t,rfl⟩
      obtain ⟨x,y,h⟩ := a r t
      exact ⟨z x y,fun i => h _ (List.mem_range.mpr i.isLt)⟩
    rintro ⟨u,t⟩
    obtain ⟨r,j,h⟩ := b (u 0) (u 1)
    exact ⟨r,j,Set.ext fun i => (h _ (List.mem_range.mpr i.isLt)).trans (t i).symm⟩
  rintro ⟨_,_,t⟩
  constructor
  · intro r u
    obtain ⟨v,h⟩ := (t _).mp ⟨r,u,rfl⟩
    exact ⟨v 0,v 1,fun i hi => h ⟨i,List.mem_range.mp hi⟩⟩
  intro x y
  obtain ⟨r,j,h⟩ := (t {i | cell k w i.val x y}).mpr ⟨z x y,fun i => Iff.rfl⟩
  exact ⟨r,j,fun i hi => Set.ext_iff.mp h ⟨i,List.mem_range.mp hi⟩⟩

end PlaneCode
end


open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

variable {A D Ω : Type} [Primcodable A] [Primcodable D]
variable {M : RingData D Ω}

theorem mem_pr {a : A → ℕ} {l : A → List ℕ} (u : Primrec a) (p : Primrec l) :
    PrimrecPred (fun z => a z ∈ l z) := by
  apply (RatTest.bex (p := fun z i => i = a z) p
    (Primrec.eq.comp .snd (u.comp .fst))).of_eq
  simp

theorem cells {K I : A → ℕ} {x y : A → Ω → ℝ} {w : Ω → Env}
    (v : ∀ {B : Type} [Primcodable B] {n : B → ℕ}, Primrec n →
      V M (fun a z => w z (n a)))
    (k : Primrec K) (i : Primrec I) (s : V M x) (t : V M y) :
    Q M (fun a z => cell (K a) (w z) (I a) (x a z) (y a z)) := by
  have c (n : ℕ) := v (Primrec.encode.comp ((i.comp .fst).pair
    ((Primrec.snd (α := A) (β := ℕ)).pair (.const n))))
  exact Q.allList (Primrec.list_range.comp k)
    (((c 0).mul (s.pre .fst)).add ((c 1).mul (t.pre .fst)) |>.lt (c 2))

abbrev both := ringData.up.up

theorem getVar {n : A → ℕ} (a : Primrec n) :
    V both (fun i z => z.1.1 (n i)) := by
  apply (V.name both (Primrec.list_cons.comp
    (Primrec.list_cons.comp (var_pr.comp a) (.const [])) (.const []))).congr
  rintro i ⟨⟨w,x⟩,y⟩
  simp [both]

theorem check_row {K N : A → ℕ} {R : A → List ℕ} (k : Primrec K) (n : Primrec N)
    (r : Primrec R) : Q both (fun a z => reads (K a) (N a) (R a) z.1.1 z.1.2 z.2) := by
  have c := Q.discrete both (mem_pr (Primrec.snd (α := A) (β := ℕ)) (r.comp .fst))
  have x : V both (fun _ : A × ℕ => fun z => z.1.2) :=
    (V.var both [ringData.variableX]).congr (by rintro _ ⟨⟨_,_⟩,_⟩; simp [both])
  have y : V both (fun _ : A × ℕ => fun z => z.2) :=
    (V.var both ringData.up.variableX).congr (by rintro _ ⟨⟨_,_⟩,_⟩; simp [both])
  have a := cells (w := fun z => z.1.1) (fun p => getVar p) (k.comp .fst) .snd x y
  apply (Q.allList (Primrec.list_range.comp n) ((c.imp a).and (a.imp c))).congr
  intro u z
  simp only [reads,iff_def]

theorem exact_test : Q ringData (fun a : ℕ × Instance => exactTable a.1 a.2) := by
  have f := Primrec.fst (α := ℕ × Instance) (β := List ℕ)
  have r := check_row (Primrec.fst.comp f) (Primrec.fst.comp (Primrec.snd.comp f)) .snd
  have l : Primrec (fun a : ℕ × Instance => rows a.2) :=
    Primrec.list_cons.comp (.const []) (Primrec.snd.comp .snd)
  have h := Q.allList l r.not.bindReal.bindReal.not
  have a := (Q.allList l r.not).not.bindReal.bindReal
  apply (h.and a).congr
  intro z w
  simp [exactTable]

theorem test_model : Q ringData (fun a : ℕ × Instance => fun w =>
    Realizes a.2 (fun i => patch a.1 w i.val)) :=
  exact_test.congr fun _ _ => exact_iff _ _ _

theorem bounded_pr : PrimrecPred (fun a : ℕ × Instance => TableModel a.1 a.2) :=
  decision test_model

end PlaneCode
end
#print axioms PlaneCode.geometry
#print axioms PlaneCode.exact_iff
#print axioms PlaneCode.bounded_pr

open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open SampleAccess PositiveInfo

theorem point_value (i : Fin 2) :
    V ringData (fun j : ℕ => fun _ => points 2 j i) := by
  have p := parseN_pr (A := Loc)
  have n := Primrec.fst.comp p
  have h := (Primrec.list_getD (0,0)).comp (Primrec.snd.comp p) (.const i.val)
  have v := (V.one ringData).div ((V.nat ringData n).add (V.one _))
  exact ((V.nat _ (Primrec.fst.comp h)).mul v).sub
    ((V.nat _ (Primrec.snd.comp h)).mul v)

theorem coefficient {A : Type} [Primcodable A] {n : A → ℕ} (p : Primrec n) :
    V ringData (fun a z => z (n a)) :=
  (V.name ringData (var_pr.comp p)).congr fun _ _ => var_ev _ _

theorem trace_pr (k i : ℕ) {w : Env} (h : Good w) :
    PrimrecPred (fun j => points 2 j ∈ patch k w i) := by
  have t := cells (w := id) (fun a => coefficient a) (.const k) (.const i)
    (point_value 0) (point_value 1)
  exact decide_at h t

variable {p : Instance} {k : ℕ}

theorem select_model (t : TableModel k p) :
    ∃ w, Realizes p (fun i => patch k w i.val) ∧ Good w ∧
      ∀ i, PrimrecPred (fun j => points 2 j ∈ patch k w i) := by
  obtain ⟨w,g,h⟩ := witness test_model (a := (k,p)) t
  exact ⟨w,h,g,fun i => trace_pr k i g⟩

theorem effective (t : Polyhedral p) : Effective 2 p := by
  obtain ⟨k,t⟩ := t
  obtain ⟨w,h,_,b⟩ := select_model t
  obtain ⟨c,e⟩ := make_program h.1 h.2.1 (fun i =>
    of_points (h.1 i) (b i.val).computablePred.to_re)
  refine ⟨c,?_⟩
  have a : (fun i : Fin p.1 => region c 2 i.val) =
      (fun i : Fin p.1 => patch k w i.val) := funext fun i => (e i).symm
  rw [a]
  exact h

theorem all_oracles (t : Polyhedral p) (Y : ℕ → ℕ) : WithOracle Y 2 p := by
  obtain ⟨c,h⟩ := effective t
  exact ⟨c.eval,(Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c,rfl⟩)).recursiveIn,h⟩

theorem ordinary (t : Polyhedral p) : Ordinary 2 p := by
  obtain ⟨_,_,h⟩ := t
  exact ⟨_,h⟩

end PlaneCode
end
#print axioms PlaneCode.select_model
#print axioms PlaneCode.effective
#print axioms PlaneCode.all_oracles
