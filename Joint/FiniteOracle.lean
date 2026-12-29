import PathSpectrum

/-! # Observing an initial segment of a total oracle

All lists here begin at coordinate zero. A finite observation of a
total oracle is positive information about its graph.
-/
open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} {Y : ℕ → ℕ}

abbrev Seq := List ℕ
abbrev Bits := List Bool

def cut (f : ℕ → X) (n : ℕ) := List.ofFn fun i : Fin n => f i.val

def Along (Y : ℕ → ℕ) (u : Seq) := ∀ i < u.length, Y i = u.getD i 0

@[simp] theorem length_cut (f : ℕ → X) (n : ℕ) : (cut f n).length = n := by simp [cut]

theorem cut_get (f : ℕ → X) (a : X) {i n : ℕ} (h : i < n) :
    (cut f n).getD i a = f i := by
  simp [cut,List.getD_eq_getElem?_getD,h]

theorem cut_succ (f : ℕ → X) (n : ℕ) : cut f (n+1) = cut f n ++ [f n] := by
  rw [cut,cut,List.ofFn_succ',List.concat_eq_append]
  rfl

theorem take_cut (f : ℕ → X) {i n : ℕ} (h : i ≤ n) : (cut f n).take i = cut f i := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  intro j hj hk
  simp [cut]

theorem cut_along (Y : ℕ → ℕ) (n : ℕ) : Along Y (cut Y n) :=
  fun _ hi => (cut_get Y 0 (by simpa using hi)).symm

theorem Along.eq {u : Seq} (h : Along Y u) : u = cut Y u.length := by
  apply List.ext_getElem
  · simp
  intro j hj _
  have e := h j hj
  simpa [cut,List.getD_eq_getElem?_getD,hj] using e.symm

theorem prefix_get {u v : List X} (e : u <+: v) (x : X) {i : ℕ} (h : i < u.length) :
    u.getD i x = v.getD i x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (h.trans_le e.length_le),Option.getD_some]
  exact e.getElem h

theorem Along.prefix {u v : Seq} (h : Along Y v) (e : u <+: v) : Along Y u :=
  fun i hi => (h i (hi.trans_le e.length_le)).trans (prefix_get e 0 hi).symm

theorem Along.comparable {u v : Seq} (hu : Along Y u) (hv : Along Y v) (a : u.length ≤ v.length) :
    u <+: v := by
  apply List.prefix_iff_eq_take.mpr
  rw [hv.eq,take_cut Y a]
  exact hu.eq

theorem along_pos (Y : ℕ → ℕ) : Pos (supply Y) (Along Y) := by
  have a := Primrec.snd (α := Seq) (β := ℕ)
  have x := (Primrec.list_getD 0).comp (Primrec.fst (α := Seq)) a
  have r := Pos.fact (A := supply Y)
  apply (Pos.all_list (Primrec.list_range.comp Primrec.list_length)
    (r.pre (Primrec₂.natPair.comp a x))).congr
  intro u
  simp [Along,supply,eq_comm]

end FiniteOracle
end
#print axioms FiniteOracle.along_pos

open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

abbrev Request := ℕ × Bool × Seq
abbrev Machine := Nat.Partrec.Code

/-- A report may use any initial part of the available data. -/
def Says (c : Machine) (i : ℕ) (b : Bool) (u : Seq) : Prop :=
  ∃ j ∈ List.range (u.length+1),
    Code.evaln u.length c (packN (i,b,u.take j)) = some 0

theorem Says.extend {c : Machine} {i : ℕ} {b : Bool} {u v : Seq} (h : Says c i b u)
    (t : u <+: v) : Says c i b v := by
  obtain ⟨j,hj,r⟩ := h
  have a := Nat.le_of_lt_succ (List.mem_range.mp hj)
  refine ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le (a.trans t.length_le)),?_⟩
  have e : u.take j = v.take j := by
    exact (List.IsPrefix.take t j).eq_of_length (by simp [min_eq_left a,min_eq_left (a.trans t.length_le)])
  rw [e] at r
  exact Code.evaln_mono t.length_le r

theorem says_pr {C : X → Machine} {I : X → ℕ} {B : X → Bool} {U : X → Seq}
    (c : Primrec C) (i : Primrec I) (b : Primrec B) (u : Primrec U) :
    PrimrecPred fun x => Says (C x) (I x) (B x) (U x) := by
  unfold Says
  refine RatTest.bex (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp u))) ?_
  have p := Primrec.fst (α := X) (β := ℕ)
  have r := Primrec.encode.comp ((i.comp p).pair ((b.comp p).pair
    (Primrec.list_take.comp .snd (u.comp p))))
  exact Primrec.eq.comp (Code.primrec_evaln.comp
    (((Primrec.list_length.comp (u.comp p)).pair (c.comp p)).pair r)) (.const (some 0))

def Prints (Y : ℕ → ℕ) (c : Machine) (b : Bool) (i : ℕ) :=
  ∃ u, Along Y u ∧ Says c i b u

theorem prints_pos (Y : ℕ → ℕ) (c : Machine) (b : Bool) :
    Pos (supply Y) (Prints Y c b) :=
  ((along_pos Y).pre (Primrec.snd (α := ℕ))).and
    (Pos.prim (says_pr (.const c) .fst (.const b) .snd)) |>.ex

end FiniteOracle
end
#print axioms FiniteOracle.says_pr
#print axioms FiniteOracle.prints_pos

open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

def page (u : Seq) : Stage :=
  (u.length,((List.range u.length).map fun i => Nat.pair i (u.getD i 0)).reverse)

theorem page_pr : Primrec page := by
  have p := Primrec.list_length (α := ℕ)
  have i := Primrec.snd (α := Seq) (β := ℕ)
  exact p.pair (Primrec.list_reverse.comp (Primrec.list_map (Primrec.list_range.comp p)
    (Primrec₂.mk (Primrec₂.natPair.comp i ((Primrec.list_getD 0).comp .fst i)))))

theorem page_cut (Y : ℕ → ℕ) (n : ℕ) : page (cut Y n) = (n,initial Y n) := by
  have a : ((List.range n).map fun i => Nat.pair i ((cut Y n).getD i 0)) =
      ((List.range n).map fun i => Nat.pair i (Y i)) := by
    exact List.map_congr_left fun i h => by rw [cut_get Y 0 (List.mem_range.mp h)]
  rw [page,length_cut,a]
  suffices ((List.range n).map fun i => Nat.pair i (Y i)).reverse = initial Y n by rw [this]
  clear a
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ,List.map_append,List.reverse_append,ih]; rfl

theorem page_valid {u : Seq} (a : Along Y u) : Good (supply Y) (page u) := by
  rw [a.eq,page_cut]
  exact initial_valid _

def Faithful (c : Machine) (Y : ℕ → ℕ) (g : ℕ → Bool) :=
  ∀ i b, Prints Y c b i ↔ g i = b

theorem report_program {r : (ℕ × Bool) × Stage → Prop} (t : PrimrecPred r) :
    ∃ c : Machine, ∀ i b u, 0 ∈ c.eval (packN (i,b,u)) ↔ r ((i,b),page u) := by
  have a := parseN_pr (A := Request)
  have b := Primrec.snd.comp a
  have p := t.comp (((Primrec.fst.comp a).pair (Primrec.fst.comp b)).pair
    (page_pr.comp (Primrec.snd.comp b)))
  have v := show Partrec _ from p.computablePred.to_re
  have z : Computable₂ (fun _ : ℕ => fun _ : Unit => (0:ℕ)) := (Computable.const 0).to₂
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (v.map z))
  refine ⟨c,fun i b u => ?_⟩
  rw [h]
  simp [parse_pack,Part.mem_assert_iff]

end FiniteOracle
end
#print axioms FiniteOracle.report_program

open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

open RealizationDegrees

theorem faithful_iff (Y : ℕ → ℕ) (g : ℕ → Bool) :
    (∃ c, Faithful c Y g) ↔ Palette (supply Y) g := by
  constructor
  · rintro ⟨c,h⟩ b
    exact (prints_pos Y c b).congr fun i => h i b
  intro p
  obtain ⟨r,v,t⟩ := PathCodes.graph p
  obtain ⟨c,hc⟩ := report_program v
  refine ⟨c,fun i b => ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,j,_,q⟩
    have a := (hc i b (u.take j)).mp (Code.evaln_sound q)
    exact (t _).1 _ (page_valid (hu.prefix (List.take_prefix _ _))) a
  intro e
  obtain ⟨m,hm⟩ := ((fed Y).eventually ((t (i,b)).2 e)).exists
  have d : 0 ∈ c.eval (packN (i,b,cut Y m)) := (hc ..).mpr (by rwa [page_cut])
  obtain ⟨k,h⟩ := Code.evaln_complete.mp d
  refine ⟨cut Y (m+k),cut_along _ _,m,List.mem_range.mpr ?_,?_⟩
  · rw [length_cut]; omega
  · rw [take_cut Y (by omega : m ≤ m+k),length_cut]
    exact Code.evaln_mono (by omega : k ≤ m+k) h

theorem reports (Y : ℕ → ℕ) (g : ℕ → Bool) :
    (∃ c, Faithful c Y g) ↔ TuringReducible (fun n => (g n).toNat) Y :=
  (faithful_iff _ _).trans (NeuralCode.bool_palette Y g)

end FiniteOracle
end
#print axioms FiniteOracle.reports

