import PartialGraph

/-! # Coding traces of oracle primitive recursion -/
open ConvexRecognition RealDec
open scoped Classical
noncomputable section
namespace OracleLevel
variable {α : Type} [Primcodable α] {f h : ℕ →. ℕ}

def step (f h : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) (fun i r => r >>= fun b => h (Nat.pair a (Nat.pair i b)))

def atS (s i : ℕ) : ℕ := (parseN s : List ℕ).getD i 0

theorem atS_pr : Primrec₂ atS :=
  (getD_pr 0).comp (parseN_pr.comp Primrec.fst) Primrec.snd |>.to₂

theorem seq_code (g : ℕ → ℕ) (n : ℕ) : ∃ s, ∀ i ≤ n, atS s i = g i := by
  let l := List.ofFn (fun j : Fin (n+1) => g j)
  refine ⟨packN l,fun i hi => ?_⟩
  have e : i < l.length := by simpa [l] using Nat.lt_succ_of_le hi
  rw [atS,parse_pack,List.getD_eq_getElem _ _ e]
  exact List.getElem_ofFn e

def value (w : Part ℕ) := if h : w.Dom then w.get h else 0

theorem value_eq {w : Part ℕ} {b : ℕ} (p : b ∈ w) : value w = b := by
  rw [Part.eq_some_iff.mpr p]
  simp [value,Part.some]

theorem trace_iff (a n b : ℕ) :
    b ∈ step f h a n ↔ ∃ s,
      atS s n = b ∧ atS s 0 ∈ f a ∧
        ∀ i < n, atS s (i+1) ∈ h (Nat.pair a (Nat.pair i (atS s i))) := by
  have next (i v : ℕ) : v ∈ step f h a (i+1) ↔
      ∃ z ∈ step f h a i, v ∈ h (Nat.pair a (Nat.pair i z)) :=
    Part.mem_bind_iff (f := step f h a i) (g := fun z => h (Nat.pair a (Nat.pair i z))) (b := v)
  constructor
  · intro hb
    obtain ⟨s,e⟩ := seq_code (fun i => value (step f h a i)) n
    have m (i) (hi : i ≤ n) : atS s i ∈ step f h a i := by
      suffices ∃ z, z ∈ step f h a i by
        obtain ⟨z,hz⟩ := this
        rwa [e i hi,value_eq hz]
      induction hi using Nat.decreasingInduction with
      | self => exact ⟨b,hb⟩
      | of_succ i _ ih =>
        obtain ⟨v,hv⟩ := ih
        obtain ⟨z,hz,_⟩ := (next _ _).mp hv
        exact ⟨z,hz⟩
    refine ⟨s,(e n le_rfl).trans (value_eq hb),m 0 (Nat.zero_le _),?_⟩
    intro i hi
    obtain ⟨z,hz,x⟩ := (next _ _).mp (m (i+1) hi)
    rw [Part.mem_unique (m i hi.le) hz]
    exact x
  rintro ⟨s,rfl,m,k⟩
  suffices ∀ i ≤ n, atS s i ∈ step f h a i from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact m
  | succ i ih => exact (next _ _).mpr ⟨_,ih (by omega),k i hi⟩

theorem Graph.recursion (g : Graph f) (k : Graph h) :
    Graph (fun v => step f h v.unpair.1 v.unpair.2) := by
  let p := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  let z := Primrec.unpair.comp (Primrec.fst.comp p)
  let a := Primrec.fst.comp z
  let n := Primrec.snd.comp z
  let s := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
  let m := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  let i := Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have e := Three.test (Primrec.eq.comp (atS_pr.comp s n) (Primrec.snd.comp p)).computablePred
  have init := g.at_inputs a (atS_pr.comp s (Primrec.const 0))
  have recs := k.at_inputs (pair_pr.comp (a.comp m) (pair_pr.comp i
    (atS_pr.comp (s.comp m) i))) (atS_pr.comp (s.comp m) (Primrec.succ.comp i))
  exact (e.and (init.and (recs.bounded n))).ex.congr fun v =>
    (trace_iff (f := f) (h := h) v.1.unpair.1 v.1.unpair.2 v.2).symm

#print axioms Graph.recursion
end OracleLevel
end
