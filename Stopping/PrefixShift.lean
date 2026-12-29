import QueryBoundary

/-! # Avoiding a finite list of point tests by a change of presentation

A common prefix changes the literal set of branches and preserves
the oracle spectrum. The construction and its inverse are uniform
on paths. The prefix is data, not an oracle.
-/
open NeuralCode Nat.Partrec RealDec PositiveInfo PathCodes RealizationDegrees
namespace PrefixShift

def check (w : List Bool) (i : ℕ) (L : List Bool) : Bool :=
  decide (L.length < w.length) ||
    (decide (L.take w.length = w) && DelayedTree.node i 0 (L.drop w.length))

def good (w : List Bool) (i : ℕ) (L : List Bool) := check w i L = true

theorem prim (w : List Bool) : PrimrecPred (fun z : ℕ × List Bool => good w z.1 z.2) := by
  have l := Primrec.snd (α := ℕ) (β := List Bool)
  have a := Primrec.nat_lt.comp (Primrec.list_length.comp l) (Primrec.const w.length)
  have b := Primrec.eq.comp (Primrec.list_take.comp (Primrec.const w.length) l) (Primrec.const w)
  have c := (Primrec₂.mk (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from Primrec.encode)).comp
    (Primrec.fst (β := List Bool)) (Primrec.const 0)
  have d := DelayedTree.prim.comp (c.pair (Primrec.list_drop.comp (Primrec.const w.length) l))
  exact (a.or (b.and d)).of_eq (by simp [good,check,DelayedTree.accepts])

theorem compiler (w : List Bool) : ∃ r : ℕ → ℕ, Primrec r ∧ ∀ i, allowedAt (r i) = good w i :=
  indices_of_family (prim w).not.computablePred.to_re

def shift (g : ℕ → Bool) (k : ℕ) (n : ℕ) := g (k+n)
def add (w : List Bool) (g : ℕ → Bool) (n : ℕ) :=
  if n < w.length then w.getD n false else g (n-w.length)

theorem split (g : ℕ → Bool) (k n : ℕ) :
    PathCodes.initial g (k+n) = PathCodes.initial g k ++ PathCodes.initial (shift g k) n := by
  induction n with
  | zero => simp [PathCodes.initial,history]
  | succ n ih => rw [← Nat.add_assoc,initial_succ,ih,initial_succ,List.append_assoc]; rfl

@[simp] theorem undo (w : List Bool) (g : ℕ → Bool) : shift (add w g) w.length = g := by
  funext n
  simp [shift,add]

@[simp] theorem front (w : List Bool) (g : ℕ → Bool) :
    PathCodes.initial (add w g) w.length = w := by
  rw [initial_eq]
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [add]

theorem paths (w : List Bool) (i : ℕ) (g : ℕ → Bool) :
    PathCodes.Path (good w i) g ↔
      PathCodes.initial g w.length = w ∧ PathCodes.Path (allowedAt i) (shift g w.length) := by
  have step (n : ℕ) : good w i (PathCodes.initial g (w.length+n)) ↔
      PathCodes.initial g w.length = w ∧
      DelayedTree.node i 0 (PathCodes.initial (shift g w.length) n) = true := by
    have s := split g w.length n
    have a : (PathCodes.initial g (w.length+n)).take w.length = PathCodes.initial g w.length :=
      take_history (Nat.le_add_right _ _)
    have b : (PathCodes.initial g (w.length+n)).drop w.length = PathCodes.initial (shift g w.length) n := by
      rw [s]
      simp
    simp [good,check,a,b]
  rw [← DelayedTree.same_paths i 0]
  constructor
  · exact fun h => ⟨((step 0).mp (h _)).1,fun n => ((step n).mp (h _)).2⟩
  rintro ⟨e,v⟩ m
  rcases lt_or_ge m w.length with h|h
  · simp [good,check,h]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (step n).mpr ⟨e,v _⟩

theorem push {A : ℕ → Prop} (w : List Bool) {g : ℕ → Bool} (a : Palette A g) :
    Palette A (add w g) := by
  apply (a.pre (Primrec.nat_sub.comp Primrec.id (Primrec.const w.length))).finite_change (Finset.range w.length)
  intro i hi
  simp [add,Finset.mem_range.mpr.mt hi]

theorem spectrum (w : List Bool) (i : ℕ) (Y : ℕ → ℕ) :
    ComputesBranch Y (good w i) ↔ ComputesBranch Y (allowedAt i) := by
  rw [← branch_oracle,← branch_oracle]
  constructor
  · rintro ⟨g,p,q⟩
    exact ⟨_,((paths _ _ _).mp p).2,q.pre (Primrec.nat_add.comp (Primrec.const _) Primrec.id)⟩
  rintro ⟨g,p,q⟩
  exact ⟨add w g,(paths _ _ _).mpr (by simp [p]),push w q⟩

theorem ordinary (w : List Bool) (i : ℕ) :
    (∃ g, Branch (good w i) g) ↔ ∃ g, Branch (allowedAt i) g := by
  simp only [← branch_iff,paths]
  exact ⟨fun ⟨_,_,a⟩ => ⟨_,a⟩,fun ⟨g,p⟩ => ⟨add w g,by simp [p]⟩⟩

/-- Compute a diagonal marker from one bit per point. -/
def marker {m : ℕ} (G : Fin m → ℕ → Bool) (K : ℕ) : List Bool :=
  List.ofFn (fun j : Fin (m+K+1) => if h : j.val < m then !(G ⟨j.val,h⟩ j.val) else false)

@[simp] theorem length {m : ℕ} (G : Fin m → ℕ → Bool) (K : ℕ) :
    (marker G K).length = m+K+1 := List.length_ofFn

theorem misses {m : ℕ} (G : Fin m → ℕ → Bool) (K : ℕ) (a : Fin m) :
    PathCodes.initial (G a) (marker G K).length ≠ marker G K := by
  intro h
  rw [initial_eq,length] at h
  have e := congrArg (fun l : List Bool => l.getD a.val false) h
  have k : a.val < m+K+1 := by omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k),
    List.getD_eq_getElem _ _ (by rw [length]; exact k)] at e
  simp only [marker,List.getElem_ofFn,dif_pos a.isLt,Fin.eta] at e
  exact (Bool.not_eq_self _).mp e.symm

theorem impossible_prefix {m : ℕ} (G : Fin m → ℕ → Bool) (K i : ℕ) (a : Fin m) :
    ¬good (marker G K) i (PathCodes.initial (G a) (marker G K).length) := by
  have h := misses G K a
  let w := marker G K
  have e : (PathCodes.initial (G a) w.length).take w.length = PathCodes.initial (G a) w.length :=
    take_history le_rfl
  unfold good check
  rw [e]
  simp only [initial_length,lt_self_iff_false,decide_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
  exact fun b => h b.1

open Filter
open scoped Classical

theorem common_time {m : ℕ} (L : Fin m → List Bool) {r : ℕ → ℕ} (p : Primrec r)
    (h : ∀ i a, ¬allowedAt (r i) (L a)) :
    ∃ N : ℕ → ℕ, Computable N ∧ ∀ i t, N i ≤ t → ∀ a,
      Code.evaln t (parseN (r i)) (packN (L a)) ≠ Option.none := by
  let P := fun i t => ∀ a, Code.evaln t (parseN (r i)) (packN (L a)) ≠ Option.none
  have fast : PrimrecPred (fun x : ℕ × ℕ => P x.1 x.2) := by
    have f (a : Fin m) : PrimrecPred (fun x : ℕ × ℕ =>
        Code.evaln x.2 (parseN (r x.1)) (packN (L a)) = Option.none) :=
      Primrec.eq.comp (Code.primrec_evaln.comp ((Primrec.snd.pair
        (parseN_pr.comp (p.comp Primrec.fst))).pair (Primrec.const _))) (Primrec.const _)
    exact (UniformCodes.Trace.fixed_ex f).not.of_eq (by simp [P])
  have ex (i) : ∃ t, P i t := by
    suffices ∀ᶠ t in atTop, P i t from this.exists
    apply eventually_all.mpr
    intro a
    have k := h i a
    rw [allowedAt,not_not] at k
    obtain ⟨y,z⟩ := Part.dom_iff_mem.mp k
    obtain ⟨n,w⟩ := Code.evaln_complete.mp z
    filter_upwards [eventually_ge_atTop n] with t u
    exact Option.ne_none_iff_exists'.mpr ⟨y,Code.evaln_mono (x := y) u w⟩
  refine ⟨_,Computable.find (P := P) fast.computablePred ex,fun i t l a => ?_⟩
  obtain ⟨z,g⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec (ex i) a)
  exact Option.ne_none_iff_exists'.mpr ⟨z,Code.evaln_mono (x := z) l g⟩

theorem avoid_finite {m : ℕ} (G : Fin m → ℕ → Bool) (K : ℕ) :
    ∃ r N : ℕ → ℕ, Primrec r ∧ Computable N ∧ ∀ i,
      ((∃ g, Branch (allowedAt (r i)) g) ↔ ∃ g, Branch (allowedAt i) g) ∧
      (∀ Y, ComputesBranch Y (allowedAt (r i)) ↔ ComputesBranch Y (allowedAt i)) ∧
      (∀ L, L.length ≤ K → allowedAt (r i) L) ∧
      ∀ t ≥ N i, ∀ a, Code.evaln t (parseN (r i))
        (packN (PathCodes.initial (G a) (m+K+1))) ≠ Option.none := by
  obtain ⟨r,p,q⟩ := compiler (marker G K)
  have h (i a) : ¬allowedAt (r i) (PathCodes.initial (G a) (m+K+1)) := by
    rw [q]
    simpa only [length] using impossible_prefix G K i a
  obtain ⟨N,c,t⟩ := common_time _ p h
  refine ⟨r,N,p,c,fun i => ?_⟩
  rw [q]
  refine ⟨ordinary _ _,spectrum _ _,fun L l => ?_,t i⟩
  have v : L.length < (marker G K).length := by rw [length]; omega
  simp only [good,check,decide_eq_true v,Bool.true_or]

#print axioms paths
#print axioms spectrum
#print axioms avoid_finite

open UniformCodes

/-- The two particular signals have known final values after
spectrum-preserving recoding. No claim is made about other labels. -/
theorem two_signals :
    ∃ r N : ℕ → ℕ, Primrec r ∧ Computable N ∧ ∀ i,
      ((∃ g, Branch (allowedAt (r i)) g) ↔ ∃ g, Branch (allowedAt i) g) ∧
      (∀ Y, ComputesBranch Y (allowedAt (r i)) ↔ ComputesBranch Y (allowedAt i)) ∧
      (∀ t, ¬Trace.test (r i) t) ∧ ∀ t ≥ N i, PointTest.hit (r i) t := by
  obtain ⟨r,N,p,c,h⟩ := avoid_finite (fun _ : Fin 1 => PointTest.high) 2
  refine ⟨r,fun i => N i + 4,p,Primrec.nat_add.to_comp.comp c (Computable.const 4),fun i => ?_⟩
  obtain ⟨a,b,d,e⟩ := h i
  exact ⟨a,b,fun t ht => (Trace.forbidden _).mp ⟨t,ht⟩ (d _ le_rfl),
    fun t l => ⟨4,(Nat.le_add_left 4 (N i)).trans l,e t ((Nat.le_add_right (N i) 4).trans l) 0⟩⟩

#print axioms two_signals
end PrefixShift
