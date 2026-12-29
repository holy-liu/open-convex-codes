import SpectrumOrder

/-! # An obstruction to a black-box row-avoidance algorithm

One word and singleton supports suffice. Even the threshold component
of stabilization determines halting in this family. This result concerns
the abstract lemma, not the fixed neural construction.
-/
open NeuralCode SizeBound Nat.Partrec RealDec RowAvoidance
namespace RowBarrier

def seen (i t : ℕ) := Code.evaln t (parseN i) 0 ≠ Option.none

def first (i t : ℕ) := seen i t ∧ ¬seen i (t-1)

theorem fast : PrimrecPred (fun z : ℕ × ℕ => seen z.1 z.2) := by
  have c := Code.primrec_evaln.comp
    ((Primrec.snd.pair (parseN_pr.comp Primrec.fst)).pair (Primrec.const 0))
  exact (Primrec.eq.comp c (Primrec.const none)).not

theorem fast_first : PrimrecPred (fun z : ℕ × ℕ => first z.1 z.2) :=
  fast.and (fast.comp (Primrec.fst.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).not

theorem mono {i t r} (a : seen i t) (l : t ≤ r) : seen i r := by
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp a
  exact Option.ne_none_iff_exists'.mpr ⟨x,Code.evaln_mono (x := x) l h⟩

theorem unique {i t r} (a : first i t) (b : first i r) : t = r := by
  rcases lt_trichotomy t r with h|h|h
  · exact (b.2 (mono a.1 (by omega))).elim
  · exact h
  exact (a.2 (mono b.1 (by omega))).elim

theorem iff_first (i) : halt i ↔ ∃ t, first i t := by
  classical
  constructor
  · intro h
    obtain ⟨x,v⟩ := Part.dom_iff_mem.mp h
    obtain ⟨n,t⟩ := Code.evaln_complete.mp v
    have z : ∃ n, seen i n := ⟨n,Option.ne_none_iff_exists'.mpr ⟨x,t⟩⟩
    have p : 0 < Nat.find z := by
      obtain ⟨y,r⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec z)
      exact Code.evaln_bound (x := y) r
    exact ⟨_,Nat.find_spec z,Nat.find_min z (by omega)⟩
  rintro ⟨t,a,_⟩
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp a
  exact Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound h⟩

def obs (i q : ℕ) (_ : Unit) (s : supports 1) :=
  ∃ t ≤ q, first i t ∧ s.val = {t}

theorem lock (i q w s) (h : obs i q w s) :
    ∃ u, q ≤ u ∧ ∀ v, u ≤ v → obs i v w s := by
  obtain ⟨t,l,r⟩ := h
  exact ⟨q,le_rfl,fun _ b => ⟨t,l.trans b,r⟩⟩

theorem word (i p : ℕ) : () ∈ reachable (obs i) p ↔ halt i := by
  rw [iff_first]
  constructor
  · rintro ⟨_,_,_,t,_,h,_⟩
    exact ⟨t,h⟩
  rintro ⟨t,h⟩
  exact ⟨max p t,le_max_left _ _,⟨{t},by simp⟩,t,le_max_right _ _,h,rfl⟩

def Avoids (i n : ℕ) :=
  ∃ p, ∀ e > n, () ∈ reachable (obs i) p →
    ∃ u, p ≤ u ∧ ∃ s, obs i u () s ∧ e ∉ s.val

theorem exists_bound (i) : ∃ n, Avoids i n := by
  obtain ⟨p,n,h⟩ := stabilize (obs i)
  exact ⟨n,p,fun e l => (h p le_rfl).2 e l ()⟩

theorem bound_iff (i n : ℕ) : Avoids i n ↔ (halt i → seen i n) := by
  constructor
  · rintro ⟨p,k⟩ h
    obtain ⟨t,a⟩ := (iff_first i).mp h
    by_cases v : t ≤ n
    · exact mono a.1 v
    obtain ⟨_,_,s,⟨r,_,b,z⟩,g⟩ := k t (Nat.lt_of_not_ge v) ((word i p).mpr h)
    exact (g (by rw [z,unique a b]; simp)).elim
  intro h
  refine ⟨0,fun e l w => ?_⟩
  obtain ⟨t,a⟩ := (iff_first i).mp ((word i _).mp w)
  have v : t ≤ n := le_of_not_gt fun u => a.2 (mono (h ((word i _).mp w)) (by omega))
  exact ⟨t,Nat.zero_le _,⟨{t},by simp⟩,⟨t,le_rfl,a,rfl⟩,
    fun m => (v.trans_lt l).ne (Finset.mem_singleton.mp m).symm⟩

theorem no_threshold : ¬∃ N : ℕ → ℕ, Computable N ∧ ∀ i, Avoids i (N i) := by
  rintro ⟨N,c,r⟩
  apply SizeBound.impossible
  apply (FieldProgram.cpPre fast.computablePred (Computable.id.pair c)).of_eq
  intro i
  refine ⟨fun a => ?_,(bound_iff _ _).mp (r i)⟩
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp a
  exact Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound h⟩

theorem no_alphabet (p : ℕ → ℕ) :
    ¬ComputablePred (fun i => () ∈ reachable (obs i) (p i)) :=
  fun h => SizeBound.impossible (h.of_eq (fun i => word i _))

#print axioms fast_first
#print axioms exists_bound
#print axioms no_threshold
#print axioms no_alphabet
end RowBarrier

