import ExecutableCodes

/-! # An executable, one-change approximation for arbitrary program indices

A failed stage certifies emptiness. A surviving stage means only that a
finite prefix passed finitely many bounded tests. Every prefix, including
the empty one, is retested at each new stage.
-/
namespace NeuralCode.Generator
open RealDec Nat.Partrec Set PositiveInfo

def passes (i t : ℕ) (L : List Bool) :=
  (Code.evaln t (parseN i) (packN L)).isNone

def search (i t : ℕ) : ℕ → List Bool → Bool
  | 0, L => passes i t L
  | n+1, L => passes i t L && (search i t n (L ++ [false]) || search i t n (L ++ [true]))

def survivesAt (i t : ℕ) := search i t t []

def stageCode (i t : ℕ) := generate (survivesAt i t)

def takeBits (g : ℕ → Bool) (k : ℕ) := List.ofFn (fun j : Fin k => g j.val)

variable {i t n : ℕ}

theorem finite_search (L : List Bool) :
    search i t n L = true ↔ ∃ g : ℕ → Bool, ∀ k ≤ n, passes i t (L ++ takeBits g k) = true := by
  induction n generalizing L with
  | zero =>
    simp [search,takeBits]
  | succ n ih =>
    rw [search,Bool.and_eq_true,Bool.or_eq_true,ih,ih]
    have next (g : ℕ → Bool) (k) :
        L ++ takeBits g (k+1) = (L ++ [g 0]) ++ takeBits (fun j => g (j+1)) k := by
      simp only [takeBits,List.ofFn_succ,List.append_assoc,List.singleton_append]
      rfl
    constructor
    · rintro ⟨h,z⟩
      have f (b) (u : ∃ g : ℕ → Bool, ∀ k ≤ n,
          passes i t (L ++ [b] ++ takeBits g k) = true) :
          ∃ g : ℕ → Bool, ∀ k ≤ n+1, passes i t (L ++ takeBits g k) = true := by
        obtain ⟨g,w⟩ := u
        let a : ℕ → Bool := fun j => Nat.casesOn j b g
        refine ⟨a,fun k hk => ?_⟩
        cases k with
        | zero => simpa [takeBits] using h
        | succ k =>
          rw [next]
          exact w _ (Nat.le_of_succ_le_succ hk)
      exact z.elim (f _) (f _)
    rintro ⟨g,h⟩
    refine ⟨by simpa [takeBits] using h 0 (by omega),?_⟩
    have u (k) (hk : k ≤ n) := (next g k) ▸ h (k+1) (by omega)
    cases b : g 0
    · left; exact ⟨fun j => g (j+1),by simpa only [b] using u⟩
    right; exact ⟨fun j => g (j+1),by simpa only [b] using u⟩

def frontier (i t : ℕ) : Set (ℕ → Bool) :=
  {g | ∀ k ≤ t, passes i t (takeBits g k) = true}

theorem passes_mono {s : ℕ} {L} (le : s ≤ t) (h : passes i t L = true) :
    passes i s L = true := by
  rw [passes,Option.isNone_iff_eq_none] at h ⊢
  by_contra a
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp a
  have b := Code.evaln_mono (x := x) le hx
  simp [h] at b

theorem stage_iff : survivesAt i t = true ↔ (frontier i t).Nonempty := by
  simp only [survivesAt,finite_search,List.nil_append,frontier,Set.Nonempty,Set.mem_ofPred_eq]

theorem frontier_mono {s : ℕ} (h : s ≤ t) : frontier i t ⊆ frontier i s :=
  fun _ a k b => passes_mono h (a k (b.trans h))

theorem one_change {s : ℕ} (h : s ≤ t) (v : survivesAt i s = false) : survivesAt i t = false := by
  by_contra! z
  have a := stage_iff.mpr ((stage_iff.mp (Bool.eq_true_of_not_eq_false z)).mono (frontier_mono h))
  simp [v] at a

theorem closed_frontier (i t : ℕ) : IsClosed (frontier i t) := by
  have a (k : ℕ) : IsClosed {g | passes i t (takeBits g k) = true} := by
    let f := fun (g : ℕ → Bool) (j : Fin k) => g j.val
    have hf : Continuous f := continuous_pi (fun j => continuous_apply j.val)
    exact (isClosed_discrete {w : Fin k → Bool | passes i t (List.ofFn w) = true}).preimage hf
  rw [show frontier i t = ⋂ k, ⋂ _ : k ≤ t, {g | passes i t (takeBits g k) = true} by
    ext; simp [frontier]]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => a k

theorem at_limit (i) : (∀ t, survivesAt i t = true) ↔ ∃ g, Branch (allowedAt i) g := by
  constructor
  · intro h
    have a := closed_frontier i
    obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (frontier i) (fun _ => frontier_mono (Nat.le_succ _)) (fun t => stage_iff.mp (h t))
      (a 0).isCompact a
    refine ⟨g,fun k bad => ?_⟩
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp bad
    obtain ⟨s,v⟩ := Code.evaln_complete.mp hx
    have q := Set.mem_iInter.mp hg (max s k) k (le_max_right s k)
    have y := passes_mono (le_max_left s k) q
    rw [passes,Option.isNone_iff_eq_none] at y
    exact (Option.ne_none_iff_exists'.mpr ⟨x,v⟩) y
  rintro ⟨g,h⟩ t
  refine stage_iff.mpr ⟨g,fun k _ => ?_⟩
  rw [passes,Option.isNone_iff_eq_none]
  by_contra a
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp a
  exact h k (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound hx⟩)

/-- Eventual agreement for ordinary recognition, for all dimensions at once. -/
theorem eventually_ordinary (i) : ∃ s, ∀ t ≥ s, ∀ d,
    Ordinary d (stageCode i t) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g := by
  by_cases a : ∃ g, Branch (allowedAt i) g
  · exact ⟨0,fun t _ d => (ordinary_generate _).trans
      (and_congr_right fun _ => iff_of_true ((at_limit i).mpr a t) a)⟩
  have v := mt (at_limit i).mp a
  push Not at v
  obtain ⟨s,z⟩ := v
  refine ⟨s,fun t h d => (ordinary_generate _).trans (and_congr_right fun _ => ?_)⟩
  rw [one_change h (by simpa using z)]
  exact iff_of_false (by decide) a

/-- No stage number is needed to check a negative certificate. -/
theorem empty_iff (i) :
    (¬∃ g, Branch (allowedAt i) g) ↔ ∃ t, survivesAt i t = false := by
  simp [← at_limit]

theorem eventually_oracle (i) (h : (∃ g, Branch (allowedAt i) g) →
    ComputesBranch (fun _ => 0) (allowedAt i)) :
    ∃ s, ∀ t ≥ s, ∀ Y d,
      WithOracle Y d (stageCode i t) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  obtain ⟨s,k⟩ := eventually_ordinary i
  refine ⟨s,fun t ht Y d => (oracle_generate _ _).trans
    (((ordinary_generate _).symm.trans (k t ht d)).trans (and_congr_right fun _ => ?_))⟩
  constructor
  · intro p
    obtain ⟨g,a,v⟩ := h p
    have z : Partrec (fun n => Part.some (g n).toNat) :=
      RecursiveIn.partrec_of_const (s := Part.some 0) v
    exact ⟨g,a,z.recursiveIn⟩
  exact fun ⟨g,a,_⟩ => ⟨g,a⟩

/-- The one-change approximation genuinely loses noncomputable spectra. -/
theorem counterexample :
    ∃ i, (∀ t, Effective 3 (stageCode i t)) ∧
      ¬ComputesBranch (fun _ => 0) (allowedAt i) := by
  obtain ⟨j,_,r⟩ := indices_of_family SizeBound.family_re
  have h : SizeBound.halt (packN Code.zero) := by
    simp [SizeBound.halt,parse_pack,Code.eval]
    trivial
  let y := packN Code.zero
  have a : ∃ g, Branch (allowedAt (j y)) g := by rw [r]; exact ⟨_,SizeBound.inhabited y⟩
  refine ⟨j y,fun t => zero_oracle.mp ((oracle_generate _ _).mpr ⟨le_rfl,(at_limit _).mpr a t⟩),?_⟩
  rw [r]
  exact SizeBound.none_if h

#print axioms one_change
#print axioms eventually_ordinary
#print axioms empty_iff
#print axioms eventually_oracle
#print axioms counterexample
end NeuralCode.Generator

