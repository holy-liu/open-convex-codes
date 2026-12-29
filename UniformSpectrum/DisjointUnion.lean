import EffectiveCubes

/-! # Disjoint union realizes conjunction, in the same dimension -/
open Set SampleAccess
open scoped Classical
noncomputable section
namespace NeuralCode
variable {m n d : ℕ} {p q : Instance}

open _root_.NeuralCode.Cube Filter

variable {U : Fin p.1 → Set (Point d)} {V : Fin q.1 → Set (Point d)}

theorem effective_samples (p : Instance) :
    Effective d p ↔ ∃ U : Fin p.1 → Set (Point d), Realizes p U ∧ ∀ i, Samples (U i) := by
  rw [effective_eq]
  exact effective_iff p

theorem empty_of_outside {b n : ℕ} {x : Point d} (hx : x ∉ zone d b) :
    seen (fun i => fit b n (U i)) x = ∅ := by
  ext i
  change x ∈ zone d b ∧ pull b n x ∈ U i ↔ False
  simp [hx]

theorem packed (hd : 0 < d) (a : Realizes p U) (b : Realizes q V) :
    ∃ n, Realizes (joinCodes p q)
      (merge (fun i => fit 0 n (U i)) (fun j => fit 3 n (V j))) := by
  obtain ⟨n,h,k⟩ := ((fits 0 a).and (fits 3 b)).exists
  let i : Fin d := ⟨0,hd⟩
  refine ⟨n,pack h k ?_ ?_⟩
  · intro x
    by_cases w : x ∈ zone d 0
    · right
      apply empty_of_outside
      intro y
      have f := (w i).2
      have g := (y i).1
      norm_num at f g
      linarith
    exact Or.inl (empty_of_outside w)
  have miss (k : ℕ) : (0 : Point d) ∉ zone d k := by
    intro u
    have v : (k:ℝ) < 0 := (u i).1
    exact (Nat.cast_nonneg _) |>.not_gt v
  exact ⟨0,empty_of_outside (miss _),empty_of_outside (miss _)⟩

theorem project_ordinary (h : Ordinary d (joinCodes p q)) : Ordinary d p ∧ Ordinary d q := by
  obtain ⟨T,t⟩ := h
  exact ⟨⟨_,(project t).1⟩,⟨_,(project t).2.1⟩⟩

theorem project_effective (h : Effective d (joinCodes p q)) : Effective d p ∧ Effective d q := by
  obtain ⟨T,t,s⟩ := (effective_samples _).mp h
  exact ⟨(effective_samples _).mpr ⟨_,(project t).1,fun _ => s _⟩,
    (effective_samples _).mpr ⟨_,(project t).2.1,fun _ => s _⟩⟩

theorem join_ordinary (hd : 0 < d) :
    Ordinary d (joinCodes p q) ↔ Ordinary d p ∧ Ordinary d q := by
  refine ⟨project_ordinary,?_⟩
  rintro ⟨⟨U,a⟩,⟨V,b⟩⟩
  obtain ⟨n,t⟩ := packed hd a b
  exact ⟨_,t⟩

theorem join_effective (hd : 0 < d) :
    Effective d (joinCodes p q) ↔ Effective d p ∧ Effective d q := by
  refine ⟨project_effective,?_⟩
  rintro ⟨f,g⟩
  obtain ⟨U,a,s⟩ := (effective_samples _).mp f
  obtain ⟨V,b,r⟩ := (effective_samples _).mp g
  obtain ⟨n,t⟩ := packed hd a b
  exact (effective_samples _).mpr ⟨_,t,merge_prop
    (fun i => fit_samples 0 n (a.1 i) (a.2.1 i) (s i))
    (fun i => fit_samples 3 n (b.1 i) (b.2.1 i) (r i))⟩

#print axioms join_ordinary
#print axioms join_effective
end NeuralCode
end
