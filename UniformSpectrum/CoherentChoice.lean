import ThresholdTest
import BinaryBranch

/-! # One realization at every precision, with coherent threshold answers -/
open QuantCover QuantCover.Lattice RatTest Filter Topology Set
open CEBalls RealDec
open scoped Classical
noncomputable section
namespace Threshold
variable {l d R M K n : ℕ} {C : Set (Set (Fin l))} {F : Fin l → Space d → ℝ}

open PositiveInfo

theorem another (F : Fin l → Space d → ℝ) (j : ℕ) : ∃ b, Says F j b := by
  by_cases h : ∃ i : Fin l, i.val = (request j).1
  · obtain ⟨i,t⟩ := h
    rcases le_total (rad (request j).2.2.2) (F i (NeuralCode.center d (request j).2)) with a|a
    · refine ⟨true,fun k e => ?_⟩
      have u : k = i := Fin.ext (e.trans t.symm)
      subst k
      simpa only [discrepancy,if_true,sub_nonpos] using a
    refine ⟨false,fun k e => ?_⟩
    have u : k = i := Fin.ext (e.trans t.symm)
    subst k
    simpa [discrepancy] using a
  exact ⟨false,fun i t => (h ⟨i,t⟩).elim⟩

theorem extend (L : List Bool) (a : possible d R M K C L) :
    ∃ b, possible d R M K C (L ++ [b]) := by
  obtain ⟨F,w,v⟩ := a
  obtain ⟨b,t⟩ := another F L.length
  refine ⟨b,F,w,fun i h => ?_⟩
  have k : i ≤ L.length := by simpa using h
  rcases k.eq_or_lt with rfl|e
  · simpa [List.getD_eq_getElem?_getD] using t
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left e]
  have m := v i (List.mem_range.mpr e)
  rw [List.getD_eq_getElem _ _ e] at m
  exact m

theorem realize_answers {f : List Bool → Bool} (empty : ∅ ∈ C) (hm : 0 < M) (hk : 0 < K)
    (h : ∀ n, possible d R M K C (history f n)) :
    ∃ F : Fin l → Space d → ℝ, Data F C R M K ∧ ∀ j, Says F j (f (history f j)) := by
  have a n := (possible_iff empty hm hk).mp (h n) n
  choose v hv u using a
  obtain ⟨F,b,w⟩ := limit_with_values _ empty hm hk hv
  refine ⟨F,w,fun j => passed b ?_⟩
  have k : ∀ᶠ n in seqF, j < n := (eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)
  filter_upwards [k] with n e
  have t := u n j (by simpa using e)
  rwa [history_read e] at t

theorem choose_data {A : ℕ → Prop} (p : ChoicePower A) {L : Words}
    (h : Data F (code l L) R M K) :
    ∃ (f : ℕ → Bool) (G : Fin l → Space d → ℝ), Data G (code l L) R M K ∧
      (∀ j, Says G j (f j)) ∧ Pos A (fun z : ℕ × Bool => f z.1 = z.2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.positive.1.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.positive.2.ne'
  have emp : ∅ ∈ code l L := ⟨[],List.mem_cons_self ..,by ext; simp [word]⟩
  have base : possible d R (i+1) (k+1) (code l L) [] := ⟨F,h,by simp⟩
  obtain ⟨f,t,v⟩ := branch p (dead l d R i k L) base extend
  obtain ⟨G,w,g⟩ := realize_answers emp h.positive.1 h.positive.2 t
  exact ⟨fun j => f (history f j),G,w,g,v⟩

#print axioms choose_data
end Threshold
end
