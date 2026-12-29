import RayReport
import SignedWitness

/-! # A primitive recursive stopping criterion after three real projections

The fourth input is the real progression parameter. Projection of the
three spatial variables produces integer univariate sign queries.
The executable coefficient bound controls the entire projected answer.
-/
open FieldProgram RealDec GridCode.Board
open scoped Classical
noncomputable section
namespace RayDecision

def slice (c : Code) (t : ℝ) : Prop := ∃ z : Slice.Tri, run c (t,z) [] = [1]

def Stops (c : Code) (B : ℕ) :=
  ∀ t : ℝ, (B:ℝ) ≤ t → (slice c t ↔ slice c B)

theorem projected : Q ground.up (fun c w => slice c w.2) := by
  let M := ground
  let v : Quad (List (List (List (List ℤ)))) :=
    ([[[M.variableX]]],[[M.up.variableX]],[M.up.up.variableX],M.up.up.up.variableX)
  have h := M.up.up.up.up.accepts_access v
  apply (show Q M.up (fun c w => ∃ x y z : ℝ,
      run c (M.up.up.up.up.point v (((w,x),y),z)) [] = [1]) from
    h.exists_real.exists_real.exists_real).congr
  rintro c ⟨a,t⟩
  simp only [RingData.point,v,RingData.eval_old,RingData.eval_new,slice]
  exact ⟨fun ⟨x,y,z,p⟩ => ⟨(x,y,z),p⟩,fun ⟨⟨x,y,z⟩,p⟩ => ⟨x,y,z,p⟩⟩

theorem lit : V ground.up (fun z : Code × ℕ => fun _ => (z.2:ℝ)) :=
  (V.int ground.up (intCast.comp Primrec.snd)).congr (by intros; simp)

theorem at_primitive : PrimrecPred (fun z : Code × ℕ => slice z.1 z.2) := by
  have h := ((V.last ground).eq lit).and (projected.pre Primrec.fst)
  apply Q.closed
  apply h.someReal.congr
  intro z w
  simp

/-- Acceptance on the whole ray and rejection on the whole ray can
each be checked directly by a closed ordered field sentence. -/
theorem stops_primitive : PrimrecPred (fun z : Code × ℕ => Stops z.1 z.2) := by
  have g := lit.le (V.last ground)
  have a := projected.pre (Primrec.fst (α := Code) (β := ℕ))
  apply Q.closed
  apply ((g.imp a).bindReal.or (g.imp a.not).bindReal).congr
  intro z w
  constructor
  · rintro (yes|no) t x
    · exact iff_of_true (yes t x) (yes _ le_rfl)
    exact iff_of_false (no t x) (no _ le_rfl)
  intro h
  by_cases b : slice z.1 z.2
  · exact Or.inl fun t x => (h t x).mpr b
  exact Or.inr fun t x e => b ((h t x).mp e)

theorem report_certificate :
    ∃ (q : Code → List (List ℤ)) (r : Code → RealDec.Table (List ℤ) → Bool),
      Primrec q ∧ Primrec₂ r ∧ ∀ c t, (RayCore.bound (q c) : ℝ) ≤ t →
        (slice c t ↔ r c (RayCore.finalReport (q c)) = true) := by
  obtain ⟨q,b,r,g,z⟩ := projected
  refine ⟨q,r,b,g,?_⟩
  intro c t u
  have e := z c ((),t) (q c) (List.Subset.refl _)
  rw [RayCore.final_correct (q c) t u] at e
  rw [e]
  exact (decide_eq_true_iff ..).symm

theorem cutoff_primitive : ∃ B : Code → ℕ, Primrec B ∧ ∀ c, Stops c (B c) := by
  obtain ⟨q,r,p,_,w⟩ := report_certificate
  exact ⟨_,RayCore.bound_prim.comp p,fun c t h =>
    (w c t h).trans (w c _ le_rfl).symm⟩

theorem Stops.mono {c : Code} {B A : ℕ} (a : Stops c B) (h : B ≤ A) : Stops c A := by
  have g : (B:ℝ) ≤ A := by exact_mod_cast h
  exact fun t u => (a t (g.trans u)).trans (a _ g).symm

theorem Stops.at_nat {c : Code} {B : ℕ} (a : Stops c B) {t : ℕ} (h : B ≤ t) :
    slice c t ↔ slice c B := a t (by exact_mod_cast h)

theorem least_cutoff : ∃ B : Code → ℕ, Computable B ∧
    ∀ c, Stops c (B c) ∧ ∀ n, Stops c n → B c ≤ n := by
  obtain ⟨F,_,e⟩ := cutoff_primitive
  have h : ∀ c, ∃ n, Stops c n := fun c => ⟨F c,e c⟩
  exact ⟨_,Computable.find (P := Stops) stops_primitive.computablePred h,
    fun c => ⟨Nat.find_spec (h c),fun _ a => Nat.find_min' _ a⟩⟩

theorem compile {α : Type} [Primcodable α] {P : α → Point → Prop} (h : Test P) :
    ∃ c : α → Code, Computable c ∧
      ∀ a t, slice (c a) t ↔ ∃ z, P a (t,z) := by
  obtain ⟨c,u,v⟩ := h
  refine ⟨c,u,fun a t => exists_congr (fun z => ?_)⟩
  rw [v]
  simp only [bit,List.cons.injEq,and_true]
  by_cases g : P a (t,z) <;> simp [g]

end RayDecision
end

#print axioms RayDecision.stops_primitive
#print axioms RayDecision.cutoff_primitive
#print axioms RayDecision.least_cutoff

