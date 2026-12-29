import JointProgram
import JointStopping

/-! # An effective stopping rule for the modified geometric construction -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup FieldProgram FullImage
open RayDecision RelayBoard
open scoped Classical
noncomputable section
namespace ExteriorGeometry
variable {J T : Type} [Finite J] [Finite T] {k : J → ℕ} {K q : ℕ}
  {D : Dirs} {R : ℝ} {S : TestSet}

theorem cold_code {s : Size k} (g : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (i : J)
    (w : Outer J T S) :
    ∃ c : ℕ → Code, Computable c ∧ ∀ N, RayDecision.slice (c N) 0 ↔
      w ∈ coldWords s S i (clip D R) N := by
  have e : Test (fun (_ : ℕ) p =>
      witness s S i ∅ (fun _ => 0) (emptyCells J T) w (clip D R p.2)) :=
    witness_test g hd hr i _ (fun _ => Term.zero) _ _
  obtain ⟨c,h,v⟩ := RayDecision.compile ((inside hd hr Computable.id).not.and e)
  exact ⟨c,h,fun N => v N 0⟩

theorem ray_code {s : Size k} (g : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (i : J)
    (U : Set (Probe J)) (m d : U → ℕ) (x : U → T) (w : Outer J T S) :
    ∃ c : Code, ∀ t : ℕ, RayDecision.slice c t ↔
      ∃ z, witness s S i U (fun l => along m d t l) x w (clip D R z) := by
  let A := fun (_ : Unit) (p : Point) (l : U) => (m l:ℝ) + p.1 * (d l:ℝ)
  have e : ∀ l, Term (fun a p => A a p l) := fun l =>
    (Term.nat (Computable.const _)).add ((Term.var 0).mul (Term.nat (Computable.const _)))
  obtain ⟨c,_,v⟩ := RayDecision.compile (witness_test g hd hr i U e x w)
  refine ⟨c (),fun t => ?_⟩
  simpa only [A,RelayBoard.along,Nat.cast_add,Nat.cast_mul] using v () t

variable {s : Size (axis q k)} (h : Separate q k) (b : Bounds (axis q k) K)
  (g : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (i : Option J) (r : Rules J T)

include g hd hr in
theorem compile_exterior : Nonempty (Programs (system h b s S i (clip D R) r)) := by
  choose ice fast ice_eq using cold_code (T := Cell T) g hd hr i
  choose ray ray_eq using
    fun y : Frames (Probe (Option J)) (Outer (Option J) (Cell T) S) T q (20*K) =>
      ray_code g hd hr i y.1 (fun j => (y.2.1 j).val) (fun j => (y.2.2.1 j).val)
        y.2.2.2.1 y.2.2.2.2
  exact ⟨ray,ray_eq,ice,fast,ice_eq⟩

include b g hd hr in
/-- No row, oracle or infinite run occurs in either the list of tests
or the finite word predicate. A single extension realizes their answer. -/
theorem effective_exterior :
    ∃ (tests : List Code) (query : Outer (Option J) (Cell T) S → ℕ → Batch),
      (∀ w, Computable (query w)) ∧
      ∀ N, cap K (farBound q (20*K) (stop tests)) ≤ N →
        ∀ (L : Layout q k r) (B : ℕ), ∃ V, Extension h L V ∧ Keeps L V B ∧
          small s S i (clip D R) (V.run h) 0 '' (box (clip D R) N)ᶜ =
            {w | RayDecision.accepts (query w N)} := by
  obtain ⟨p⟩ := compile_exterior h b g hd hr i r
  refine ⟨p.list,fun w N => (p.ice w N,p.choices w,p.cutoff),?_,?_⟩
  · exact fun w => (p.fast w).pair (Computable.const _)
  intro N l L B
  obtain ⟨V,u,v,e⟩ := p.saturate h l L B
  refine ⟨V,u,v,e.trans ?_⟩
  ext w
  exact p.table_check w _ _

end ExteriorGeometry
end

#print axioms ExteriorGeometry.compile_exterior
#print axioms ExteriorGeometry.effective_exterior

