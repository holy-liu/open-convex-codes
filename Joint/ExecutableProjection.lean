import ExecutableSigns

/-! # Eliminate one real variable from an adaptive sign program

Follow constant queries directly, reuse every previously assigned sign,
and visit only successful leaves when checking real feasibility.
-/
namespace RealEngine
variable {D : Type} [DecidableEq D]

def lookup (p : List D) : Tests D → Option ℤ
  | [] => none
  | (q,s)::l => if p = q then some s else lookup p l

def dispatch (p : List D) (l : Tests D) (k : ℤ → Tests D → Tree D Bool) : Tree D Bool :=
  match p with
  | [] => k 0 l
  | [d] => .ask d (fun s => k s l)
  | _ =>
    match lookup p l with
    | some z => k z l
    | none =>
      (k 0 ((p,0)::l)).either fun _ =>
        (k 1 ((p,1)::l)).either fun _ => k (-1) ((p,-1)::l)

def Ops.walk (M : Ops D) : Tree (List D) Bool → Tests D → Tree D Bool
  | .done b,l => if b then M.feasible l else pure false
  | .ask p f,l => dispatch p l (fun s => walk M (f s))

def Ops.project (M : Ops D) (p : Tree (List D) Bool) := M.walk p []

end RealEngine

open RealDec Polynomial
noncomputable section
namespace RealEngine
variable {D Ω : Type} [Primcodable D] (M : RingData D Ω) (w : Ω)

theorem meets_cons (p : List D) (s : ℤ) (l : Tests D) (x : ℝ) :
    meets (M.pol w) ((p,s)::l) x ↔ sign M.up (w,x) p = s ∧ meets (M.pol w) l x := by
  simp only [RealDec.meets,List.forall_mem_cons,sign,RingData.up_ev,atP]

variable [DecidableEq D]

theorem lookup_ok (p : List D) (s : ℤ) (l : Tests D) (m : lookup p l = some s)
    (x : ℝ) (v : meets (M.pol w) l x) : sign M.up (w,x) p = s := by
  induction l with
  | nil => simp [lookup] at m
  | cons a l ih =>
    obtain ⟨q,z⟩ := a
    rw [lookup] at m
    rw [meets_cons] at v
    by_cases t : p = q
    · rw [if_pos t] at m
      rw [t,← Option.some.inj m]
      exact v.1
    exact ih (by rwa [if_neg t] at m) v.2

theorem walk_ok (p : Tree (List D) Bool) (l : Tests D) :
    Tree.run (sign M w) ((ops M).walk p l) = true ↔
      ∃ x, meets (M.pol w) l x ∧ Tree.run (sign M.up (w,x)) p = true := by
  induction p generalizing l with
  | done b =>
    cases b <;> simp [Ops.walk,feasible_ok]
  | ask p f ih =>
    rw [Ops.walk]
    have result (s : ℤ) (u : ∀ x, meets (M.pol w) l x → sign M.up (w,x) p = s) :
        Tree.run (sign M w) ((ops M).walk (f s) l) = true ↔
          ∃ x, meets (M.pol w) l x ∧
            Tree.run (sign M.up (w,x)) (.ask p f) = true := by
      rw [ih]
      exact exists_congr fun x => and_congr_right fun h => by rw [Tree.run,u x h]
    cases p with
    | nil =>
      apply result 0
      intro x _
      rw [sign,RingData.up_ev,RingData.pol_nil,eval_zero,sg_zero]
    | cons d p =>
      cases p with
      | nil =>
        change Tree.run (sign M w) ((ops M).walk (f (sign M w d)) l) = true ↔ _
        apply result
        intro x _
        simp [sign,RingData.up_ev]
      | cons a b =>
        let t := d::a::b
        simp only [dispatch]
        cases g : lookup (d::a::b) l with
        | some s => exact result s (lookup_ok M w _ _ _ g)
        | none =>
          simp only [Tree.run_either,Bool.or_eq_true,ih,meets_cons]
          constructor
          · rintro (⟨x,⟨h,v⟩,k⟩|⟨x,⟨h,v⟩,k⟩|⟨x,⟨h,v⟩,k⟩) <;>
              exact ⟨x,v,by rw [Tree.run,h]; exact k⟩
          rintro ⟨x,v,k⟩
          rw [Tree.run] at k
          rcases sg_trichotomy (M.up.ev (w,x) t) with h|h|h
          · exact Or.inl ⟨x,⟨h,v⟩,by rwa [← h]⟩
          · exact Or.inr (Or.inl ⟨x,⟨h,v⟩,by rwa [← h]⟩)
          exact Or.inr (Or.inr ⟨x,⟨h,v⟩,by rwa [← h]⟩)

theorem project_ok (p : Tree (List D) Bool) :
    Tree.run (sign M w) ((ops M).project p) = true ↔
      ∃ x, Tree.run (sign M.up (w,x)) p = true := by
  rw [Ops.project,walk_ok]
  simp [meets]

end RealEngine
end
#print axioms RealEngine.project_ok
