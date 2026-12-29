import ExecutableProjection
import RayReport

/-! # A concrete stopping algorithm following just the eventual branch

The cutoff of a node covers its own sign and the cutoff of its eventual
successor. Unrealized subtrees do not enter the bound.
-/
namespace RealEngine

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2
abbrev P4 := List P3
abbrev Program := Tree P4 Bool
abbrev Spatial := Tree P3 Bool
abbrev Ray := Tree P1 Bool

def ground (p : Tree ℤ Bool) := Tree.run RayCore.sign p
def decide3 (p : Spatial) :=
  ground (Ops.ints.project (Ops.ints.up.project (Ops.ints.up.up.project p)))

def collapse (p : Program) : Ray :=
  Ops.ints.up.project (Ops.ints.up.up.project (Ops.ints.up.up.up.project p))

def atNat (p : Ray) (n : ℕ) :=
  Tree.run (fun c => RayCore.sign (RayCore.horner c n)) p

def future : Ray → ℕ × Bool
  | .done b => (0,b)
  | .ask c next =>
    let h := RayCore.height c + 1
    let r := future (next (RayCore.sign (RayCore.horner c h)))
    (max h r.1,r.2)

end RealEngine

open RealDec
noncomputable section
namespace RealEngine

def holds3 (p : Spatial) (x y z : ℝ) :=
  Tree.run (sign RealDec.ground.up.up.up ((((),x),y),z)) p = true

def holds (p : Program) (t x y z : ℝ) :=
  Tree.run (sign RealDec.ground.up.up.up.up (((((),t),x),y),z)) p = true

def event (p : Program) (t : ℝ) := ∃ x y z : ℝ, holds p t x y z

theorem ground_eq : RayCore.sign = sign RealDec.ground () :=
  funext fun a => (RayCore.sign_cast a).symm

theorem decide3_ok (p : Spatial) : decide3 p = true ↔ ∃ x y z : ℝ, holds3 p x y z := by
  rw [decide3,ground,ground_eq,← ops_ground,← ops_up,← ops_up,project_ok]
  exact exists_congr fun x => (project_ok _ _ _).trans
    (exists_congr fun y => project_ok _ _ _)

theorem atNat_ok (p : Ray) (n : ℕ) :
    atNat p n = Tree.run (sign RealDec.ground.up ((),n)) p := by
  have f : (fun c => RayCore.sign (RayCore.horner c n)) = sign RealDec.ground.up ((),n) :=
    funext fun c => by
      change _ = sg (RayCore.value c n)
      rw [← RayCore.horner_eq,RayCore.sign_cast]
  exact congrArg (fun s => Tree.run s p) f

theorem future_ok (p : Ray) (t : ℝ) (h : ((future p).1:ℝ) ≤ t) :
    Tree.run (sign RealDec.ground.up ((),t)) p = (future p).2 := by
  induction p with
  | done => rfl
  | ask c next ih =>
    simp only [future,Nat.cast_max,Nat.cast_add,Nat.cast_one,max_le_iff] at h ⊢
    have v : sign RealDec.ground.up ((),t) c =
        RayCore.sign (RayCore.horner c (RayCore.height c + 1)) := by
      change sg (RayCore.value c t) = _
      rw [RayCore.sign_fixed c (y := ↑(RayCore.height c+1:ℕ)) h.1 (by simp),
        ← RayCore.horner_eq,RayCore.sign_cast]
    rw [Tree.run,v]
    exact ih _ h.2

theorem collapse_ok (p : Program) (t : ℝ) :
    Tree.run (sign RealDec.ground.up ((),t)) (collapse p) = true ↔ event p t := by
  rw [collapse,← ops_ground,← ops_up,← ops_up,← ops_up,project_ok]
  exact exists_congr fun x => (project_ok _ _ _).trans
    (exists_congr fun y => project_ok _ _ _)

theorem at_event (p : Program) (n : ℕ) : atNat (collapse p) n = true ↔ event p n := by
  rw [atNat_ok,collapse_ok]

theorem eventual_event (p : Program) (t : ℝ) (h : ((future (collapse p)).1:ℝ) ≤ t) :
    event p t ↔ (future (collapse p)).2 = true := by
  rw [← collapse_ok,future_ok _ _ h]

end RealEngine
end
#print axioms RealEngine.decide3_ok
#print axioms RealEngine.at_event
#print axioms RealEngine.eventual_event
