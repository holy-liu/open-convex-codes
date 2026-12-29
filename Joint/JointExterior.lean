import ProjectionPairs
import JointWitness

/-! # The exterior of the clipped chart is a bounded observation system -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen FullImage
open RelayBoard Set
open scoped Classical
noncomputable section
namespace ExteriorGeometry
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {K q : ℕ}

def emptyCells (J T : Type) : ↥(∅ : Set (Probe J)) → T :=
  fun i => False.elim (notMem_empty _ i.property)

def coldWords (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large) (N : ℕ) :
    Set (Outer J T S) :=
  {w | ∃ z ∉ box f N, witness s S i ∅ (fun _ => 0) (emptyCells J T) w (f z)}

theorem cold_iff (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large) (N : ℕ)
    (a : Run k r) (w : Outer J T S) : w ∈ coldWords s S i f N ↔
    ∃ z ∉ box f N, (∀ l, ¬ active k (f z).1.1 l) ∧ small s S i f a 0 z = w := by
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  have v := witness_iff s S i ∅ (fun _ => 0) (emptyCells J T) w (f z) a
    (fun l => (notMem_empty _ l.property).elim)
  simp only [Nat.cast_zero,mem_empty_iff_false,iff_false] at v
  rw [v]
  exact and_congr_right fun _ => ⟨And.right,fun e => ⟨fun l => (notMem_empty _ l.property).elim,e⟩⟩

def system (h : Separate q k) (b : Bounds (axis q k) K) (s : Size (axis q k))
    (S : TestSet) (i : Option J) (f : Slice.Tri → Large) (r : Rules J T) :
    Observation (Probe (Option J)) (Outer (Option J) (Cell T) S) q k r (20*K) where
  seen N L := small s S i f (L.run h) 0 '' (box f N)ᶜ
  cold := coldWords s S i f
  accepts U n x w := ∃ z, witness s S i U (fun l => n l) x w (f z)
  capture := cap K
  limit := lim
  fixed := by
    intro N L w y
    obtain ⟨z,o,_,e⟩ := (cold_iff s S i f N (L.run h) w).mp y
    exact ⟨z,o,e⟩
  cover := by
    intro B N bn L w y no
    obtain ⟨z,o,e⟩ := y
    let p := (f z).1.1
    let U : Set (Probe (Option J)) := {l | active (axis q k) p l}
    let n := fun l : U => addr (axis q k) p l.val
    have liveU : Nonempty U := by
      by_contra g
      apply no
      exact (cold_iff s S i f N (L.run h) w).mpr ⟨z,o,fun l u => g ⟨⟨l,u⟩⟩,e⟩
    refine ⟨U,liveU,n,?_,?_,z,?_⟩
    · intro l
      exact lt_of_not_ge fun v => o (CrossReadout.grows bn (active.capture b l.property v))
    · exact fun l u => compare_active b l.property u.property
    · apply (witness_iff s S i U n _ w (f z) (L.run h) (fun _ => rfl)).mpr
      exact ⟨fun _ => Iff.rfl,fun _ => rfl,e⟩
  sound := by
    intro N U a n x w y big L g
    obtain ⟨z,o⟩ := y
    obtain ⟨d,e,y⟩ := (witness_iff s S i U n x w (f z) (L.run h) g).mp o
    refine ⟨z,?_,y⟩
    obtain ⟨l⟩ := a
    intro v
    have g0 := ((d _).mpr l.property).limit b v
    rw [e l] at g0
    exact (big l).not_ge g0

theorem single_exterior [Finite J] [Finite T]
    (h : Separate q k) (b : Bounds (axis q k) K) (s : Size (axis q k))
    (S : TestSet) (i : Option J) (f : Slice.Tri → Large) (r : Rules J T)
    {C N : ℕ} (z : (system h b s S i f r).Stable C)
    (l : cap K (farBound q (20*K) C) ≤ N)
    (L : Layout q k r) (B : ℕ) :
    ∃ V, Extension h L V ∧ Keeps L V B ∧
      small s S i f (V.run h) 0 '' (box f N)ᶜ = (system h b s S i f r).table C N :=
  (system h b s S i f r).exact_table h z l L B

end ExteriorGeometry
end

#print axioms ExteriorGeometry.single_exterior

