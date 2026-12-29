import PairOrbit
import RelativeSerialize
import GeometryTheorems
import UniversalModel

/-! # Pair constraints are necessary and an exact image suffices -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest OrbitRead RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set
open scoped Classical
noncomputable section
namespace PairBoard
variable {L : Type} {K : Checks L} {A : ℕ → Prop} {u : Device K} {s : Size u.k} {S : TestSet}
  {D : Dirs} {R : ℝ} {e d : ℕ}

def SolvesIn (A : ℕ → Prop) (K : Checks L) :=
  ∃ e v, K.Valid e v ∧ Palette A v

theorem necessary [Finite L] {b : Drawing (u.spec s S) e (RSpace d)}
    (pr : Prepared s S) (h : Device.Presented A b) : SolvesIn A K := by
  obtain ⟨w,center,v⟩ := Device.orbit pr h
  obtain ⟨_,tail⟩ := extractParts b w center
  obtain ⟨m,a⟩ := u.activated w.partialRun tail
  have z : Palette A (fun j => u.atCell w.partialRun m j 0) := by
    intro t
    apply ((h (some (.inr (color t,.base)))).trace (v m 0)).congr
    intro j
    exact (identifies b w _ (by rw [← u.coordinate]; exact Tape.addr_reach _ _) t).symm
  exact ⟨_,_,u.extract w.partialRun a,z.map u.left⟩

theorem decode [Finite L] [Fintype u.T] (pr : Prepared s S) (C : Set (Joint u.J u.T S e))
    (h : ModelIn A d (emit (u.spec s S) e C)) : SolvesIn A K := by
  unfold emit at h
  split at h
  · next ok =>
    obtain ⟨U,v,o⟩ := h
    have l := CurveSplit.as_lists (p := (_,serial C)) (U := U) v
    obtain ⟨b,hb⟩ := recoverDrawing ok (fun x i => x ∈ U i) l.1 l.2
    apply necessary (b := b) pr
    intro j
    have eq : {x | b.b x j} = U ((ord (Option (Base u.J u.T S)) Slot e) (.inl j)) :=
      Set.ext fun x => Iff.of_eq (hb x j)
    rw [eq]
    exact o _
  exact (ExactRequest.reject.choose_spec ⟨d,by
    have a := h.ordinary
    rwa [ordinary_eq] at a⟩).elim

def wordAt (u : Device K) (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ)
    {e : ℕ} {v : ℕ → L} (a : K.Valid e v) :=
  whole s S 0 (clip D R) 0 (u.run e a) (Device.cutoff e)

theorem draw (g : Chart u.law s S 0 u.bad D R) {v : ℕ → L} (a : K.Valid e v) :
    ∃ w : Drawing (u.spec s S) 0 Tri, (fun x => (w.b x,w.g x)) = wordAt u s S D R a := by
  obtain ⟨w,b,c⟩ := g 0 (u.run e a) (Device.cutoff e) trivial (u.quiet e v)
  exact ⟨w,by rw [b,c]; rfl⟩

theorem encode [Finite L] [Fintype u.T] (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (g : Chart u.law s S 0 u.bad D R) {v : ℕ → L} (a : K.Valid e v)
    (z : Palette A v) (big : 3 ≤ d) :
    ModelIn A d (emit (u.spec s S) 0 (range (wordAt u s S D R a))) := by
  obtain ⟨w,b⟩ := draw g a
  apply serialize w (by rw [b]) big
  intro i
  have t (x) : w.b x = (wordAt u s S D R a x).1 := congrArg Prod.fst (congrFun b x)
  have q (x) : w.g x = (wordAt u s S D R a x).2 := congrArg Prod.snd (congrFun b x)
  simp_rw [t,q]
  exact relative_chart pr hd hr (u.run e a) (u.visible e z) 0 0 (Device.cutoff e) i

#print axioms decode
#print axioms encode
end PairBoard
end
