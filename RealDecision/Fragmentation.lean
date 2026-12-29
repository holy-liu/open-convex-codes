import Barriers
import ExcludedLevel

/-! # A criterion for infinitely many components of an entire atom -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Filter Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {F : Frame (H d)} {G : Set (H d)}

/-- The two copies must agree on the central hyperplane.
The positivity assertion holds on the original set without a plane
restriction. -/
structure Copies (F : Frame (H d)) (A A' : Set (Space d)) : Prop where
  main : OpenCone (hom A)
  copy : OpenCone (hom A')
  first : F.a ∈ closure (hom A)
  second : F.bx ∈ closure (hom A')
  same : ∀ q, F.z q = 0 → (q ∈ hom A ↔ q ∈ hom A')
  weight : ∀ u ∈ A, 0 < F.w (u,1)

theorem Copies.pair {F : Frame (H 3)} {A A' : Set (Space 3)} (h : Copies F A A') :
    Pair F (hom A) (hom A') := ⟨h.main,h.copy,h.first,h.second,h.same⟩

theorem cuts {F : Frame (H 3)} {G : Set (H 3)} (s : Seed F G)
    (hy : 0 < F.vy.2) {A A' B B' C : Set (Space 3)}
    (a : Copies F A A') (b : Copies F B B')
    (sub : C ⊆ A \ B) (off : C ⊆ A' \ B')
    (v : visits s C) (w : visits s (B \ A)) : Fragmented C := by
  have la := visits.limit s (A := A) (Frequently.mono v fun _ h => ⟨h.1,(sub h.2).1⟩) hy a.main
  have lb := visits.limit s (A := B) (Frequently.mono w fun _ h => ⟨h.1,h.2.1⟩) hy b.main
  obtain ⟨k,hk⟩ := Frequently.exists v
  have old : s.X k ∈ hom A := ⟨hk.1,(sub hk.2).1⟩
  apply gaps (cut_continuous (F := F) fun u h => a.weight u (sub h).1)
  · exact Frequently.mono v fun n h => ⟨_,h.2,cut_site s n h.1⟩
  apply (Frequently.and_eventually w (eventually_ge_atTop k)).mono
  rintro n ⟨m,kn⟩ ⟨u,hu,eq⟩
  have l := sub hu
  have r := off hu
  exact excluded s a.pair b.pair la lb kn old
    ⟨⟨m.1,m.2.1⟩,fun c => m.2.2 c.2⟩ ((mk_hom _).mpr l.1) ((mk_hom _).mpr r.1)
      (fun t => l.2 ((mk_hom _).mp t)) (fun t => r.2 ((mk_hom _).mp t)) (a.weight u l.1) eq

/-- In dimension three no restriction to the sampled section is necessary. -/
theorem fragmented_atom (s : Seed F G) (hy : 0 < F.vy.2)
    {A A' B B' C : Set (Space d)} (a : Copies F A A') (b : Copies F B B')
    (sub : C ⊆ A \ B) (off : C ⊆ A' \ B')
    (v : visits s C) (w : visits s (B \ A)) :
    Fragmented (C ∩ plane s) ∧ (d = 3 → Fragmented C) := by
  constructor
  · have h := many_parts s hy a.main b.main sub v w
    have t : C ∩ plane s ⊆ {u | 0 < F.w (u,1)} := fun u m => a.weight u (sub m.1).1
    rwa [inter_eq_left.mpr t] at h
  rintro rfl
  exact cuts s hy a b sub off v w

#print axioms fragmented_atom
end CurveSplit
end
