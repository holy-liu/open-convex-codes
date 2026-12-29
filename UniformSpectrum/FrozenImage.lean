import PositiveClosure
import RelativeOpen

/-! # Freezing a maximal exact image by fixing finitely many path values

For a fixed partial program, consider all total binary extensions.
Pick a realization with an inclusion-maximal word set among these runs.
One witness point for each word freezes the entire code on a cylinder.
-/
open Filter GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open LocalReadout FullImage EffectiveBoard TransferCE BinaryExtension RealDec Set
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {e : ℕ} {u : Kit} {s : Size u.k} {S : TestSet}

/-- The finite prefix is allowed to depend on the program. -/
abbrev Paths (e : ℕ) := {g : ℕ → ℕ // Path (program e) g}

def agree (n : ℕ) (a b : Paths e) := ∀ j ≤ n, a.val j = b.val j

theorem freeze_range {X W : Type} [Finite W] (w : Paths e → X → W)
    (h : ∀ a x, ∀ᶠ n in atTop, ∀ b, agree n a b → w a x = w b x) :
    ∃ a n, ∀ b, agree n a b → range (w b) = range (w a) := by
  let H : Set (Set W) := range (fun a => range (w a))
  obtain ⟨f,t⟩ := BinaryExtension.inhabited (program e)
  have ne : H.Nonempty := ⟨_,⟨f,t⟩,rfl⟩
  obtain ⟨C,⟨a,rfl⟩,m⟩ := Set.Finite.exists_maximalFor id H (Set.toFinite _) ne
  have v : ∀ᶠ n in atTop, ∀ c ∈ range (w a), ∀ b, agree n a b → c ∈ range (w b) := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    rintro _ ⟨x,rfl⟩
    exact (h a x).mono fun n k b z => ⟨x,(k b z).symm⟩
  obtain ⟨n,l⟩ := v.exists
  refine ⟨a,n,fun b t => ?_⟩
  have i : range (w a) ⊆ range (w b) := fun _ k => l _ k b t
  exact Set.Subset.antisymm (m ⟨b,rfl⟩ i) i

def board (u : Kit) (a : Paths e) := u.run e 0 a.property

theorem local_color (a : Paths e) (t : u.T) (x y : ℝ) :
    ∀ᶠ n in atTop, ∀ b, agree n a b →
      (Color (board u a).val t x y ↔ Color (board u b).val t x y) := by
  obtain ⟨N,h⟩ := exists_nat_gt x
  have bound : x ≤ 2*((N:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have v : ∀ᶠ n in atTop, ∀ m ≤ budget N, Tape.point m 1 ≤ n :=
    (eventually_all_finite (finite_Iic (budget N))).mpr (fun m _ => eventually_ge_atTop _)
  filter_upwards [v] with n k b e'
  apply same_colour t bound
  intro m hm
  simp only [board,Kit.run,Kit.cells,e' _ (k _ hm)]

theorem local_panel (a : Paths e) (j : Shift) (p : Space) (l : Name u.J u.T) :
    ∀ᶠ n in atTop, ∀ b, agree n a b →
      (shade (mainField s (board u a) l) j p ↔ shade (mainField s (board u b) l) j p) := by
  let x := j.xx p / j.ww p
  let y := j.yy p / j.ww p
  rcases l with v|⟨t,_|⟨i,_|_⟩⟩
  · rcases v with (_|_)|(_|_) <;> exact Eventually.of_forall (fun _ _ _ => Iff.rfl)
  · exact (local_color a t x (y-1/100+s.d.e)).mono fun _ z b h => and_congr_right fun _ => z b h
  · exact (local_color a t x (y/(u.k i:ℝ)^2-1/100+s.d.e)).mono fun _ z b h =>
      and_congr_right fun _ => z b h
  exact (local_color a t (x/(u.k i:ℝ)) (y/(u.k i:ℝ)^2-1/100+s.d.e)).mono fun _ z b h =>
    and_congr_right fun _ => z b h

def image (u : Kit) (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ) (a : Paths e) :=
  whole s S 0 (clip D R) e (board u a) 0

theorem frozen (u : Kit) (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ) (e : ℕ) :
    ∃ a : Paths e, ∃ n, ∀ b, agree n a b →
      range (image u s S D R b) = range (image u s S D R a) := by
  apply freeze_range
  intro a x
  let p := clip D R x
  have v : ∀ᶠ n in atTop, ∀ j l, ∀ b : Paths e, agree n a b →
      (shade (mainField s (board u a) l) j p.1.1 ↔ shade (mainField s (board u b) l) j p.1.1) :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => local_panel a j _ l
  filter_upwards [v] with n h b m
  refine Prod.ext ?_ rfl
  funext i
  rcases i with _|⟨_,_⟩|⟨l,j⟩
  · rfl
  · rfl
  exact propext (h j l b m)

#print axioms frozen
end RealizationDegrees
end
