import FinitePalette

/-! # Ball certificates from finite pieces of a colour sequence

Every query submitted to real arithmetic uses only ordinary finite data.
No decision procedure with an infinite real or colour oracle is used.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open LocalReadout LastTest FullImage RationalSetup EffectiveBoard TransferCE
open FieldProgram PositiveInfo Filter Set Topology
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet}
  {D : Dirs} {R : ℝ}

def Proofs (A : ℕ → Prop) (f : ℕ → Tri → Prop) :=
  Pos A (fun b : CEBalls.B =>
    ∀ y, dist y (FieldProgram.center b) < CEBalls.rad b.2.2 → f b.2.2 y)

def LocalBalls (A : ℕ → Prop) (U : Tri → Prop) :=
  ∃ f : ℕ → Tri → Prop, Proofs A f ∧
    (∀ n x, f n x → U x) ∧
    ∀ x, U x → ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, f n y

theorem of_patch {U : Tri → Prop} (h : Patch U) : LocalBalls A U := by
  obtain ⟨f,t,v,w⟩ := h
  have a := cube.pre ((Computable.const (0:ℕ)).pair (Computable.id (α := CEBalls.B)))
  have b := t.pre (Computable.snd.comp (Computable.snd (α := ℕ) (β := RatTest.Vertex × ℕ)))
  exact ⟨_,Pos.of_computable (spatial unbounded_computable (a.imp b)),v,w⟩

theorem open_in {d : ℕ} {U : Tri → Prop} (h : LocalBalls A U) (e : 3 ≤ d) :
    OpenIn A {x | U (project3 e x)} := by
  obtain ⟨f,t,v,w⟩ := h
  exact ⟨_,t,FieldProgram.covered v w e⟩

def panel (s : Size k) (D : Dirs) (R : ℝ) (j : Shift) (l : Name J T) (boxed : Bool)
    (n : ℕ) (c : ℕ → T) (y : Tri) :=
  (boxed = true → CrossReadout.Box n (proj D R y)) ∧ shade (baseCheck s n c l) j (proj D R y)

theorem panel_proofs [Finite T] (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (j : Shift) (l : Name J T) (boxed : Bool) {c : ℕ → T} (h : Palette A c) :
    Proofs A (fun n => panel s D R j l boxed n c) := by
  let _ : Primcodable T := Primcodable.ofEquiv _ (Finite.equivFin T)
  let X := CEBalls.B × List T
  let seq := fun z : X => fun m => z.2.getD m (c 0)
  let length := fun z : X => z.1.2.2
  have a := Primrec.fst (α := CEBalls.B) (β := List T)
  have n : Computable length := (Primrec.snd.comp (Primrec.snd.comp a)).to_comp
  have colours : Colours seq := by
    intro t
    exact (Primrec.eq.comp ((Primrec.list_getD _).comp (Primrec.snd.comp Primrec.fst)
      Primrec.snd) (Primrec.const t)).computablePred
  have t : Test (fun z : X => fun p => panel s D R j l boxed (length z) (seq z) p.2) := by
    obtain ⟨x,y,w⟩ := axes (α := X) hd hr j
    have u := (Term.zero.lt w).and (base (x.div w) (y.div w) n q.width colours l)
    have z : ComputablePred (fun _ : X => boxed = true) := (Primrec.eq.comp (Primrec.const boxed) (Primrec.const true)).computablePred
    exact ((Test.bool z).imp (inside hd hr n)).and u
  have v := cube.pre ((Computable.const (0:ℕ)).pair a.to_comp)
  have z := spatial (P := fun a : X => fun y => dist y (FieldProgram.center a.1) < CEBalls.rad (length a) →
    panel s D R j l boxed (length a) (seq a) y) unbounded_computable (v.imp t)
  have same (b : CEBalls.B) (L) (e : Prefix c (b,L)) (y : Tri) :
      panel s D R j l boxed b.2.2 (seq (b,L)) y ↔ panel s D R j l boxed b.2.2 c y :=
    and_congr_right fun _ => and_congr_right fun _ =>
      panel_match (fun m w => (e m (List.mem_range.mpr (Nat.lt_succ_of_le w))).symm) _ _ _
  apply ((prefix_positive h).and (Pos.of_computable z)).ex.congr
  intro b
  constructor
  · rintro ⟨L,m,g⟩ y a
    exact (same b L m y).mp (g y a)
  intro g
  obtain ⟨L,m⟩ := prefix_exists c b
  exact ⟨L,m,fun y a => (same b L m y).mpr (g y a)⟩

#print axioms panel_proofs
end RealizationDegrees
end
