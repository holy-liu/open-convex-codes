import RoofSignals

/-! # Commuting finite unions with a settled sequence of tests -/
open Filter Set TailLimits RealEngine
open scoped Classical
namespace TailLimits
variable {A : Type} {S : Set A}

theorem finite_choice (h : S.Finite) {p : A → ℕ → Prop} (g : ∀ i ∈ S, Settles (p i)) :
    (∀ᶠ n in atTop, ∃ i ∈ S, p i n) ↔ ∃ i ∈ S, ∀ᶠ n in atTop, p i n := by
  constructor
  · intro z
    by_contra b
    have u : ∀ᶠ n in atTop, ∀ i ∈ S, ¬p i n :=
      (eventually_all_finite h).mpr fun i e =>
        (g i e).resolve_left fun t => b ⟨i,e,t⟩
    obtain ⟨n,⟨i,v,a⟩,x⟩ := (z.and u).exists
    exact x i v a
  rintro ⟨i,v,t⟩
  exact t.mono fun _ z => ⟨i,v,z⟩

open DoubleLimit
variable {p : A → Program} {q : Program} {f : A → ℕ → ℕ → Prop} {P : ℕ → ℕ → Prop}

theorem one_step (h : S.Finite) (g : ∀ i, Implements (f i) (p i) q)
    (v : ∀ j t, P j t ↔ ∃ i ∈ S, f i j t) (j : ℕ) :
    (∀ᶠ t in atTop, P j t) ↔ ∃ i ∈ S, ∀ᶠ t in atTop, f i j t :=
  (eventually_congr (Eventually.of_forall (v j))).trans
    (finite_choice h (fun i _ => (g i).fixed j))

theorem first_choice (h : S.Finite) (g : ∀ i, Implements (f i) (p i) q)
    (v : ∀ j t, P j t ↔ ∃ i ∈ S, f i j t) :
    First P ↔ ∃ i ∈ S, First (f i) :=
  (eventually_congr (Eventually.of_forall (one_step h g v))).trans
    (finite_choice h (fun i _ => (g i).outer))

theorem last_choice (h : S.Finite) (g : ∀ i, Implements (f i) (p i) q)
    (v : ∀ j t, P j t ↔ ∃ i ∈ S, f i j t) :
    Last P ↔ ∃ i ∈ S, Last (f i) := by
  have l (t) : (∀ᶠ j in atTop, P j t) ↔ ∃ i ∈ S, ∀ᶠ j in atTop, f i j t :=
    (eventually_congr (Eventually.of_forall fun j => v j t)).trans
      (finite_choice h (fun i _ => (g i).flip.fixed t))
  exact (eventually_congr (Eventually.of_forall l)).trans
    (finite_choice h (fun i _ => (g i).flip.outer))

theorem early_bound (h : S.Finite) (g : ∀ i, Implements (f i) (p i) q)
    (v : ∀ j t, P j t ↔ ∃ i ∈ S, f i j t) {j : ℕ}
    (c : ∀ i ∈ S, (report (p i) q).1 ≤ j) (z : ∀ᶠ t in atTop, P j t) :
    First P := by
  obtain ⟨i,u,b⟩ := (one_step h g v j).mp z
  exact (first_choice h g v).mpr ⟨i,u,((g i).cut j (c i u)).mp b⟩

end TailLimits
#print axioms TailLimits.first_choice
#print axioms TailLimits.last_choice
#print axioms TailLimits.early_bound

/-! # All words are covered by complete signal records -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

open Filter Set
open scoped Classical
noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ} {j t : ℕ} {z : XYZ} {a : Answer J}

def possible [DecidableEq J] (l : List Six) (js : List J) (s : Size k)
    (i : J) (U : Set (Probe J)) (x : U → T) (w : Outer J T (tests l)) :=
  {a | a ∈ answers l js ∧ HasWord l s i U x w a}

theorem possible_finite [DecidableEq J] (l : List Six) (js : List J) (s : Size k)
    (i : J) (U : Set (Probe J)) (x : U → T) (w : Outer J T (tests l)) :
    (possible l js s i U x w).Finite := by
  exact ((answers l js).list.finite_toSet).subset fun _ g => Sweep.mem_list.mpr g.1

def target (l : List Six) (s : Size k) (v : Candidate) (i : J) (U : Set (Probe J))
    (m d : U → ℕ) (x : U → T) (w : Decorated J T (tests l)) (j : ℕ) :=
  Trial (sectionAt v) w.2 (fun z =>
    witness s (tests l) i U (FaceProgram.move m d j) x w.1 (sectionAt v z))

theorem by_record [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (i : J) (x : U → T) (w : Decorated J T (tests l)) (j t : ℕ) :
    target l s v i U m d x w j t ↔ ∃ a ∈ possible l js s i U x w.1,
      DoubleLimit.run (pack l js k q v (affine (pad U m) (pad U d)) a)
        (gate v (flagCode w.2)) j t := by
  constructor
  · rintro ⟨z,b,e⟩
    obtain ⟨a,g,f⟩ := complete c l s (sectionAt v z) (extendNum U (FaceProgram.move m d j))
    exact ⟨a,⟨g,(hasWord_ok i x w.1 f).mpr b⟩,
      (gate_run ..).mpr ⟨z,(along_ok c h).mpr f,e⟩⟩
  rintro ⟨a,⟨_,g⟩,b⟩
  obtain ⟨z,u,e⟩ := (gate_run ..).mp b
  exact ⟨z,(hasWord_ok i x w.1 ((along_ok c h).mp u)).mp g,e⟩

end
end RoofObservation
#print axioms RoofObservation.by_record

/-! # One executable cutoff uniform in the bad predicate, palette and word -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage FaceProgram
namespace RoofObservation
variable {J T : Type} {k : J → ℕ}

def options4 := Sweep.cross Sweep.bits Sweep.bits
theorem four (u : Bool × Bool) : u ∈ options4 := by
  rcases u with ⟨b,d⟩
  simp [options4]

def pairs [DecidableEq J] (l : List Six) (js : List J) :=
  Sweep.cross (answers l js) options4

def effort (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (z : Motion J) (y : Answer J × (Bool × Bool)) :=
  (DoubleLimit.report (pack l js k q v (affine z.1 z.2) y.1) (gate v y.2)).1

def cornerAt [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (z : Motion J) :=
  (pairs l js).top (effort l js k q v z)

def cutoff [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (B D : ℕ) :=
  (motions js B D).top (cornerAt l js k q v)

open Filter Set TailLimits
noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
    {U : Set (Probe J)} {m d : U → ℕ} {B D : ℕ} {j : ℕ}

theorem cutoff_le [DecidableEq J] (c : Listed js)
    (bm : ∀ i, m i ≤ B) (bd : ∀ i, d i ≤ D)
    {a : Answer J} (g : a ∈ answers l js) (u : Bool × Bool) :
    effort l js k q v (pad U m,pad U d) (a,u) ≤
      cutoff l js k q v B D := by
  have b := Sweep.le_top (cornerAt l js k q v)
    ((motions_ok c).mpr ⟨pad_le bm,pad_le bd⟩)
  have y : (a,u) ∈ pairs l js := Sweep.mem_cross.mpr ⟨g,four u⟩
  have p := Sweep.le_top (effort l js k q v (pad U m,pad U d)) y
  unfold cutoff
  exact p.trans b

theorem uniform [DecidableEq J] (c : Listed js) (h : (q:ℝ) = s.d.e)
    (bm : ∀ i, m i ≤ B) (bd : ∀ i, d i ≤ D)
    (i : J) (x : U → T) (w : Decorated J T (tests l))
    (r : cutoff l js k q v B D ≤ j) (b : ∀ᶠ t in atTop, target l s v i U m d x w j t) :
    First (target l s v i U m d x w) := by
  apply early_bound (possible_finite l js s i U x w.1)
    (fun _ _ _ => Iff.rfl) (by_record (m := m) (d := d) c h i x w) _ b
  exact fun _ z => (cutoff_le c bm bd z.1 _).trans r

theorem stable {I : Type} {k₀ : I → ℕ} {r : Rules I T} {c K : ℕ}
    [DecidableEq I] {axes : List (Option I)}
    (h : RelayBoard.Separate c k₀) (b : Bounds (RelayBoard.axis c k₀) K)
    {s : Size (RelayBoard.axis c k₀)} (d : Listed axes) (e : (q:ℝ) = s.d.e)
    (l : List Six) (v : Candidate) (i : Option I) :
    (sweep h b s (tests l) i (sectionAt v) r (compiled h b d e l v i)).Stable
      (cutoff l axes (RelayBoard.axis c k₀) q v
        (RelayBoard.startBound c (20*K)) (RelayBoard.strideBound c (20*K))) := by
  intro U m n x w a j z p
  exact uniform d e a.small a.step i x w z p

end
end RoofObservation
#print axioms RoofObservation.cutoff_le
#print axioms RoofObservation.stable

