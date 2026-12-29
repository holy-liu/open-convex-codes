import LegalTemplates

/-! # Realizing all feasible exterior measurements -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry RelayBoard FaceProgram
namespace FiniteBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e C N : ℕ} {v : Candidate}
    {i : Option J}

abbrev Samples (J T : Type) := Seed (Probe (Option J)) T

def palette [DecidableEq T] (z : Samples J T) (j : Probe (Option J)) (t : Shade T) :=
  decide (z.color j = t)

def paint [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J) (q : ℕ)
    (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e C : ℕ) (z : Samples J T) :=
  hot l (options js) (axis q k) w v i e C z.use z.initial z.step (palette z)

def outside [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J) (q : ℕ)
    (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e C N K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) : Sweep (Pixel (Option J) (Shade T) l e) :=
  (cold l (options js) (axis q k) w v i e N).union
    ((templates js k edge c q (20*K) (probes (options js))).bind (paint l js q k w v i e C))

noncomputable section
def scene (s : Size (axis q k)) (l : List Six) (v : Candidate) (i : Option J) (e C : ℕ)
    (U : Set (Probe (Option J))) (m d : U → ℕ) (x : U → Cell T) :=
  Images s l v i e U (move m d C) x (fun _ => True)

def outerWords (s : Size (axis q k)) (l : List Six) (v : Candidate) (i : Option J)
    (e C N K : ℕ) (r : Rules J T) :=
  (FullImage.lift (tests l) e '' coldWords s (tests l) i (sectionAt v) N) ∪
    {y | ∃ (U : Set (Probe (Option J))) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
      Regular q k (20*K) m d ∧ Feasible q k r m d x ∧ y ∈ scene s l v i e C U m d x}

variable [DecidableEq J] [DecidableEq T]

theorem paint_ok (h : Listed js) (a : (w:ℝ) = s.d.e) (z : Samples J T) :
    Renders Shade.read (paint l js q k w v i e C z) (scene s l v i e C z.U z.m z.d z.x) := by
  unfold paint scene
  refine hot_ok (z := z.x) (opts h) a ?_
  intro j t
  change decide (z.color j.val = t) = true ↔ (z.color j.val).read = t.read
  rw [decide_eq_true_eq,Shade.injective.eq_iff]

theorem outside_ok (h : Law js edge r) (a : (w:ℝ) = s.d.e) :
    Renders Shade.read (outside l js q k w v i e C N K edge c) (outerWords s l v i e C N K r) := by
  have z : Listed js := h.all
  apply (cold_ok (opts z) a).union
  refine Renders.bind (fun b _ => paint_ok z a b) ?_
  intro y
  exact (enumerates (k := k) (q := q) (H := 20*K) h c (probes_ok (opts z))
    (fun U m d x => y ∈ scene s l v i e C U m d x)).symm

end
end FiniteBoard
#print axioms FiniteBoard.outside_ok

/-! # Incidence lists for a numerical board -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry RelayBoard FaceProgram
namespace FiniteBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e C N : ℕ} {v : Candidate}
    {i : Option J}

def numbering (l : List Six) (e : ℕ) (axes : Catalogue J) (c : Catalogue T) :=
  labels l e axes.option (alphabet c)

def blend [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J) (q : ℕ) (k : J → ℕ)
    (w : ℚ) (v : Candidate) (i : Option J) (e C N K : ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (z : ℕ → Shade T) :=
  (interior l (options js) (axis q k) w v i e N (fun n u => decide (z n = u))).union
    (outside l js q k w v i e C N K edge c)

def compute [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J) (q : ℕ) (k : J → ℕ)
    (w : ℚ) (v : Candidate) (i : Option J) (e C N K : ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (z : ℕ → Shade T) (h : Listed js) :=
  (numbering l e (Catalogue.fromList js h) c).pack (blend l js q k w v i e C N K edge c z)

def thresholdFor [DecidableEq J] (l : List Six) (js : List J) (q : ℕ) (k : J → ℕ)
    (w : ℚ) (v : Candidate) (K : ℕ) :=
  cutoffFor l (options js) (axis q k) w v (startBound q (20*K)) (strideBound q (20*K))

noncomputable section
variable [DecidableEq J] [DecidableEq T]
variable {u : Rules (Option J) (Cell T)} {z : ℕ → Shade T}

theorem blend_ok (h : Law js edge r) (b : Bounds (axis q k) K) (a : (w:ℝ) = s.d.e)
    (g : Run (axis q k) u) (t : ∀ n, (z n).read = g.val n) :
    Renders Shade.read (blend l js q k w v i e C N K edge c z)
      (whole s (tests l) i (sectionAt v) e g 0 '' box (sectionAt v) N ∪
        outerWords s l v i e C N K r) := by
  refine Renders.union (interior_ok (opts h.all) b a g ?_) (outside_ok h a)
  intro n y
  rw [decide_eq_true_eq,← t,Shade.injective.eq_iff]

omit [DecidableEq T] in
theorem steady (h : Listed js) (a : (w:ℝ) = s.d.e)
    (U : Set (Probe (Option J))) (m d : U → ℕ) (x : U → Cell T)
    (y : Outer (Option J) (Cell T) (tests l)) (p : Regular q k (20*K) m d)
    {t u : ℕ} (ht : thresholdFor l js q k w v K ≤ t)
    (hu : thresholdFor l js q k w v K ≤ u) :
    (∃ z, witness s (tests l) i U (move m d t) x y (sectionAt v z)) ↔
      ∃ z, witness s (tests l) i U (move m d u) x y (sectionAt v z) := by
  exact ⟨fun ⟨z,b⟩ => send (opts h) a p.small p.step i x y ht hu z b,
    fun ⟨z,b⟩ => send (opts h) a p.small p.step i x y hu ht z b⟩

end
end FiniteBoard
#print axioms FiniteBoard.blend_ok
#print axioms FiniteBoard.steady

