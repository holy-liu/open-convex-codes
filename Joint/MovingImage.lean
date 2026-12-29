import SafeSeeds
import StationaryPixels
import NumericalBoard
import WordGuards

/-! # Active rows from the two lists of templates -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

def padded {I : Type} (u : I → Bool) (m : I → ℕ) (j : I) :=
  if u j then m j else 0

def activeSeed [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e : ℕ) (late : Bool)
    (z : Samples J T) :=
  activeRows l (options js) (axis q k) w v i e late z.use
    (padded z.use z.initial) (padded z.use z.step) (maskB z.use (palette z))

def stageOne [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) :=
  (templates js k edge c q (20*K) (probes (options js))).bind
    (activeSeed l js q k w v i e false)

def stageTwo [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) (mark : T → Bool) :=
  (quietTemplates js k edge c q (20*K) (probes (options js)) mark).bind
    (activeSeed l js q k w v i e true)

noncomputable section

def movingWords (s : Size (axis q k)) (l : List Six) (v : Candidate) (i : Option J)
    (e K : ℕ) (r : Rules J T) (late : Bool) (bad : T → Prop) :=
  {y | ∃ (U : Set (Probe (Option J))) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
    Regular q k (20*K) m d ∧
    (if late then Quiet.Fits bad q k r m d x else Feasible q k r m d x) ∧
    y ∈ exteriorAt s l v i e late U m d x}

variable [DecidableEq J] [DecidableEq T]

theorem padded_eq {I : Type} (u : Probe I → Bool) (m : Probe I → ℕ) :
    padded u m = pad (mask u) (sub m) := by
  funext j
  by_cases h : u j = true
  · simp [padded,h,pad,show j ∈ mask u from h,sub]
  simp [padded,h,pad,show j ∉ mask u from h]

theorem seed_renders (h : Listed js) (a : (w:ℝ) = s.d.e)
    (z : Samples J T) (late : Bool) :
    Renders Shade.read (activeSeed l js q k w v i e late z)
      (exteriorAt s l v i e late z.U z.m z.d z.x) := by
  rw [activeSeed,padded_eq,padded_eq]
  refine render_active (opts h) a late (fun _ => Iff.rfl) ?_
  intro j t
  by_cases v : j ∈ mask z.use
  · have o : z.use j = true := v
    simp only [maskB,o,Bool.true_and,extendCell,dif_pos v,palette,decide_eq_true_eq]
    exact Shade.injective.eq_iff.symm
  have o : ¬z.use j = true := v
  simp [maskB,o,extendCell,v]

theorem first_rows (h : Law js edge r) (a : (w:ℝ) = s.d.e) (bad : T → Prop) :
    Renders Shade.read (stageOne l js q k w v i e K edge c) (movingWords s l v i e K r false bad) := by
  refine Renders.bind (fun z _ => seed_renders h.all a z false) ?_
  intro y
  exact (enumerates (k := k) (q := q) (H := 20*K) h c (probes_ok (opts h.all))
    (fun U m d x => y ∈ exteriorAt s l v i e false U m d x)).symm

theorem second_rows (h : Law js edge r) (a : (w:ℝ) = s.d.e)
    (b : ∀ t, mark t = true ↔ bad t) :
    Renders Shade.read (stageTwo l js q k w v i e K edge c mark)
      (movingWords s l v i e K r true bad) := by
  refine Renders.bind (fun z _ => seed_renders h.all a z true) ?_
  intro y
  exact (enumerate_quiet (k := k) (q := q) (H := 20*K) h c (probes_ok (opts h.all)) b
    (fun U m d x => y ∈ exteriorAt s l v i e true U m d x)).symm

end
end RoofObservation
#print axioms RoofObservation.first_rows
#print axioms RoofObservation.second_rows

/-! # Combining the inactive, early and late lists -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

def printedOutside [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e N K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) (mark : T → Bool) :=
  (inactive l (options js) (axis q k) w v i e N).union
    ((stageOne l js q k w v i e K edge c).union (stageTwo l js q k w v i e K edge c mark))

def margin [DecidableEq J] (l : List Six) (js : List J) (q : ℕ)
    (k : J → ℕ) (w : ℚ) (v : Candidate) (K : ℕ) :=
  cap K (farBound q (20*K) (cutoff l (options js) (axis q k) w v
    (startBound q (20*K)) (strideBound q (20*K))))

noncomputable section

def table (s : Size (axis q k)) (l : List Six) (v : Candidate) (i : Option J)
    (e N K : ℕ) (r : Rules J T) (bad : T → Prop) :=
  finalIce s l v i e N ∪
    (movingWords s l v i e K r false bad ∪ movingWords s l v i e K r true bad)

theorem table_eq (h : Separate q k) (b : Bounds (axis q k) K)
    (g : Compiled h b s (tests l) i (sectionAt v) r) :
    table s l v i e N K r bad = FullImage.lift (tests l) e ''
      outside h b s (tests l) i (sectionAt v) r g bad N := by
  rw [outside,← Set.image_comp]
  ext y
  constructor
  · rintro (⟨w,z,rfl⟩|⟨U,o,m,d,x,f,t,w,z,rfl⟩|⟨U,o,m,d,x,f,t,w,z,rfl⟩)
    · exact ⟨w,Or.inl z,rfl⟩
    · exact ⟨w,Or.inr ⟨U,o,m,d,x,f,Or.inl ⟨t,z⟩⟩,rfl⟩
    exact ⟨w,Or.inr ⟨U,o,m,d,x,f,Or.inr ⟨t,z⟩⟩,rfl⟩
  rintro ⟨w,z,rfl⟩
  rcases z with y | ⟨U,o,m,d,x,f,⟨t,z⟩|⟨t,z⟩⟩
  · exact Or.inl ⟨w,y,rfl⟩
  · exact Or.inr (Or.inl ⟨U,o,m,d,x,f,t,w,z,rfl⟩)
  exact Or.inr (Or.inr ⟨U,o,m,d,x,f,t,w,z,rfl⟩)

variable [Finite J] [Finite T] [DecidableEq J] [DecidableEq T]

theorem rendered (y : Law js edge r) (a : (w:ℝ) = s.d.e)
    (o : ∀ t, mark t = true ↔ bad t) :
    Renders Shade.read (printedOutside l js q k w v i e N K edge c mark)
      (table s l v i e N K r bad) :=
  (inactive_ok (opts y.all) a).union ((first_rows y a bad).union (second_rows y a o))

omit [DecidableEq T] in
theorem table_exact (h : Separate q k) (b : Bounds (axis q k) K)
    (y : Listed js) (a : (w:ℝ) = s.d.e) (l : List Six)
    (p : margin l js q k w v K ≤ N) (L : Layout q k r) (B : ℕ)
    {M : ℕ} (cl : Quiet.CleanFrom bad M L) :
    ∃ R, ∀ᶠ t in atTop, ∃ V, Extension h L V ∧ Keeps L V B ∧ Quiet.CleanFrom bad R V ∧
      FullImage.lift (tests l) e '' (small s (tests l) i (sectionAt v) (V.run h) t ''
        (box (sectionAt v) N)ᶜ) = table s l v i e N K r bad := by
  obtain ⟨R,z⟩ := exact_exterior h b s (tests l) i (sectionAt v) r _
    (stable h b (opts y) a l v i) p L B cl
  refine ⟨R,z.mono fun t u => ?_⟩
  obtain ⟨V,g,d,f,c⟩ := u
  exact ⟨V,g,d,f,by rw [c,table_eq h b (compiled h b (opts y) a l v i)]⟩

end
end RoofObservation
#print axioms RoofObservation.rendered
#print axioms RoofObservation.table_exact

/-! # A single list with a moving final half-space -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

def canvas [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e N K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) (mark : T → Bool) (z : ℕ → Shade T) :=
  (middle l (options js) (axis q k) w v i e N (fun n t => decide (z n = t))).union
    (printedOutside l js q k w v i e N K edge c mark)

def emitCode [DecidableEq J] [DecidableEq T] (l : List Six) (js : List J)
    (q : ℕ) (k : J → ℕ) (w : ℚ) (v : Candidate) (i : Option J) (e N K : ℕ)
    (edge : J → T → T → Bool) (c : Catalogue T) (mark : T → Bool) (z : ℕ → Shade T)
    (h : Listed js) :=
  (numbering l e (Catalogue.fromList js h) c).pack
    (canvas l js q k w v i e N K edge c mark z)

open LocalReadout LocalGuard
noncomputable section

def blueprint (s : Size (axis q k)) (l : List Six) (v : Candidate) (i : Option J)
    (e N K : ℕ) (r : Rules J T) (bad : T → Prop) (z : ℕ → Shade T) :=
  interiorCode s (tests l) i (sectionAt v) e N (loose (axis q k) (fun n => (z n).read)) ∪
    table s l v i e N K r bad

variable [Finite J] [Finite T] [DecidableEq J] [DecidableEq T]

theorem canvas_ok (y : Law js edge r) (b : Bounds (axis q k) K) (a : (w:ℝ) = s.d.e)
    (o : ∀ t, mark t = true ↔ bad t) (z : ℕ → Shade T) :
    Renders Shade.read (canvas l js q k w v i e N K edge c mark z)
      (blueprint s l v i e N K r bad z) := by
  let u := loose (axis q k) (fun n => (z n).read)
  have g (n : ℕ) (x : Shade T) : decide (z n = x) = true ↔ u.val n = x.read := by
    rw [decide_eq_true_eq]
    exact Shade.injective.eq_iff.symm
  obtain ⟨t,d,f⟩ := ((FullImage.steady s (tests l) i (sectionAt v) e N u).and
    (middle_ok (l := l) (v := v) (i := i) (N := N) (e := e) (opts y.all) b a u g)).exists
  rw [← d] at f
  exact f.union (rendered y a o)

omit [DecidableEq T] in
theorem all_words (h : Separate q k) (b : Bounds (axis q k) K)
    (y : Listed js) (a : (w:ℝ) = s.d.e) (l : List Six)
    (p : margin l js q k w v K ≤ N) (span : CrossReadout.span (axis q k i) e ≤ N)
    (L : Layout q k r) {M : ℕ} (cl : Quiet.CleanFrom bad M L) (z : ℕ → Shade T)
    (matchZ : ∀ n ≤ budget N, (L.run h).val n = (z n).read) :
    ∀ᶠ t in atTop, ∃ V, Extension h L V ∧ Keeps L V (budget N) ∧ Quiet.CleanFrom bad t V ∧
      range (whole s (tests l) i (sectionAt v) e (V.run h) t) =
        blueprint s l v i e N K r bad z := by
  let u := loose (axis q k) (fun n => (z n).read)
  obtain ⟨R,g⟩ := table_exact (e := e) (i := i) h b y a l p L (budget N) cl
  filter_upwards [g,eventually_ge_atTop R,
    FullImage.steady s (tests l) i (sectionAt v) e N u] with t e0 ht d
  obtain ⟨V,f,j,c,m⟩ := e0
  refine ⟨V,f,j,c.mono ht,?_⟩
  let u' := loose (axis q k) (V.run h).val
  have eq (n) (hn : n ≤ budget N) : u'.val n = u.val n := (j.same h hn).trans (matchZ n hn)
  have same (x) (hx : x ∈ box (sectionAt v) N) :
      whole s (tests l) i (sectionAt v) e (V.run h) t x =
        whole s (tests l) i (sectionAt v) e u t x := by
    refine Prod.ext ?_ rfl
    funext b
    cases b with
    | none => rfl
    | some b => exact congrFun (freeze s (tests l) _ h.all eq hx) b
  unfold blueprint
  rw [d,← m]
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : x ∈ box (sectionAt v) N
    · exact Or.inl ⟨x,hx,(same x hx).symm⟩
    exact Or.inr ⟨_,⟨x,hx,rfl⟩,(lift_eq s (tests l) i _ (h.all i) span _ t hx).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,same x hx⟩
  exact ⟨x,lift_eq s (tests l) i _ (h.all i) span _ t hx⟩

end
end RoofObservation
#print axioms RoofObservation.canvas_ok
#print axioms RoofObservation.all_words

