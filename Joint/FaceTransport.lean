import PanelLanguage

/-! # A numbering-independent renderer for a measured face -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

variable {V : Type} {l : List Six} {s : Size k}

abbrev Entry (l : List Six) := {u : Six // u ∈ l}
abbrev MainKey (J V : Type) (l : List Six) :=
  Option ((Entry l × Bool) ⊕ (Board.Name J V × Shift))
abbrev Tag (J V : Type) (l : List Six) (e : ℕ) :=
  MainKey J V l ⊕ (Fin (e+1) × Slot)

def mainBit (a : Answer J) (color : Probe J → V → Bool) : MainKey J V l → Bool
  | none => a .ceiling
  | some (.inl (g,b)) => a (.sign g.val b)
  | some (.inr (.inl (.inl b),u)) => a (.panel (none,u) b true)
  | some (.inr (.inl (.inr i),u)) => a (.exc i u)
  | some (.inr (.inr (z,i),u)) => a (.panel (i,u) false (color (i,u) z))

def slotProbe (i : J) (a : Slot) : Probe J := (a.1.map (fun b => (i,b)),a.2)

def slotBit (a : Answer J) (i : J) (f : Probe J → Bool) (u : Slot) :=
  a (.panel (slotProbe i u) false (f (slotProbe i u)))

abbrev Pixel (J V : Type) (l : List Six) (e : ℕ) := Tag J V l e → Bool

def emit {e : ℕ} (a : Answer J) (i : J) (color : Probe J → V → Bool)
    (mark : ℕ → Probe J → Bool) : Pixel J V l e
  | .inl m => mainBit a color m
  | .inr (n,u) => slotBit a i (mark n.val) u

noncomputable section

def entry (g : Entry l) : ↥(tests l) := ⟨hi g.val,has_tests l _ g.property⟩

def name (f : V → T) : Board.Name J V → Board.Name J T
  | .inl a => .inl a
  | .inr (z,i) => .inr (f z,i)

def mainLabel (f : V → T) : MainKey J V l → B J T (tests l)
  | none => none
  | some (.inl (g,b)) => some (.inl (entry g,b))
  | some (.inr (u,t)) => some (.inr (name f u,t))

abbrev Target (J T : Type) (S : TestSet) (e : ℕ) := B J T S ⊕ (Fin (e+1) × Slot)
def decode {e : ℕ} (f : V → T) : Tag J V l e → Target J T (tests l) e
  | .inl u => .inl (mainLabel f u)
  | .inr u => .inr u

def lit {S : TestSet} {e : ℕ} (w : Joint J T S e) : Target J T S e → Prop
  | .inl u => w.1 u
  | .inr (i,j) => w.2 i j

theorem main_onto {f : V → T} (g : Function.Surjective f) :
    Function.Surjective (mainLabel (J := J) (l := l) f) := by
  rintro (_|⟨⟨h,b⟩,u⟩|⟨n,u⟩)
  · exact ⟨none,rfl⟩
  · obtain ⟨v,p,rfl⟩ := member.mp b
    exact ⟨some (.inl (⟨v,p⟩,u)),rfl⟩
  rcases n with t|⟨z,i⟩
  · exact ⟨some (.inr (.inl t,u)),rfl⟩
  obtain ⟨x,rfl⟩ := g z
  exact ⟨some (.inr (.inr (x,i),u)),rfl⟩

theorem onto {e : ℕ} {f : V → T} (g : Function.Surjective f) :
    Function.Surjective (decode (J := J) (l := l) (e := e) f) := by
  rintro (u|t)
  · obtain ⟨x,rfl⟩ := main_onto g u
    exact ⟨.inl x,rfl⟩
  exact ⟨.inr t,rfl⟩

variable {a : Answer J} {p : Large} {r : Probe J → ℝ}
theorem Accurate.panel (h : Accurate l s p r a) (i : Probe J) (b v : Bool)
    {P : Prop} (m : v = true ↔ P) :
    a (.panel i b v) = true ↔ ExteriorGeometry.test s p.1.1 r i b P := by
  rw [h (.panel i b v) trivial,reading,propext m]

theorem Accurate.main (h : Accurate l s p r a) (i : J) (f : V → T)
    (m : Probe J → V → Bool) (u : Probe J → T → Prop) (g : ∀ j z, m j z = true ↔ u j (f z))
    (t : MainKey J V l) :
    mainBit a m t = true ↔ (viewed s (tests l) i r u p).1 (mainLabel f t) := by
  rcases t with _|⟨v,b⟩|⟨(b|⟨z,j⟩),w⟩
  · exact h .ceiling trivial
  · exact h (.sign v.val b) v.property
  · rcases b with t|(_|j)
    · exact h.panel (none,w) t true (iff_of_true rfl trivial)
    · exact h (.exc none w) trivial
    exact h (.exc (some j) w) trivial
  exact h.panel (j,w) false _ (g _ z)

theorem Accurate.off (h : Accurate l s p r a) (i : J) (u : Probe J → T → Prop) (b : Slot) :
    slotBit a i (fun _ => false) b = true ↔ (viewed s (tests l) i r u p).2 b :=
  h.panel (slotProbe i b) false false (iff_of_false (by decide) id)

end
end FaceProgram
#print axioms FaceProgram.onto
#print axioms FaceProgram.Accurate.main

/-! # Exact address masks and recovery of a whole word from one answer -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

variable {V : Type} {l : List Six} {s : Size k} {e : ℕ}

def selects (js : List J) (u : Probe J → Bool) (a : Answer J) :=
  (probes js).all fun i => (a (.live i) == u i) && (!u i || a (.centered i))

def localOK (js : List J) (a : Answer J) :=
  (probes js).all fun i => !a (.live i) || a (.centered i)

noncomputable section
def Matches (f : V → T) (z : Pixel J V l e) (w : Joint J T (tests l) e) :=
  ∀ i, z i = true ↔ lit w (decode f i)

variable {a : Answer J} {y : Large} {r : Probe J → ℝ} {js : List J}
variable {U : Set (Probe J)} {m : U → ℝ}
def Requested (_s : Size k) (p : Large) (U : Set (Probe J)) (m : U → ℝ) :=
  (∀ i, active k p.1.1 i ↔ i ∈ U) ∧
    (∀ i : U, ExteriorGeometry.center (ExteriorGeometry.xx k i.val p.1.1) (m i))

def Mask (U : Set (Probe J)) (a : Answer J) :=
  (∀ i, a (.live i) = true ↔ i ∈ U) ∧ ∀ i ∈ U, a (.centered i) = true

theorem selects_ok (c : Listed js) {u : Probe J → Bool} (b : ∀ i, u i = true ↔ i ∈ U) :
    selects js u a = true ↔ Mask U a := by
  have v : ∀ i, i ∈ probes js := probes_ok c
  simp only [selects,List.all_eq_true,v,true_implies,Bool.and_eq_true,beq_iff_eq,
    Stencil.bool_imp,forall_and,Mask]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨fun i => by rw [h,b],fun i g => t i ((b i).mpr g)⟩
  rintro ⟨h,t⟩
  exact ⟨fun i => Bool.eq_iff_iff.mpr ((h i).trans (b i).symm),fun i g => t i ((b i).mp g)⟩

theorem Accurate.request (h : Accurate l s y (extendNum U m) a) :
    Mask U a ↔ Requested s y U m := by
  have f (i : Probe J) := h (.live i) trivial
  have g (i : Probe J) (b : i ∈ U) : a (.centered i) = true ↔
      active k y.1.1 i ∧ ExteriorGeometry.center (ExteriorGeometry.xx k i y.1.1) (m ⟨i,b⟩) := by
    rw [h (.centered i) trivial,reading,extendNum,dif_pos b]
  simp only [Mask,f,reading,Requested]
  apply and_congr_right
  intro e
  refine ⟨fun t i => ((g _ i.property).mp (t _ i.property)).2,?_⟩
  exact fun t i b => (g i b).mpr ⟨(e i).mpr b,t ⟨i,b⟩⟩

theorem Accurate.localRequest (c : Listed js) (h : Accurate l s y r a) :
    localOK js a = true ↔
      ∀ i, active k y.1.1 i → ExteriorGeometry.center (ExteriorGeometry.xx k i y.1.1) (r i) := by
  have v : ∀ i, i ∈ probes js := probes_ok c
  simp only [localOK,List.all_eq_true,v,true_implies,Stencil.bool_imp,
    h (.live _) trivial,h (.centered _) trivial,reading]
  exact forall_congr' fun i => ⟨fun t b => (t b).2,fun t b => ⟨b,t b⟩⟩

theorem Accurate.lift (h : Accurate l s y r a) (i : J) (f : V → T)
    (m : Probe J → V → Bool) (u : Probe J → T → Prop) (g : ∀ j z, m j z = true ↔ u j (f z)) :
    Matches f (emit a i m (fun _ _ => false))
      (FullImage.lift (tests l) e (viewed s (tests l) i r u y)) := by
  rintro (t|⟨_,t⟩)
  · exact h.main i f m u g t
  exact h.off i u t

theorem Accurate.same {z : Large} {d : Probe J → ℝ}
    (h : Accurate l s y r a) (g : Accurate l s z d a) (i : J) (u : Probe J → T → Prop) :
    viewed s (tests l) i r u y = viewed s (tests l) i d u z := by
  classical
  let m (j : Probe J) (t : T) := decide (u j t)
  have j (x : Probe J) (t : T) : m x t = true ↔ u x (id t) := decide_eq_true_iff
  apply Prod.ext
  · funext key
    obtain ⟨p,rfl⟩ := main_onto (J := J) (l := l) (Function.surjective_id (α := T)) key
    exact propext ((h.main i id m u j p).symm.trans (g.main i id m u j p))
  funext key
  exact propext ((h.off i u key).symm.trans (g.off i u key))

end
end FaceProgram
#print axioms FaceProgram.Accurate.request
#print axioms FaceProgram.Accurate.same

/-! # One computed horizon for every palette and every exterior word

Only the geometry of the requests enters the maximization. For each
bounded pair of address tables we preserve the entire measurement list
at once, including both possible answers of every colour comparison.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

def affine (m d : Probe J → ℕ) (i : Probe J) := E.nat (m i) + E.t*E.nat (d i)
def constant (m : Probe J → ℕ) (i : Probe J) := E.nat (m i)

def arrays [DecidableEq J] (js : List J) (B : ℕ) :=
  Sweep.tables 0 (Sweep.through B) (probes js)

abbrev Motion (J : Type) := (Probe J → ℕ) × (Probe J → ℕ)
def motions [DecidableEq J] (js : List J) (B D : ℕ) :=
  Sweep.cross (arrays js B) (arrays js D)

def horizonOf (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ) (v : Candidate)
    (z : Motion J) :=
  horizon (ask k q v (affine z.1 z.2)) (meter l js) (yes true)

def cutoffFor [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (B D : ℕ) :=
  (motions js B D).top (horizonOf l js k q v)

noncomputable section
variable {l : List Six} {js : List J} {s : Size k} {q : ℚ} {v : Candidate}
variable {m d : Probe J → ℕ} {t u B D : ℕ}

theorem arrays_ok [DecidableEq J] (c : Listed js) :
    m ∈ arrays js B ↔ ∀ i, m i ≤ B := by
  simp only [arrays,Sweep.tables_ok (probes_ok c),Sweep.mem_through]

theorem motions_ok [DecidableEq J] (c : Listed js) :
    (m,d) ∈ motions js B D ↔ (∀ i, m i ≤ B) ∧ ∀ i, d i ≤ D := by
  rw [motions,Sweep.mem_cross,arrays_ok c,arrays_ok c]

theorem value_affine (x : XYZ) (i : Probe J) :
    values t (affine m d) x i = (↑(m i + t*d i):ℝ) := by simp [values,affine]

theorem value_constant (x : XYZ) (i : Probe J) :
    values t (constant m) x i = (m i:ℝ) := by simp [values,constant]

def pad (U : Set (Probe J)) (f : U → ℕ) (i : Probe J) : ℕ := by
  classical
  exact if h : i ∈ U then f ⟨i,h⟩ else 0

theorem pad_le {U : Set (Probe J)} {f : U → ℕ} (b : ∀ i, f i ≤ B) (i : Probe J) :
    pad U f i ≤ B := by
  unfold pad
  split
  · exact b _
  exact Nat.zero_le _

def move {U : Set (Probe J)} (f g : U → ℕ) (t : ℕ) := fun i => ((f i+t*g i:ℕ):ℝ)

theorem value_pad {U : Set (Probe J)} (f g : U → ℕ) (x : XYZ) (t : ℕ) :
    values t (affine (pad U f) (pad U g)) x = extendNum U (move f g t) := by
  funext i
  by_cases h : i ∈ U <;> simp [value_affine,pad,extendNum,move,h]

theorem send [DecidableEq J] (c : Listed js) (a : (q:ℝ) = s.d.e)
    {U : Set (Probe J)} {f g : U → ℕ} (bf : ∀ i, f i ≤ B) (bg : ∀ i, g i ≤ D)
    (i : J) (z : U → T) (w : Outer J T (tests l))
    (ht : cutoffFor l js k q v B D ≤ t) (hu : cutoffFor l js k q v B D ≤ u)
    (x : XYZ) (h : witness s (tests l) i U (move f g t) z w (sectionAt v x)) :
    ∃ y : XYZ, witness s (tests l) i U (move f g u) z w (sectionAt v y) := by
  classical
  have b := Sweep.le_top (horizonOf l js k q v)
    ((motions_ok c).mpr ⟨pad_le bf,pad_le bg⟩)
  obtain ⟨y,hxy⟩ := transfer_any (ask k q v (affine (pad U f) (pad U g))) (meter l js)
    (b.trans ht) (b.trans hu) x
  let z1 := extendNum U (move f g t)
  let z2 := extendNum U (move f g u)
  let r := fun j => decide (reading s (sectionAt v x) z1 j)
  have r1 : Accurate l s (sectionAt v x) z1 r := fun _ _ => decide_eq_true_iff
  have r2 : Accurate l s (sectionAt v y) z2 r := by
    intro j hj
    have h0 := hxy j ((meter_ok c j).mpr hj)
    rw [ask_ok _ _ a,ask_ok _ _ a] at h0
    change reading s _ (values t _ x) _ ↔ reading s _ (values u _ y) _ at h0
    rw [value_pad,value_pad] at h0
    exact (r1 j hj).trans h0
  have m := r2.request.mp (r1.request.mpr ⟨h.1,h.2.1⟩)
  exact ⟨y,m.1,m.2,(r2.same r1 i (extendCell U z)).trans h.2.2⟩

end
end FaceProgram
#print axioms FaceProgram.send

