import JointWitness
import ChartSearch
import JointPatterns

/-! # Arithmetic for all shifted and scaled panels -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

def hx (v : Triple) : Shift → E
  | .sx => px v + pz v
  | _ => px v

def hy (v : Triple) : Shift → E
  | .sy => py v + pz v
  | _ => py v

def hw (v : Triple) : Shift → E
  | .sw => pw v + pz v
  | _ => pw v

def horizontalAt (k : J → ℕ) (v : Triple) (i : Probe J) :=
  hx v i.2 / hw v i.2 / E.nat (ax k i.1)
def verticalAt (k : J → ℕ) (v : Triple) (i : Probe J) :=
  hy v i.2 / hw v i.2 / E.nat ((dy k i.1)^2)

def stripTest (u v : E) :=
  conj (RealEngine.lt half u) (conj (RealEngine.le (u*u-1) v) (RealEngine.le v (u*u+2*u+2)))
def highTest (u v : E) :=
  conj (RealEngine.lt half u) (RealEngine.lt (u*u+2*u+2) v)
def centreTest (u m : E) :=
  conj (RealEngine.le m (u+half)) (RealEngine.lt (u+half) (m+1))
def touchAt (m u : E) := 2*m*u - m*m + E.rat (1/10)

def checkTest (q : ℚ) (b : Bool) (u v m : E) (r : Bool) :=
  let h := (if b then v-2*u-1 else v)-oneCent+E.rat q
  disj (highTest u v) (conj (stripTest u v)
    (conj (RealEngine.lt (chordAt m u) h)
      (conj (RealEngine.lt (chordAt (m-1) u) h)
        (disj (yes r) (RealEngine.lt (touchAt m u) h)))))

def liveTest (k : J → ℕ) (v : Triple) (i : Probe J) :=
  conj (RealEngine.lt 0 (hw v i.2)) (stripTest (horizontalAt k v i) (verticalAt k v i))

def panel (k : J → ℕ) (q : ℚ) (v : Triple) (m : Probe J → E) (i : Probe J) (b r : Bool) :=
  conj (RealEngine.lt 0 (hw v i.2))
    (checkTest q b (horizontalAt k v i) (verticalAt k v i) (m i) r)

noncomputable section
variable (t : ℝ) (x : XYZ) (v : Triple)

@[simp] theorem hx_ok (i : Shift) :
    atE t x (hx v i) = i.xx (pt v x).1.1 := by
  cases i <;> simp only [hx,at_add,px_ok,pz_ok] <;> rfl
@[simp] theorem hy_ok (i : Shift) :
    atE t x (hy v i) = i.yy (pt v x).1.1 := by
  cases i <;> simp only [hy,at_add,py_ok,pz_ok] <;> rfl
@[simp] theorem hw_ok (i : Shift) :
    atE t x (hw v i) = i.ww (pt v x).1.1 := by
  cases i <;> simp only [hw,at_add,pw_ok,pz_ok] <;> rfl

@[simp] theorem horizontal_ok (i : Probe J) :
    atE t x (horizontalAt k v i) = ExteriorGeometry.xx k i (pt v x).1.1 := by
  simp only [horizontalAt,at_div,hx_ok,hw_ok,at_nat]
  rfl
@[simp] theorem vertical_ok (i : Probe J) :
    atE t x (verticalAt k v i) = ExteriorGeometry.yy k i (pt v x).1.1 := by
  simp only [verticalAt,at_div,hy_ok,hw_ok,at_nat,Nat.cast_pow]
  rfl

@[simp] theorem strip_ok (u valY : E) :
    atP t x (stripTest u valY) ↔ ExteriorGeometry.strip (atE t x u) (atE t x valY) := by
  simp [stripTest,ExteriorGeometry.strip,half,sq]

@[simp] theorem centre_ok (u m : E) :
    atP t x (centreTest u m) ↔ ExteriorGeometry.center (atE t x u) (atE t x m) := by
  simp [centreTest,ExteriorGeometry.center,half]

theorem check_ok {d : Width} {q : ℚ} (h : (q:ℝ) = d.e) (b : Bool) (u valY m : E) (r : Bool) :
    atP t x (checkTest q b u valY m r) ↔
      check d b (atE t x u) (atE t x valY) (atE t x m) (r = true) := by
  cases b <;> simp [checkTest,highTest,check,oneCent,half,chordAt,line,touchAt,touch,adjust,h,sq]

@[simp] theorem live_ok (i : Probe J) :
    atP t x (liveTest k v i) ↔ active k (pt v x).1.1 i := by
  simp [liveTest,active]

theorem panel_ok {s : Size k} {q : ℚ} (h : (q:ℝ) = s.d.e) (m : Probe J → E)
    (i : Probe J) (b r : Bool) : atP t x (panel k q v m i b r) ↔
    ExteriorGeometry.test s (pt v x).1.1 (fun j => atE t x (m j)) i b (r = true) := by
  simp [panel,ExteriorGeometry.test,check_ok _ _ h]

end
end FaceProgram
#print axioms FaceProgram.panel_ok

/-! # Geometry bits which do not depend on the palette -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

inductive Signal (J : Type) where
  | ceiling
  | sign (f : Six) (b : Bool)
  | exc (i : Option J) (u : Shift)
  | live (i : Probe J)
  | centered (i : Probe J)
  | panel (i : Probe J) (b r : Bool)
  deriving DecidableEq

def excTest (k : J → ℕ) (v : Triple) (i : Option J) (u : Shift) :=
  let arg := hx v u / hw v u
  let left := match i with
    | none => arg
    | some j => arg / E.nat (k j)
  conj (RealEngine.lt 0 (hw v u)) (conj (RealEngine.lt 0 left)
    (RealEngine.lt (left*left) (hy v u / hw v u)))

def askRaw (k : J → ℕ) (q : ℚ) (v : Triple) (m : Probe J → E) : Signal J → Program
  | .ceiling => RealEngine.lt 0 (2*py v+pz v-2*pw v)
  | .sign f b => sees v f b
  | .exc j u => excTest k v j u
  | .live i => liveTest k v i
  | .centered i => conj (liveTest k v i) (centreTest (horizontalAt k v i) (m i))
  | .panel i b r => panel k q v m i b r

def ask (k : J → ℕ) (q : ℚ) (v : Candidate) (m : Probe J → E) (i : Signal J) :=
  conj (RealEngine.lt E.x (E.nat v.2)) (askRaw k q v.1 m i)

def inBox (v : Candidate) (N : ℕ) := conj (RealEngine.lt E.x (E.nat v.2))
  (Tree.any (fun u =>
    conj (RealEngine.lt 0 (hw v.1 u))
    (conj (RealEngine.le (hw v.1 u) (2*hx v.1 u))
    (conj (RealEngine.le (hx v.1 u) (E.nat N*hw v.1 u))
      (RealEngine.le (hy v.1 u) (E.nat N*hw v.1 u))))) shifts)

noncomputable section

def exceptional (k : J → ℕ) (p : Space) : Option J → Shift → Prop
  | none,u => shade Exceptional u p
  | some j,u => shade (Emid (k j)) u p

def reading (s : Size k) (p : Large) (m : Probe J → ℝ) : Signal J → Prop
  | .ceiling => 0 < roof 0 p.1.1
  | .sign f b => Sign b (hi f p)
  | .exc i u => exceptional k p.1.1 i u
  | .live i => active k p.1.1 i
  | .centered i => active k p.1.1 i ∧ ExteriorGeometry.center (ExteriorGeometry.xx k i p.1.1) (m i)
  | .panel i b r => ExteriorGeometry.test s p.1.1 m i b (r = true)

def sectionAt (v : Candidate) := clip (dirs v.1) v.2

variable (t : ℝ) (x : XYZ) {s : Size k} {q : ℚ}

theorem zero (s : Size k) (m : Probe J → ℝ) (i : Signal J) : ¬ reading s 0 m i := by
  cases i with
  | sign f b => cases b <;> simp [reading,Sign]
  | exc j u => cases j <;> simp [reading,exceptional,shade]
  | _ => simp [reading,active,ExteriorGeometry.test]

theorem exc_ok (v : Triple) (j : Option J) (u : Shift) :
    atP t x (excTest k v j u) ↔ exceptional k (pt v x).1.1 j u := by
  cases j <;> simp [excTest,exceptional,shade,Exceptional,Emid,sq]

theorem raw_ok (h : (q:ℝ) = s.d.e) (v : Triple) (m : Probe J → E) (i : Signal J) :
    atP t x (askRaw k q v m i) ↔ reading s (pt v x) (fun j => atE t x (m j)) i := by
  cases i with
  | ceiling =>
    simp [askRaw,reading,roof]
  | sign f b => exact sees_ok ..
  | exc j u => exact exc_ok ..
  | live i => exact live_ok ..
  | centered i => simp only [askRaw,at_conj,live_ok,centre_ok,horizontal_ok,reading]
  | panel i b r => exact panel_ok t x v h m i b r

theorem ask_ok (h : (q:ℝ) = s.d.e) (v : Candidate) (m : Probe J → E) (i : Signal J) :
    atP t x (ask k q v m i) ↔ reading s (sectionAt v x) (fun j => atE t x (m j)) i := by
  rw [ask,at_conj,at_lt,at_x,at_nat,raw_ok t x h]
  by_cases a : x.1 < (v.2:ℝ)
  · simp only [a,true_and,sectionAt,clip,if_true,pt]
  simp [a,sectionAt,clip,zero]

theorem inBox_ok (v : Candidate) (N : ℕ) :
    atP t x (inBox v N) ↔ x ∈ box (sectionAt v) N := by
  simp only [box,Set.mem_ofPred_eq,inBox,at_conj,at_lt,at_x,at_nat,at_any,at_le,at_zero,
    at_mul,at_two,hw_ok,hx_ok,hy_ok,shifts_all,true_and,sectionAt,clip,pt]
  by_cases a : x.1 < (v.2:ℝ)
  · simp only [a,if_true,true_and,CrossReadout.Box]
  simp [a,CrossReadout.Box]

end
end FaceProgram
#print axioms FaceProgram.ask_ok
#print axioms FaceProgram.inBox_ok

/-! # The palette-independent measurement list -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice GridCode.Model
open ExteriorGeometry Stencil RealEngine FullImage
namespace FaceProgram
variable {J T : Type} {k : J → ℕ}

def options (l : List J) := none :: l.map some
def booleans := [false,true]
def probes (js : List J) : List (Probe J) := options (js ×ˢ booleans) ×ˢ shifts

def meter (l : List Six) (js : List J) : List (Signal J) :=
  [.ceiling] ++
  ((l ×ˢ booleans).map fun z => .sign z.1 z.2) ++
  (((options js) ×ˢ shifts).map fun z => .exc z.1 z.2) ++
  (probes js).map Signal.live ++
  (probes js).map Signal.centered ++
  ((probes js ×ˢ (booleans ×ˢ booleans)).map fun z => .panel z.1 z.2.1 z.2.2)

def Listed (l : List J) := ∀ j, j ∈ l
variable {l : List Six} {js : List J}

theorem opts (c : Listed js) : Listed (options js) := by
  rintro (_|j)
  · exact List.mem_cons_self
  simp [options,c j]

theorem product {ls : List T} (c : Listed js) (d : Listed ls) : Listed (js ×ˢ ls) := by
  rintro ⟨i,j⟩
  exact List.mem_product.mpr ⟨c i,d j⟩

theorem bools : Listed booleans := by
  intro i
  cases i <;> simp [booleans]

theorem probes_ok (c : Listed js) : Listed (probes js) :=
  product (opts (product c bools)) shifts_all

def Relevant (l : List Six) : Signal J → Prop
  | .sign v _ => v ∈ l
  | _ => True

theorem meter_ok (c : Listed js) (i : Signal J) :
    i ∈ meter l js ↔ Relevant l i := by
  have d : ∀ p, p ∈ probes js := probes_ok c
  have e : ∀ j, j ∈ options js := opts c
  have b : ∀ r, r ∈ booleans := bools
  cases i <;> simp [meter,Relevant,List.mem_product,e,b,d,shifts_all]

abbrev Answer (J : Type) := Signal J → Bool
def snapshot [DecidableEq J] (l : List Six) (js : List J) (k : J → ℕ) (q : ℚ)
    (v : Candidate) (m : Probe J → E) (n : ℕ) (p : Program) : Sweep (Answer J) :=
  scan (fun r => RealEngine.quick r n) (ask k q v m) (meter l js) p

noncomputable section
variable {s : Size k} {q : ℚ} {v : Candidate} {m : Probe J → E} {n : ℕ} {p : Program}

def Accurate (l : List Six) (s : Size k) (y : Large) (r : Probe J → ℝ) (a : Answer J) :=
  ∀ i, Relevant l i → (a i = true ↔ reading s y r i)

def values (n : ℕ) (m : Probe J → E) (x : XYZ) := fun i : Probe J => atE n x (m i)

theorem records_ok (c : Listed js) (h : (q:ℝ) = s.d.e) (x : XYZ) (a : Answer J) :
    Records (ask k q v m) (meter l js) n x a ↔
    Accurate l s (sectionAt v x) (values n m x) a := by
  simp only [Records,Accurate,meter_ok c,ask_ok _ _ h]
  rfl

section
variable [DecidableEq J]
attribute [local irreducible] RealEngine.scan meter
theorem snap_sound (c : Listed js) (h : (q:ℝ) = s.d.e) {a : Answer J}
    (e : a ∈ snapshot l js k q v m n p) :
    ∃ x : XYZ, atP n x p ∧ Accurate l s (sectionAt v x) (values n m x) a := by
  rw [snapshot] at e
  obtain ⟨_,rfl,x,b,g⟩ := scan_sound (exactQuick n) e
  exact ⟨x,b,(records_ok c h x a).mp g⟩

theorem snap_full (c : Listed js) (h : (q:ℝ) = s.d.e) (l : List Six) (v : Candidate)
    (m : Probe J → E) {x : XYZ} (e : atP n x p) :
    ∃ a ∈ snapshot l js k q v m n p, Accurate l s (sectionAt v x) (values n m x) a := by
  obtain ⟨a,r,g⟩ := scan_full (exactQuick n) (ask k q v m) (meter l js) rfl e
  exact ⟨a,r,(records_ok c h x a).mp g⟩
end
end
end FaceProgram
#print axioms FaceProgram.snap_sound
#print axioms FaceProgram.snap_full

