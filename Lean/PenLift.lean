import PenFocus

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

inductive Shift where
  | base | sx | sy | sw
deriving DecidableEq

instance : Fintype Shift := ⟨{.base,.sx,.sy,.sw},by intro i; cases i <;> simp⟩

namespace Shift
noncomputable def xx : Shift → Coord
  | sx => X+Z
  | _ => X
noncomputable def yy : Shift → Coord
  | sy => Y+Z
  | _ => Y
noncomputable def ww : Shift → Coord
  | sw => W+Z
  | _ => W
noncomputable def tt : Shift → Coord
  | base => Z
  | _ => -Z

noncomputable def point : Shift → Space
  | base => (0,0,0,1)
  | sx => (1,0,0,-1)
  | sy => (0,1,0,-1)
  | sw => (0,0,1,-1)

def Beam (i : Shift) (m n : ℕ) (p : Space) : Prop :=
  0 < i.ww p ∧ i.xx p = (m:ℝ)*i.ww p ∧ i.yy p = (n:ℝ)*i.ww p

noncomputable def rr (i : Shift) (m : ℕ) : Coord := i.xx - (m:ℝ) • i.ww
noncomputable def qq (i : Shift) (n : ℕ) : Coord := i.yy - (n:ℝ) • i.ww

theorem focusList (i : Shift) (m n : ℕ) :
    ∀ᶠ S in atTop, Focused S i.tt i.ww (i.rr m) (i.qq n) := by
  have ht : Exact i.tt := by cases i <;> first | exact exactZ | exact exactZ.neg
  have hx : Exact i.xx := by cases i <;> first | exact exactX | exact exactX.add exactZ
  have hy : Exact i.yy := by cases i <;> first | exact exactY | exact exactY.add exactZ
  have hw : Exact i.ww := by cases i <;> first | exact exactW | exact exactW.add exactZ
  exact focus_tests ht hw (hx.sub (hw.times m)) (hy.sub (hw.times n))

theorem onto (i : Shift) (m n : ℕ) (a b c : ℝ) :
    ∃ p, i.tt p = 1 ∧ i.rr m p = a ∧ i.ww p = b ∧ i.qq n p = c := by
  refine ⟨i.point + ((a+m*b,c+n*b,b,0) : Space),?_⟩
  cases i <;> simp [point,tt,rr,qq,xx,yy,ww]
  constructor <;> ring

theorem focused_point {i : Shift} {p : Space} {m n : ℕ} (hr : i.rr m p = 0)
    (hs : i.ww p = 0) (hq : i.qq n p = 0) : p = i.tt p • i.point := by
  have hx : i.xx p = 0 := by simpa [rr,hs] using hr
  have hy : i.yy p = 0 := by simpa [qq,hs] using hq
  rcases p with ⟨x,y,w,z⟩
  cases i <;> simp [xx,yy,ww,tt,point] at hx hy hs ⊢ <;> grind

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lift {i : Shift} {m n : ℕ} {S : TestSet} (g : Focused S i.tt i.ww (i.rr m) (i.qq n))
    {d : Instrument E} (pr : d.Profiles S) :
    ∃ x, project d x = i.point ∧ Near d S (i.Beam m n) x := by
  obtain ⟨x,hx,hr,hs,hq,cap⟩ := focus g (i.onto m n) pr
  refine ⟨(i.tt (project d x))⁻¹ • x,?_,?_⟩
  · rw [show project d ((i.tt (project d x))⁻¹ • x) =
        (i.tt (project d x))⁻¹ • project d x by simp [project]]
    exact (congrArg (fun u : Space => (i.tt (project d x))⁻¹ • u)
      (focused_point hr hs hq)).trans (inv_smul_smul₀ hx.ne' _)
  intro A ca inc
  apply cap.scale (inv_pos.mpr hx) A ca
  intro y hy
  apply inc
  refine ⟨hy.1,?_⟩
  intro p match'
  obtain ⟨r,s,w⟩ := hy.2 p match'
  simp only [rr,qq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at r s
  exact ⟨w,r,s⟩

end Shift
#print axioms Shift.lift

end GridCode.Pen
