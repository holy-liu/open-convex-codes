import FracAccess
import FieldProgram

/-! # Symbolic execution of all four-input field programs -/
open scoped Classical
open FieldProgram
noncomputable section
namespace RealDec
abbrev Quad (D : Type) := D × D × D × D

namespace RingData
variable {D Ω α : Type} [Primcodable D] [Primcodable α] (M : RingData D Ω)

def test (P : Prop) : Frac D := if P then M.whole M.o else M.whole M.z

@[simp] theorem value_test (w : Ω) (P : Prop) :
    M.value w (M.test P) = bit P := by
  by_cases h : P <;> simp [test,bit,h,M.ez,M.eo]

theorem test_access {P : α → Ω → Prop} [∀ a, DecidablePred (P a)]
    (h : Access M (fun a w => decide (P a w))) :
    Access M (fun a w => M.test (P a w)) := by
  apply (h.branch (Access.const M (M.whole M.o)) (Access.const M (M.whole M.z))).congr
  intro a w
  by_cases h : P a w <;> simp [test,h]

def runOp (i : ℕ) (x y : Frac D) (w : Ω) : Frac D :=
  if i = 0 then M.fadd x y w
  else if i = 1 then M.fsub x y w
  else if i = 2 then M.fmul x y
  else if i = 3 then M.fdiv x y
  else if i = 4 then M.test (M.value w x < M.value w y)
  else if i = 5 then M.test (M.value w x ≤ M.value w y)
  else if i = 6 then M.test (M.value w x = 1 ∧ M.value w y = 1)
  else if i = 7 then M.test (M.value w x = 1 ∨ M.value w y = 1)
  else if i = 8 then M.test (M.value w x = M.value w y)
  else M.whole M.z

theorem runOp_access {i : α → Ω → ℕ} {x y : α → Ω → Frac D}
    (k : Access M i) (u : Access M x) (v : Access M y) :
    Access M (fun a w => M.runOp (i a w) (x a w) (y a w) w) := by
  have t (n : ℕ) := k.eq (Access.const M n)
  have a : Access M (fun a w => decide (M.value w (x a w) = 1)) :=
    (u.feq (Access.const M (M.whole M.o))).congr (by intros; simp [M.eo])
  have b : Access M (fun a w => decide (M.value w (y a w) = 1)) :=
    (v.feq (Access.const M (M.whole M.o))).congr (by intros; simp [M.eo])
  exact (t 0).branch (u.fadd v) <| (t 1).branch (u.fsub v) <|
    (t 2).branch (u.bin v M.fmul_pr) <| (t 3).branch (u.bin v M.fdiv_pr) <|
    (t 4).branch (M.test_access (u.flt v)) <| (t 5).branch (M.test_access (u.fle v)) <|
    (t 6).branch (M.test_access (a.both b)) <| (t 7).branch (M.test_access (a.either b)) <|
    (t 8).branch (M.test_access (u.feq v)) (Access.const M (M.whole M.z))

@[simp] theorem value_runOp (i : ℕ) (x y : Frac D) (w : Ω) :
    M.value w (M.runOp i x y w) = op i (M.value w x) (M.value w y) := by
  rcases i with _|_|_|_|_|_|_|_|_|i <;> simp [op,runOp,M.ez]

def sel (v : Quad D) (i : ℕ) :=
  if i = 0 then v.1 else if i = 1 then v.2.1 else if i = 2 then v.2.2.1 else v.2.2.2

theorem sel_pr (v : Quad D) : Primrec (sel v) :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const v.1)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const v.2.1)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const v.2.2.1)
        (Primrec.const v.2.2.2)))

def point (v : Quad D) (w : Ω) : Point :=
  (M.ev w v.1,M.ev w v.2.1,M.ev w v.2.2.1,M.ev w v.2.2.2)

theorem ev_sel (v : Quad D) (w : Ω) (i : ℕ) :
    M.ev w (sel v i) = coord (M.point v w) i := by
  rcases i with _|_|_|i <;> simp [coord,point,sel]

abbrev Stack (D : Type) := List (Frac D)

variable (v : Quad D)

def act (z : Stack D × ℕ × ℕ) (w : Ω) : Stack D :=
  let (s,k,i) := z
  if k = 0 then M.whole (M.natural i) :: s
  else if k = 1 then M.whole (sel v i) :: s
  else if 2 ≤ s.length then
    M.runOp i (s.getD 1 (M.whole M.z)) (s.getD 0 (M.whole M.z)) w :: s.drop 2
  else []

theorem act_access : Access M (M.act v) := by
  have t := Access.pure M (Primrec.id (α := Stack D × ℕ × ℕ))
  have s := t.fst
  have k := t.snd.fst
  have i := t.snd.snd
  have j (n : ℕ) := s.bin (Access.const M n) (getD_pr (M.whole M.z))
  have opA := M.runOp_access i (j 1) (j 0)
  have lenA := (Access.const M 2).bin (s.post Primrec.list_length) Primrec.nat_le.decide
  exact (k.eq (Access.const M 0)).branch
    ((i.post (M.whole_pr.comp M.natural_pr)).bin s Primrec.list_cons) <|
    (k.eq (Access.const M 1)).branch
    ((i.post (M.whole_pr.comp (sel_pr v))).bin s Primrec.list_cons) <|
    lenA.branch (opA.bin ((Access.const M 2).bin s Primrec.list_drop) Primrec.list_cons)
      (Access.const M [])

theorem act_spec (w : Ω) (s : Stack D) (ins : ℕ × ℕ) :
    (M.act v (s,ins) w).map (M.value w) =
      FieldProgram.step (M.point v w) (s.map (M.value w)) ins := by
  obtain ⟨k,i⟩ := ins
  rcases k with _|_|k
  · simp [act,FieldProgram.step]
  · simp [act,FieldProgram.step,ev_sel]
  rcases s with _|⟨y,_|⟨x,r⟩⟩ <;> simp [act,FieldProgram.step,List.getD_eq_getElem?_getD]

def exec (c : Code) (w : Ω) : Stack D := c.foldl (fun s i => M.act v (s,i) w) []

theorem exec_access : Access M (M.exec v) :=
  (M.act_access v).foldl.pre ((Primrec.const []).pair Primrec.id)

theorem exec_spec (c : Code) (w : Ω) :
    (M.exec v c w).map (M.value w) = run c (M.point v w) [] := by
  suffices ∀ s : Stack D, (c.foldl (fun s i => M.act v (s,i) w) s).map (M.value w) =
      run c (M.point v w) (s.map (M.value w)) from this []
  unfold run
  induction c with
  | nil => exact fun _ => rfl
  | cons i c ih =>
    intro s
    rw [List.foldl_cons,List.foldl_cons,ih,act_spec]

theorem accepts_access :
    Access M (fun c w => decide (run c (M.point v w) [] = [1])) := by
  have s := M.exec_access v
  have h := (s.post Primrec.list_length).eq (Access.const M 1)
  have k := (s.bin (Access.const M 0) (getD_pr (M.whole M.z))).feq (Access.const M (M.whole M.o))
  apply (h.both k).congr
  intro c w
  apply decide_eq_decide.mpr
  rw [← M.exec_spec v c w,value_whole,M.eo]
  rcases M.exec v c w with _|⟨a,_|⟨b,r⟩⟩ <;> simp [List.getD_eq_getElem?_getD]

#print axioms accepts_access
end RingData
end RealDec
end
