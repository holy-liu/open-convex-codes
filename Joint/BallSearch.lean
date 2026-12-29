import GraphCriterion

/-! # Computing bounded observations and choosing a successful stage -/
open Filter PositiveInfo RealDec OracleLevel
open scoped Classical
noncomputable section
namespace BallNet
variable {Y : ℕ → ℕ} {X D : Type} [Primcodable X] [Primcodable D]

def Value (Y : ℕ → ℕ) (f : ℕ → X) := Total Y (fun n => packN (f n))

namespace Value
variable {f : ℕ → X} {g : ℕ → D}

theorem nat {v : ℕ → ℕ} : Value Y v ↔ Total Y v := by
  simp only [Value,packN,Encodable.encode_nat]

theorem of_pr (h : Primrec f) : Value Y f :=
  Total.prim (Primrec.encode.comp h)

theorem pre (h : Value Y f) {u : ℕ → ℕ} (a : Total Y u) : Value Y (fun n => f (u n)) :=
  Total.comp h a

theorem pair (h : Value Y f) (k : Value Y g) : Value Y (fun n => (f n,g n)) := by
  simp only [Value,packN,Encodable.encode_prod_val] at *
  exact Total.pair h k

theorem map [Inhabited X] (h : Value Y f) {u : X → D} (p : Primrec u) :
    Value Y (fun n => u (f n)) := by
  have r := Total.comp (Total.prim (Primrec.encode.comp (p.comp parseN_pr))) h
  change Total Y (fun n => packN (u (parseN (packN (f n))))) at r
  simpa only [parse_pack,Value] using r

theorem graph (Y : ℕ → ℕ) : Value Y (fun n => (n,PositiveInfo.initial Y n)) :=
  (of_pr Primrec.id).pair initial_total

theorem search {u : ℕ → ℕ} (h : Total Y u)
    (a : ∀ x, ∃ m, u (Nat.pair x m) = 0) :
    ∃ v, Total Y v ∧ ∀ x, u (Nat.pair x (v x)) = 0 := by
  let p := fun x k => Part.some (decide (u (Nat.pair x k) = 0))
  have c : Nat.RecursiveIn {answer Y} (fun x => Nat.rfind (p x)) := by
    apply (show Nat.RecursiveIn {answer Y} (answer u) from h).rfind.of_eq
    intro x
    simp [answer,p]
  have d (x : ℕ) : (Nat.rfind (p x)).Dom := by
    obtain ⟨k,e⟩ := a x
    exact Nat.rfind_dom.mpr ⟨k,Part.mem_some_iff.mpr (decide_eq_true e).symm,fun _ => trivial⟩
  refine ⟨fun x => (Nat.rfind (p x)).get (d x),c.of_eq (fun x => Part.eq_some_iff.mpr
    (Part.get_mem (d x))),?_⟩
  intro x
  exact of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (d x)))).symm

end Value

end BallNet
end
#print axioms BallNet.Value.graph
#print axioms BallNet.Value.search

open Filter PositiveInfo RealDec OracleLevel
open scoped Classical
noncomputable section
namespace BallNet
variable {Y : ℕ → ℕ} {X D : Type} [Primcodable X] [Primcodable D]

/-- The search argument may refer to the finite stages at both times. -/
theorem chain {H : ℕ × Stage × Stage → Prop} (t : PrimrecPred H)
    (a : ∀ n i : ℕ, ∃ j : ℕ, H (n,(i,PositiveInfo.initial Y i),j,PositiveInfo.initial Y j))
    (k : ℕ) :
    ∃ e : ℕ → ℕ, Total Y e ∧ e 0 = k ∧ ∀ n,
      H (n,(e n,PositiveInfo.initial Y (e n)),e (n+1),PositiveInfo.initial Y (e (n+1))) := by
  have n := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have i := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have j := Primrec.snd.comp Primrec.unpair
  let w := Value.graph Y
  have r := (Value.of_pr n).pair ((w.pre (.prim i)).pair (w.pre (.prim j)))
  let cost := fun z => if H z then 0 else 1
  have c : Primrec cost := Primrec.ite t (.const 0) (.const 1)
  have v := Value.nat.mp (r.map c)
  obtain ⟨f,u,g⟩ := Value.search v (by
    intro x
    obtain ⟨y,hy⟩ := a x.unpair.1 x.unpair.2
    exact ⟨y,by simp only [Nat.unpair_pair,cost,if_pos hy]⟩)
  let e : ℕ → ℕ := fun n => Nat.rec k (fun m i => f (Nat.pair m i)) n
  have eq (m : ℕ) : e (m+1) = f (Nat.pair m (e m)) := rfl
  refine ⟨e,Total.loop u eq,rfl,?_⟩
  intro m
  rw [eq]
  simpa [cost] using g (Nat.pair m (e m))

end BallNet
end
#print axioms BallNet.chain

