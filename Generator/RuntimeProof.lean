import RunCore
import StageSearch
import SafetyGraph
import ZeroMenu

/-! # Connecting the runnable code with the proofs

An early return in the executable search avoids constructing long codes
for lists of bits. It is exact because a bounded evaluation cannot run
on a number as large as its own time budget.
-/
namespace NC
open NeuralCode

theorem viable_eq (G : Graph) (n) : viable G n = Generator.viable G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [viable,Generator.viable,ih]; rfl

theorem graph_eq (G : Graph) (q) : graphCode G q = Generator.graphCode G q := by
  unfold graphCode core Generator.graphCode Generator.core
  rw [viable_eq]
  rfl

theorem route_eq (G : Graph) (q n) : route G q n = Generator.route G q n := by
  unfold route Generator.route walk Generator.walk chooseBit Generator.chooseBit core Generator.core
  rw [viable_eq]
  rfl

theorem enc_grow (L : List Bool) (b : Bool) :
    Encodable.encode L < Encodable.encode (L ++ [b]) := by
  induction L with
  | nil => rw [List.nil_append,Encodable.encode_list_cons]; exact Nat.zero_lt_succ _
  | cons a l ih =>
    rw [List.cons_append,Encodable.encode_list_cons,Encodable.encode_list_cons]
    exact Nat.succ_lt_succ (Nat.pair_lt_pair_right _ ih)

theorem skip {t : ℕ} (i n : ℕ) {L : List Bool} (h : t ≤ Encodable.encode L) :
    Generator.search i t n L = true := by
  have a (s : List Bool) (l : t ≤ Encodable.encode s) : Generator.passes i t s = true := by
    rw [Generator.passes,Option.isNone_iff_eq_none]
    by_contra e
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp e
    exact (Nat.not_lt_of_ge l) (Nat.Partrec.Code.evaln_bound (x := x) hx)
  induction n generalizing L with
  | zero => exact a L h
  | succ n ih =>
    rw [Generator.search,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨a L h,Or.inl (ih (h.trans (enc_grow L _).le))⟩

theorem search_eq (i t n : ℕ) (L : List Bool) :
    search i t n L = Generator.search i t n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [search]
    split
    · exact (skip _ _ (by assumption)).symm
    rw [Generator.search,ih,ih]
    rfl

theorem stage_eq (i t) : stageCode i t = Generator.stageCode i t := by
  unfold stageCode Generator.stageCode survivesAt Generator.survivesAt
  rw [search_eq]
  rfl

theorem runtime_graph (G : Graph) (q) :
    (∀ d, Ordinary d (graphCode G q) ↔ 3 ≤ d ∧ ∃ g, Branch (safe G q) g) ∧
    ∀ Y d, PositiveInfo.WithOracle Y d (graphCode G q) ↔ 3 ≤ d ∧ ComputesBranch Y (safe G q) := by
  rw [graph_eq]
  exact ⟨(Generator.graph_exact G q).1,(Generator.graph_exact G q).2.2⟩

theorem runtime_stage (i) : ∃ s, ∀ t ≥ s, ∀ d,
    Ordinary d (stageCode i t) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g := by
  simp only [stage_eq]
  exact Generator.eventually_ordinary i

theorem runtime_negative (i) : (¬∃ g, Branch (allowedAt i) g) ↔ ∃ t, survivesAt i t = false := by
  simp only [survivesAt,search_eq]
  exact Generator.empty_iff i

#print axioms runtime_graph
#print axioms route_eq
#print axioms runtime_stage
#print axioms runtime_negative
end NC

open GridCode GridCode.Board GridCode.Pen FullImage ExactRequest
namespace NC
variable {J T : Type} [Fintype J] [Fintype T] {S : TestSet}

theorem repeat_parse (e : ℕ) (l : List ℕ) :
    parse (B J T S) Slot e (repeatWord (Fintype.card (B J T S)) (Fintype.card Slot) e l) =
    FullImage.lift S e (baseList _ l,unitList (B J T S) Slot 0 l) := by
  let b := Fintype.card (B J T S)
  let h := Fintype.card Slot
  apply Prod.ext
  · funext i
    let j := (Fintype.equivFin _ i).val
    have lt : j < b := (Fintype.equivFin _ i).isLt
    change (j ∈ repeatWord b h e l) = (j ∈ l)
    simp [repeatWord,lt,show j < b+(e+1)*h by omega]
  funext j i
  let r := (Fintype.equivFin _ i).val
  have lt : r < h := (Fintype.equivFin _ i).isLt
  have q : r + h*j.val < (e+1)*h := by
    have a := Nat.mul_le_mul_right h (show j.val+1 ≤ e+1 from j.isLt)
    rw [Nat.add_mul,one_mul,mul_comm j.val] at a
    omega
  change (b + (r + h*j.val) ∈ repeatWord b h e l) = (b + (r + h*0) ∈ l)
  simp only [repeatWord,List.mem_filter,List.mem_range,decide_eq_true_eq,
    show b + (r+h*j.val) < b+(e+1)*h by omega,true_and,
    if_neg (show ¬b+(r+h*j.val) < b by omega),Nat.add_sub_cancel_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,mul_zero,add_zero]

def semantics (B H : Type) [Fintype B] [Fintype H] (e : ℕ) (l : List (List ℕ)) :=
  parse B H e '' {w | w ∈ l}

theorem assemble_exact (e : ℕ) (I W : List (List ℕ)) :
    semantics (B J T S) Slot e (assemble (Fintype.card (B J T S)) (Fintype.card Slot) e I W).2 =
    semantics (B J T S) Slot e I ∪ FullImage.lift S e ''
      ((fun l => (baseList (B J T S) l,unitList (B J T S) Slot 0 l)) '' {l | l ∈ W}) := by
  ext w
  constructor
  · rintro ⟨l,h,rfl⟩
    rcases List.mem_append.mp h with a|a
    · exact Or.inl ⟨l,a,rfl⟩
    obtain ⟨m,t,rfl⟩ := List.mem_map.mp a
    exact Or.inr ⟨_,⟨m,t,rfl⟩,(repeat_parse _ _).symm⟩
  rintro (⟨l,t,rfl⟩|⟨_,⟨l,t,rfl⟩,rfl⟩)
  · exact ⟨l,List.mem_append_left _ t,rfl⟩
  exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem t),repeat_parse _ _⟩

#print axioms repeat_parse
#print axioms assemble_exact
end NC

namespace NC
theorem layer_eq (b w i) : layer b w i = UniformCodes.layer b w i := rfl

theorem padded (b w i : ℕ) :
    (layer b w i).unpair.1 = i ∧ 6 * w * b < layer b w i :=
  ⟨by simp [layer],Nat.right_le_pair _ _⟩

#print axioms layer_eq
#print axioms padded
end NC

