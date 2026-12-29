import ExecutableCodes

/-! # Executable compilation of binary safety automata

States are numbered from zero. Each pair stores the successor for input
zero and input one, respectively. Leaving the array rejects. A single
descending sequence of lists computes the greatest viable subset.
-/

namespace NeuralCode.Generator
open PositiveInfo RealizationDegrees

abbrev Graph := List (ℕ × ℕ)

def go (G : Graph) (q : ℕ) (b : Bool) : ℕ :=
  let v := G.getD q (G.length,G.length)
  bif b then v.2 else v.1

def safe (G : Graph) (q : ℕ) (L : List Bool) := L.foldl (go G) q < G.length

def prune (G : Graph) (V : List ℕ) :=
  V.filter fun q => decide (go G q false ∈ V ∨ go G q true ∈ V)

def viable (G : Graph) : ℕ → List ℕ
  | 0 => List.range G.length
  | n+1 => prune G (viable G n)

def core (G : Graph) := viable G G.length

def graphCode (G : Graph) (q : ℕ) := generate (decide (q ∈ core G))

def chooseBit (G : Graph) (q : ℕ) : Bool := decide (go G q true ∈ core G)

def walk (G : Graph) (q : ℕ) (n : ℕ) : ℕ :=
  Nat.rec q (fun _ s => go G s (chooseBit G s)) n

def route (G : Graph) (q : ℕ) (n : ℕ) := chooseBit G (walk G q n)

variable (G : Graph) (q : ℕ)

theorem shorter (n) : (viable G (n+1)).Sublist (viable G n) := List.filter_sublist

theorem stable : prune G (core G) = core G := by
  have desc (n) : prune G (viable G n) = viable G n ∨ (viable G n).length + n ≤ G.length := by
    induction n with
    | zero => exact Or.inr (by simp [viable])
    | succ n ih =>
      by_cases h : prune G (viable G n) = viable G n
      · left; rw [viable,h,h]
      have v := (shorter G n).length_le
      have t : (viable G (n+1)).length ≠ (viable G n).length :=
        fun a => h ((shorter G n).eq_of_length a)
      have w := ih.resolve_left h
      exact Or.inr (by omega)
  rcases desc G.length with a|a
  · exact a
  have z : core G = [] := List.length_eq_zero_iff.mp (by unfold core; omega)
  rw [z]; rfl

theorem bounded (n) : viable G n ⊆ List.range G.length := by
  induction n with
  | zero => exact List.Subset.refl _
  | succ n h => exact fun _ a => h ((shorter G n).subset a)

theorem next (h : q ∈ core G) : go G q (chooseBit G q) ∈ core G := by
  have a : q ∈ prune G (core G) := by rw [stable]; exact h
  have b := of_decide_eq_true (List.mem_filter.mp a).2
  by_cases c : go G q true ∈ core G
  · simp [chooseBit,c]
  simpa [chooseBit,c] using b.resolve_right c

theorem guiding (h : q ∈ core G) : Branch (safe G q) (route G q) := by
  have stays (n) : walk G q n ∈ core G := by
    induction n with
    | zero => exact h
    | succ n ih => exact next G _ ih
  have atN (n) : (PathCodes.initial (route G q) n).foldl (go G) q = walk G q n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PathCodes.initial_succ,List.foldl_append,ih]
      rfl
  rw [← branch_iff]
  intro n
  unfold safe
  rw [atN]
  exact List.mem_range.mp (bounded G _ (stays n))

theorem survives {g} (h : Branch (safe G q) g) : q ∈ core G := by
  let atN := fun n => (PathCodes.initial g n).foldl (go G) q
  have v (m n) : atN n ∈ viable G m := by
    induction m generalizing n with
    | zero => exact List.mem_range.mpr (branch_iff.mpr h n)
    | succ m ih =>
      refine List.mem_filter.mpr ⟨ih n,decide_eq_true ?_⟩
      have t : go G (atN n) (g n) ∈ viable G m := by
        have z := ih (n+1)
        rw [show atN (n+1) = go G (atN n) (g n) by
          simp [atN,PathCodes.initial_succ]] at z
        exact z
      cases f : g n <;> rw [f] at t
      · exact Or.inl t
      exact Or.inr t
  exact v G.length 0

theorem route_pr : Primrec (route G q) := by
  have l : Primrec (fun i => go G i true) :=
    Primrec.snd.comp ((Primrec.list_getD _).comp (Primrec.const G) Primrec.id)
  have r : Primrec (fun i => go G i false) :=
    Primrec.fst.comp ((Primrec.list_getD _).comp (Primrec.const G) Primrec.id)
  have mem (V : List ℕ) : PrimrecPred (fun i => go G i true ∈ V) := by
    induction V with
    | nil => exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 1)).of_eq (fun i => by simp)
    | cons i t ih =>
      exact ((Primrec.eq.comp l (Primrec.const i)).or ih).of_eq (fun j => List.mem_cons.symm)
  have c : Primrec (chooseBit G) := (mem (core G)).decide
  have s : Primrec (fun i => go G i (chooseBit G i)) := c.cond l r
  have w : Primrec (walk G q) := Primrec.nat_rec' (h := fun _ p => go G p.2 (chooseBit G p.2))
    Primrec.id (Primrec.const q) (s.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact c.comp w

theorem oracle_path (Y : ℕ → ℕ) :
    q ∈ core G ↔ ComputesBranch Y (safe G q) := by
  refine ⟨fun h => ⟨route G q,guiding G q h,(bool_palette _ _).mp ?_⟩,?_⟩
  · exact fun t => Pos.prim (Primrec.eq.comp (route_pr G q) (Primrec.const t))
  exact fun ⟨_,b,_⟩ => survives G q b

theorem graph_exact :
    (∀ d, Ordinary d (graphCode G q) ↔ 3 ≤ d ∧ ∃ g, Branch (safe G q) g) ∧
    (∀ d, Effective d (graphCode G q) ↔ 3 ≤ d ∧ ComputesBranch (fun _ => 0) (safe G q)) ∧
    ∀ Y d, WithOracle Y d (graphCode G q) ↔ 3 ≤ d ∧ ComputesBranch Y (safe G q) := by
  have v (Y : ℕ → ℕ) (d : ℕ) := (oracle_generate (d := d) (decide (q ∈ core G)) Y).trans
    (and_congr_right (fun _ => decide_eq_true_iff.trans (oracle_path G q Y)))
  refine ⟨fun d => (ordinary_generate _).trans ?_,fun d => zero_oracle.symm.trans (v _ d),v⟩
  exact and_congr_right fun _ => decide_eq_true_iff.trans
    ⟨fun h => ⟨_,guiding G q h⟩,fun ⟨_,h⟩ => survives G q h⟩

theorem graph_index {i} (h : ∀ g, Branch (allowedAt i) g ↔ Branch (safe G q) g) :
    (∀ d, Ordinary d (graphCode G q) ↔ 3 ≤ d ∧ ∃ g, Branch (allowedAt i) g) ∧
    ∀ Y d, WithOracle Y d (graphCode G q) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i) := by
  simp only [ComputesBranch,h]
  exact ⟨(graph_exact G q).1,(graph_exact G q).2.2⟩

#print axioms route_pr
#print axioms graph_exact
#print axioms graph_index
end NeuralCode.Generator

