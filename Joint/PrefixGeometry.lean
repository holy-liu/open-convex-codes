import QuietPrograms
import RuntimeProof

/-! # Downward domains in the second coordinate of the pairing function

Every program with outermost constructor prec has this property, even
when both of its subprograms use arbitrary unbounded searches.
-/
namespace PrefixShape
abbrev Program := Nat.Partrec.Code
def Free (c : Program) (n : ℕ) := ¬ (c.eval n).Dom

def Down (c : Program) :=
  ∀ a b k : ℕ, b ≤ k → Free c (Nat.pair a b) → Free c (Nat.pair a k)

theorem prec_down (f h : Program) : Down (f.prec h) := by
  intro a b k t v
  induction t with
  | refl => exact v
  | step _ ih =>
    intro m
    obtain ⟨z,u⟩ := Part.dom_iff_mem.mp m
    rw [Nat.Partrec.Code.eval_prec_succ,Part.bind_eq_bind,Part.mem_bind_iff] at u
    obtain ⟨y,g,_⟩ := u
    exact ih (Part.dom_iff_mem.mpr ⟨y,g⟩)

theorem pair_down {f h : Program} (a : Down f) (b : Down h) :
    Down (f.pair h) := by
  intro i j k w z g
  obtain ⟨_,x⟩ := Part.dom_iff_mem.mp g
  obtain ⟨_,u,_,v,_⟩ := PathCheck.paired x
  have m : (f.eval (Nat.pair i j)).Dom := by
    by_contra d
    exact a i j k w d (Part.dom_iff_mem.mpr ⟨_,u⟩)
  have n : (h.eval (Nat.pair i j)).Dom := by
    by_contra d
    exact b i j k w d (Part.dom_iff_mem.mpr ⟨_,v⟩)
  exact z ⟨m,n⟩

def word (g : ℕ → Bool) (n : ℕ) := List.ofFn fun i : Fin n => g i.val
def Path (c : Program) (g : ℕ → Bool) := ∀ n, Free c (Encodable.encode (word g n))
def tail (g : ℕ → Bool) := fun n => g (n+1)

theorem cons (g : ℕ → Bool) (n : ℕ) :
    word g (n+1) = g 0 :: word (tail g) n := by
  rw [word,List.ofFn_succ]
  rfl

theorem grows (g : ℕ → Bool) (n : ℕ) :
    Encodable.encode (word g n) < Encodable.encode (word g (n+1)) := by
  rw [word,word,List.ofFn_succ',List.concat_eq_append]
  exact NC.enc_grow _ _

theorem mono (g : ℕ → Bool) : StrictMono (fun n => Encodable.encode (word g n)) :=
  strictMono_nat_of_lt_succ (grows g)

theorem path_iff (j : ℕ) (g : ℕ → Bool) :
    NeuralCode.Branch (NeuralCode.allowedAt j) g ↔ Path (Nat.Partrec.Code.ofNatCode j) g := Iff.rfl

end PrefixShape
#print axioms PrefixShape.prec_down
#print axioms PrefixShape.pair_down
#print axioms PrefixShape.path_iff

/-! # A universal cylinder and two fixed tests for nonemptiness -/
namespace PrefixShape
variable {c : Program} {g : ℕ → Bool}

theorem zero : Encodable.encode (word g 0) = 0 := rfl
theorem one : word g 1 = [g 0] := by simp [word,List.ofFn_succ]
theorem two : word g 2 = [g 0,g 1] := by simp [word,List.ofFn_succ]

theorem necessary (d : Down c) (u : Path c g) : Free c 0 ∧ Free c 10 := by
  refine ⟨u 0,?_⟩
  have a := u 1
  have b := u 2
  rw [one] at a
  rw [two] at b
  cases h : g 0
  · rw [h] at b
    cases v : g 1
    · rw [v] at b
      exact d 1 0 3 (by decide) b
    rw [v] at b
    exact b
  rw [h] at a
  exact d 1 1 3 (by decide) a

theorem false_pair (q : ℕ) (v : 2 ≤ q) :
    (Nat.pair (Encodable.encode false) q).succ = Nat.pair 1 q := by
  change (Nat.pair 0 q).succ = _
  rw [Nat.pair,Nat.pair,if_pos (by omega),if_pos (by omega)]

theorem cylinder (d : Down c) (z : Free c 0) (p : Free c 10)
    (h : g 0 = false) (k : g 1 = true) : Path c g := by
  intro n
  match n with
  | 0 => exact z
  | 1 =>
    rw [one,h]
    exact d 0 0 1 (by decide) z
  | n+2 =>
    rw [cons,h,Encodable.encode_list_cons]
    have a : 3 ≤ Encodable.encode (word (tail g) (n+1)) := by
      have b := (mono (tail g)).monotone (Nat.le_add_left 1 n)
      change Encodable.encode (word (tail g) 1) ≤ _ at b
      rw [one,show tail g 0 = true from k] at b
      exact b
    rw [false_pair _ (by omega)]
    exact d 1 3 _ a p

def witness (n : ℕ) := decide (0 < n)

theorem inhabited_iff (d : Down c) :
    (∃ g, Path c g) ↔ Free c 0 ∧ Free c 10 :=
  ⟨fun ⟨_,h⟩ => necessary d h,fun ⟨z,p⟩ => ⟨witness,cylinder d z p rfl rfl⟩⟩

theorem uniform (d : Down c) (u : ∃ g, Path c g) (h : g 0 = false) (k : g 1 = true) :
    Path c g :=
  let z := (inhabited_iff d).mp u
  cylinder d z.1 z.2 h k

end PrefixShape
#print axioms PrefixShape.inhabited_iff
#print axioms PrefixShape.uniform

/-! # Three bits determine the whole path class -/
namespace PrefixShape
variable {c : Program} {g : ℕ → Bool}

theorem true_pair (q : ℕ) (v : 3 ≤ q) :
    (Nat.pair (Encodable.encode true) q).succ = Nat.pair 2 q := by
  change (Nat.pair 1 q).succ = _
  rw [Nat.pair,Nat.pair,if_pos (by omega),if_pos (by omega)]

theorem extend (d : Down c) (b : Bool) {r s : ℕ} (h : 2 ≤ r) (k : r ≤ s)
    (v : Free c (Nat.pair (Encodable.encode b) r).succ) :
    Free c (Nat.pair (Encodable.encode b) s).succ := by
  cases b with
  | false =>
    rw [false_pair r h] at v
    rw [false_pair s (h.trans k)]
    exact d 1 _ _ k v
  | true =>
    by_cases e : 3 ≤ r
    · rw [true_pair r e] at v
      rw [true_pair s (e.trans k)]
      exact d 2 _ _ k v
    have t : r = 2 := by omega
    subst r
    rcases k.eq_or_lt with a|a
    · exact a ▸ v
    rw [true_pair s a]
    exact d 2 0 s (Nat.zero_le s) v

theorem three (d : Down c) :
    Path c g ↔ ∀ n ≤ 3, Free c (Encodable.encode (word g n)) := by
  refine ⟨fun h n _ => h n,?_⟩
  intro h n
  rcases le_or_gt n 3 with v|v
  · exact h n v
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have a := h 3 le_rfl
  rw [cons,Encodable.encode_list_cons] at a ⊢
  exact extend d (g 0) ((mono (tail g)).id_le 2)
    ((mono (tail g)).monotone (show 2 ≤ k by omega)) a

theorem three_eq (d : Down c) {u : ℕ → Bool} (h : ∀ i < 3, g i = u i) :
    Path c g ↔ Path c u := by
  rw [three d,three d]
  refine forall_congr' fun n => forall_congr' fun a => ?_
  have v : word g n = word u n :=
    congrArg List.ofFn (funext fun i : Fin n => h i.val (i.isLt.trans_le a))
  rw [v]

end PrefixShape
#print axioms PrefixShape.extend
#print axioms PrefixShape.three_eq

/-! # Cylinder coordinates for the nine possible classes -/
namespace PrefixShape
variable {c : Program} {g : ℕ → Bool}

theorem test (d : Down c) :
    Path c g ↔ Free c 0 ∧ Free c (Encodable.encode [g 0]) ∧
      Free c (Encodable.encode [g 0,g 1]) ∧ Free c (Encodable.encode [g 0,g 1,g 2]) := by
  have w : word g 3 = [g 0,g 1,g 2] := by simp [word,List.ofFn_succ]
  rw [three d]
  constructor
  · intro a
    exact ⟨a 0 (by decide),by rw [← one];exact a 1 (by decide),
      by rw [← two];exact a 2 (by decide),by rw [← w];exact a 3 le_rfl⟩
  rintro ⟨z,a,b,v⟩ n h
  interval_cases n
  · exact z
  · rw [one]; exact a
  · rw [two]; exact b
  rw [w]
  exact v

theorem form (d : Down c) (z : Free c 0) (p : Free c 10) :
    Path c g ↔
      if g 0 then Free c 3 ∧ (if g 1 then Free c 11 else if g 2 then Free c 102 else Free c 6)
      else if g 1 then True else Free c 2 := by
  rw [test d]
  have u : Free c (Encodable.encode [false]) := d 0 0 1 (by decide) z
  have y : Free c (Encodable.encode [true,false]) := d 0 0 2 (by decide) z
  cases a : g 0 <;> cases b : g 1 <;> cases t : g 2 <;>
    simp only [z,u,y,true_and,Bool.false_eq_true,if_false,if_true]
  · exact and_iff_left_of_imp fun h => d 1 0 2 (by decide) h
  · exact and_iff_left_of_imp fun h => d 1 0 10 (by decide) h
  · exact iff_true_intro ⟨p,d 1 3 4 (by decide) p⟩
  · exact iff_true_intro ⟨p,d 1 3 11 (by decide) p⟩
  · rfl
  · rfl
  · exact and_congr_right fun _ => and_iff_left_of_imp fun h => d 2 3 4 (by decide) h
  exact and_congr_right fun _ => and_iff_left_of_imp fun h => d 2 3 11 (by decide) h

end PrefixShape
#print axioms PrefixShape.form

