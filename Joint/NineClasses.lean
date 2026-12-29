import PrefixGeometry

/-! # The nine profiles exhaust the downward case -/
namespace PrefixShape
abbrev Profile := Option (Bool × Fin 4)
abbrev Stream := ℕ → Bool

def weight (g : Stream) : ℕ := if g 1 then 2 else if g 2 then 1 else 3

def shape : Profile → Set Stream
  | none => ∅
  | some (f,k) => {g | if g 0 then weight g ≤ k.val else if g 1 then True else f = true}

variable {c : Program}

theorem rank (d : Down c) : ∃ k : Fin 4, ∀ g : Stream,
    (Free c 3 ∧ (if g 1 then Free c 11 else if g 2 then Free c 102 else Free c 6)) ↔
      weight g ≤ k.val := by
  by_cases a : Free c 3
  · by_cases b : Free c 6
    · have u : Free c 11 := d 2 0 3 (by decide) b
      have v : Free c 102 := d 2 0 10 (by decide) b
      exact ⟨3,fun g => by cases h : g 1 <;> cases t : g 2 <;> simp [a,b,u,v,weight,h,t]⟩
    by_cases u : Free c 11
    · have v : Free c 102 := d 2 3 10 (by decide) u
      exact ⟨2,fun g => by cases h : g 1 <;> cases t : g 2 <;> simp [a,b,u,v,weight,h,t]⟩
    by_cases v : Free c 102
    · exact ⟨1,fun g => by cases h : g 1 <;> cases t : g 2 <;> simp [a,b,u,v,weight,h,t]⟩
    exact ⟨0,fun g => by cases h : g 1 <;> cases t : g 2 <;> simp [a,b,u,v,weight,h,t]⟩
  exact ⟨0,fun g => by cases h : g 1 <;> cases t : g 2 <;> simp [a,weight,h,t]⟩

theorem classify (d : Down c) : ∃ r, {g | Path c g} = shape r := by
  classical
  by_cases a : ∃ g, Path c g
  · obtain ⟨z,p⟩ := (inhabited_iff d).mp a
    obtain ⟨k,h⟩ := rank d
    refine ⟨some (decide (Free c 2), k),?_⟩
    ext g
    change Path c g ↔ if g 0 then weight g ≤ k.val else
      if g 1 then True else decide (Free c 2) = true
    rw [form d z p,decide_eq_true_eq,h]
  exact ⟨none,Set.eq_empty_of_forall_notMem fun g u => a ⟨g,u⟩⟩

end PrefixShape
#print axioms PrefixShape.classify

/-! # Different profiles determine different path sets -/
namespace PrefixShape

def probe (k : Fin 4) (n : ℕ) : Bool :=
  if n = 0 then true else if n = 1 then decide (k.val = 2) else decide (k.val = 1)

theorem probe_weight (k : Fin 4) (h : k ≠ 0) : weight (probe k) = k.val := by
  fin_cases k <;> first | contradiction | rfl

theorem probe_read (f : Bool) (k m : Fin 4) (h : k ≠ 0) :
    probe k ∈ shape (some (f,m)) ↔ k ≤ m := by
  change (if probe k 0 then weight (probe k) ≤ m.val else if probe k 1 then True else f = true) ↔ _
  rw [if_pos (show probe k 0 = true from rfl),probe_weight k h]
  rfl

theorem rank_le {a b : Bool} {k m : Fin 4}
    (h : shape (some (a,k)) = shape (some (b,m))) : k ≤ m := by
  by_cases v : k = 0
  · exact v ▸ Fin.zero_le _
  exact (probe_read b k m v).mp (h ▸ (probe_read a k k v).mpr le_rfl)

theorem recognizes (a : Bool) (k : Fin 4) : witness ∈ shape (some (a,k)) := by
  simp [shape,witness]

theorem shape_injective : Function.Injective shape := by
  rintro (_|⟨a,k⟩) (_|⟨b,m⟩) h
  · rfl
  · exact (Set.notMem_empty _ (h.symm ▸ recognizes b m)).elim
  · exact (Set.notMem_empty _ (h ▸ recognizes a k)).elim
  have u : a = b := by
    have t := Set.ext_iff.mp h (fun _ => false)
    simpa [shape] using t
  rw [u,le_antisymm (rank_le h) (rank_le h.symm)]

end PrefixShape
#print axioms PrefixShape.shape_injective

/-! # Realizing a primitive recursive family of initial segments -/
namespace PrefixShape

theorem domain_code {P : ℕ → Prop} (h : PrimrecPred P) :
    ∃ c : Program, ∀ n, (c.eval n).Dom ↔ P n := by
  classical
  let w (n : ℕ) : Part ℕ := bif decide (P n) then Part.some 0 else Part.none
  have k : Partrec w := Partrec.cond h.decide.to_comp
    (Computable.const (0:ℕ)).partrec Partrec.none
  obtain ⟨c,f⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp k)
  refine ⟨c,fun n => ?_⟩
  rw [f]
  by_cases a : P n <;> simp [w,a]

theorem step_dom (f h : Program) (i j : ℕ) :
    ((f.prec h).eval (Nat.pair i (j+1))).Dom ↔
      ∃ t ∈ (f.prec h).eval (Nat.pair i j), (h.eval (Nat.pair i (Nat.pair j t))).Dom := by
  rw [Nat.Partrec.Code.eval_prec_succ,Part.bind_eq_bind,Part.dom_iff_mem]
  constructor
  · rintro ⟨k,b⟩
    obtain ⟨t,u,v⟩ := Part.mem_bind_iff.mp b
    exact ⟨t,u,Part.dom_iff_mem.mpr ⟨k,v⟩⟩
  rintro ⟨t,u,g⟩
  obtain ⟨k,v⟩ := Part.dom_iff_mem.mp g
  exact ⟨k,Part.mem_bind_iff.mpr ⟨t,u,v⟩⟩

theorem lengths {L : ℕ → ℕ} (h : Primrec L) :
    ∃ f u : Program, ∀ i j, Free (f.prec u) (Nat.pair i j) ↔ L i ≤ j := by
  obtain ⟨f,a⟩ := domain_code (Primrec.nat_lt.comp (Primrec.const 0) h)
  have v : PrimrecPred (fun n : ℕ => n.unpair.2.unpair.1 + 1 < L n.unpair.1) :=
    Primrec.nat_lt.comp
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
      (h.comp (Primrec.fst.comp Primrec.unpair))
  obtain ⟨u,b⟩ := domain_code v
  refine ⟨f,u,fun i j => ?_⟩
  suffices g : ((f.prec u).eval (Nat.pair i j)).Dom ↔ j < L i by
    rw [Free,g,not_lt]
  induction j with
  | zero => rw [Nat.Partrec.Code.eval_prec_zero];exact a i
  | succ j ih =>
    rw [step_dom]
    simp only [b,Nat.unpair_pair]
    constructor
    · exact fun ⟨_,_,e⟩ => e
    intro e
    obtain ⟨t,w⟩ := Part.dom_iff_mem.mp (ih.mpr (by omega))
    exact ⟨t,w,e⟩

end PrefixShape
#print axioms PrefixShape.lengths

/-! # Sharpness for outer primitive recursion -/
namespace PrefixShape

def lastLength (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => 11
  | 1 => 4
  | 2 => 1
  | _ => 0

def cuts (b : Bool) (k : Fin 4) (n : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) n 0 (fun t => Nat.casesOn (motive := fun _ => ℕ) t (if b then 0 else 1) (fun _ => lastLength k))

theorem cuts_pr (b : Bool) (k : Fin 4) : Primrec (cuts b k) :=
  by
  unfold cuts
  apply Primrec.nat_casesOn Primrec.id (.const 0)
  exact Primrec.nat_casesOn Primrec.snd (.const (if b then 0 else 1))
    (h := fun _ _ => lastLength k) (Primrec.const _)

theorem cuts_right (k : Fin 4) (g : Stream) :
    (if g 1 then lastLength k ≤ 3 else if g 2 then lastLength k ≤ 10
      else lastLength k ≤ 0) ↔ weight g ≤ k.val := by
  fin_cases k <;> cases h : g 1 <;> cases t : g 2 <;> simp [lastLength,weight,h,t]

theorem realize (r : Profile) : ∃ f u : Program, {g | Path (f.prec u) g} = shape r := by
  rcases r with _ | ⟨b,k⟩
  · obtain ⟨f,u,h⟩ := lengths (Primrec.const (1:ℕ))
    refine ⟨f,u,Set.eq_empty_of_forall_notMem fun g t => ?_⟩
    exact (show ¬(1:ℕ) ≤ 0 by decide) ((h 0 0).mp (t 0))
  obtain ⟨f,u,h⟩ := lengths (cuts_pr b k)
  let c := f.prec u
  have z : Free c 0 := (h 0 0).mpr le_rfl
  have p : Free c 10 := (h 1 3).mpr (by cases b <;> simp [cuts])
  have l : Free c 2 ↔ b = true := (h 1 0).trans (by cases b <;> simp [cuts])
  have t : Free c 3 := (h 1 1).mpr (by cases b <;> simp [cuts])
  have x : Free c 6 ↔ lastLength k ≤ 0 := h 2 0
  have y : Free c 11 ↔ lastLength k ≤ 3 := h 2 3
  have v : Free c 102 ↔ lastLength k ≤ 10 := h 2 10
  refine ⟨f,u,?_⟩
  ext g
  change Path c g ↔ if g 0 then weight g ≤ k.val else if g 1 then True else b = true
  rw [form (prec_down f u) z p]
  rw [l,iff_true_intro t,true_and,x,y,v,cuts_right]

def classes := {S : Set Stream | ∃ f u : Program, {g | Path (f.prec u) g} = S}

theorem exactly : classes = Set.range shape := by
  ext S
  constructor
  · rintro ⟨f,u,rfl⟩
    obtain ⟨r,h⟩ := classify (prec_down f u)
    exact ⟨r,h.symm⟩
  rintro ⟨r,rfl⟩
  exact realize r

theorem nine : classes.ncard = 9 := by
  rw [exactly,Set.ncard_range_of_injective shape_injective,Nat.card_eq_fintype_card]
  simp [Profile]

end PrefixShape
#print axioms PrefixShape.realize
#print axioms PrefixShape.exactly
#print axioms PrefixShape.nine

