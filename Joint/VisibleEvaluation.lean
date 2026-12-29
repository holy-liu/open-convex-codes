import PrefixBridge

/-! # Reading the entire finite evaluator relative to any branch -/
open PositiveInfo RealizationDegrees RealDec Nat.Partrec
open scoped Classical
noncomputable section
namespace PrefixMachine
namespace Visible
variable {A : ℕ → Prop} {g : ℕ → Bool} {a b c d : ℕ → ℕ}

theorem words (v : Palette A g) (p : Primrec a) (q : Primrec b) :
    PositiveInfo.Pos A (fun z : ℕ × List Bool => word g (a z.1) (b z.1) = z.2) := by
  have i := Primrec.fst (α := ℕ × List Bool) (β := ℕ)
  have j := Primrec.fst.comp i
  have m := Primrec.nat_add.comp (p.comp j) Primrec.snd
  have t := (Primrec.list_getD false).comp (Primrec.snd.comp i) Primrec.snd
  have z := (PathCodes.graph v).pre (m.pair t)
  have n := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List Bool))
  have l := Primrec.eq.comp (q.comp Primrec.fst) n
  apply ((PositiveInfo.Pos.prim l).and (PositiveInfo.Pos.all_list (Primrec.list_range.comp n) z)).congr
  rintro ⟨u,L⟩
  change (b u = L.length ∧ ∀ i ∈ List.range L.length, g (a u+i) = L.getD i false) ↔ _
  rw [← PathCodes.follows_iff (fun i => g (a u+i)),PathCodes.Follows,NeuralCode.initial_eq]
  simp only [word_eq]
  constructor
  · rintro ⟨k,j⟩
    rw [k]
    exact j.symm
  rintro rfl
  simp

theorem segment (v : Palette A g) (p : Primrec a) (q : Primrec b) (r : Primrec c) :
    Palette A (fun m => decide (value g (a m) (b m) = c m)) := by
  have t : Primrec (fun z : ℕ × List Bool => decide (Encodable.encode z.2 = c z.1)) :=
    (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) (r.comp Primrec.fst)).decide
  intro w
  have l := PositiveInfo.Pos.prim (A := A) (Primrec.eq.comp t (Primrec.const w))
  apply ((words v p q).and l).ex.congr
  intro n
  simp [value]
  rfl

theorem decide_p {P : ℕ → Prop} [DecidablePred P] (h : PrimrecPred P) :
    Palette A (fun n => decide (P n)) :=
  fun t => PositiveInfo.Pos.prim (Primrec.eq.comp h.decide (Primrec.const t))

theorem bin (k : ℕ) (p : Primrec a) (q : Primrec b) :
    Primrec fun m => binary k (a m) (b m) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp p q)) (Primrec.const k)

theorem entry (v : Palette A g) (p : Primrec a) (q : Primrec b) (r : Primrec c)
    (s : Primrec d) (op : Tag) :
    Palette A (fun m => exactTable g op (a m) (b m) (c m) (d m)) := by
  cases op with
  | add => exact decide_p (Primrec.eq.comp (Primrec.nat_add.comp p q) r)
  | mul => exact decide_p (Primrec.eq.comp (Primrec.nat_mul.comp p q) r)
  | pair => exact decide_p (Primrec.eq.comp (Primrec₂.natPair.comp p q) r)
  | both => exact decide_p (Primrec.eq.comp (bin 4 p q) r)
  | compose => exact decide_p (Primrec.eq.comp (bin 6 p q) r)
  | recurse => exact decide_p (Primrec.eq.comp (bin 5 p q) r)
  | search =>
    exact decide_p (Primrec.eq.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) p) (Primrec.const 7)) r)
  | step =>
    have x : Primrec (fun m => Code.ofNatCode (b m)) :=
      (parseN_pr (A := Code)).comp q
    exact decide_p (Primrec.eq.comp (Code.primrec_evaln.comp ((p.pair x).pair r))
      (Primrec.option_some.comp s))
  | bit => exact v.pre p
  | segment => exact segment v p q r

end Visible
end PrefixMachine
end
#print axioms PrefixMachine.Visible.entry

/-! # Every tile is uniformly computable from a branch -/
open PositiveInfo RealizationDegrees RealDec Nat.Partrec
open scoped Classical
noncomputable section
namespace PrefixMachine
namespace Visible
variable {A : ℕ → Prop} {g : ℕ → Bool} {a b c d : ℕ → ℕ}

open GridCode.Tape.Effective

theorem valuation (i : Ax) : Primrec fun m => locate m i := by
  let D := fun m k => scale i ^ k ∣ m
  have dp : PrimrecRel D :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (power.comp
      (Primrec.const (scale i)) Primrec.snd)) (Primrec.const 0)).of_eq
        (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  apply (Primrec.nat_findGreatest Primrec.id dp).of_eq
  intro m
  rw [Nat.findGreatest_eq_iff,locate]
  by_cases z : m = 0
  · subst m; simp; grind
  have iff (k) : D m k ↔ k ≤ m.factorization (scale i) :=
    (prime i).pow_dvd_iff_le_factorization z
  exact ⟨(Nat.lt_pow_self (prime i).one_lt).le.trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero z) ((iff _).mpr le_rfl)),
    fun _ => (iff _).mpr le_rfl,fun _ h _ a => h.not_ge ((iff _).mp a)⟩


theorem cap_visible (p : Primrec a) : Palette A fun m => cap (a m) := by
  intro t
  exact PositiveInfo.Pos.prim ((Primrec.eq.comp (Primrec.nat_min.comp p (Primrec.const 8))
    (Primrec.const t.val)).of_eq (fun m => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩))

theorem gauge {u : ℕ → Pos} (p : ∀ i, Primrec fun m => u m i) :
    Palette A (fun m => Gauge.real (u m)) := by
  have l : Palette A (fun m => fun i => cap (u m i)) :=
    Palette.family fun i => cap_visible (p i)
  have t : Palette A (fun m => fun i j => decide (u m i < u m j)) :=
    Palette.family fun i => Palette.family fun j => decide_p (Primrec.nat_lt.comp (p i) (p j))
  have w : Palette A (fun m => fun i j => decide (u m i+1 = u m j)) :=
    Palette.family fun i => Palette.family fun j =>
      decide_p (Primrec.eq.comp (Primrec.succ.comp (p i)) (p j))
  exact (l.prod (t.prod w)).map fun z => Gauge.mk z.1 z.2.1 z.2.2

theorem tile_visible {u : ℕ → Pos} {arm : ℕ → Bool} (p : ∀ i, Primrec fun m => u m i)
    (on : Palette A arm) (T : Table)
    (z : ∀ (f : ℕ → Ref → ℕ), (∀ i, Primrec fun m => f m i) →
      ∀ op, Palette A (fun m => refRead T (f m) op)) :
    Palette A (fun m => tile (arm m) T (u m)) := by
  have l : Palette A (fun m => ports T (valuesAt (u m))) := by
    apply Palette.family
    intro i
    apply z (fun m => coord (wire i) (valuesAt (u m))) _ (wire i).op
    intro j
    simp only [← pin_index]
    exact p _
  have r : Palette A (fun m => refRead T (references (u m))) :=
    Palette.family (z (fun m => references (u m)) (fun _ => p _))
  exact ((gauge p).prod (on.prod (l.prod r))).map
    (fun z => Tile.mk z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem blank_visible (p : Primrec a) (q : Primrec b) :
    Palette A (fun m => mock (a m) (b m)) :=
  tile_visible (u := fun m => locate (b m)) (fun i => (valuation i).comp q)
    (decide_p (Primrec.eq.comp ((valuation row).comp q) p)) off
    (fun _ _ _ => Palette.const _ _)

theorem forward (v : Palette A g) (e : ℕ) : Palette A (write e g) := by
  have s : Palette A (fun m => tile (decide (locate m row = e)) (exactTable g) (locate m)) :=
    tile_visible (u := locate) valuation (decide_p (Primrec.eq.comp (valuation row)
      (Primrec.const e))) _ (fun _ p o => entry v (p 0) (p 1) (p 2) (p 3) o)
  have b := blank_visible (A := A) (Primrec.const e) Primrec.id
  have t := (Primrec.eq.comp (valuation row) (Primrec.const e)).and
    (Primrec.eq.comp (valuation lock) (Primrec.const e))
  apply (Palette.select t s b).congr
  intro n
  by_cases h : locate n row = e ∧ locate n lock = e <;> simp [write,draw,shield,mock,blank,h]

theorem fast : FieldProgram.Colours mock := by
  have z := blank_visible (A := fun _ => True) (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)
  intro t
  apply (FieldProgram.cpPre (UniformCodes.plain_comp z t)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp).of_eq
  intro x
  simp only [Nat.unpair_pair]

end Visible
end PrefixMachine
end
#print axioms PrefixMachine.Visible.forward
#print axioms PrefixMachine.Visible.fast
