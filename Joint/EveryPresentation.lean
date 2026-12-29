import SpectrumOrder

/-! # A bounded switch that eventually identifies its first firing time -/
open Nat.Partrec RealDec NeuralCode NeuralCode.SizeBound
namespace PathSplice

def hit (x t : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln t (parseN x) 0).isSome

def offset (x n : ℕ) :=
  Nat.findGreatest (fun t => hit x t = false) n + 1

theorem hit_pr : Primrec₂ hit :=
  Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.snd.pair (parseN_pr.comp Primrec.fst)).pair (.const 0)))

theorem offset_pr : Primrec₂ offset := by
  have p : PrimrecRel (fun z : ℕ × ℕ => fun t => hit z.1 t = false) :=
    Primrec.eq.comp (hit_pr.comp (Primrec.fst.comp .fst) .snd) (Primrec.const false)
  exact Primrec.succ.comp (Primrec.nat_findGreatest Primrec.snd p)

theorem fires (x : ℕ) : halt x ↔ ∃ t, hit x t = true := by
  simp only [halt,Part.dom_iff_mem,Nat.Partrec.Code.evaln_complete,
    hit,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

theorem later {x s t : ℕ} (h : hit x s = true) (u : s ≤ t) : hit x t = true := by
  obtain ⟨a,v⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨a,Nat.Partrec.Code.evaln_mono u v⟩

theorem inert {x : ℕ} (h : ¬halt x) (t : ℕ) : hit x t = false := by
  have v : hit x t ≠ true := fun g => h ((fires x).mpr ⟨t,g⟩)
  simpa using v

theorem switch_time {x : ℕ} (h : halt x) :
    ∃ s, (∀ n, hit x n = true ↔ s ≤ n) ∧ (∀ n, s ≤ n → offset x n = s) := by
  have v := (fires x).mp h
  let s := Nat.find v
  have a : hit x s = true := Nat.find_spec v
  have e (n) : hit x n = true ↔ s ≤ n :=
    ⟨fun b => Nat.find_min' v b,fun l => later a l⟩
  have pos : 0 < s := by
    by_contra! w
    rw [Nat.eq_zero_of_le_zero w] at a
    simp [hit,Nat.Partrec.Code.evaln] at a
  refine ⟨s,e,?_⟩
  intro n hn
  have l : Nat.findGreatest (fun i => hit x i = false) n = s-1 := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega,fun _ => ?_,fun i hi _ => ?_⟩
    · have m : hit x (s-1) ≠ true := fun b => (by have := (e _).mp b; omega)
      simpa using m
    rw [(e i).mpr (by omega)]
    decide
  unfold offset
  rw [l]
  omega

end PathSplice
#print axioms PathSplice.offset_pr
#print axioms PathSplice.switch_time

/-! # Primitive recursive production of a family of forbidden-prefix indices -/
open Nat.Partrec RealDec NeuralCode NeuralCode.SizeBound
namespace PathSplice
abbrev Bits := List Bool
abbrev Input := ℕ × Bits

def rules (i j x : ℕ) (L : Bits) :=
  if hit x L.length then allowedAt j (L.drop (offset x L.length)) else allowedAt i L

def route (i j : ℕ) (z : Input) : ℕ × Bits :=
  bif hit z.1 z.2.length then (j,z.2.drop (offset z.1 z.2.length)) else (i,z.2)

theorem routing (i j : ℕ) : Primrec (route i j) := by
  have l : Primrec (fun z : Input => z.2.length) := Primrec.list_length.comp .snd
  exact Primrec.cond (hit_pr.comp .fst l)
    (Primrec.pair (.const j) (Primrec.list_drop.comp (offset_pr.comp .fst l) .snd))
    (Primrec.pair (.const i) .snd)

theorem indexed (i j : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, allowedAt (f x) = rules i j x := by
  apply indices_of_family
  have u := (Nat.Partrec.Code.eval_part.comp
    (parseN_pr.comp (Primrec.fst.comp (routing i j))).to_comp
    (Primrec.encode.comp (Primrec.snd.comp (routing i j))).to_comp).dom_re
  apply u.of_eq
  intro z
  cases h : hit z.1 z.2.length <;> simp [rules,route,h,allowedAt,packN]

theorem unchanged (i j : ℕ) {x : ℕ} (h : ¬halt x) :
    rules i j x = allowedAt i := by
  funext L
  simp [rules,inert h]

def graft (P Q : Bits → Prop) (s : ℕ) (L : Bits) :=
  if s ≤ L.length then Q (L.drop s) else P L

theorem changed (i j : ℕ) {x : ℕ} (h : halt x) :
    ∃ s, rules i j x = graft (allowedAt i) (allowedAt j) s := by
  obtain ⟨s,v,k⟩ := switch_time h
  refine ⟨s,?_⟩
  funext L
  unfold rules graft
  by_cases g : s ≤ L.length
  · rw [if_pos ((v _).mpr g),if_pos g,k _ g]
  rw [if_neg (mt (v _).mp g),if_neg g]

end PathSplice
#print axioms PathSplice.indexed
#print axioms PathSplice.changed

/-! # The spectrum after a finite delay

The initial path need not be computable. Only a finite fragment of it
is hard coded when transferring an oracle computation.
-/
open NeuralCode RealizationDegrees PositiveInfo
namespace PathSplice
abbrev Stream := ℕ → Bool
variable {P Q : Bits → Prop} {f g : Stream} {s : ℕ}

def bits (u : Stream) (n : ℕ) := List.ofFn fun i : Fin n => u i.val
def shift (s : ℕ) (g : Stream) := fun n => g (s+n)
def merge (s : ℕ) (f g : Stream) := fun n => if n < s then f n else g (n-s)

theorem drop_bits (s n : ℕ) (g : Stream) :
    (bits g (s+n)).drop s = bits (shift s g) n := by
  apply List.ext_getElem (by simp [bits])
  intro i u v
  simp only [List.getElem_drop,bits,List.getElem_ofFn,shift]

theorem shift_path (h : Branch (graft P Q s) g) : Branch Q (shift s g) := by
  intro n
  change Q (bits (shift s g) n)
  rw [← drop_bits]
  have v : graft P Q s (bits g (s+n)) := h _
  rw [graft,if_pos (by simp [bits])] at v
  exact v

theorem merge_path (h : Branch P f) (u : Branch Q g) (s : ℕ) :
    Branch (graft P Q s) (merge s f g) := by
  intro n
  change graft P Q s (bits (merge s f g) n)
  unfold graft
  rw [show (bits (merge s f g) n).length = n by simp [bits]]
  split
  next a =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [drop_bits,show shift s (merge s f g) = g from by
      funext i; simp [shift,merge]]
    exact u k
  next a =>
    have e : bits (merge s f g) n = bits f n := by
      apply congrArg List.ofFn
      funext i
      exact if_pos (i.isLt.trans (Nat.lt_of_not_ge a))
    rw [e]
    exact h n

theorem splice_palette {A : ℕ → Prop} (s : ℕ) (f : Stream) (h : Palette A g) :
    Palette A (merge s f g) := by
  have p : Primrec (fun n => (bits f s).getD n false) :=
    (Primrec.list_getD false).comp (.const _) .id
  have u : Palette A (fun n => (bits f s).getD n false) :=
    fun b => PositiveInfo.Pos.of_computable (Primrec.eq.comp p (.const b)).computablePred
  refine (Palette.select (Primrec.nat_lt.comp Primrec.id (.const s)) u
    (h.pre (Primrec.nat_sub.comp .id (.const s)))).congr fun n => ?_
  simp only [merge,id_eq]
  split
  next d =>
    rw [List.getD_eq_getElem _ _ (by simpa [bits])]
    simp only [bits,List.getElem_ofFn]
  rfl

theorem oracle (h : ∃ f, Branch P f) (s : ℕ) (Y : ℕ → ℕ) :
    ComputesBranch Y (graft P Q s) ↔ ComputesBranch Y Q := by
  obtain ⟨f,v⟩ := h
  constructor
  · rintro ⟨g,b,t⟩
    exact ⟨_,shift_path b,(bool_palette Y _).mp
      (((bool_palette Y g).mpr t).pre (Primrec.nat_add.comp (.const s) .id))⟩
  rintro ⟨g,b,t⟩
  exact ⟨_,merge_path v b s,(bool_palette Y _).mp (splice_palette s f ((bool_palette Y g).mpr t))⟩

end PathSplice
#print axioms PathSplice.merge_path
#print axioms PathSplice.oracle

/-! # Replacing the oracle spectrum conditionally on halting -/
open NeuralCode NeuralCode.SizeBound RealDec
namespace PathSplice

def Live (j : ℕ) := ∃ g, Branch (allowedAt j) g
def Solvable (j : ℕ) := ComputesBranch (fun _ => 0) (allowedAt j)

theorem substitute {i j : ℕ} (a : Live i) (b : Live j) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, Live (f x) ∧
      (¬halt x → allowedAt (f x) = allowedAt i) ∧
      (halt x → ∀ Y, ComputesBranch Y (allowedAt (f x)) ↔ ComputesBranch Y (allowedAt j)) := by
  obtain ⟨f,p,h⟩ := indexed i j
  refine ⟨f,p,fun x => ?_⟩
  by_cases y : halt x
  · obtain ⟨s,v⟩ := changed i j y
    have eq := (h x).trans v
    refine ⟨?_,fun k => (k y).elim,fun _ Y => ?_⟩
    · unfold Live
      rw [eq]
      obtain ⟨_,l⟩ := a
      obtain ⟨_,r⟩ := b
      exact ⟨_,merge_path l r s⟩
    rw [eq]
    exact oracle a s Y
  have eq := (h x).trans (unchanged i j y)
  refine ⟨?_,fun _ => eq,fun u => (y u).elim⟩
  unfold Live
  rw [eq]
  exact a

theorem opposite (i : ℕ) : ∃ j, Live j ∧ (Solvable j ↔ ¬Solvable i) := by
  obtain ⟨f,_,h⟩ := indices_of_family (P := SizeBound.tree) SizeBound.family_re
  by_cases a : Solvable i
  · let x := packN Nat.Partrec.Code.zero
    have t : halt x := by
      simp [x,halt,parse_pack,Nat.Partrec.Code.eval]
      trivial
    refine ⟨f x,?_,iff_of_false ?_ (not_not_intro a)⟩
    · unfold Live
      rw [h]
      exact ⟨_,SizeBound.inhabited x⟩
    unfold Solvable
    rw [h]
    exact SizeBound.none_if t
  have v : ∃ x, ¬halt x := by
    by_contra! u
    exact SizeBound.impossible ((computablePred_iff_computable_decide.mpr
      (Computable.const true)).of_eq (fun _ => iff_of_true trivial (u _)))
  obtain ⟨x,w⟩ := v
  have e : Branch (SizeBound.tree x) (fun _ => false) := fun _ t => w t.1
  refine ⟨f x,?_,iff_of_true ?_ a⟩
  · unfold Live
    rw [h]
    exact ⟨_,e⟩
  unfold Solvable
  rw [h]
  exact ⟨_,e,TuringReducible.refl _⟩

theorem flip {i : ℕ} (a : Live i) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, Live (f x) ∧
      (¬halt x → allowedAt (f x) = allowedAt i) ∧
      (halt x → (Solvable (f x) ↔ ¬Solvable i)) := by
  obtain ⟨j,b,t⟩ := opposite i
  obtain ⟨f,p,h⟩ := substitute a b
  exact ⟨f,p,fun x => ⟨(h x).1,(h x).2.1,fun k => ((h x).2.2 k _).trans t⟩⟩

end PathSplice
#print axioms PathSplice.substitute
#print axioms PathSplice.flip

/-! # No sound enumerable test covers all presentations of one live predicate -/
open NeuralCode NeuralCode.SizeBound RealDec
namespace PathSplice

theorem evasion {A : ℕ → Prop} {i : ℕ} (a : Live i) (r : REPred A)
    (safe : ∀ j, Live j → A j → (Solvable j ↔ Solvable i)) :
    ∃ j, allowedAt j = allowedAt i ∧ ¬A j := by
  by_contra! v
  obtain ⟨f,p,h⟩ := flip a
  have q : REPred (fun c : Nat.Partrec.Code => A (f (packN c))) :=
    (show Partrec _ from r).comp ((p.comp Primrec.encode).to_comp)
  apply ComputablePred.halting_problem_not_re 0
  apply q.of_eq
  intro c
  have y : halt (packN c) ↔ (c.eval 0).Dom := by rw [halt,parse_pack]
  rw [←y]
  obtain ⟨l,d,t⟩ := h (packN c)
  refine ⟨fun u z => ?_,fun u => v _ (d u)⟩
  have b := safe _ l u
  have e := t z
  exact (iff_not_self (a := Solvable i)) (b.symm.trans e)

theorem same_outcome (N : ℕ) (v : Prop) :
    PrimrecPred (fun p : Instance => p.1 ≤ N ∧ (Effective 3 p ↔ v)) := by
  by_cases h : v
  · exact (bounded_pr N).of_eq fun _ => by simp [h]
  exact ((Primrec.nat_le.comp Primrec.fst (.const N)).and (bounded_pr N).not).of_eq
    fun p => by simp only [h,iff_false];tauto

def Tests (F : ℕ → Instance) :=
  ∀ j, Live j → (Effective 3 (F j) ↔ Solvable j)

theorem width_on_every_fiber {F : ℕ → Instance} (c : Computable F) (t : Tests F)
    {i : ℕ} (a : Live i) (N : ℕ) :
    ∃ j, allowedAt j = allowedAt i ∧ N < (F j).1 := by
  have r := FieldProgram.cpPre (same_outcome N (Solvable i)).computablePred c
  obtain ⟨j,v,b⟩ := evasion a r.to_re
    (fun j l h => (t j l).symm.trans h.2)
  have g : Live j := by unfold Live;rw [v];exact a
  have w : Solvable j ↔ Solvable i := by unfold Solvable;rw [v]
  exact ⟨j,v,lt_of_not_ge fun y => b ⟨y,(t j g).trans w⟩⟩

end PathSplice
#print axioms PathSplice.evasion
#print axioms PathSplice.width_on_every_fiber

