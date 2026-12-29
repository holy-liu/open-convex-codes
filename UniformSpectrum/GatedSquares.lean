import PathSpectrum
import RowAvoidance

/-! # A uniform family of dormant and activated path systems

The row number carries the tree index and arbitrary padding. A finite
header can demand the marked root. Actual records are delayed beyond
the visible window. Every bounded set of letter values can be copied
by a computable solution when the header is not required. -/
open PositiveInfo RealDec RealizationDegrees
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace Indexed
open PathCodes.System

def dropRoot (g : Gate) : Gate := if g.2.2.2.2 = 0 then g else (0,0,0,0,0)

theorem dropped (q : Node → ℕ → Prop) (x : Vector) (h : x (idOf []) = 1) :
    (∀ w, equation x (dropRoot (gate q w))) ↔ (∀ w, equation x (gate q w)) := by
  have zero : equation x (0,0,0,0,0) → x 0 = 0 := by
    simp [equation,(binary (x 0)).1,(binary (x 0)).2.1]
  constructor
  · intro a w
    have z := zero (a ([],0,0))
    by_cases e : w.2.2 = 1
    · simp [gate,e,equation,z,h,(binary (1:F)).1]
    have k := a w
    rwa [show dropRoot (gate q w) = gate q w by
      unfold dropRoot; apply if_pos; simp only [gate,e,if_false]; split_ifs <;> rfl] at k
  intro a w
  unfold dropRoot
  split
  · exact a _
  exact a ([],0,0)

theorem batch_pr {q : ℕ × Node → ℕ → Prop} (h : PrimrecRel q) : Primrec (fun z : ℕ × ℕ => gate (fun L => q (z.1.unpair.1,L)) (parseN z.2)) := by
  have i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst (β := ℕ)))
  have w := (parseN_pr (A := Request)).comp (Primrec.snd (α := ℕ))
  have a := Primrec.fst.comp w
  have b := Primrec.snd.comp w
  have n := Primrec.snd.comp b
  have z := Primrec.const (α := ℕ × ℕ) (0:ℕ)
  have m i := Primrec.eq.comp n (Primrec.const i)
  have p k := id_pr.comp (Primrec.list_append.comp a (Primrec.const [k]))
  have u := Primrec.ite (h.comp (i.pair a) (Primrec.fst.comp b)) (id_pr.comp a) z
  exact Primrec.ite (m 0) (Primrec.const (0,0,0,0,0)) (Primrec.ite (m 1)
    (Primrec.const (0,0,idOf [],0,1)) (Primrec.ite (m 2)
      ((p false).pair ((p true).pair (Primrec.const (0,0,0)))) (Primrec.ite (m 3)
        ((Primrec.const (idOf [])).pair ((p false).pair ((p true).pair ((id_pr.comp a).pair z))))
        (z.pair (z.pair (u.pair (z.pair z)))))))


structure Family where
  Q : ℕ → System
  pa : Primrec (fun z : ℕ × ℕ => (Q z.1).a z.2)
  pb : Primrec (fun z : ℕ × ℕ => (Q z.1).b z.2)
  pu : Primrec (fun z : ℕ × ℕ => (Q z.1).u z.2)
  pv : Primrec (fun z : ℕ × ℕ => (Q z.1).v z.2)
  zero : ∀ e n, (Q e).c n = 0

theorem family {P : ℕ → Node → Prop} (neg : REPred (fun z : ℕ × Node => ¬P z.1 z.2)) :
    ∃ U : Family, ∀ (e : ℕ) (x : Vector), x (idOf []) = 1 → ((U.Q e).Solves x ↔ chain (P e.unpair.1) x) := by
  obtain ⟨q,r,v⟩ := GridCode.Board.Check.approx neg
  let d := fun z : ℕ × ℕ => gate (fun L => q (z.1.unpair.1,L)) (parseN z.2)
  have a : Primrec d := batch_pr r
  have b := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a)))
  have c : Primrec (fun z => dropRoot (d z)) :=
    Primrec.ite (Primrec.eq.comp b (Primrec.const 0)) a (Primrec.const _)
  have t := Primrec.snd.comp c
  have j := Primrec.snd.comp t
  have k := Primrec.snd.comp j
  have l := Primrec.snd.comp k
  have f i := (Primrec.const (α := ℕ) (i:ℕ)).pair Primrec.id
  let U : Family := ⟨fun i => ⟨_,_,_,_,_,(Primrec.fst.comp c).comp (f i),
    (Primrec.fst.comp t).comp (f i),(Primrec.fst.comp j).comp (f i),
    (Primrec.fst.comp k).comp (f i),l.comp (f i)⟩,
    Primrec.fst.comp c,Primrec.fst.comp t,Primrec.fst.comp j,Primrec.fst.comp k,by
      intro i n
      change (dropRoot (d (i,n))).2.2.2.2 = 0
      unfold dropRoot
      split <;> first | assumption | rfl⟩
  refine ⟨U,fun e x h => ?_⟩
  let g := fun L => q (e.unpair.1,L)
  have z : ∀ L, ¬P e.unpair.1 L ↔ ∃ n, g L n := fun L => v (e.unpair.1,L)
  rw [← agrees z,← dropped g x h]
  change (∀ n, equation x (dropRoot (gate g (parseN n)))) ↔ _
  exact ⟨fun a w => by simpa only [parse_pack] using a (packN w),fun a _ => a _⟩

namespace Family
variable (U : Family)

theorem net_uniform {D : Type} [Primcodable D] {f g h w : D → ℕ} (d : Primrec w) (p : Primrec f) (q : Primrec g) (r : Primrec h) (a b : Record) :
    PrimrecPred (fun z => (U.Q (w z)).net (f z) (g z) (h z) a b) := by
  have e := Primrec.fst.comp (index_pr.comp q)
  have t := Primrec.fst.comp (Primrec.snd.comp (index_pr.comp q))
  have l := Primrec.snd.comp (Primrec.snd.comp (index_pr.comp q))
  have i := Primrec.nat_mod.comp t p
  have j := Primrec.nat_div.comp t p
  have s := Primrec.nat_mul.comp p p
  have v := Primrec.nat_lt.comp l s
  have z := Primrec.const (α := D) (0:ℕ)
  unfold net link
  refine (implies (Primrec.eq.comp q r) (fixed _)).and ?_
  refine implies (Primrec.nat_lt.comp t s) (implies (Primrec.nat_le.comp l s) ?_)
  refine (implies (Primrec.eq.comp l z) (fixed _)).and ((implies v (fixed _)).and ?_)
  refine (implies v (implies (Primrec.eq.comp r (addr_pr e l t)) (fixed _))).and ?_
  refine (implies v (implies (Primrec.eq.comp r (addr_pr e t (Primrec.succ.comp l))) (fixed _))).and ?_
  refine (implies (Primrec.eq.comp l s) (by
    simp only [bit,U.zero,if_pos]
    simpa only [bit,U.zero,if_pos] using (U.Q 0).piece_pr i j e a)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (U.pa.comp (d.pair e)) i z)) (fixed _)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (U.pb.comp (d.pair e)) j z)) (fixed _)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (U.pu.comp (d.pair e)) i z)) (fixed _)).and ?_
  exact implies (Primrec.eq.comp r (addr_pr (U.pv.comp (d.pair e)) i z)) (fixed _)


theorem blank (e : ℕ) : (U.Q e).Solves 0 := by simp [System.Solves,bit,U.zero]

theorem blank_ideal (e m : ℕ) : (U.Q e).Ideal m (fun _ => (⟨0,0,0,0,0,0,0,0,0⟩ : Record)) := by
  refine ⟨0,0,?_,?_⟩
  · intro i j _
    simp [accum,flow,weight,piece,bit,U.zero]
  funext n
  simp [render,System.record,accum,flow]

end Family
open GridCode.Tape GridCode.Tape.Effective LocalReadout CrossReadout
def reach (e : ℕ) := factor 0 ^ e * factor 1 ^ e
def size (e : ℕ) := e + reach e
def radius (e : ℕ) := span (size e) 1
def delay (e : ℕ) := e + budget (radius e) + 1


theorem reach_pr : Primrec reach := Primrec.nat_mul.comp (power.comp (Primrec.const _) Primrec.id)
    (power.comp (Primrec.const _) Primrec.id)
theorem radius_pr : Primrec radius := by
  have a := Primrec.nat_add.comp Primrec.id reach_pr
  exact Primrec.nat_mul.comp (power.comp a (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (power.comp
      (Primrec.succ.comp (power.comp a (Primrec.const 1))) (Primrec.const 2))) (Primrec.const 2))

theorem delay_pr : Primrec delay := Primrec.succ.comp
  (Primrec.nat_add.comp Primrec.id (budget_p.comp radius_pr))

abbrev Letter := Prop × Prop × Record
def blankR : Record := ⟨0,0,0,0,0,0,0,0,0⟩
def want (j : ℕ) : F := if j = 0 then 1 else 0
def loc (j : ℕ) := System.addr (idOf []) j 0
def line (e : ℕ) (C : ℕ → Record) (j : ℕ) : Letter :=
  (j < e, j ≤ e ∧ (C (loc j)).raw = want j, if delay e ≤ j then C (j-delay e) else blankR)

def rule (U : Family) (e j t : ℕ) (a b : Letter) :=
  (j = t → a = b) ∧ (a.1 ↔ j < e) ∧
  (j ≤ e → t = delay e + loc j → a.2.1 → b.2.2.raw = want j) ∧
  (delay e ≤ j → delay e ≤ t → (U.Q e).net (e+1) (j-delay e) (t-delay e) a.2.2 b.2.2)

def tests (U : Family) : PairBoard.Checks Letter where
  ok := rule U
  eq _ _ _ _ h := h.1 rfl
  pr a b := by
    have e := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have j := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have t := Primrec.snd (α := ℕ × ℕ) (β := ℕ)
    have d := delay_pr.comp e
    have i := addr_pr (Primrec.const (idOf [])) j (Primrec.const 0)
    refine (implies (Primrec.eq.comp j t) (fixed _)).and ?_
    have q := Primrec.nat_lt.comp j e
    refine (show PrimrecPred (fun z : (ℕ × ℕ) × ℕ => a.1 ↔ z.1.2 < z.1.1) from
      ((implies (fixed a.1) q).and (implies q (fixed a.1))).of_eq (by simp [iff_iff_implies_and_implies])).and ?_
    refine (implies (Primrec.nat_le.comp j e) (implies (Primrec.eq.comp t
      (Primrec.nat_add.comp d i)) (implies (fixed _) ?_))).and ?_
    · exact switch (1:F) (0:F) (R := fun _ v => b.2.2.raw = v)
        (Primrec.eq.comp j (Primrec.const 0)) (fixed _) (fixed _)
    exact implies (Primrec.nat_le.comp d j) (implies (Primrec.nat_le.comp d t)
      (U.net_uniform e (Primrec.succ.comp e) (Primrec.nat_sub.comp j d)
        (Primrec.nat_sub.comp t d) _ _))

variable {e : ℕ} {C : ℕ → Record} {U : Family} {A : ℕ → Prop}

theorem valid_line (v : (U.Q e).Ideal (e+1) C) : (tests U).Valid e (line e C) := by
  intro j t
  refine ⟨fun h => congrArg _ h,Iff.rfl,?_,?_⟩
  · rintro _ rfl h
    simpa [line] using h.2
  intro a b
  simp only [line, if_pos a, if_pos b]
  exact (U.Q e).ideal_valid (Nat.succ_pos _) v _ _

def unpack (e : ℕ) (w : ℕ → Letter) (n : ℕ) := (w (delay e + n)).2.2

theorem read_line {w : ℕ → Letter} (v : (tests U).Valid e w)
    (t : ∀ j ≤ e, (w j).2.1) (p : Palette A w) :
    ∃ x : Vector, x (idOf []) = 1 ∧ (U.Q e).Solves x ∧ Palette A x := by
  have h : (U.Q e).Valid (e+1) (unpack e w) := by
    intro j m
    have b := (v (delay e+j) (delay e+m)).2.2.2 (by omega) (by omega)
    simpa only [unpack,Nat.add_sub_cancel_left] using b
  have a : Palette A (unpack e w) :=
    (p.pre (Primrec.nat_add.comp (Primrec.const _) Primrec.id)).map (fun z => z.2.2)
  refine ⟨_,?_,h.solves (Nat.succ_pos _),(read_visible a).total _⟩
  unfold System.total
  have f (j) (hj : j ∈ range (e+1)) : readX (unpack e w) (idOf []) j = want j :=
    (v j (delay e + loc j)).2.2.1 (Nat.le_of_lt_succ (mem_range.mp hj)) rfl
      (t j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_congr rfl f]
  unfold want
  simp

theorem active {x : Vector} (p : (U.Q e).Solves x) (o : x (idOf []) = 1)
    (a : Palette A x) :
    ∃ C, (U.Q e).Ideal (e+1) C ∧ Palette A C ∧ ∀ j ≤ e, (line e C j).2.1 := by
  let Q := U.Q e
  let X := Q.adjusted (e+1) 0 ∅ x 0
  let H := Q.repaired (e+1) 0 ∅ x 0 0
  have c := Q.adjusted_visible a (e+1) 0 ∅ 0
  have d := Q.corrected_access c (accessible_trim A ∅ 0) (e+1) (hub (e+1) 0)
  refine ⟨Q.render (e+1) X H,⟨X,H,Q.repair (Nat.succ_pos _) ∅ 0 0 p,rfl⟩,
    Q.render_palette c d _,fun j hj => ⟨hj,?_⟩⟩
  have b : j < (e+1)*(e+1) := (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  simp [render,loc,System.record,b,X,adjusted,trim,carriers,System.total,o,want]

theorem loc_pr : Primrec loc := addr_pr (Primrec.const _) Primrec.id (Primrec.const _)

theorem palette_line (e : ℕ) (a : Palette A C) : Palette A (line e C) := by
  have x := Palette.decides (A := A) (Primrec.nat_lt.comp Primrec.id (Primrec.const e)).computablePred
  have z := Palette.decides (A := A) (Primrec.nat_le.comp Primrec.id (Primrec.const e)).computablePred
  have y := Palette.decides (A := A) (Primrec.eq.comp Primrec.id (Primrec.const (0:ℕ))).computablePred
  have p := (z.prod (y.prod (a.pre loc_pr))).map
    (fun w => w.1 ∧ w.2.2.raw = (if w.2.1 then 1 else 0))
  have r := Palette.select (Primrec.nat_le.comp (Primrec.const (delay e)) Primrec.id)
    (a.pre (Primrec.nat_sub.comp Primrec.id (Primrec.const (delay e)))) (Palette.const A blankR)
  apply (x.prod (p.prod r)).congr
  intro n
  by_cases u : n = 0 <;> simp [line,want,u]

theorem repair_line (v : (U.Q e).Ideal (e+1) C) (S : Finset ℕ) (b : 6*S.card ≤ e) :
    ∃ D, (U.Q e).Ideal (e+1) D ∧ Palette A D ∧ ∀ j ∈ S, line e D j = line e C j := by
  let V := S.image loc ∪ S.image (fun j => j-delay e)
  have c : V.card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨D,h,k,u⟩ := (U.Q e).flexible v V (by omega) (U.blank e) (Palette.const A 0)
  refine ⟨D,h,k,fun j hj => ?_⟩
  simp only [line,u _ (mem_union_left _ (mem_image_of_mem loc hj)),
    u _ (mem_union_right _ (mem_image_of_mem (fun j => j-delay e) hj))]

#print axioms family
#print axioms read_line
#print axioms active
#print axioms repair_line
end Indexed
end PathCodes
end

