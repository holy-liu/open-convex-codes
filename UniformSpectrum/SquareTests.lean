import SquareRecords

/-! # Uniformly primitive recursive compatibility, including the side length -/
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace System
variable (Q : System) {m : ℕ}

section
variable {D : Type} [Primcodable D] {f g h : D → ℕ} {P T : D → Prop}

theorem fixed (R : Prop) : PrimrecPred (fun _ : D => R) :=
  primrecPred_iff_primrec_decide.mpr (Primrec.const _)

theorem implies (p : PrimrecPred P) (t : PrimrecPred T) :
    PrimrecPred (fun i => P i → T i) :=
  (p.not.or t).of_eq (by simp [imp_iff_not_or])

theorem switch {B : Type} (v w : B) (p : PrimrecPred P) [DecidablePred P]
    {R : D → B → Prop} (x : PrimrecPred (fun i => R i v)) (y : PrimrecPred (fun i => R i w)) :
    PrimrecPred (fun i => R i (if P i then v else w)) := by
  apply ((p.and x).or (p.not.and y)).of_eq
  intro i
  by_cases u : P i <;> simp [u]

theorem pair_pr : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode

theorem addr_pr (p : Primrec f) (q : Primrec g) (r : Primrec h) :
    Primrec fun i => addr (f i) (g i) (h i) := pair_pr.comp p (pair_pr.comp q r)

theorem index_pr : Primrec index :=
  (Primrec.fst.comp Primrec.unpair).pair (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

theorem piece_pr (p : Primrec f) (q : Primrec g) (r : Primrec h) (a : Record) :
    PrimrecPred (fun z => a.curr = piece (f z) (g z) a.a a.b a.u a.v (Q.bit (h z))) := by
  have b (v : F) : PrimrecPred (fun z => a.curr = piece (f z) (g z) a.a a.b a.u a.v v) := by
    have c (w : F) : PrimrecPred (fun z => a.curr = a.a*a.b + (if g z = 0 then a.u+a.v+w else 0)) :=
      switch (a.u+a.v+w) (0:F) (R := fun _ t => a.curr = a.a*a.b+t)
        (Primrec.eq.comp q (Primrec.const 0)) (fixed _) (fixed _)
    exact switch v (0:F) (R := fun z w => a.curr = a.a*a.b + (if g z = 0 then a.u+a.v+w else 0))
      (Primrec.eq.comp p (Primrec.const 0)) (c _) (c _)
  exact switch (0:F) (1:F) (R := fun z v => a.curr = piece (f z) (g z) a.a a.b a.u a.v v)
    (Primrec.eq.comp (Q.pc.comp r) (Primrec.const 0)) (b _) (b _)

theorem net_pr (p : Primrec f) (q : Primrec g) (r : Primrec h) (a b : Record) :
    PrimrecPred (fun z => Q.net (f z) (g z) (h z) a b) := by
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
  refine (implies (Primrec.eq.comp l s) (Q.piece_pr i j e a)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (Q.pa.comp e) i z)) (fixed _)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (Q.pb.comp e) j z)) (fixed _)).and ?_
  refine (implies (Primrec.eq.comp r (addr_pr (Q.pu.comp e) i z)) (fixed _)).and ?_
  exact implies (Primrec.eq.comp r (addr_pr (Q.pv.comp e) i z)) (fixed _)

end
#print axioms net_pr
end System
end PathCodes
end
