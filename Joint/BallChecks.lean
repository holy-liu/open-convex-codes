import BallDistances

/-! # Primitive recursive checks with variable numbers of labels -/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem fin_all (j : Primrec J) {P : X → ℕ → Prop}
    (a : PrimrecPred fun t : X × ℕ => P t.1 t.2) :
    PrimrecPred fun x => ∀ i : Fin (J x), P x i.val := by
  apply (RatTest.ball (p := P) (rangeP j) a).of_eq
  exact fun _ => ⟨fun h i => h i.val (List.mem_range.mpr i.isLt),
    fun h i hi => h ⟨i,List.mem_range.mp hi⟩⟩

theorem fin_ex (j : Primrec J) {P : X → ℕ → Prop}
    (a : PrimrecPred fun t : X × ℕ => P t.1 t.2) :
    PrimrecPred fun x => ∃ i : Fin (J x), P x i.val := by
  apply (bex (p := P) (rangeP j) a).of_eq
  exact fun _ => ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,List.mem_range.mp hi⟩,h⟩,
    fun ⟨i,h⟩ => ⟨i.val,List.mem_range.mpr i.isLt,h⟩⟩

variable {T : X → List ℕ}

theorem extra_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (t : Primrec T) (h : MaskPR u) (f : MaskPR v) :
    PrimrecPred fun x => Extra (D x) (A x) (S x) (N x) (u x) (v x) (word (J x) (T x)) := by
  unfold Extra word
  simp only [mem_ofPred_eq]
  refine RatTest.ball (nodes_pr d r s (Primrec.succ.comp n)) ?_
  refine imp (bounded_pr (takeF d) (takeF r) (takeF s) (takeF (Primrec.succ.comp n)) .snd) ?_
  have q := Primrec.fst (α := X × Vertex) (β := ℕ)
  have e := Primrec.fst.comp q
  have memb := memNat (Primrec.snd (α := X × Vertex) (β := ℕ)) (t.comp e)
  refine imp (fin_all (takeF j) (P := fun z i => i ∈ T z.1 →
      Near (D z.1) (A z.1) (S z.1) (N z.1) (u z.1) i z.2) ?_)
    (fin_ex (takeF j) (P := fun z i => i ∉ T z.1 ∧ v z.1 i z.2 = true) ?_)
  · exact imp memb (near_pr (d.comp e) (r.comp e) (s.comp e) (n.comp e) .snd
      (Primrec.snd.comp q) (h.pre e))
  exact memb.not.and ((f.pre e).read .snd (Primrec.snd.comp q))

theorem seen_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (t : Primrec T) (h : MaskPR u) (f : MaskPR v) :
    PrimrecPred fun x => Seen (D x) (A x) (S x) (N x) (u x) (v x) (word (J x) (T x)) := by
  unfold Seen word
  simp only [mem_ofPred_eq]
  have next := Primrec.succ.comp n
  refine bex (nodes_pr d r s next) ?_
  refine (distance_le (size_rc (takeF d) (takeF s) (takeF next) .snd) (rcCast (takeF r))
    (fun _ => norm_nonneg _) (fun _ => Nat.cast_nonneg _)).and ?_
  have q := Primrec.fst (α := X × Vertex) (β := ℕ)
  have e := Primrec.fst.comp q
  have memb := memNat (Primrec.snd (α := X × Vertex) (β := ℕ)) (t.comp e)
  let pointOf := fun z : X × Vertex => ptAt (D z.1) (S z.1) (N z.1+1) z.2
  refine (fin_all (takeF j) (P := fun z i => i ∈ T z.1 →
    core (A z.1) (S z.1) (u z.1) i (pointOf z)) ?_).and
    (fin_all (takeF j) (P := fun z i => i ∉ T z.1 →
    ¬cell (A z.1) (S z.1) (N z.1) (v z.1) i (pointOf z)) ?_)
  · exact imp memb (core_pr (d.comp e) (r.comp e) (s.comp e) (next.comp e) .snd
      (Primrec.snd.comp q) (h.pre e))
  exact imp memb.not (cell_pr (d.comp e) (r.comp e) (s.comp e) (n.comp e) (next.comp e) .snd
    (Primrec.snd.comp q) (f.pre e)).not

end BallNet
end
#print axioms BallNet.extra_pr
#print axioms BallNet.seen_pr

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem forward_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (w : Primrec W) (h : MaskPR u) (f : MaskPR v) :
    PrimrecPred fun x => Forward (D x) (J x) (A x) (S x) (N x) (W x) (u x) (v x) := by
  unfold Forward
  refine PrimrecPred.and (fin_all j ?_) ?_
  · exact glue_pr (takeF d) (takeF r) (takeF s) (takeF n) .snd (h.pre .fst) (f.pre .fst)
  have a : PrimrecPred fun x => ∀ t ∈ (List.range (J x)).sublists', ¬found (J x) (W x) t →
      Extra (D x) (A x) (S x) (N x) (u x) (v x) (word (J x) t) := by
    refine RatTest.ball (subP j) ?_
    exact imp (found_pr (takeF j) (takeF w) .snd).not
      (extra_pr (takeF d) (takeF j) (takeF r) (takeF s) (takeF n) .snd (h.pre .fst) (f.pre .fst))
  apply a.of_eq
  intro x
  constructor
  · intro b T ht
    obtain ⟨t,m,rfl⟩ := repr_word T
    exact b t m (fun g => ht ((listed_iff t).mp g))
  · exact fun b t _ c => b _ (fun g => c ((listed_iff t).mpr g))

theorem retain_pr (d : Primrec D) (j : Primrec J) (r : Primrec A) (s : Primrec S)
    (n : Primrec N) (w : Primrec W) (h : MaskPR u) (f : MaskPR v) :
    PrimrecPred fun x => Retain (D x) (J x) (A x) (S x) (N x) (W x) (u x) (v x) := by
  have a : PrimrecPred fun x => ∀ t ∈ [] :: W x,
      Seen (D x) (A x) (S x) (N x) (u x) (v x) (word (J x) t) := by
    refine RatTest.ball (consP w) ?_
    exact seen_pr (takeF d) (takeF j) (takeF r) (takeF s) (takeF n) .snd (h.pre .fst) (f.pre .fst)
  apply a.of_eq
  intro x
  constructor
  · rintro b _ ⟨t,ht,rfl⟩
    exact b t ht
  · exact fun b t c => b _ ⟨t,c,rfl⟩

end BallNet
end
#print axioms BallNet.forward_pr
#print axioms BallNet.retain_pr

