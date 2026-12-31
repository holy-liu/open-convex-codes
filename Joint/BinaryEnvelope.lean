import WitnessColumns

/-! # A binary tree for a problem on Baire space

This is a version of Simpson's embedding construction with binary DNR
as the extra mass problem. Each column uses a row of markers and a row
of padding bits. A transition to true at height k can name k. A marker
that is still false at height k forces diagonal avoidance up to stage k.
-/
open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

def addr (n k r : ℕ) := Nat.pair n (Nat.pair k r)
def mark (n k : ℕ) := addr n k 0
def pad (n i : ℕ) := addr n i 1

def Edge (g : ℕ → Bool) (n k : ℕ) :=
  g (mark n k) = true ∧ (k = 0 ∨ g (mark n (k-1)) = false)

def Reads (h : Bits) (i : ℕ) (b : Bool) := i < h.length ∧ h.getD i false = b

def Seen (h : Bits) (n k : ℕ) :=
  Reads h (mark n k) true ∧ (k = 0 ∨ Reads h (mark n (k-1)) false)

def Shows (h : Bits) (u : Seq) :=
  ∀ n ∈ List.range u.length, Seen h n (u.getD n 0)

theorem reads_cut {s b} : Reads (cut g s) i b ↔ i < s ∧ g i = b := by
  unfold Reads
  rw [length_cut]
  exact and_congr_right fun t => by rw [cut_get g false t]

theorem Seen.edge {s} (a : Seen (cut g s) n k) : Edge g n k :=
  ⟨(reads_cut.mp a.1).2,a.2.imp_right fun p => (reads_cut.mp p).2⟩

theorem Edge.late (a : Edge g n k) : ∀ᶠ s in atTop, Seen (cut g s) n k := by
  filter_upwards [eventually_gt_atTop (mark n k),eventually_gt_atTop (mark n (k-1))]
    with s t v
  exact ⟨reads_cut.mpr ⟨t,a.1⟩,a.2.imp_right fun p => reads_cut.mpr ⟨v,p⟩⟩

theorem shows_late (a : ∀ n, Edge g n (f n)) (l : ℕ) :
    ∀ᶠ s in atTop, Shows (cut g s) (cut f l) := by
  apply (eventually_all_finite (List.range (cut f l).length).finite_toSet).mpr
  intro j t
  have b : j < l := by simpa using t
  rw [cut_get f 0 b]
  exact (a j).late

theorem edge_exists (b : ∃ k, g (mark n k) = true) : ∃ k, Edge g n k := by
  refine ⟨Nat.find b,Nat.find_spec b,?_⟩
  by_cases h : Nat.find b = 0
  · exact Or.inl h
  exact Or.inr (Bool.not_eq_true _ |>.mp (Nat.find_min b (by omega : Nat.find b - 1 < Nat.find b)))

end BinaryEnvelope
end
#print axioms BinaryEnvelope.shows_late

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

abbrev Triple := ℕ × ℕ × ℕ

def CheckPad (h : Bits) (w : Triple) :=
  ¬(Reads h (mark w.1 w.2.1) false ∧ pad w.1 w.2.2 < h.length ∧
    Code.evaln w.2.1 (Code.ofNatCode w.2.2) w.2.2 =
      some (h.getD (pad w.1 w.2.2) false).toNat)

def Tree (P : D × Seq → Prop) (x : D) (h : Bits) :=
  ∀ r ∈ List.range h.length,
    CheckPad h (parseN r) ∧ (¬Shows h (parseN r) ∨ P (x,parseN r))

def Guard (g : ℕ → Bool) :=
  ∀ n k, g (mark n k) = false → ∀ i,
    Code.evaln k (Code.ofNatCode i) i ≠ some (g (pad n i)).toNat

theorem from_data (a : Guard g)
    (b : ∀ u, (∀ n < u.length, Edge g n (u.getD n 0)) → P (x,u)) :
    Branch (Tree P x) g := by
  intro s
  change Tree P x (cut g s)
  intro r _
  constructor
  · generalize parseN (A := Triple) r = w
    obtain ⟨n,k,i⟩ := w
    rintro ⟨m,p,v⟩
    have j : pad n i < s := by simpa using p
    simp only [cut_get g false j] at v
    exact a n k (reads_cut.mp m).2 i v
  apply or_iff_not_imp_left.mpr
  intro q
  exact b _ fun n t => (not_not.mp q n (List.mem_range.mpr t)).edge

theorem guard_of_branch (a : Branch (Tree P x) g) : Guard g := by
  intro n k z i e
  let r := packN (n,k,i)
  let s := r + mark n k + pad n i + 1
  have b : Tree P x (cut g s) := a s
  have d := (b r (by rw [length_cut,List.mem_range]; unfold s; omega)).1
  simp only [r,parse_pack] at d
  have j : pad n i < s := by unfold s; omega
  have l : mark n k < s := by unfold s; omega
  apply d
  refine ⟨reads_cut.mpr ⟨l,z⟩,by simpa using j,?_⟩
  simpa only [cut_get g false j] using e

theorem path_of_edges (a : Branch (Tree P x) g) (z : ∀ n, Edge g n (f n)) :
    PathAt P x f := by
  intro l
  let r := packN (cut f l)
  obtain ⟨s,b,j⟩ := ((shows_late z l).and (eventually_gt_atTop r)).exists
  have t : Tree P x (cut g s) := a s
  have q := (t r (by simpa using j)).2
  simp only [r,parse_pack] at q
  exact q.resolve_left (not_not.mpr b)

end BinaryEnvelope
end
#print axioms BinaryEnvelope.path_of_edges

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

theorem mark_pr : Primrec₂ mark :=
  Primrec₂.natPair.comp .fst (Primrec₂.natPair.comp .snd (.const 0))

theorem pad_pr : Primrec₂ pad :=
  Primrec₂.natPair.comp .fst (Primrec₂.natPair.comp .snd (.const 1))

theorem bit_pr : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (.const 1) (.const 0)).of_eq (by intro b; cases b <;> rfl)

variable [Primcodable D]

theorem reads_pr {H : D → Bits} {I : D → ℕ} (b : Bool) (p : Primrec H) (q : Primrec I) :
    PrimrecPred fun z => Reads (H z) (I z) b :=
  (Primrec.nat_lt.comp q (Primrec.list_length.comp p)).and
    (Primrec.eq.comp ((Primrec.list_getD false).comp p q) (.const b))

theorem seen_pr {H : D → Bits} {N K : D → ℕ} (p : Primrec H) (n : Primrec N) (k : Primrec K) :
    PrimrecPred fun z => Seen (H z) (N z) (K z) :=
  (reads_pr true p (mark_pr.comp n k)).and ((Primrec.eq.comp k (.const 0)).or
    (reads_pr false p (mark_pr.comp n (Primrec.nat_sub.comp k (.const 1)))))

theorem shows_pr {H : D → Bits} {U : D → Seq} (p : Primrec H) (u : Primrec U) :
    PrimrecPred fun z => Shows (H z) (U z) :=
  RatTest.ball (Primrec.list_range.comp (Primrec.list_length.comp u))
    (seen_pr (p.comp .fst) .snd ((Primrec.list_getD 0).comp (u.comp .fst) .snd))

theorem check_pr {H : D → Bits} {T : D → Triple} (h : Primrec H) (t : Primrec T) :
    PrimrecPred fun z => CheckPad (H z) (T z) := by
  have n := Primrec.fst.comp t
  have k := Primrec.fst.comp (Primrec.snd.comp t)
  have i := Primrec.snd.comp (Primrec.snd.comp t)
  have p := pad_pr.comp n i
  have v := bit_pr.comp ((Primrec.list_getD false).comp h p)
  have c : Primrec Code.ofNatCode := parseN_pr
  have e := Code.primrec_evaln.comp ((k.pair (c.comp i)).pair i)
  exact ((reads_pr false h (mark_pr.comp n k)).and
    ((Primrec.nat_lt.comp p (Primrec.list_length.comp h)).and
      (Primrec.eq.comp e (Primrec.option_some.comp v)))).not

theorem tree_pr (a : PrimrecPred P) :
    PrimrecPred fun z : D × Bits => Tree P z.1 z.2 := by
  have p := Primrec.fst (α := D × Bits) (β := ℕ)
  have h := Primrec.snd.comp p
  have u := (parseN_pr (A := Seq)).comp (Primrec.snd (α := D × Bits))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.list_length.comp .snd))
    ((check_pr h (parseN_pr.comp .snd)).and
      ((shows_pr h u).not.or (a.comp ((Primrec.fst.comp p).pair u))))

end BinaryEnvelope
end
#print axioms BinaryEnvelope.tree_pr

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

def BitTotal (Y : Oracle) (g : ℕ → Bool) := Total Y (fun i => (g i).toNat)

theorem edges_total (t : BitTotal Y g) (a : ∀ n, ∃ k, g (mark n k) = true) :
    ∃ f, Total Y f ∧ ∀ n, Edge g n (f n) := by
  have d := Primrec.fst.comp Primrec.unpair
  have k := Primrec.snd.comp Primrec.unpair
  have u := (Value.nat.mpr t).pre (Total.prim (mark_pr.comp d k))
  have v := (Value.nat.mpr t).pre (Total.prim (mark_pr.comp d
    (Primrec.nat_sub.comp k (.const 1))))
  have b := (Value.of_pr k).pair (u.pair v)
  have q : PrimrecPred fun z : ℕ × ℕ × ℕ => z.2.1 = 1 ∧ (z.1 = 0 ∨ z.2.2 = 0) :=
    (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 1)).and
      ((Primrec.eq.comp .fst (.const 0)).or
        (Primrec.eq.comp (Primrec.snd.comp .snd) (.const 0)))
  obtain ⟨f,m,r⟩ := pick q b (by
    intro n
    obtain ⟨i,w⟩ := edge_exists (a n)
    exact ⟨i,by simpa only [Nat.unpair_pair,Bool.toNat_eq_one,Bool.toNat_eq_zero,Edge] using w⟩)
  exact ⟨f,m,fun n => by
    simpa only [Nat.unpair_pair,Bool.toNat_eq_one,Bool.toNat_eq_zero,Edge] using r n⟩

theorem infinite_column (a : Guard g) (t : BitTotal Y g) (h : ∀ k, g (mark n k) = false) :
    BinaryDNR Y := by
  refine ⟨fun i => (g (pad n i)).toNat,fun i => Bool.toNat_le _,?_,?_⟩
  · exact RecursiveIn.iff_nat.mpr (Total.comp t (Total.prim (pad_pr.comp (.const n) .id)))
  intro c z
  obtain ⟨k,w⟩ := Code.evaln_complete.mp z
  apply a n k (h k) (packN c)
  rw [SpectrumIndex.decode_code]
  exact w

theorem decode (a : ComputesBranch Y (Tree P x)) : BinaryDNR Y ∨ HasPath P x Y := by
  obtain ⟨g,r,q⟩ := a
  have t : BitTotal Y g := RecursiveIn.iff_nat.mp q
  by_cases h : ∀ n, ∃ k, g (mark n k) = true
  · obtain ⟨f,b,w⟩ := edges_total t h
    exact Or.inr ⟨f,path_of_edges r w,b⟩
  push Not at h
  obtain ⟨n,e⟩ := h
  exact Or.inl (infinite_column (n := n) (guard_of_branch r) t (by simpa using e))

end BinaryEnvelope
end
#print axioms BinaryEnvelope.decode

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

def cell (l k r : ℕ) : Bool :=
  if r = 0 then decide (l ≤ k) else decide (Code.evaln l (Code.ofNatCode k) k = some 0)

def encode (f : Oracle) (a : ℕ) :=
  cell (f a.unpair.1) a.unpair.2.unpair.1 a.unpair.2.unpair.2

theorem cell_pr : Primrec fun z : Triple => cell z.1 z.2.1 z.2.2 := by
  have k := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have c : Primrec Code.ofNatCode := parseN_pr
  have e := Code.primrec_evaln.comp ((Primrec.fst.pair (c.comp k)).pair k)
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .snd) (.const 0))
    (Primrec.nat_le.comp .fst k).decide (Primrec.eq.comp e (.const (some 0))).decide

theorem encode_total (t : Total Y f) : BitTotal Y (encode f) := by
  have p := (Value.nat.mpr t).pre (Total.prim (Primrec.fst.comp Primrec.unpair))
  have q := Value.of_pr (Y := Y) (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact Value.nat.mp (((p.pair q).map cell_pr).map bit_pr)

theorem cell_ok (i : ℕ) (h : k < n) :
    Code.evaln k (Code.ofNatCode i) i ≠ some (cell n i 1).toNat := by
  intro t
  have z : Code.evaln n (Code.ofNatCode i) i = some (cell n i 1).toNat :=
    Code.evaln_mono h.le t
  unfold cell at z
  generalize Code.evaln n (Code.ofNatCode i) i = a at z
  by_cases d : a = some 0
  · simp [d] at z
  simp [d] at z

theorem guard_encode (f : Oracle) : Guard (encode f) := by
  intro n k h i
  have b : k < f n := by simpa [encode,mark,addr,cell] using h
  simpa only [encode,pad,addr,Nat.unpair_pair] using cell_ok i b

theorem edge_encode (a : Edge (encode f) n k) : f n = k := by
  have t := a.1
  have v := a.2
  simp [mark,addr,encode,cell] at t v
  omega

theorem encode_path (a : HasPath P x Y) : ComputesBranch Y (Tree P x) := by
  obtain ⟨f,t,r⟩ := a
  refine ⟨encode f,from_data (guard_encode _) ?_,RecursiveIn.iff_nat.mpr (encode_total r)⟩
  intro u j
  have h : Along f u := fun n v => edge_encode (j n v)
  rw [h.eq]
  exact t _

end BinaryEnvelope
end
#print axioms BinaryEnvelope.encode_path

open RealDec FiniteOracle PositiveInfo OracleLevel BallNet Nat.Partrec Filter
open NeuralCode BaireTree WitnessColumns
open scoped Classical
noncomputable section
namespace BinaryEnvelope
variable {D : Type} {P : D × Seq → Prop} {x : D} {Y f : Oracle}
variable {g : ℕ → Bool} {n k i : ℕ} {h : Bits} {u : Seq}

def endless (f : Oracle) (a : ℕ) : Bool :=
  if a.unpair.2.unpair.2 = 0 then false else decide (f a.unpair.2.unpair.1 = 1)

theorem endless_total (t : Total Y f) : BitTotal Y (endless f) := by
  have q := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have a := (Value.nat.mpr t).pre (Total.prim (Primrec.fst.comp q))
  have b := Value.of_pr (Y := Y) (Primrec.snd.comp q)
  have p : Primrec fun z : ℕ × ℕ => if z.1 = 0 then false else decide (z.2 = 1) :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const false)
      (Primrec.eq.comp .snd (.const 1)).decide
  exact Value.nat.mp (((b.pair a).map p).map bit_pr)

theorem fallback (h : BinaryDNR Y) (root : P (x,[])) : ComputesBranch Y (Tree P x) := by
  obtain ⟨f,l,t,d⟩ := h
  refine ⟨endless f,from_data ?_ ?_,RecursiveIn.iff_nat.mpr
    (endless_total (RecursiveIn.iff_nat.mp t))⟩
  · intro n k _ i e
    have b : (endless f (pad n i)).toNat = f i := by
      have c := l i
      by_cases r : f i = 1
      · simp [endless,pad,addr,r]
      simp [endless,pad,addr,show f i = 0 by omega]
    rw [b] at e
    have j := d (Code.ofNatCode i)
    have v : packN (Code.ofNatCode i) = i := by
      rw [packN,Code.encodeCode_eq,PrefixMachine.write_decode]
    rw [v] at j
    exact j (Code.evaln_sound e)
  intro u w
  cases u with
  | nil => exact root
  | cons a b =>
    have r := (w 0 (by simp)).1
    simp [mark,addr,endless] at r

theorem compactify (root : P (x,[])) :
    ComputesBranch Y (Tree P x) ↔ BinaryDNR Y ∨ HasPath P x Y :=
  ⟨decode,fun h => h.elim (fun a => fallback a root) encode_path⟩

open SplittingMap

/-- A uniform effective G-delta class on Baire space can be represented
on Cantor space after adjoining the binary DNR degrees. -/
theorem envelope [Primcodable D] [Inhabited D] {W : Query2 D → Prop} (a : PrimrecPred W) :
    PrimrecPred (fun z : D × Bits => Tree (valid W) z.1 z.2) ∧
      ∀ x Y, ComputesBranch Y (Tree (valid W) x) ↔ BinaryDNR Y ∨ Solves W x Y := by
  refine ⟨tree_pr (valid_pr a),fun x Y => ?_⟩
  have r : valid W (x,[]) := by simp [valid]
  rw [compactify r,WitnessColumns.uniform a]

end BinaryEnvelope
end
#print axioms BinaryEnvelope.compactify
#print axioms BinaryEnvelope.envelope
