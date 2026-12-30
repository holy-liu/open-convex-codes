import SplittingMap

/-! # The image of a tree through a limit splitting map

We can recognize membership using repeated finite checks on arbitrarily
late approximations. The code of a node is stable for each fixed node.
No computable bound on its stabilization time is required.
-/
open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

variable {t : Step} {P : Seq → Prop} {f Y : Oracle}

def Follows (P : Seq → Prop) (t : Step) (Y : Oracle) :=
  ∀ u, Along Y (stem t u) → P u ∧
    ∀ i, Along Y (stem t u ++ [i]) → Along Y (stem t (u ++ [i]))

theorem Tracks.follows (a : Splits t) (h : Tracks t f Y)
    (q : ∀ n, P (cut f n)) : Follows P t Y := by
  intro u w
  have k := h.address a w
  refine ⟨by rw [k.eq]; exact q _,fun i r => ?_⟩
  have l := (along_snoc.mp r).2
  have d := h.digit a u.length
  rw [← k.eq,l] at d
  have v := along_snoc.mpr ⟨k,d.symm⟩
  rw [v.eq]
  exact h _

def recover (t : Step) (Y : Oracle) : ℕ → Seq
  | 0 => []
  | n+1 => recover t Y n ++ [Y (stem t (recover t Y n)).length]

def readBack (t : Step) (Y : Oracle) : Oracle := fun n => Y (stem t (recover t Y n)).length

theorem recover_eq (t : Step) (Y : Oracle) (n : ℕ) :
    recover t Y n = cut (readBack t Y) n := by
  induction n with
  | zero => simp [cut,recover]
  | succ n ih => rw [cut_succ,recover,← ih]; rfl

theorem Follows.tracks (a : Follows P t Y) : Tracks t (readBack t Y) Y := by
  intro n
  rw [← recover_eq]
  induction n with
  | zero => simp [recover,Along]
  | succ n h =>
    rw [recover]
    exact (a _ h).2 _ (along_snoc.mpr ⟨h,rfl⟩)

theorem Follows.path (a : Follows P t Y) : ∀ n, P (cut (readBack t Y) n) :=
  fun n => (a _ (a.tracks n)).1

theorem follows_iff (a : Splits t) :
    Follows P t Y ↔ ∃ f, (∀ n, P (cut f n)) ∧ Tracks t f Y :=
  ⟨fun h => ⟨_,h.path,h.tracks⟩,fun ⟨_,q,h⟩ => h.follows a q⟩

end SplittingMap
end
#print axioms SplittingMap.follows_iff

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

def Gate (C : Prop) (a b : Seq) (i : ℕ) (Y : Oracle) :=
  (¬Along Y a ∨ C) ∧ (¬Along Y (a ++ [i]) ∨ Along Y b)

def Visible (C : Prop) (a b : Seq) (i : ℕ) (w : Seq) :=
  (a ++ [i]).length ≤ w.length ∧ b.length ≤ w.length ∧
  (¬a <+: w ∨ C) ∧ (¬(a ++ [i]) <+: w ∨ b <+: w)

theorem visible_correct {Y : Oracle} {a b w : Seq} {C : Prop} {i : ℕ}
    (h : Along Y w) (p : (a ++ [i]).length ≤ w.length) (q : b.length ≤ w.length) :
    Visible C a b i w ↔ Gate C a b i Y := by
  have e (v : Seq) (t : v.length ≤ w.length) : v <+: w ↔ Along Y v :=
    ⟨fun k => h.prefix k,fun j => j.comparable h t⟩
  have j := (List.prefix_append a [i]).length_le.trans p
  simp only [Visible,Gate,p,q,e a j,e _ p,e _ q,true_and]

theorem visible_iff (Y : Oracle) (a b : Seq) (C : Prop) (i : ℕ) :
    (∃ w, Along Y w ∧ Visible C a b i w) ↔ Gate C a b i Y := by
  constructor
  · rintro ⟨w,h,t⟩
    exact (visible_correct h t.1 t.2.1).mp t
  let n := (a ++ [i]).length + b.length
  exact fun t => ⟨cut Y n,cut_along Y n,(visible_correct (cut_along Y n)
    (by simp [n]) (by simp [n])).mpr t⟩

theorem gate_iff {P : Seq → Prop} {t : Step} {Y : Oracle} :
    (∀ u i, Gate (P u) (stem t u) (stem t (u ++ [i])) i Y) ↔ Follows P t Y := by
  constructor
  · intro h u a
    exact ⟨(h u 0).1.resolve_left (not_not.mpr a),
      fun i v => (h u i).2.resolve_left (not_not.mpr v)⟩
  intro h u i
  exact ⟨or_iff_not_imp_left.mpr (fun k => (h _ (not_not.mp k)).1),
    or_iff_not_imp_left.mpr (fun k =>
      (h _ (along_snoc.mp (not_not.mp k)).1).2 _ (not_not.mp k))⟩

end SplittingMap
end
#print axioms SplittingMap.gate_iff

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

abbrev Request := Seq × ℕ × ℕ
abbrev Query2 (D : Type) := D × ℕ × Seq × ℕ

def Gdelta (W : Query2 D → Prop) (z : D) (Y : Oracle) :=
  ∀ j, ∃ w s, Along Y w ∧ W (z,j,w,s)

def Matrix (P : D × Seq → Prop) (R : Query X → Prop) (z : Query2 (X × D)) :=
  let v := parseN (A := Request) z.2.1
  let s := z.2.2.2
  let t := safeAt R z.1.1 s
  v.2.2 ≤ s ∧ Visible (P (z.1.2,v.1)) (stem t v.1)
    (stem t (v.1 ++ [v.2.1])) v.2.1 z.2.2.1

theorem at_limit {t : Step} (a : Approaches (safeAt R x) t)
    (P : D × Seq → Prop) (d : D) (Y : Oracle) :
    Gdelta (Matrix P R) (x,d) Y ↔ Follows (fun u => P (d,u)) t Y := by
  rw [← gate_iff]
  constructor
  · intro h u i
    obtain ⟨n,k⟩ := eventually_atTop.1 ((a.finite u).and (a.finite (u ++ [i])))
    obtain ⟨w,s,b,r⟩ := h (packN (u,i,n))
    simp only [Matrix,parse_pack] at r
    obtain ⟨j,l⟩ := k s r.1
    rw [j,l] at r
    exact (visible_iff _ _ _ _ _).mp ⟨w,b,r.2⟩
  intro h z
  let v := parseN (A := Request) z
  obtain ⟨w,b,r⟩ := (visible_iff _ _ _ _ _).mpr (h v.1 v.2.1)
  obtain ⟨s,k,j,l⟩ := ((eventually_ge_atTop v.2.2).and
    ((a.finite v.1).and (a.finite (v.1 ++ [v.2.1])))).exists
  refine ⟨w,s,b,k,?_⟩
  simp only [v] at j l r
  simp only [j,l]
  exact r

end SplittingMap
end
#print axioms SplittingMap.at_limit

open RealDec FiniteOracle BaireTree OracleBarrier Filter
open scoped Classical
noncomputable section
namespace SplittingMap
variable {X D : Type} {R : Query X → Prop} {x : X}

variable [Primcodable X] [Primcodable D]

theorem visible_pr {C : D → Prop} {A B W : D → Seq} {I : D → ℕ}
    (p : PrimrecPred C) (a : Primrec A) (b : Primrec B) (i : Primrec I) (w : Primrec W) :
    PrimrecPred fun z => Visible (C z) (A z) (B z) (I z) (W z) := by
  have h := Primrec.list_append.comp a (Primrec.list_cons.comp i (.const []))
  have n := Primrec.list_length.comp w
  exact (Primrec.nat_le.comp (Primrec.list_length.comp h) n).and
    ((Primrec.nat_le.comp (Primrec.list_length.comp b) n).and
    (((prefix_pr a w).not.or p).and ((prefix_pr h w).not.or (prefix_pr b w))))

theorem matrix_pr {P : D × Seq → Prop} (p : PrimrecPred P) (r : PrimrecPred R) :
    PrimrecPred (Matrix P R) := by
  have a := Primrec.fst (α := X × D) (β := ℕ × Seq × ℕ)
  have b := Primrec.snd (α := X × D) (β := ℕ × Seq × ℕ)
  have s := Primrec.snd.comp (Primrec.snd.comp b)
  have v := (parseN_pr (A := Request)).comp (Primrec.fst.comp b)
  have i := Primrec.fst.comp (Primrec.snd.comp v)
  have u := Primrec.fst.comp v
  have t := Primrec.fst.comp a
  have w := Primrec.list_append.comp u (Primrec.list_cons.comp i (.const []))
  have h := visible_pr (p.comp ((Primrec.snd.comp a).pair u))
    (stem_pr r t s u) (stem_pr r t s w) i (Primrec.fst.comp (Primrec.snd.comp b))
  exact (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp v)) s).and h

omit [Primcodable D] in
theorem separation (P : D × Seq → Prop) (r : PrimrecPred R) (h : ExcludesZero R x)
    (d : D) :
    ((∃ Y, Gdelta (Matrix P R) (x,d) Y) ↔ ∃ f, PathAt P d f) ∧
    ∀ Y, Gdelta (Matrix P R) (x,d) Y →
      ¬Satisfies R x Y ∧ ¬PositiveInfo.Total zero Y := by
  obtain ⟨t,a,b⟩ := exists_map r h
  have k := at_limit b P d
  refine ⟨⟨?_,?_⟩,fun Y v => ((k Y).mp v).tracks.separation a⟩
  · rintro ⟨Y,v⟩
    exact ⟨_,((k Y).mp v).path⟩
  rintro ⟨f,t⟩
  exact ⟨_,(k _).mpr ((a.splits.tracks f).follows a.splits t)⟩

end SplittingMap
end
#print axioms SplittingMap.matrix_pr
#print axioms SplittingMap.separation

