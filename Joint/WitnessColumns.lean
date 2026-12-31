import LimitBranches

/-! # Coding a sequence and finite witnesses in one Baire branch

For each demand the second coordinate records how many values of
the first coordinate to read, together with the numerical witness.
Choosing such evidence requires only the oracle computing the sequence.
-/
open RealDec FiniteOracle BaireTree SplittingMap PositiveInfo BallNet OracleLevel
open scoped Classical
noncomputable section
namespace WitnessColumns
variable {D : Type} {W : Query2 D → Prop} {x : D} {Y f : Oracle}

theorem cuts (h : Total Y f) : Value Y (cut f) := by
  let v := fun z : ℕ => (parseN (A := Seq) z.unpair.2) ++ [f z.unpair.1]
  have p := Value.of_pr (Y := Y) ((parseN_pr (A := Seq)).comp (Primrec.snd.comp Primrec.unpair))
  have q := Value.nat.mpr (h.comp (.prim (Primrec.fst.comp Primrec.unpair)))
  have t : Primrec fun z : Seq × ℕ => z.1 ++ [z.2] :=
    Primrec.list_append.comp .fst (Primrec.list_cons.comp .snd (.const []))
  have k : Value Y v := (p.pair q).map t
  apply Total.loop k
  intro n
  simp only [v,Nat.unpair_pair,parse_pack,cut_succ]

theorem pick {A : Type} [Primcodable A] [Inhabited A] {p : A → Prop}
    {g : ℕ → A} (a : PrimrecPred p) (b : Value Y g)
    (h : ∀ i, ∃ j, p (g (Nat.pair i j))) :
    ∃ e, Total Y e ∧ ∀ i, p (g (Nat.pair i (e i))) := by
  let cost := fun w => if p w then 0 else 1
  have w : Primrec cost := Primrec.ite a (.const 0) (.const 1)
  obtain ⟨e,t,k⟩ := Value.search (Value.nat.mp (b.map w)) (by
    intro i
    obtain ⟨j,r⟩ := h i
    exact ⟨j,if_pos r⟩)
  exact ⟨e,t,fun i => by simpa [cost] using k i⟩

theorem certificates [Primcodable D] [Inhabited D] (a : PrimrecPred W)
    (r : Total Y f) (h : Gdelta W x f) :
    ∃ e, Total Y e ∧ ∀ i, W (x,i,cut f (e i).unpair.1,(e i).unpair.2) := by
  have i := Primrec.fst.comp Primrec.unpair
  have b := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have z := (Value.of_pr (Y := Y) (Primrec.const x)).pair
    ((Value.of_pr i).pair (((cuts r).pre (.prim (Primrec.fst.comp b))).pair
      (Value.of_pr (Primrec.snd.comp b))))
  obtain ⟨e,t,k⟩ := pick a z (by
    intro n
    obtain ⟨u,m,d,l⟩ := h n
    exact ⟨Nat.pair u.length m,by simpa only [Nat.unpair_pair,← d.eq] using l⟩)
  refine ⟨e,t,fun n => ?_⟩
  simpa only [Nat.unpair_pair] using k n

end WitnessColumns
end
#print axioms WitnessColumns.certificates

open RealDec FiniteOracle BaireTree SplittingMap PositiveInfo BallNet OracleLevel
open scoped Classical
noncomputable section
namespace WitnessColumns
variable {D : Type} {W : Query2 D → Prop} {x : D} {Y f : Oracle}

def data (g : Oracle) : Oracle := fun i => (g i).unpair.1

def proofAt (t : ℕ) := t.unpair.2.unpair

def valid (W : Query2 D → Prop) (z : D × Seq) :=
  ∀ i ∈ List.range z.2.length,
    let w := proofAt (z.2.getD i 0)
    ¬w.1 ≤ z.2.length ∨ W (z.1,i,(z.2.take w.1).map (fun v => v.unpair.1),w.2)

theorem valid_pr [Primcodable D] (p : PrimrecPred W) : PrimrecPred (valid W) := by
  have a := Primrec.fst (α := D × Seq) (β := ℕ)
  have u := Primrec.snd.comp a
  have b := Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp ((Primrec.list_getD 0).comp u .snd)))
  have n := Primrec.fst.comp b
  have y : Primrec₂ (fun _ : (D × Seq) × ℕ => fun i : ℕ => i.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .snd)
  have h := Primrec.list_map (Primrec.list_take.comp n u) y
  exact RatTest.ball (Primrec.list_range.comp (Primrec.list_length.comp .snd))
    ((Primrec.nat_le.comp n (Primrec.list_length.comp u)).not.or
      (p.comp ((Primrec.fst.comp a).pair (Primrec.snd.pair (h.pair (Primrec.snd.comp b))))))

theorem data_cut (g : Oracle) {n k : ℕ} (h : n ≤ k) :
    ((cut g k).take n).map (fun v => v.unpair.1) = cut (data g) n := by
  rw [take_cut g h]
  simp [cut,data,List.map_ofFn,Function.comp_def]

theorem valid_path {g : Oracle} : PathAt (valid W) x g ↔
    ∀ i, W (x,i,cut (data g) (proofAt (g i)).1,(proofAt (g i)).2) := by
  constructor
  · intro h i
    let n := (proofAt (g i)).1
    have l : n ≤ i+1+n := by omega
    have j := h (i+1+n) i (by simp; omega)
    simp only [length_cut,cut_get g 0 (show i < i+1+n by omega)] at j
    have w := j.resolve_left (not_not.mpr l)
    rwa [data_cut g l] at w
  intro a k i v
  have t : i < k := by simpa using v
  simp only [length_cut,cut_get g 0 t]
  by_cases h : (proofAt (g i)).1 ≤ k
  · right
    rw [data_cut g h]
    exact a i
  exact Or.inl h

def HasPath (P : D × Seq → Prop) (x : D) (Y : Oracle) :=
  ∃ g, PathAt P x g ∧ Total Y g

def Solves (W : Query2 D → Prop) (x : D) (Y : Oracle) :=
  ∃ f, Gdelta W x f ∧ Total Y f

theorem uniform [Primcodable D] [Inhabited D] (p : PrimrecPred W) :
    HasPath (valid W) x Y ↔ Solves W x Y := by
  constructor
  · rintro ⟨g,h,t⟩
    exact ⟨data g,fun i => ⟨_,_,cut_along _ _,valid_path.mp h i⟩,
      (Total.prim (Primrec.fst.comp Primrec.unpair)).comp t⟩
  rintro ⟨f,h,t⟩
  obtain ⟨e,a,b⟩ := certificates p t h
  refine ⟨_,valid_path.mpr ?_,t.pair a⟩
  have j : data (fun n => Nat.pair (f n) (e n)) = f := by funext n; simp [data]
  intro i
  simpa only [j,proofAt,Nat.unpair_pair] using b i

end WitnessColumns
end
#print axioms WitnessColumns.valid_pr
#print axioms WitnessColumns.uniform
