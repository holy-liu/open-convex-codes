import BinarySeparator

/-! # A branch through a pruned co-c.e. family of binary histories -/
open RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop}

def history (f : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => history f n ++ [f (history f n)]

@[simp] theorem history_length (f : List Bool → Bool) (n : ℕ) : (history f n).length = n := by
  induction n <;> simp_all [history]

theorem take_history {f : List Bool → Bool} {i n : ℕ} (e : i ≤ n) :
    (history f n).take i = history f i := by
  induction e with
  | refl => simp
  | @step k h ih =>
    rw [history,List.take_append_of_le_length (by simpa using h : i ≤ (history f k).length),ih]

theorem history_read {f : List Bool → Bool} {i n : ℕ} (e : i < n) :
    (history f n).getD i false = f (history f i) := by
  have u := take_history (f := f) (i := i+1) e
  have w : i < (history f n).length := by simpa using e
  rw [List.take_succ_eq_append_getElem w,take_history e.le,history] at u
  rw [List.getD_eq_getElem _ _ w]
  simpa using u

def Legal (f : List Bool → Bool) (L : List Bool) :=
  ∀ i ∈ List.range L.length, f (L.take i) = L.getD i false

theorem history_valid (f : List Bool → Bool) (n : ℕ) : Legal f (history f n) := by
  intro i hi
  have e : i < n := by simpa using hi
  rw [history_read e,take_history e.le]

theorem history_eq {f : List Bool → Bool} {L : List Bool} (u : Legal f L)
    {n : ℕ} (h : L.length = n) : L = history f n := by
  have t (i : ℕ) (e : i ≤ L.length) : L.take i = history f i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have k : i < L.length := e
      have w := u i (List.mem_range.mpr k)
      rw [List.getD_eq_getElem _ _ k,ih k.le] at w
      rw [List.take_succ_eq_append_getElem k,ih k.le,← w,history]
  subst n
  simpa using t L.length le_rfl

theorem history_graph {f : List Bool → Bool}
    (h : Pos A (fun z : List Bool × Bool => f z.1 = z.2)) :
    Pos A (fun z : ℕ × Bool => f (history f z.1) = z.2) := by
  have w : Pos A (Legal f) := by
    exact Pos.all_list (Primrec.list_range.comp Primrec.list_length) (h.pre
      ((Primrec.list_take.comp Primrec.snd Primrec.fst).pair
        ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)))
  have a := Primrec.fst (α := ℕ × Bool) (β := List Bool)
  have b := Primrec.snd (α := ℕ × Bool) (β := List Bool)
  have c := Pos.prim (A := A) (Primrec.eq.comp (Primrec.list_length.comp b) (Primrec.fst.comp a))
  apply (c.and ((w.pre b).and (h.pre (b.pair (Primrec.snd.comp a))))).ex.congr
  rintro ⟨n,y⟩
  constructor
  · rintro ⟨L,l,t,g⟩
    exact (history_eq t l) ▸ g
  intro g
  exact ⟨_,history_length f n,history_valid f n,g⟩

theorem branch {T : List Bool → Prop} (h : ChoicePower A)
    (neg : REPred (fun L => ¬T L)) (base : T [])
    (extend : ∀ L, T L → ∃ b, T (L++[b])) :
    ∃ f, (∀ n, T (history f n)) ∧
      Pos A (fun z : ℕ × Bool => f (history f z.1) = z.2) := by
  have g (b : Bool) : REPred (fun n => ¬T (parseN n ++ [b])) := by
    obtain ⟨r,u,t⟩ := GridCode.Board.Check.approx neg
    have m := Primrec.list_append.comp (parseN_pr (A := List Bool)) (Primrec.const [b])
    have s : PrimrecRel (fun n k => r (parseN n ++ [b]) k) :=
      PrimrecRel.comp u (m.comp Primrec.fst) Primrec.snd
    exact (GridCode.Board.Check.enumerate s).of_eq fun _ => (t _).symm
  obtain ⟨a,p,k⟩ := h.separator (g false) (g true)
  let f := fun L : List Bool => a (packN L)
  refine ⟨f,?_,history_graph (p.pre ((Primrec.encode.comp Primrec.fst).pair Primrec.snd))⟩
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [history]
    have v := k (packN (history f n))
    simp only [parse_pack] at v
    obtain ⟨y,t⟩ := extend _ ih
    cases z : f (history f n) with
    | false =>
      by_contra bad
      cases y with
      | false => exact bad t
      | true => exact Bool.noConfusion (z.symm.trans (v.1 bad (not_not.mpr t)))
    | true =>
      by_contra bad
      cases y with
      | false => exact Bool.noConfusion (z.symm.trans (v.2 bad (not_not.mpr t)))
      | true => exact bad t

#print axioms branch
end PositiveInfo
end
