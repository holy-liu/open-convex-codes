import EffectiveUpper

/-! # Binary extension with a computable solution is Sigma^0_3-complete

The bits do not interact. At position j the only possible obligation is
to disagree with the output (if binary) of a single partial program at j.
Every instance has an ordinary solution. No choice of witnesses or auxiliary
halting bound enters the computable reduction.
-/

open Filter CEBalls RatTest
open scoped Classical
noncomputable section
namespace BinaryExtension
open Nat.Partrec

def flip (v : ℕ) := if v = 0 then 1 else 0
theorem bounded (v : ℕ) : flip v ≤ 1 := by unfold flip; split <;> omega
theorem different (v : ℕ) : v ≠ flip v := by unfold flip; split <;> omega

def Path (c : Code) (f : ℕ → ℕ) :=
  (∀ j, f j ≤ 1) ∧ ∀ j v, v ∈ c.eval j → f j = flip v

def solvable (c : Code) := ∃ f, Computable f ∧ Path c f

/-- All indices have ordinary solutions. Every position has at most one forced bit. -/
theorem inhabited (c : Code) : ∃ f, Path c f := by
  refine ⟨fun j => flip (if h : (c.eval j).Dom then (c.eval j).get h else 0),
    fun _ => bounded _,?_⟩
  intro j v hv
  dsimp only
  rw [dif_pos (show (c.eval j).Dom from hv.1)]
  exact congrArg flip (Part.mem_unique (Part.get_mem _) hv)

abbrev Mat := ((ℕ × ℕ) × ℕ) × ℕ → Prop
variable (R : Mat)

/-- Finite progress for at least one of the first n+1 proposed witnesses. -/
def ready (e n m s : ℕ) :=
  ∃ a ∈ List.range (n+1), ∀ b ∈ List.range m, ∃ t ∈ List.range s, R (((e,a),b),t)

theorem mono {e n m s u : ℕ} (h : ready R e n m s) (l : s ≤ u) :
    ready R e n m u := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨a,ha,fun b h => ?_⟩
  obtain ⟨t,ht,hr⟩ := hb b h
  exact ⟨t,List.mem_range.mpr ((List.mem_range.mp ht).trans_le l),hr⟩

theorem advance {e a n : ℕ} (le : a ≤ n) (ok : ∀ b, ∃ t, R (((e,a),b),t)) (m : ℕ) :
    ∃ s, ready R e n m s := by
  have p : ∀ᶠ s : ℕ in atTop, ∀ b ∈ Set.Iio m, ∃ t ∈ List.range s, R (((e,a),b),t) := by
    apply (eventually_all_finite (Set.finite_Iio m)).mpr
    intro b _
    obtain ⟨t,ht⟩ := ok b
    filter_upwards [eventually_gt_atTop t] with s hs
    exact ⟨t,List.mem_range.mpr hs,ht⟩
  obtain ⟨s,hs⟩ := p.exists
  exact ⟨s,a,List.mem_range.mpr (by omega),fun b h => hs b (List.mem_range.mp h)⟩

theorem ceiling {e n : ℕ} (bad : ∀ a ≤ n, ¬∀ b, ∃ t, R (((e,a),b),t)) :
    ∃ B, ∀ a ≤ n, ∀ s m, ready R e a m s → m ≤ B := by
  have p : ∀ᶠ B : ℕ in atTop, ∀ a ∈ Set.Iic n,
      ∃ b ≤ B, ∀ t, ¬R (((e,a),b),t) := by
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro a ha
    have z := bad a ha
    push Not at z
    obtain ⟨b,hb⟩ := z
    filter_upwards [eventually_ge_atTop b] with B h
    exact ⟨b,h,hb⟩
  obtain ⟨B,hB⟩ := p.exists
  refine ⟨B,?_⟩
  rintro a ha s m ⟨u,hu,h⟩
  obtain ⟨b,hb,no⟩ := hB u (le_trans (Nat.le_of_lt_succ (List.mem_range.mp hu)) ha)
  by_contra! l
  obtain ⟨t,_,ht⟩ := h b (List.mem_range.mpr (by omega))
  exact no t ht

theorem stuck {e n : ℕ} (bad : ∀ a ≤ n, ¬∀ b, ∃ t, R (((e,a),b),t)) :
    ∃ m s, ready R e n m s ∧ ∀ t, ¬ready R e n (m+1) t := by
  obtain ⟨B,hB⟩ := ceiling R bad
  let S := {m | ∃ s, ready R e n m s}
  have fin : S.Finite := (Set.finite_Iic B).subset (fun m ⟨s,h⟩ => hB n le_rfl s m h)
  have ne : S.Nonempty := ⟨0,0,0,by simp,by simp⟩
  obtain ⟨m,⟨s,hs⟩,top⟩ := Set.exists_max_image S id fin ne
  exact ⟨m,s,hs,fun t ht => Nat.not_succ_le_self m (top _ ⟨t,ht⟩)⟩

def diag (j s : ℕ) := Code.evaln s (unpack j.unpair.1) j

def demand (e j s : ℕ) : Option ℕ :=
  if ready R e j.unpair.1 j.unpair.2 s ∧ ¬ready R e j.unpair.1 (j.unpair.2+1) s
  then diag j s else none

def valid (e : ℕ) (g : ℕ → ℕ) :=
  (∀ j, g j ≤ 1) ∧ ∀ j s v, v ∈ demand R e j s → g j = flip v

theorem blocks {e : ℕ} {g : ℕ → ℕ} (hg : Computable g) (ok : valid R e g) :
    ∃ a, ∀ b, ∃ t, R (((e,a),b),t) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  let n := Encodable.encode c
  by_contra h
  obtain ⟨m,s,hs,never⟩ := stuck R (n := n) (fun a _ ha => h ⟨a,ha⟩)
  let j := Nat.pair n m
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp (show g j ∈ c.eval j by rw [hc]; exact Part.mem_some _)
  apply different (g j)
  apply ok.2 j (max s t)
  have eq : j.unpair = (n,m) := Nat.unpair_pair _ _
  simp only [demand,eq,mono R hs (le_max_left s t),not_false_eq_true,never,and_self,if_true,
    diag,n,full]
  exact Code.evaln_mono (le_max_right _ _) ht

section Computation
variable {A : Type} [Primcodable A] {E N M S : A → ℕ}

theorem ready_pr (h : PrimrecPred R) (e : Primrec E) (n : Primrec N)
    (m : Primrec M) (s : Primrec S) :
    PrimrecPred fun x => ready R (E x) (N x) (M x) (S x) := by
  unfold ready
  refine bex (rangeP (Primrec.succ.comp n)) ?_
  refine RatTest.ball (rangeP (takeF m)) ?_
  refine bex (rangeP (takeF (takeF s))) ?_
  exact h.comp ((((takeF (takeF (takeF e))).pair (takeF (takeF Primrec.snd))).pair
    (takeF Primrec.snd)).pair Primrec.snd)

theorem diag_pr (j : Primrec N) (s : Primrec S) : Primrec fun x => diag (N x) (S x) :=
  Code.primrec_evaln.comp ((s.pair (unpack_pr.comp
    (Primrec.fst.comp (Primrec.unpair.comp j)))).pair j)

theorem demand_pr (h : PrimrecPred R) (e : Primrec E) (j : Primrec N) (s : Primrec S) :
    Primrec fun x => demand R (E x) (N x) (S x) := by
  have n := Primrec.fst.comp (Primrec.unpair.comp j)
  have m := Primrec.snd.comp (Primrec.unpair.comp j)
  exact Primrec.ite ((ready_pr R h e n m s).and
    (ready_pr R h e n (Primrec.succ.comp m) s).not) (diag_pr j s) (Primrec.const none)

theorem flip_pr : Primrec flip := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
  (Primrec.const 1) (Primrec.const 0)
end Computation

/-- All small rows together have only finitely many potentially forced bits. -/
theorem settle {e a : ℕ} (bad : ∀ n < a, ¬∀ b, ∃ t, R (((e,n),b),t)) :
    ∃ T, ∀ j, j.unpair.1 < a → ∀ s v, v ∈ demand R e j s → ∀ t ≥ T, v ∈ diag j t := by
  have finite : ∀ n < a, ∃ B, ∀ s m, ready R e n m s → m ≤ B := by
    intro n hn
    obtain ⟨B,hB⟩ := ceiling R (n := n) (fun k hk => bad k (lt_of_le_of_lt hk hn))
    exact ⟨B,hB n le_rfl⟩
  have eventual : ∀ᶠ T : ℕ in atTop, ∀ n ∈ Set.Iio a, ∀ m s v,
      v ∈ demand R e (Nat.pair n m) s → v ∈ diag (Nat.pair n m) T := by
    apply (eventually_all_finite (Set.finite_Iio _)).mpr
    intro n hn
    obtain ⟨B,hB⟩ := finite n hn
    have all : ∀ᶠ T : ℕ in atTop, ∀ m ∈ Set.Iic B, ∀ s v,
        v ∈ diag (Nat.pair n m) s → v ∈ diag (Nat.pair n m) T := by
      apply (eventually_all_finite (Set.finite_Iic _)).mpr
      intro m _
      by_cases existsD : ∃ s v, v ∈ diag (Nat.pair n m) s
      · obtain ⟨s,v,hv⟩ := existsD
        filter_upwards [eventually_ge_atTop s] with t ht
        intro u w hw
        have : w = v := Part.mem_unique (Code.evaln_sound hw) (Code.evaln_sound hv)
        exact this.symm ▸ Code.evaln_mono ht hv
      exact Eventually.of_forall (fun _ s v hv => (existsD ⟨s,v,hv⟩).elim)
    filter_upwards [all] with T h
    intro m s v hv
    simp only [demand,Nat.unpair_pair] at hv
    split at hv
    · next u => exact h m (hB s m u.1) s v hv
    contradiction
  obtain ⟨T,hT⟩ := eventual.exists
  refine ⟨T,fun j hj s v hv t ht => Code.evaln_mono ht ?_⟩
  simpa only [Nat.pair_unpair,diag] using hT _ hj j.unpair.2 s v (by simpa only [Nat.pair_unpair])

theorem build (hr : PrimrecPred R) {e : ℕ} (ok : ∃ a, ∀ b, ∃ t, R (((e,a),b),t)) :
    ∃ g, Computable g ∧ valid R e g := by
  let a := Nat.find ok
  obtain ⟨T,hT⟩ := settle R (a := a) (fun _ h => Nat.find_min ok h)
  let stop := fun j s : ℕ =>
    T ≤ s ∧ (j.unpair.1 < a ∨ ready R e j.unpair.1 (j.unpair.2+1) s)
  have total : ∀ j, ∃ s, stop j s := by
    intro j
    rcases lt_or_ge j.unpair.1 a with h|h
    · exact ⟨T,le_rfl,.inl h⟩
    obtain ⟨s,hs⟩ := advance R h (Nat.find_spec ok) (j.unpair.2+1)
    exact ⟨max T s,le_max_left _ _,.inr (mono R hs (le_max_right _ _))⟩
  have jp := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have n := Primrec.fst.comp jp
  have pr : PrimrecPred (fun p : ℕ × ℕ => stop p.1 p.2) :=
    (Primrec.nat_le.comp (Primrec.const T) Primrec.snd).and
      ((Primrec.nat_lt.comp n (Primrec.const a)).or (ready_pr R hr (Primrec.const e)
        n (Primrec.succ.comp (Primrec.snd.comp jp)) Primrec.snd))
  let time := fun j => Nat.find (total j)
  have tc : Computable time := Computable.find (P := stop)
    (computablePred_iff_computable_decide.mpr pr.decide.to_comp) total
  have comp := (diag_pr (Primrec.fst (α := ℕ) (β := ℕ)) Primrec.snd).to_comp.to₂.comp
    Computable.id tc
  refine ⟨fun j => flip ((diag j (time j)).getD 0),
    flip_pr.to_comp.comp ((Primrec.option_getD.to_comp).comp comp (Computable.const 0)),
    fun j => bounded _,?_⟩
  intro j s v hv
  have ht : stop j (time j) := Nat.find_spec (total j)
  have h : v ∈ diag j (time j) := by
    rcases ht.2 with l|l
    · exact hT j l s v hv _ ht.1
    unfold demand at hv
    split at hv
    · next u =>
      exact Code.evaln_mono (le_of_not_ge (fun g => u.2 (mono R l g))) hv
    contradiction
  simp only [Option.mem_def.mp h,Option.getD_some]

theorem compile (h : PrimrecPred R) :
    ∃ f : ℕ → Code, Computable f ∧ ∀ e g, Path (f e) g ↔ valid R e g := by
  have jp := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have p := Partrec.rfindOpt (f := fun (z : ℕ) s => demand R z.unpair.1 z.unpair.2 s)
    (demand_pr R h (Primrec.fst.comp jp) (Primrec.snd.comp jp) Primrec.snd).to_comp.to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp p)
  obtain ⟨F,comp,spec⟩ := Code.smn
  refine ⟨F c,comp.comp (Computable.const c) Computable.id,fun e g => ?_⟩
  have he (j) : (F c e).eval j = Nat.rfindOpt (demand R e j) := by
    rw [spec,hc]
    simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨bin,step⟩
    refine ⟨bin,fun j s v hv => ?_⟩
    obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨s,v,hv⟩)
    obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hu
    have same : u = v := by
      unfold demand at hv ht
      split at ht <;> try contradiction
      split at hv <;> try contradiction
      exact Part.mem_unique (Code.evaln_sound ht) (Code.evaln_sound hv)
    exact step j v (by rw [he,← same]; exact hu)
  rintro ⟨bin,step⟩
  refine ⟨bin,fun j v hv => ?_⟩
  rw [he] at hv
  obtain ⟨s,hs⟩ := Nat.rfindOpt_spec hv
  exact step j s v hs

theorem hard {P : ℕ → Prop} (h : SigmaThree P) :
    ∃ f : ℕ → Code, Computable f ∧ ∀ e, P e ↔ solvable (f e) := by
  obtain ⟨R,hr,H⟩ := h
  obtain ⟨f,hf,eq⟩ := compile R hr
  refine ⟨f,hf,fun e => ?_⟩
  rw [H]
  constructor
  · intro t
    obtain ⟨g,hg,hv⟩ := build R hr t
    exact ⟨g,hg,(eq e g).mpr hv⟩
  rintro ⟨g,hg,hv⟩
  exact blocks R hg ((eq e g).mp hv)

def test (c d : Code) (j t k : ℕ) :=
  let y := Code.evaln k d j
  let z := Code.evaln t c j
  y.isSome = true ∧ y.getD 0 ≤ 1 ∧ (z.isSome = true → y.getD 0 = flip (z.getD 0))

theorem test_pr {A : Type} [Primcodable A] {C D : A → Code} {J T K : A → ℕ}
    (c : Primrec C) (d : Primrec D) (j : Primrec J) (t : Primrec T) (k : Primrec K) :
    PrimrecPred fun x => test (C x) (D x) (J x) (T x) (K x) := by
  have y := Code.primrec_evaln.comp ((k.pair d).pair j)
  have z := Code.primrec_evaln.comp ((t.pair c).pair j)
  have val := Primrec.option_getD.comp y (Primrec.const 0)
  exact (Primrec.eq.comp (Primrec.option_isSome.comp y) (Primrec.const true)).and
    ((Primrec.nat_le.comp val (Primrec.const 1)).and
      (imp (Primrec.eq.comp (Primrec.option_isSome.comp z) (Primrec.const true))
        (Primrec.eq.comp val (flip_pr.comp (Primrec.option_getD.comp z (Primrec.const 0))))))

theorem at_stage {c : Code} {f : ℕ → ℕ} :
    Path c f ↔ (∀ j, f j ≤ 1) ∧
      ∀ j t v, v ∈ Code.evaln t c j → f j = flip v := by
  refine ⟨fun h => ⟨h.1,fun j _ v hv => h.2 j v (Code.evaln_sound hv)⟩,?_⟩
  rintro ⟨b,h⟩
  refine ⟨b,fun j v hv => ?_⟩
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp hv
  exact h j t v ht

theorem characterize (c : Code) :
    solvable c ↔ ∃ d, ∀ j t, ∃ k, test c d j t k := by
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨d,hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    refine ⟨d,fun j t => ?_⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp (show g j ∈ d.eval j by rw [hd]; exact Part.mem_some _)
    refine ⟨k,?_⟩
    simp only [test,Option.mem_def.mp hk,Option.isSome_some,Option.getD_some,true_and]
    refine ⟨h.1 j,fun hs => ?_⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
    rw [hv]
    exact h.2 j v (Code.evaln_sound hv)
  rintro ⟨d,h⟩
  have total (j) : (d.eval j).Dom := by
    obtain ⟨k,hk⟩ := h j 0
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hk.1
    exact (Code.evaln_sound hv).1
  let g := fun j => (d.eval j).get (total j)
  have hg : Computable g := by
    apply Partrec.nat_iff.mpr
    apply Code.exists_code.mpr
    refine ⟨d,funext (fun j => Part.ext (fun v => ?_))⟩
    change v ∈ d.eval j ↔ v ∈ Part.some (g j)
    simp only [Part.mem_some_iff]
    exact ⟨fun hv => Part.mem_unique hv (Part.get_mem _),
      fun hv => hv.symm ▸ Part.get_mem _⟩
  have spec (j t) : g j ≤ 1 ∧ ((Code.evaln t c j).isSome = true →
      g j = flip ((Code.evaln t c j).getD 0)) := by
    obtain ⟨k,hk⟩ := h j t
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hk.1
    have eq : v = g j := Part.mem_unique (Code.evaln_sound hv) (Part.get_mem _)
    simpa only [hv,eq,Option.getD_some] using hk.2
  refine ⟨g,hg,at_stage.mpr ⟨fun j => (spec j 0).1,fun j t v hv => ?_⟩⟩
  simpa only [Option.mem_def.mp hv,Option.getD_some] using
    (spec j t).2 (Option.isSome_iff_exists.mpr ⟨v,hv⟩)

theorem upper : SigmaThree solvable := by
  have f := Primrec.fst (α := (Code × ℕ) × ℕ) (β := ℕ)
  have g := Primrec.fst.comp f
  have p := Primrec.unpair.comp (Primrec.snd.comp f)
  refine ⟨_,test_pr (Primrec.fst.comp g) (unpack_pr.comp (Primrec.snd.comp g))
    (Primrec.fst.comp p) (Primrec.snd.comp p) Primrec.snd,fun c => ?_⟩
  rw [characterize]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨Encodable.encode d,fun j => ?_⟩
    simpa only [full] using h j.unpair.1 j.unpair.2
  rintro ⟨n,h⟩
  exact ⟨unpack n,fun j t => by simpa only [Nat.unpair_pair] using h (Nat.pair j t)⟩

theorem complete : SigmaThree solvable ∧ ∀ P : ℕ → Prop, SigmaThree P →
    ∃ f : ℕ → Code, Computable f ∧ ∀ e, P e ↔ solvable (f e) :=
  ⟨upper,fun _ h => hard h⟩

#print axioms complete
#print axioms inhabited
end BinaryExtension
end

