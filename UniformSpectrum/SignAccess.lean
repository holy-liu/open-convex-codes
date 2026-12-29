import SignJumps
import SignedPR

/-! # Computation using finitely many signs of parameter expressions -/
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α β γ δ : Type} [Primcodable D] [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/-- A ring presentation with real evaluation depending on parameters. -/
structure RingData (D Ω : Type) [Primcodable D] where
  ev : Ω → D → ℝ
  z : D
  o : D
  add : D → D → D
  neg : D → D
  mul : D → D → D
  pa : Primrec₂ add
  pn : Primrec neg
  pm : Primrec₂ mul
  ez : ∀ w, ev w z = 0
  eo : ∀ w, ev w o = 1
  ea : ∀ w i j, ev w (add i j) = ev w i + ev w j
  en : ∀ w i, ev w (neg i) = -ev w i
  em : ∀ w i j, ev w (mul i j) = ev w i * ev w j

variable (M : RingData D Ω)
abbrev Table (D : Type) := List (D × ℤ)

def report (w : Ω) (l : List D) : Table D := l.map fun i => (i,sg (M.ev w i))

def extendRows (i : D) (ts : List (Table D)) : List (Table D) :=
  ts.flatMap fun t => [(i,0)::t,(i,1)::t,(i,-1)::t]

def tables (l : List D) : List (Table D) := l.foldr extendRows [[]]

theorem reports (w : Ω) (l : List D) : report M w l ∈ tables l := by
  induction l with
  | nil => simp [report,tables]
  | cons i l ih =>
    apply List.mem_flatMap.mpr
    refine ⟨report M w l,ih,?_⟩
    rcases sg_trichotomy (M.ev w i) with h|h|h <;> simp [report,h]

theorem faithful (w : Ω) {l : List D} {t : Table D} (h : t ∈ tables l)
    (e : ∀ a ∈ t, sg (M.ev w a.1) = a.2) : report M w l = t := by
  induction l generalizing t with
  | nil => simpa [tables,report,eq_comm] using h
  | cons i l ih =>
    obtain ⟨u,hu,x⟩ := List.mem_flatMap.mp h
    have k (a : ℤ) (v : t = (i,a)::u) : report M w (i::l) = t := by
      subst t
      have g : sg (M.ev w i) = a := e _ List.mem_cons_self
      have b := ih hu (fun y hy => e _ (List.mem_cons_of_mem _ hy))
      change (i,sg (M.ev w i)) :: report M w l = _
      rw [g,b]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with v|v|v <;> exact k _ v

theorem tables_pr : Primrec (tables (D := D)) := by
  have a : Primrec₂ (fun i : D => fun t : Table D =>
      [(i,0)::t,(i,1)::t,(i,-1)::t]) := by
    have p (v : ℤ) := Primrec.list_cons.comp
      ((Primrec.fst (α := D) (β := Table D)).pair (Primrec.const v)) Primrec.snd
    apply Primrec₂.mk
    exact Primrec.list_cons.comp (p _) (Primrec.list_cons.comp (p _)
      (Primrec.list_cons.comp (p _) (Primrec.const [])))
  have b : Primrec₂ (fun _ : List D => fun z : D × List (Table D) => extendRows z.1 z.2) := by
    apply Primrec₂.mk
    unfold extendRows
    apply Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
    apply Primrec₂.mk
    exact a.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]]) b

/-- The first function lists sufficient tests. The second reads their
answers from any larger accurate report. Both functions are primitive
recursive on discrete data. -/
def Access (f : α → Ω → β) :=
  ∃ q : α → List D, Primrec q ∧ ∃ r : α → Table D → β, Primrec₂ r ∧
    ∀ a w l, q a ⊆ l → r a (report M w l) = f a w

namespace Access

theorem pure {f : α → β} (p : Primrec f) : Access M (fun a _ => f a) :=
  ⟨fun _ => [],Primrec.const [],fun a _ => f a,by
    apply Primrec₂.mk
    exact p.comp Primrec.fst,fun _ _ _ _ => rfl⟩

theorem const (v : β) : Access M (fun _ : α => fun _ => v) := pure M (Primrec.const _)

theorem read : Access M (fun i w => sg (M.ev w i)) := by
  refine ⟨fun i => [i],Primrec.list_cons.comp Primrec.id (Primrec.const []),
    fun i t => (t.lookup i).getD 0,?_,?_⟩
  · apply Primrec₂.mk
    exact Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.fst Primrec.snd) (Primrec.const _)
  intro i w l h
  have m := h List.mem_cons_self
  clear h
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : i = a
    · subst i
      simp [report]
    have t := ih ((List.mem_cons.mp m).resolve_left e)
    have j : (i == a) = false := beq_eq_false_iff_ne.mpr e
    change (List.lookup i ((a,sg (M.ev w a)) :: report M w l)).getD 0 = _
    rw [List.lookup_cons,j]
    exact t

variable {M} {f : α → Ω → β} {g : α → Ω → γ}

theorem congr (h : Access M f) {u : α → Ω → β} (e : ∀ a w, f a w = u a w) : Access M u :=
  (funext fun a => funext (e a)) ▸ h

theorem pair (h : Access M f) (k : Access M g) :
    Access M (fun a w => (f a w,g a w)) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  obtain ⟨p,hp,t,ht,e⟩ := k
  refine ⟨_,Primrec.list_append.comp hq hp,fun a l => (r a l,t a l),?_,?_⟩
  · apply Primrec₂.mk
    exact (hr.comp Primrec.fst Primrec.snd).pair (ht.comp Primrec.fst Primrec.snd)
  intro a w l hl
  exact Prod.ext (c _ _ _ (fun _ m => hl (List.mem_append_left _ m)))
    (e _ _ _ (fun _ m => hl (List.mem_append_right _ m)))

theorem pre (h : Access M f) {a : γ → α} (p : Primrec a) : Access M (fun z w => f (a z) w) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  refine ⟨_,hq.comp p,fun z t => r (a z) t,?_,fun z => c _⟩
  apply Primrec₂.mk
  exact hr.comp (p.comp Primrec.fst) Primrec.snd

theorem post (h : Access M f) {u : β → γ} (p : Primrec u) :
    Access M (fun a w => u (f a w)) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  refine ⟨q,hq,fun a t => u (r a t),?_,fun a w l m => congrArg u (c a w l m)⟩
  apply Primrec₂.mk
  exact p.comp (hr.comp Primrec.fst Primrec.snd)

theorem bin (h : Access M f) (k : Access M g) {u : β → γ → δ} (p : Primrec₂ u) :
    Access M (fun a w => u (f a w) (g a w)) :=
  (h.pair k).post (p.comp Primrec.fst Primrec.snd)

theorem bounded (h : Access M f) : ∃ b : α → List β, Primrec b ∧ ∀ a w, f a w ∈ b a := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  refine ⟨_,Primrec.list_map (tables_pr.comp hq) hr,fun a w => ?_⟩
  exact List.mem_map.mpr ⟨_,reports M w _,c a w _ (List.Subset.refl _)⟩

theorem bind (h : Access M f) {t : β → Ω → γ} (k : Access M t) :
    Access M (fun a w => t (f a w) w) := by
  obtain ⟨b,hb,hit⟩ := h.bounded
  obtain ⟨q,hq,r,hr,c⟩ := h
  obtain ⟨v,hv,g,hg,e⟩ := k
  have x : Primrec₂ (fun _ : α => v) := by
    apply Primrec₂.mk
    exact hv.comp Primrec.snd
  refine ⟨_,Primrec.list_append.comp hq (Primrec.list_flatMap hb x),
    fun a l => g (r a l) l,?_,?_⟩
  · apply Primrec₂.mk
    exact hg.comp (hr.comp Primrec.fst Primrec.snd) Primrec.snd
  intro a w l m
  change g (r a (report M w l)) _ = _
  rw [c a w l (fun _ z => m (List.mem_append_left _ z))]
  exact e _ _ _ (fun _ z => m (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hit a w,z⟩)))

theorem list (h : Access M f) : Access M (fun l : List α => fun w => l.map fun a => f a w) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  have x : Primrec₂ (fun _ : List α => q) := by
    apply Primrec₂.mk
    exact hq.comp Primrec.snd
  refine ⟨_,Primrec.list_flatMap Primrec.id x,
    fun l t => l.map (fun a => r a t),?_,?_⟩
  · apply Primrec₂.mk
    apply Primrec.list_map Primrec.fst
    apply Primrec₂.mk
    exact hr.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  intro l w t m
  exact List.map_congr_left fun a ha => c a w t (fun _ z => m (List.mem_flatMap.mpr ⟨_,ha,z⟩))

theorem map {l : α → Ω → List β} (h : Access M l) {t : β → Ω → γ} (k : Access M t) :
    Access M (fun a w => (l a w).map fun b => t b w) :=
  h.bind k.list

theorem mapWith {l : α → Ω → List β} (h : Access M l)
    {t : α × β → Ω → γ} (k : Access M t) :
    Access M (fun a w => (l a w).map fun b => t (a,b) w) := by
  have j : Primrec₂ (fun a : α => fun s : List β => s.map fun b => (a,b)) := by
    apply Primrec₂.mk
    apply Primrec.list_map Primrec.snd
    apply Primrec₂.mk
    exact (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  apply (((pure M Primrec.id).bin h j).map k).congr
  intro a w
  simp

theorem fst {t : α → Ω → β × γ} (h : Access M t) :
    Access M (fun a w => (t a w).1) := h.post Primrec.fst

theorem snd {t : α → Ω → β × γ} (h : Access M t) :
    Access M (fun a w => (t a w).2) := h.post Primrec.snd

theorem branch {P : α → Ω → Prop} [∀ a, DecidablePred (P a)]
    (b : Access M (fun a w => decide (P a w))) (h : Access M f) {g : α → Ω → β} (k : Access M g) :
    Access M (fun a w => if P a w then f a w else g a w) := by
  have c : Primrec (fun t : Bool × β × β => bif t.1 then t.2.1 else t.2.2) :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact ((b.pair (h.pair k)).post c).congr fun a w => by simp

theorem eq (h : Access M f) {g : α → Ω → β} (k : Access M g) [DecidableEq β] :
    Access M (fun a w => decide (f a w = g a w)) := h.bin k Primrec.eq.decide

theorem readAt {x : α → Ω → D} (h : Access M x) :
    Access M (fun a w => sg (M.ev w (x a w))) := h.bind (read M)

#print axioms bind
#print axioms mapWith
end Access
end RealDec
end

