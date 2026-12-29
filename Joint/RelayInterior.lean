import RelayReadout

/-! # Computing the interior using a fixed empty background -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open RealizationDegrees PositiveInfo Set RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Indexed.Family} {q : ℕ} (u : PairBoard.Device (Indexed.tests U))

def wrap {T : Type} (q n : ℕ) (t : T) : Cell T :=
  ⟨n = 1,n = q,n = q*q,band q 0 n,band q 1 n,band q 2 n,band q 3 n,
   if band q 0 n then some t else none⟩

def known (q e n : ℕ) : paint u := wrap q n (mock u (rest U) e n)

theorem before {T : Type} [Finite T] {A : ℕ → Prop} {n : ℕ → ℕ} {t : ℕ → T}
    (hn : Primrec n) (z : Palette A t) (q : ℕ) :
    Palette A (fun m => wrap q (n m) (t m)) := by
  have eq (a : ℕ) : Palette A (fun m => n m = a) :=
    detect (Primrec.eq.comp hn (Primrec.const a))
  have v (d : ℕ) : Palette A (fun m => band q d (n m)) := detect ((band_prim q d).comp hn)
  have y := (eq 1).prod ((eq q).prod (eq (q*q)))
  have w := (v 0).prod ((v 1).prod ((v 2).prod (v 3)))
  exact ((y.prod w).prod z).map fun ⟨⟨⟨a,b,c⟩,d,i,j,l⟩,x⟩ =>
    Cell.mk a b c d i j l (if d then some x else none)

theorem known_comp (q : ℕ) : Colours (known u q) := by
  have z : Palette (fun _ => True)
      (fun n => mock u (rest U) n.unpair.1 n.unpair.2) :=
    fun t => Pos.of_computable (cpPre (mock_comp u (rest U) t) Computable.unpair)
  have y := before (Primrec.snd.comp Primrec.unpair) z q
  intro t
  apply (cpPre (plain_comp y t) (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp).of_eq
  intro a
  simp only [Nat.unpair_pair,known]

variable (h : Separate q u.k) {e : ℕ}

theorem known_agrees (pos : 0 < e) (C : LitRow U e) {n : ℕ}
    (b : n ≤ budget (Indexed.radius e)) :
    ((RelayBoard.main q (zeroRun u pos C)).run h).val n = known u q e n := by
  have eq : (zeroRun u pos C).val n = mock u (rest U) e n :=
    matches_mock u (p := zeros U) (q := zeros U) (fun _ _ => rfl) C.property.2 n b
  simp only [Layout.run,RelayBoard.main,Sheet.draw,Sheet.signal,live,known,wrap,eq,
    true_or,and_true]

variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}

def combined (s : Size (axes u q)) (S : TestSet) (f : Tri → Large)
    (W : Set (Outer (Option u.J) (paint u) S)) (e : ℕ) :
    Set (Joint (Option u.J) (paint u) S e) :=
  finiteWord s S (mainSlot u) f e (Indexed.radius e) (known u q e) 0 '' box f (Indexed.radius e) ∪
    FullImage.lift S e '' W

theorem combine (s : Size (axes u q)) (S : TestSet) (f : Tri → Large)
    (W : Set (Outer (Option u.J) (paint u) S)) (pos : 0 < e)
    (a : Run (axes u q) (rules u.indexed))
    (j : ∀ n ≤ budget (Indexed.radius e), a.val n = known u q e n)
    (o : small s S (mainSlot u) f a 0 '' (box f (Indexed.radius e))ᶜ = W) :
    range (whole s S (mainSlot u) f e a 0) = combined u s S f W e := by
  have same (x : Tri) (hx : x ∈ box f (Indexed.radius e)) :
      whole s S (mainSlot u) f e a 0 x =
        finiteWord s S (mainSlot u) f e (Indexed.radius e) (known u q e) 0 x :=
    (LastTest.agrees s S _ f e a 0 0 x (by simp)).symm.trans
      (finite_eq s S _ f e _ a _ j 0 hx)
  unfold combined
  rw [← o]
  have k : 1 ≤ axes u q (mainSlot u) := (Tape.prime 0).one_le
  have l : CrossReadout.span (axes u q (mainSlot u)) e ≤ Indexed.radius e := radius_bound u pos
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    by_cases b : x ∈ box f (Indexed.radius e)
    · exact Or.inl ⟨x,b,(same x b).symm⟩
    exact Or.inr ⟨_,⟨x,b,rfl⟩,(lift_eq s S _ f k l a 0 b).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,same x hx⟩
  exact ⟨x,lift_eq s S _ f k l a 0 hx⟩

variable [Fintype (paint u)]

theorem interior_test (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) :
    Test (fun z : Job => fun y =>
      finiteWord s S (mainSlot u) (clip D R) z.1 (Indexed.radius z.1) (known u q z.1) 0 y.2 =
        parse (B (Option u.J) (paint u) S) Slot z.1 z.2) := by
  have a : Computable (fun z : Job => z.1) := Computable.fst
  have n := Indexed.radius_pr.to_comp.comp a
  have c := onJobs (known_comp u q)
  refine compareWord a Primrec.snd
    (b := fun z y => (finiteWord s S (mainSlot u) (clip D R) z.1 (Indexed.radius z.1)
      (known u q z.1) 0 y.2).1)
    (g := fun z y j t => shade (flagCheck s (mainSlot u) (Indexed.radius z.1) j t.1) t.2
      (FieldProgram.loc D R y))
    ?_ (slotLabel pr hd hr (n.comp Computable.fst) _ Computable.snd)
  rintro (_|j)
  · exact fixed_roof hd hr
  cases j with
  | inl j => exact mainLabel pr hd hr n c (mainSlot u) Prod.fst (some (.inl j))
  | inr j => exact mainLabel pr hd hr n c (mainSlot u) Prod.fst (some (.inr j))

end RelayReduction
end

#print axioms RelayReduction.known_comp
#print axioms RelayReduction.combine
#print axioms RelayReduction.interior_test

