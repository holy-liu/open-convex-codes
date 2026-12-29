import GeometricFamily

/-! # Least numerical representatives of incidence equivalence classes -/
open RealDec NeuralCode Incidence
open scoped Classical
noncomputable section
namespace CodeCanonical

def offset (p : Instance) :=
  Nat.findGreatest (fun n => Similar p (parseN (packN p - n))) (packN p)

def rank (p : Instance) := packN p - offset p

def canon (p : Instance) : Instance := parseN (rank p)

theorem offset_pr : Primrec offset := by
  have v : Primrec (fun z : Instance × ℕ => packN z.1 - z.2) :=
    Primrec.nat_sub.comp (Primrec.encode.comp .fst) .snd
  exact Primrec.nat_findGreatest Primrec.encode (similar_pr.comp .fst (parseN_pr.comp v))

theorem rank_pr : Primrec rank := Primrec.nat_sub.comp Primrec.encode offset_pr

theorem canon_pr : Primrec canon := parseN_pr.comp rank_pr

theorem holds (p : Instance) : Similar p (canon p) := by
  have h : Similar p (parseN (packN p - 0)) := by
    rw [Nat.sub_zero,parse_pack]
    exact identical _
  exact Nat.findGreatest_spec (P := fun n => Similar p (parseN (packN p - n)))
    (Nat.zero_le (packN p)) h

theorem least (p : Instance) {n : ℕ} (h : Similar p (parseN n)) :
    rank p ≤ n := by
  unfold rank
  by_cases t : n ≤ packN p
  · have k : packN p - n ≤ offset p := by
      exact Nat.le_findGreatest (P := fun m => Similar p (parseN (packN p - m)))
        (Nat.sub_le ..) (by rwa [Nat.sub_sub_self t])
    omega
  omega

theorem equal {p q : Instance} (e : Similar p q) : rank p = rank q :=
  le_antisymm (least p (e.trans (holds q))) (least q (e.symm.trans (holds p)))

theorem iff_eq {p q : Instance} : Similar p q ↔ canon p = canon q := by
  refine ⟨fun e => congrArg parseN (equal e),fun h => ?_⟩
  have z := holds p
  rw [h] at z
  exact z.trans (holds q).symm

theorem idempotent (p : Instance) : canon (canon p) = canon p :=
  iff_eq.mp (holds p).symm

end CodeCanonical
end
#print axioms CodeCanonical.canon_pr
#print axioms CodeCanonical.iff_eq

/-! # Two choices of presentation, literal or normalized up to isomorphism -/
open RealDec NeuralCode Incidence
open scoped Classical
noncomputable section
namespace CodeCanonical

theorem reduce_same (p : Instance) : Similar p (Incidence.reduce p) :=
  ⟨_,quotient (Incidence.reduce p)⟩

def representative (p : Instance) := Incidence.reduce (canon p)

theorem representative_pr : Primrec representative :=
  reduce_pr.comp canon_pr

theorem represents (p : Instance) : Similar p (representative p) :=
  (holds p).trans (reduce_same _)

theorem rep_iff {p q} : representative p = representative q ↔ Similar p q := by
  constructor
  · intro h
    have e := represents p
    rw [h] at e
    exact e.trans (represents q).symm
  exact fun e => congrArg Incidence.reduce (iff_eq.mp e)

theorem normal (p) : ExactCompiler.Normal (representative p) :=
  ExactCompiler.normalized _

structure Convention where
  form : Instance → Instance
  primitive : Primrec form
  stable : ∀ p, form (form p) = form p
  agrees : ∀ p, Similar p (form p)

def literal : Convention := ⟨id,.id,fun _ => rfl,identical⟩
def abstractCode : Convention :=
  ⟨representative,representative_pr,fun p => rep_iff.mpr (represents p).symm,represents⟩

end CodeCanonical
end
#print axioms CodeCanonical.rep_iff
#print axioms CodeCanonical.normal

