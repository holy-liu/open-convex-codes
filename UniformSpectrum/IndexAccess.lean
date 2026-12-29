import IndexAlgorithm

/-! # Computing Tarski queries by bounded sign access -/
open Polynomial
open scoped Classical
noncomputable section
namespace RealDec
namespace RingData

variable {D Ω α : Type} [Primcodable D] [Primcodable α] (M : RingData D Ω)

def remove (p q : List D) (w : Ω) :=
  M.plus (M.scale (M.mul (M.lead p w) (M.lead p w)) q)
    (M.opp (M.scale (M.mul (M.lead q w) (M.lead p w))
      (M.shift p ((M.pol w q).natDegree - (M.pol w p).natDegree))))

theorem pol_remove (p q : List D) (w : Ω) :
    M.pol w (M.remove p q w) = cancelTop (M.pol w p) (M.pol w q) := by
  simp [remove,cancelTop,M.em,sub_eq_add_neg]

theorem remove_access {p q : α → Ω → List D} (h : Access M p) (k : Access M q) :
    Access M (fun a w => M.remove (p a w) (q a w) w) := by
  have u := h.bind M.lead_access
  have v := k.bind M.lead_access
  have shift := h.bin ((k.bind M.deg_access).bin (h.bind M.deg_access) Primrec.nat_sub) M.shift_pr
  exact (((u.bin u M.pm).bin k M.scale_pr).bin
    (((v.bin u M.pm).bin shift M.scale_pr).post M.opp_pr) M.plus_pr)

def step (z : State (List D)) (w : Ω) : State (List D) :=
  let (p,q,a,b) := z
  if M.pol w p = 0 then z
  else if len (M.pol w p) ≤ len (M.pol w q) then (p,M.remove p q w,a,b)
  else (q,p,a+b*(posEnd (M.pol w p) * posEnd (M.pol w q) -
    negEnd (M.pol w p) * negEnd (M.pol w q)),-b)

theorem step_access : Access M M.step := by
  have t := Access.pure M (Primrec.id (α := State (List D)))
  have p := t.fst
  have q := t.snd.fst
  have a := t.snd.snd.fst
  have b := t.snd.snd.snd
  have diff := ((p.bind M.pos_access).bin (q.bind M.pos_access) intMul).bin
    ((p.bind M.neg_access).bin (q.bind M.neg_access) intMul) intSub
  have swap := q.pair (p.pair ((a.bin (b.bin diff intMul) intAdd).pair (b.post intNeg)))
  have reduce := p.pair ((M.remove_access p q).pair t.snd.snd)
  exact (p.bind M.zero_access).branch t
    (((p.bind M.size_access).bin (q.bind M.size_access) Primrec.nat_le.decide).branch reduce swap)

def decode (w : Ω) (z : State (List D)) : State Pol :=
  (M.pol w z.1,M.pol w z.2.1,z.2.2)

theorem decode_step (w : Ω) (z : State (List D)) :
    M.decode w (M.step z w) = update (M.decode w z) := by
  obtain ⟨p,q,a,b⟩ := z
  simp only [decode,step,update]
  by_cases hp : M.pol w p = 0
  · simp [hp]
  by_cases le : len (M.pol w p) ≤ len (M.pol w q) <;> simp [hp,le,pol_remove]

theorem decode_iter (w : Ω) (z : State (List D)) (n : ℕ) :
    M.decode w ((fun y => M.step y w)^[n] z) = update^[n] (M.decode w z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',decode_step,ih,Function.iterate_succ_apply']

theorem index_access : Access M (fun z : List D × List D => fun w =>
    index (M.pol w z.1) (M.pol w z.2)) := by
  let n := fun z : List D × List D => 2 * (z.1.length + z.2.length) + 1
  have pn : Primrec n := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) (Primrec.const 1)
  have init := Access.pure M ((Primrec.fst (α := List D) (β := List D)).pair
    (Primrec.snd.pair (Primrec.const ((0:ℤ),(1:ℤ)))))
  apply (M.step_access.times init (Access.pure M pn)).snd.snd.fst.congr
  rintro ⟨p,q⟩ w
  have h : cost (M.pol w p) (M.pol w q) ≤ n (p,q) := by
    have := M.len_bound w p
    have := M.len_bound w q
    unfold cost n
    dsimp only
    split <;> omega
  change (M.decode w ((fun z => M.step z w)^[n (p,q)] (p,q,0,1))).2.2.1 = _
  rw [decode_iter]
  change (update^[n (p,q)] (M.pol w p,M.pol w q,0,1)).2.2.1 = _
  rw [run_index _ _ _ _ _ h,one_mul,zero_add]

theorem query_access : Access M (fun z : List D × List D => fun w =>
    query (M.pol w z.1) (M.pol w z.2)) := by
  apply (M.index_access.pre (Primrec.fst.pair
    (M.prod_pr.comp (M.diff_pr.comp Primrec.fst) Primrec.snd))).congr
  intro z w
  simp [query]

#print axioms query_access
end RingData
end RealDec
end
