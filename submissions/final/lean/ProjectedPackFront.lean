import ProjectedPack
import Lvm6AsmRing
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset
noncomputable section
set_option maxHeartbeats 800000
def flat:Fin 64 × Fin 65536 ≃ Fin (2^22):=finProdFinEquiv
def stack (m:Witness):Stack:=fun n =>
  if h:n < 2^22 then
    let sr:=flat.symm ⟨n,h⟩
    m sr.1 sr.2
  else 0
theorem stack_at (m:Witness) (s:Fin 64) (r:Fin 65536) :
    stack m (flat (s,r)).val=m s r:=by
  simp [stack]
theorem flat_val (s:Fin 64) (r:Fin 65536) :
    (flat (s,r)).val=r.val + 65536*s.val:=finProdFinEquiv_apply_val _
def weights (c:StackClaim6):WeightTable :=
  fun r s => c.1 (boolPt 22 (r.val + 65536*s.val))
theorem holds (m:Witness) (c:StackClaim6) :
    c.Holds 22 (stack m)↔front m (weights c)=c.2:=by
  unfold StackClaim6.Holds
  rw [← Equiv.sum_comp flat,Fintype.sum_prod_type,sum_comm]
  simp only [stack_at]
  simp only [flat_val,front,raw,weights,mul_comm]
open scoped Classical
def batchBad (cs:List StackClaim6) (x:Message):Finset E2 :=
  if ∀ c∈cs,c.Holds 22 (stack (restore x)) then ∅
  else univ.filter fun z => StackClaim6.Holds 22 (Ring.batch z cs) (stack (restore x))
theorem batchBad_count (cs:List StackClaim6) (x:Message) :
    (batchBad cs x).card≤cs.length - 1:=by
  unfold batchBad
  split
  · simp
  rename_i h
  push Not at h
  obtain ⟨c,hc,hf⟩:=h
  let q:=stack (restore x)
  have he : ∃ z∈cs.map (fun c => sdef 22 c q),z≠0 :=
    ⟨sdef 22 c q,List.mem_map_of_mem hc,mt (holds_iff_sdef 22 c q).mpr hf⟩
  have hb:=Ring.card_polyEvalF_zero_le _ he
  rw [List.length_map] at hb
  refine (card_le_card ?_).trans hb
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← sdef_batch]
  exact (holds_iff_sdef 22 _ _).mp (mem_filter.mp hz).2
theorem batch_count (cs:List StackClaim6) (hc:cs.length=6)
    (S:Finset Message) (hs:S.card≤940) :
    (S.biUnion (batchBad cs)).card≤940 * 5:=by
  have hb:=card_biUnion_le_card_mul S (batchBad cs) (cs.length-1)
    (fun x _ => batchBad_count cs x)
  rw [hc] at hb
  exact hb.trans (Nat.mul_le_mul_right 5 hs)
theorem batch_sound {cs:List StackClaim6} {S:Finset Message} {x:Message} {z:E2}
    (hz:z∉S.biUnion (batchBad cs)) (hx:x∈S)
    (he:front (restore x) (weights (Ring.batch z cs))=(Ring.batch z cs).2) :
    ∀ c∈cs,c.Holds 22 (stack (restore x)):=by
  by_contra hn
  apply hz
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  unfold batchBad
  rw [ite_eq_right hn]
  exact mem_filter.mpr ⟨mem_univ _,(holds _ _).mpr he⟩
theorem stack_transfer {R:Outer} (hr:Valid R) {Y:Partial}
    (hy : ∀ j v,Y j=some v→admissible v)
    (S:Finset Message) (hs : ∀ x∈S,211977≤(ProjectedCode.support (encode R) x Y).card)
    (cs:List StackClaim6) (hc:cs.length=6) :
    (S.biUnion (batchBad cs)).card≤940*5 ∧
    ∀ z∉S.biUnion (batchBad cs),∀ y:E2,
      let b:=Ring.batch z cs
      let w:=weights b
      (S.biUnion (bad w b.2 y)).card≤940 ∧
      ∀ η∉S.biUnion (bad w b.2 y),∀ x∈S,
        claim x (mixed w η)=target b.2 y η →
        from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
        (∀ c∈cs,c.Holds 22 (stack (restore x))):=by
  refine ⟨batch_count cs hc S (outer_bound hr S hs),?_⟩
  intro z hz y
  have ht:=outer_transfer hr hy S hs (weights (Ring.batch z cs)) (Ring.batch z cs).2 y
  refine ⟨ht.1,?_⟩
  intro η hη x hx he
  have h:=ht.2 η hη x hx he
  exact ⟨h.1,h.2.1,batch_sound hz hx h.2.2.1⟩
end
end Lvm6.ProjectedPack
