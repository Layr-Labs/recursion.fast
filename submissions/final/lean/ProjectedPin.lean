import ProjectedPackFront
import FourCheckpointProjection
import Lvm6WhirCommit
import Lvm6VBRing
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset KBB
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
abbrev Point:=Fin 22→E2
abbrev Points:=Point × Point
def probe (u:Point) (y:E2):StackClaim6 :=
  (fun pt => eqPt (List.ofFn u) pt,y)
def evalAt (x:Message) (u:Point):E2 :=
  Whir.evalS (fun pt => eqPt (List.ofFn u) pt) (stack (restore x))
theorem probe_holds (x:Message) (u:Point) (y:E2) :
    (probe u y).Holds 22 (stack (restore x))↔evalAt x u=y:=Iff.rfl
theorem tab_injective:Function.Injective fun x:Message => Whir.tabQ (stack (restore x)):=by
  intro x y h
  have hs:restore x=restore y:=by
    funext s r
    let b:=(LeanVM.Protocol.Whir.bitsEquiv 22).symm (flat (s,r))
    have he:LeanVM.Protocol.Whir.bitsToNat b=(flat (s,r)).val:=by
      rw [← LeanVM.Protocol.Whir.bitsEquiv_val]
      simp [b]
    have ht:=(algebraMap K E2).injective (congrFun h b)
    change stack (restore x) (LeanVM.Protocol.Whir.bitsToNat b) =
      stack (restore y) (LeanVM.Protocol.Whir.bitsToNat b) at ht
    rw [he,stack_at,stack_at] at ht
    exact ht
  simpa only [pack_restore] using congrArg pack hs
def roots (x y:Message):=univ.filter fun u:Point => evalAt x u=evalAt y u
theorem root_bound {x y:Message} (h:x≠y) :
    (roots x y).card≤22 * Fintype.card E2 ^ 21:=by
  simp only [roots,evalAt,Whir.evalS_eq_mle]
  exact Whir.card_mle_eq_le (k:=21) (tab_injective.ne h)
def collide (s:Finset Message):Finset Points :=
  univ.filter fun u:Points => ∃ x∈s,∃ y∈s,x≠y ∧
    evalAt x u.1=evalAt y u.1∧evalAt x u.2=evalAt y u.2
theorem collide_two (s:Finset Message) (hs:s.card=2) :
    (collide s).card≤(22 * Fintype.card E2 ^ 21)^2:=by
  obtain ⟨x,y,hne,rfl⟩:=card_eq_two.mp hs
  have hsub:collide {x,y} ⊆ roots x y ×ˢ roots x y:=by
    intro u hu
    obtain ⟨a,ha,b,hb,hab,e₁,e₂⟩:=(mem_filter.mp hu).2
    simp only [mem_insert,mem_singleton] at ha hb
    simp only [mem_product,roots,mem_filter,mem_univ,true_and]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨e₁,e₂⟩
    · exact ⟨e₁.symm,e₂.symm⟩
    · exact absurd rfl hab
  refine (card_le_card hsub).trans ?_
  rw [card_product,sq (22 * _)]
  exact Nat.mul_le_mul (root_bound hne) (root_bound hne)
theorem pin_count {S:Finset Message} (hs:S.card≤940) :
    (collide S).card≤Nat.choose 940 2 * (22 * Fintype.card E2 ^ 21)^2:=by
  have hsub:collide S ⊆ (S.powersetCard 2).biUnion collide:=by
    intro u hu
    obtain ⟨x,hx,y,hy,hne,e₁,e₂⟩:=(mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨{x,y},mem_powersetCard.mpr ⟨?_,card_pair hne⟩,
      mem_filter.mpr ⟨mem_univ _,x,by simp,y,by simp,hne,e₁,e₂⟩⟩
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ collide _ (fun s h =>
    collide_two s (mem_powersetCard.mp h).2)).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hs)
def pinned (S:Finset Message) (u:Points) (y:E2 × E2) :=
  S.filter fun x => evalAt x u.1=y.1∧evalAt x u.2=y.2
theorem pin_unique {S:Finset Message} {u:Points} (h:u∉collide S) (y:E2 × E2) :
    (pinned S u y).card≤1:=by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨hx,hx₁,hx₂⟩:=mem_filter.mp hx
  obtain ⟨hz,hz₁,hz₂⟩:=mem_filter.mp hz
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_univ _,x,hx,z,hz,hn,
    hx₁.trans hz₁.symm,hx₂.trans hz₂.symm⟩)
def six (u:Points) (y:E2 × E2) (o:Four.PhaseOutput):List StackClaim6 :=
  probe u.1 y.1 :: probe u.2 y.2 :: o.1 :: o.2
theorem six_order (u:Points) (y:E2 × E2) (o:Four.PhaseOutput) (z:E2) :
    Ring.batch z (six u y o) =
      ProgB.claimOfBH o.1 (probe u.1 y.1 :: probe u.2 y.2 :: o.2) z:=rfl
theorem six_length (u:Points) (y:E2 × E2)
    (Ti:Ty.TInst6) (p:Four.FrontOut) (c:StackClaim6) :
    (six u y (c,Four.afterFrob Ti p)).length=6:=rfl
theorem six_true {S:Finset Message} {x:Message} (hx:x∈S)
    {u:Points} {y:E2 × E2} {o:Four.PhaseOutput}
    (h : ∀ c∈six u y o,c.Holds 22 (stack (restore x))) :
    x∈pinned S u y∧Four.phaseHolds o (stack (restore x)):=by
  simp only [six,List.forall_mem_cons] at h
  exact ⟨mem_filter.mpr ⟨hx,h.1,h.2.1⟩,h.2.2⟩
theorem pin_transfer {R:Outer} (hr:Valid R) {Y:Partial}
    (hy : ∀ j v,Y j=some v→admissible v)
    (S:Finset Message) (hs : ∀ x∈S,211977≤(ProjectedCode.support (encode R) x Y).card) :
    (collide S).card≤Nat.choose 940 2 * (22 * Fintype.card E2 ^ 21)^2 ∧
    ∀ u∉collide S,∀ y:E2 × E2,(pinned S u y).card≤1 ∧
    ∀ o:Four.PhaseOutput,o.2.length=3 →
      let cs:=six u y o
      (S.biUnion (batchBad cs)).card≤940*5 ∧
      ∀ z∉S.biUnion (batchBad cs),∀ t:E2,
        let b:=ProgB.claimOfBH o.1 (probe u.1 y.1 :: probe u.2 y.2 :: o.2) z
        let w:=weights b
        (S.biUnion (bad w b.2 t)).card≤940 ∧
        ∀ η∉S.biUnion (bad w b.2 t),∀ x∈S,
          claim x (mixed w η)=target b.2 t η →
          from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
          x∈pinned S u y∧Four.phaseHolds o (stack (restore x)):=by
  refine ⟨pin_count (outer_bound hr S hs),?_⟩
  intro u hu y
  refine ⟨pin_unique hu y,?_⟩
  intro o ho
  have ht:=stack_transfer hr hy S hs (six u y o) (by simp [six,ho])
  refine ⟨ht.1,?_⟩
  intro z hz t
  have hb:=ht.2 z hz t
  refine ⟨hb.1,?_⟩
  intro η hη x hx he
  have hf:=hb.2 η hη x hx he
  exact ⟨hf.1,hf.2.1,six_true hx hf.2.2⟩
end
end Lvm6.ProjectedPack
