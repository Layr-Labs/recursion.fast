import OuterLanes
namespace ProjectedOuterRecovery.Lanes
open Finset Lvm6.ProjectedCode Quad.Tasks.Inner.Physical
open Lvm6.ProjectedPack
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
def message (x:Message):Fin 47→Fin 65536→Quad.Tasks.Inner.Physical.H :=
  fun l a => convert (to47 x a l)
def observed (Y:Partial):Fin 47→Fin (2^22)→Quad.Tasks.Inner.Physical.H :=
  fun l j => convert (compress ((Y j).getD 0) l)
def unpack (m:Fin 47→Fin 65536→Quad.Tasks.Inner.Physical.H) :=
  from47 (fun a l => convert.symm (m l a))
def hits (r:PR) (Y:Partial) (x:Message) :=
  support (encode (rebase r)) x Y
theorem align {r:PR} (hr:Scalar r 211977 940 84121)
    (Y:Partial) (hy : ∀ j v,Y j=some v→admissible v)
    (x:Message) (hx:211977≤(hits r Y x).card) :
    unpack (message x)=x ∧
    ∀ j∈hits r Y x,∀ l,observed Y l j=r j (message x l):=by
  obtain ⟨hm,_,hc⟩:=recover (valid hr) hy hx
  refine ⟨?_,?_⟩
  · simp only [unpack,message,RingEquiv.symm_apply_apply]
    exact hm
  intro j hj l
  have h:Y j=some (encode (rebase r) x j):=(mem_filter.mp hj).2.symm
  rw [observed,h,hc,Option.getD_some,compress_expand]
  exact rebase_apply r j _
def centers (r:PR) (Y:Partial):=univ.filter fun x:Message =>
  211977≤(hits r Y x).card
def groups (r:PR) (Y:Partial):=(centers r Y).image (hits r Y)
theorem count {r:PR} (hr:Scalar r 211977 940 84121) (Y:Partial) :
    (groups r Y).card≤940:=by
  refine card_image_le.trans (outer_bound (valid hr) (Y:=Y) _ ?_)
  exact fun _ h => (mem_filter.mp h).2
theorem members {r:PR} {Y:Partial} {x:Message}
    (hx:211977≤(hits r Y x).card):hits r Y x∈groups r Y :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
end
end ProjectedOuterRecovery.Lanes
