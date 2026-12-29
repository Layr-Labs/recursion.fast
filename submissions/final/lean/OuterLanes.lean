import ProjectedPack
import PackedBridge
namespace ProjectedOuterRecovery.Lanes
open Finset Lvm6.ProjectedCode
open Quad.Tasks.Inner.Physical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev Base:=LeanVM.Parameters.K
abbrev Small := ↥Lvm6.ProjectedPack.H
abbrev Iso:=Small ≃+* H
def whole:Base ≃+* K:=Lvm.FK.ringEquivBF64.symm.trans SuffixCheckBridge.base
def convert:Iso where
  toFun u:=⟨whole u.val,by
    change (whole u.val)^(2^32)=whole u.val
    rw [← map_pow]
    exact congrArg whole ((show u.val^(2^32)=u.val by
      simpa only [Lvm6.ProjectedPack.frob,iterateFrobenius_def] using
        Lvm6.ProjectedPack.mem_H.mp u.property))⟩
  invFun u:=⟨whole.symm u.val,by
    apply Lvm6.ProjectedPack.mem_H.mpr
    rw [Lvm6.ProjectedPack.frob,iterateFrobenius_def,← map_pow]
    exact congrArg whole.symm u.property⟩
  left_inv _:=Subtype.ext (whole.symm_apply_apply _)
  right_inv _:=Subtype.ext (whole.apply_symm_apply _)
  map_mul' _ _:=Subtype.ext (map_mul whole _ _)
  map_add' _ _:=Subtype.ext (map_add whole _ _)
abbrev PR:=Rows H (2^22) 65536
abbrev front:=Lvm6.ProjectedPack.Outer
def rebase (r:PR):front:=fun j =>
  { toFun:=fun x => convert.symm (r j (fun i => convert (x i)))
    map_add':=by
      intro x y
      have eq:(fun i => convert ((x+y) i)) =
          (fun i => convert (x i)) + (fun i => convert (y i)):=by
        funext i
        exact map_add _ _ _
      rw [eq,map_add,map_add]
    map_smul':=by
      intro c x
      have eq:(fun i => convert ((c • x) i))=convert c • (fun i => convert (x i)):=by
        funext i
        exact map_mul _ _ _
      rw [eq,map_smul,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]
      rfl }
theorem rebase_apply (r:PR) (j:Fin (2^22)) (x:Fin 65536→Small) :
    convert (rebase r j x)=r j (fun i => convert (x i)) :=
  convert.apply_symm_apply _
theorem valid {r:PR} (hr:Scalar r 211977 940 84121) :
    Lvm6.ProjectedPack.Valid (rebase r):=by
  let t:=fun (x:Fin 65536→Small) i => convert (x i)
  have hinj:Function.Injective t :=
    fun _ _ h => funext fun i => convert.injective (congrFun h i)
  constructor
  · intro x hx
    have h0:t x≠0:=by
      intro h
      apply hx
      apply hinj
      rw [h]
      exact funext fun i => (map_zero convert).symm
    refine le_trans (card_le_card ?_) (hr.zeros _ h0)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(rebase_apply r j x).symm.trans
      ((congrArg convert (mem_filter.mp hj).2).trans (map_zero convert))⟩
  · intro y S hc hs
    apply hr.list (fun j => convert (y j)) (S.image t) (by rw [card_image_of_injective _ hinj,hc])
    intro v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    refine (hs x hx).trans (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(rebase_apply r j x).symm.trans
      (congrArg convert (mem_filter.mp hj).2)⟩
end
end ProjectedOuterRecovery.Lanes
