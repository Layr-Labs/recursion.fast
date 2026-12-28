import StackSpec
import ParentSponge
import SharedGrid

namespace Packed674.Shared
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Packed674.Unified.Terminal Packed674.Compact.Matrix
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
attribute [local irreducible] liveCache liveLay program liveOk checkedData baseEntries blocks physical

def HiddenEnd.wire (p : HiddenEnd) : Wire.Result := ⟨⟨p.ry,p.bits⟩,1,p.full⟩

namespace PrivateGrid

def acc (z : Nat → K) : List E2 × E2 :=
  ((List.range 44).map (fun i => pairAt z (accStart+2*i)),pairAt z (accStart+88))

theorem point_eq (z : Nat → K) :
    blocks.toList.flatMap (pointOf z) = (acc z).1 := by
  let indices := fun (p : Nat × Nat) => (List.range p.2).map (p.1 + ·)
  have rearrange (ds : List Block) : ds.flatMap (pointOf z) =
      (((ds.map Block.offset).zip (ds.map Block.width)).flatMap indices).map
        (fun i => pairAt z (accStart+2*i)) := by
    induction ds with
    | nil => rfl
    | cons b ds ih => simp only [List.flatMap_cons,List.map_cons,List.zip_cons_cons,
        List.map_append,ih,indices,List.map_map,pointOf,Function.comp_def]
  rw [rearrange,physical_layout.1,physical_layout.2.1]
  rfl

def phi (x : Hdr) := Lvm6.Inner4Ary.Ty2.phiBothE (iBdep x).Ti0.Q (iBdep x).Ti0.lay
  (iBdep x).Ti1.Q (iBdep x).Ti1.lay

def good (x : Hdr) (s : Stack) :=
  let z := Placement.view s (publicWords x)
  PhB.AccOkBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay (acc z) ∧
  parentSponge s ∧ Ty.WiringRelE program liveLay
    (Packed674.Compact.Matrix.restore Packed674.Compact.columns (z ∘ redirect))

def start (valid : liveOk = true) (check : checkedData.1 = true) (x : Hdr) (s : Stack)
    (stmt : RecursionFast.Digest) :
    Spec (hiddenJoined (augment baseEntries physical))
      (fun _ => ¬ (good x s ∧ stmt = Lvm.KSponge.stDigest (Placement.st s 2501)))
      (fun p _ => KBB.SpongeShapeB 12 p.sp ∧ p.ry.length = 21 ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        ¬ (p.wire.valid (publicWords x) s ∧ KBB.SpongeClaimsB 12 25 (parentColumn s) (Placement.output s) p.sp ∧
          opened p (Placement.view s (publicWords x)) (phi x)
            (acc (Placement.view s (publicWords x))).2 ∧
          stmt = Lvm.KSponge.stDigest (Placement.st s 2501)))
      Params17BS.εIB_enn 0 0 := by
  let z := Placement.view s (publicWords x)
  refine (stackSpec (C := fun _ => (Set.univ : Set Unit)) (fun _ => z) (fun _ => phi x)
    (fun _ => (acc z).2) (fun _ => both_linear _ _ _ _) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => stmt = Lvm.KSponge.stDigest (Placement.st s 2501)) valid check (fun _ => parentColumn s) (fun _ => Placement.output s)).mono
    ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hp _ _ h
    exact hp ⟨⟨by rw [point_eq] at h; exact h.2.2.2.1,⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2.2⟩
  · intro p _ hp
    obtain ⟨hs,hr,hg,hp,hw,hy,hd⟩ := hp
    refine ⟨hs,hr,hg,hp,hw,hy,fun t => hd () (Set.mem_univ _) ⟨t.2.1,?_,t.2.2.1,t.2.2.2⟩⟩
    unfold Ty.mleYE
    rw [hr]
    change p.full = Placement.atPoint (2^21) p.ry (Placement.view s (publicWords x))
    simpa only [Wire.Result.valid,HiddenEnd.wire,one_mul] using t.1

end PrivateGrid
end
end Packed674.Shared
