import G3RReplay
import G3RTreeBridge
import G3PTree
import Lvm6TyFollows
import Lvm6TyNoCommit

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm6.V.T24N

open RecursionFast Lvm LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Verifier
open Lvm6.Ty Lvm6.V.T24

theorem typedPhase24_follows (sh : Shape) (hsub : sh.subT = subT17)
    (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    Follows (typedPhase24 sh Ti pw acc) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)) := by
  unfold typedPhase24
  split
  · rw [hsub, ← List.append_nil (opsOf sh.levs (subT17.typed ++ subT17.bus))]
    exact Follows.bind' (typedProgE_follows Ti L6 pw acc sh.levs) fun _ ↦ rfl
  · trivial

theorem spongePhase24_follows (sh : Shape) :
    Follows (spongePhase24 sh) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhase24
  split_ifs with hs
  · rw [hs.2, SP.spongePart_P18, opsOf_append, ← List.append_nil (opsOf sh.levs (QK.linkItems 13))]
    exact Follows.bind' (QK.spCaller6_follows sh.levs 13 (by norm_num)) fun _ ↦
      Follows.bind' (QK.ksLink_follows sh.levs 13 10 (SP.contRowsP Node.T24.placement24)) fun _ ↦ rfl
  · trivial

theorem openOps24_eq : opsOf P17T24.levs P17T24.openPart = opsOf P17.levs P17.openPart := by
  decide +kernel

theorem leafBytes24 : (P17T24.levs.getD 0 default).lb = 144 := by
  decide +kernel

theorem prog6_sched24 (inst : Inst24) (vk : Digest) (x : List UInt8) :
    Follows (prog6 (phases24 inst) P17T24 vk x) (opsOf P17T24.levs (sched6T24 P17T24)) := by
  have htree : R9T24.treeItems24 (P17T24.logN + 1) = treePartT24 P17T24 := by decide +kernel
  have hr sl st := Follows.bind' (o₁ := []) (o₂ := opsOf P17T24.levs P17T24.ringPart)
    (follows_require (sl.length + st.length ≤ P17T24.J₀)) fun _ ↦ ringPhase24_follows P17T24 sl st
  simp only [sched6T24, opsOf_append, List.append_assoc]
  rw [← List.append_assoc (opsOf P17T24.levs P17T24.subT.typed) (opsOf P17T24.levs P17T24.subT.bus),
    ← opsOf_append P17T24.levs P17T24.subT.typed P17T24.subT.bus]
  exact Follows.bind' (commit6_follows P17T24) fun c0 ↦
    Follows.bind' (treeProgS24_follows P17T24 _ htree) fun t ↦
    Follows.bind' (spongePhase24_follows P17T24) fun s ↦
    Follows.bind' (typedPhase24_follows P17T24 rfl _ _ _) fun ty ↦
    Follows.bind' (hr [t.slices, s.slices] (stackedOf c0 t s ty)) fun cl ↦ by
      rw [openOps24_eq]
      exact Whir.whirP_follows cl

theorem prog6_noGrind24 (inst : Inst24) (vk : Digest) (x : List UInt8) :
    (prog6 (phases24 inst) P17T24 vk x).NoGrind :=
  (prog6_sched24 inst vk x).noGrind

theorem spongePhase24_noCommit (sh : Shape) : Stmt.noCommit (spongePhase24 sh) := by
  have h : (spongePhase24 sh).NoCommit := by
    unfold spongePhase24 SP.spongeBodyP
    split
    · refine K.nc_bind' (K.nc_spCaller6 13) fun _ ↦ K.nc_bind' ?_ fun _ ↦ K.nc_ret _
      unfold Lvm.E2V.ksLinkProgE2
      exact K.nc_bind' (K.nc_e2Samples _ _) fun _ ↦ K.nc_bind' (K.nc_sumcheckE2 _ _ _ _) fun _ ↦
        K.nc_bind' (K.nc_e2Reads _) fun _ ↦ K.nc_bind' (K.nc_require _) fun _ ↦ K.nc_ret _
    · trivial
  exact fun _ _ hr ↦ h.reach_commits hr

theorem typedPhase24_noCommit (sh : Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    Stmt.noCommit (typedPhase24 sh Ti pw acc) := by
  have h : (typedPhase24 sh Ti pw acc).NoCommit := by
    unfold typedPhase24
    split
    · exact K.nc_bind' (nc_typedProgE Ti L6 pw acc) fun _ ↦ K.nc_ret _
    · trivial
  exact fun _ _ hr ↦ h.reach_commits hr

theorem ringPhase24_noCommit (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ringPhase24 sh sl st) :=
  QK.nc_of_follows (ringPhase24_follows sh sl st) fun ht w hm ↦ by
    rw [ringOps] at hm
    simp at hm

end Lvm6.V.T24N

namespace Lvm6.Node.T24

open R9T24 Lvm.Loop.Build Lvm.Har Lvm6.QK

theorem nodeTreeClaimsHar24 (gate : Cell) :
    Har gate
      (treeG24 .idRC false 17 (List.range 24) 18 aTree24 gate >>= fun t ↦ pure t.toClaims)
      (treeProg24 18) (layItems (treePartT24 P17T24) aTree24) TreeClaimsRep24 := by
  have hi : treeItems24 18 = treePartT24 P17T24 := by decide +kernel
  rw [← hi]
  exact treeClaimsHar24 .idRC (by decide) false 18 (by decide) aTree24 gate

end Lvm6.Node.T24
