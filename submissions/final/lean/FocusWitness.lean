import FocusFinish
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

open Lvm6.FocusWire Lvm6.FocusWire.Frozen
open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)
open Classical
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)
open FocusTail
noncomputable def forestExt (K : KCertMchg S modeX R) :=
  ExBip S modeX (fun c x h => match modeX x with
    | .tag228 => K.K0.ext c x h
    | .mchg => K.extM c x h)

theorem finish (K : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    (hTag0 : ∀ x, ValidStmt S x → modeX x = .tag228 → CommitsTagOK0 S (S.P x))
    (L : Log) (c : Digest) (π : Proof) (hfb : ¬ FullBad L) {pin : Pins}
    (size : L.length ≤ logCap) (good : ¬failed (pathLabel (rootsAt S modeX)) pin L)
    (small : forestW modeX K L < 1)
    (acc : (VBip S modeX c π).runLog L = some true) :
    ∃ w, forestExt modeX K c π L = some w ∧ R c w := by
  obtain ⟨x,h,pre,valid,ext,hist⟩ := final_good_mchg modeX K hNoFS hProg hTag0 L c π hfb size good small acc
  unfold forestExt
  refine ⟨_,ext _,?_⟩
  rcases hist with ⟨tag,reach,accept,nb,bnd,nd⟩|⟨tag,rep,eq,post⟩
  · rw [tag]
    exact K.K0.extract ((Bool.and_eq_true _ _).mp pre).1 reach accept nb bnd nd
  · rw [tag]
    exact K.extractM pre valid tag eq post

#print axioms finish
end Lvm.Bip
