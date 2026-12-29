import Lvm6KStmt
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
def TreeShapeOK (sh:Lvm6.Shape):Prop :=
  sh.κ=sh.logN + 1∧sh.layers=24∧sh.prodLen=47∧sh.treeTape=true∧sh.posRounds=11
instance (sh:Lvm6.Shape):Decidable (TreeShapeOK sh):=by
  unfold TreeShapeOK; infer_instance
def treeProgS6 (sh:Lvm6.Shape) (x:Lvm6.Hdr):VerifierProgram Lvm6.TreeOut :=
  if TreeShapeOK sh then
    if sh.M=sh.logN + 5∧4≤sh.logN∧sh.logN≤25 then
      treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
    else VerifierProgram.fail
  else VerifierProgram.fail
end Lvm6.K
