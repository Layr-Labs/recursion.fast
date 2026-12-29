import LvmQAsmHarBase
import LvmQBusBase
import LvmQAcc
section
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1
-- adapted from LvmQSigParts.ok_bind' (WP-12)
theorem adv_e_le (p:Ptr) (δ:List Seg):p.e≤(p.adv δ).e:=by
  simp only [Ptr.adv]; exact Nat.le_add_right _ _
theorem kc_val_one {M:Mem} {n:Nat} (h:M.k n=1):(kc n).val M=1:=by
  show FE.ofK (M.k n)=1; rw [h]; rfl
end Lvm.QAcc
end
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM
variable {M:Mem}
theorem sumE_eq (l:List FE):sumE l=l.sum:=by
  rw [sumE,foldl_add_id,zero_add]
def tablePointC (evc:List (List Cell × List Cell)):List Cell :=
  evc.foldl (fun r e => if r.length < e.1.length then e.1 else r) []
end Lvm.QAcc
