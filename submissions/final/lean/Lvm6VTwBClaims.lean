-- Computable twins of Step-16 `1-SP` typed stack claims (`M_K = 20` / `M_32 = 21`, `Pure4` + `Leaf4`,
-- `liftTowerF` on `regionTotalF`, and Direct-Frobenius `wFrobWtBF` on `21` vars for `23` `W` bit planes).
import Lvm6VTwBTy
import Lvm6FormatInner4Ary
import PackedBundle0204
import PackedBundle0266

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT)
open Lvm6.Tower32 (liftTowerF liftTowerF_dec)
open Finset

/-- Computable `FE2` Direct-Frobenius weight of merged `W` (`23` bit planes at `127 * 2^14 + u`, `21` vars). -/
def wFrobWtBF (o : OutBF) (k : Fin 32) (X : List FE2) : FE2 :=
  (∑ b : Fin 32, Lvm6.Tower32.tau32FE2 b * Lvm6.Tower32.invFrobFE2 k.1 (PhB.wPlaneWt o.ry o.c0 o.c1 b.1)) *
    eqPtF (List.ofFn (fun i : Fin 14 => Lvm6.Tower32.invFrobFE2 k.1 (o.ry.getD i.1 0)) ++ bitsF 127 7) X

end Lvm6.V
