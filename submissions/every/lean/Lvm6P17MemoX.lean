import Lvm6P17Memo
import Lvm6XFront6Run

-- l59 derives the replay sources directly from P17. Downstream proofs use the same equality.
set_option autoImplicit false

namespace Lvm6

noncomputable def srcsP17 : List X.Src :=
  X.srcsOp (V.capOfL P17.levs) (V.occL P17.levs) (fun i => (P17.levs.getD i default).t) []
      (V.widths (sched6 P17)) (hdrLen P17) 1 (opsOf P17.levs (sched6 P17))

theorem srcsOp_P17 :
    X.srcsOp (V.capOfL P17.levs) (V.occL P17.levs) (fun i => (P17.levs.getD i default).t) []
      (V.widths (sched6 P17)) (hdrLen P17) 1 (opsOf P17.levs (sched6 P17)) = srcsP17 := rfl

end Lvm6
