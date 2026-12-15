import Lvm6P17MemoS
import Lvm6QP17Memo
import Lvm6QP17
import Lvm6QFormat
import Lvm6AsmProg

-- l59 derives the operation table directly from P17. Downstream proofs use the same equality.
set_option autoImplicit false

namespace Lvm6

open Q

noncomputable def opsP17 : List Op :=
  opsOf P17.levs (sched6 P17)

theorem opsOf_P17 : opsOf P17.levs (sched6 P17) = opsP17 := rfl

end Lvm6
