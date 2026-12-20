-- New for lvm6 (Strike 2B): shared `fE2Samples`, `coreD`, `spD` used by `Lvm6KMultiTw` and `Lvm6VTwR`.
import Lvm6VTwH

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- Fast `e2Samples g n`. -/
def fE2Samples (g : ℕ) : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fE2Sample g) fun x => VF.bind (fE2Samples g n) fun xs => VF.pure (x :: xs)

theorem tw_e2Samples (g : ℕ) : ∀ n, TwinF (List.map FE2.toE2) (e2Samples g n) (fE2Samples g n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => e2Samples g n >>= fun xs => pure (x :: xs)) (tw_e2Sample g) fun x =>
      tw_bind (tw_e2Samples g n) fun xs => tw_pure rfl

/-- The decoding of the multi-segment sponge core's value. -/
def coreD (r : HeadOutF × EndOutF) : Lvm6.K.HeadOut × Lvm6.K.EndOut := (r.1.dec, r.2.dec)

/-- The decoding of the multi-segment sponge caller's value. -/
def spD (r : List FE2 × List FE2 × (HeadOutF × EndOutF)) : Lvm6.K.SpOut :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreD r.2.2)

end Lvm6.V
