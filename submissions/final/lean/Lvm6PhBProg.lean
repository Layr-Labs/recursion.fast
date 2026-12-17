-- Shape B header public words (`1-SP`: Copy 0 = `Pure4` with 44-var `accIn`, Copy 1 = `Leaf4` with `leafStmtF x.h x.n`).
import Lvm6PhBClaims

set_option autoImplicit false

namespace Lvm6.PhB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6)
open Lvm6.Inner4Ary.Ty2 (pwCopy0 pwCopy1)

/-- Convert an `E2` scalar to its two `FK` words `(re, im)`. -/
def e2WordsFK (z : E2) : List FK := [FK.ofBF64 z.re, FK.ofBF64 z.im]

/-- 90 `FK` words of a 44-var `Φ_both` accumulator `(acc.1, acc.2)`. -/
def accWordsOf44 (acc : List E2 × E2) : List FK :=
  ((List.range 44).flatMap fun i ↦ e2WordsFK (acc.1.getD i 0)) ++ e2WordsFK acc.2

/-- Copy 0 (`Pure4`) public words: `PUB[1] = 1`, `PUB[7..10] = x.c'`, `PUB[11..14] = x.vk`, `PUB[15..104] = x.accIn`. -/
def pwAOf (Ti0 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy0 true x.c' x.vk (accWordsOf44 x.accIn) (Lvm6.QD.pubBase Ti0)

/-- Copy 1 (`Leaf4`) public words: `PUB[1] = 1`, `PUB[7..10] = leafStmtF x.h x.n`, `PUB[11..14] = x.vk`. -/
def pwBOf (Ti1 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy1 (leafStmtF x.h x.n.toNat) x.vk (Lvm6.QD.pubBase Ti1)

end Lvm6.PhB
