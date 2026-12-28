import ProjectedReadResource
import LvmXDecCost

namespace Multiproof.TruncatedMerkle

open Lvm.X

theorem hasOut_readLook (mode : Bool) (bX pL : Nat) : hasOut (readLook mode bX pL) = false := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, hasOut]

theorem hasOut_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) :
    hasOut (walkPath bX pL mode D) = false := by
  induction D generalizing mode with
  | zero => rfl
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, hasOut, hasOut_readLook, ih]

theorem hasOut_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    hasOut (projectedReadIR bX pL capW wB nPos D z occ) = false := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, hasOut, hasOut_walkPath, hasOut_readLook]

end Multiproof.TruncatedMerkle
