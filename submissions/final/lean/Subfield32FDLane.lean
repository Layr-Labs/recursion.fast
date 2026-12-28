import PackedBundle0131
import Subfield32NTT
import Lvm6FDCost
import Lvm6FDSemLam

section BroadPackedBundle0144
section ScopeSubfield32FDIR

set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
def leafBody : XIR :=
  .seq (copyPoint zU zI) (.seq (.store zA zU) (.seq (.blk [.op .xor zT zU cOne, .op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne]))))

def leavesIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)

/-- Rolled `parentBodyS` loop counter (unused in NTT `< 187` and `Lvm6.FD` `190..207`, strictly `< 208`). -/
def zC3 : ℕ := 188
/-- Rolled `parentBodyS` loop count (`= 2`, strictly `< 208`). -/
def zN3 : ℕ := 189

/-- Inverse NTT for tree level `h`: `Block-16` for `h ≥ 5`, tight unblocked for `h < 5`. -/
def parentBfly (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.bfly16NIR N (h + 1) tb else NTT.bflyTightNIR N (h + 1) tb

/-- Forward NTT for tree level `h`: `Block-16` for `h ≥ 5`, tight unblocked for `h < 5`. -/
def parentFwd (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.fwd16NIR N (h + 2) tb else NTT.fwdTightNIR N (h + 2) tb

/-- One child-extension iteration inside rolled `parentBodyS`: extend row at `rA0`, then point `rA0` to `wA`. -/
def parentExtStep (N ℓ B h : ℕ) : XIR :=
  .seq (parentBfly N h (tbA B)) (.seq (parentFwd N h (tbA B)) (.blk [.const rA0 (toWord (wA B ℓ))]))

/-- **Rolled parent body**: 2-iteration loop over `(bfly; fwd)` for children `X` and `W`, halving `treeIR` size. -/
def parentBodyS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ)), .const zN3 (toWord 2)])
    (.seq (.loopK zC3 zN3 (toWord 2) (parentExtStep N ℓ B h))
    (.seq (.blk [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))

/-- Rolled tree level `h`: its `2^(ℓ − h − 1)` parents. -/
def tLevelIRS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBodyS N ℓ B h))

/-- Rolled tree levels `0 … h − 1`. -/
def treeIRS (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIRS N ℓ B h) (tLevelIRS N ℓ B h)

def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (NTT.wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIRS N ℓ B ℓ) (invsIR ℓ B))))

def synBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)), .op .add zA zD zI,
    .const zD (toWord (tA B ℓ)), .op .add zB zD zI, .const zD (toWord (gA B ℓ)), .op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq mulPoint
        (.blk [.op .xor zS1 zS1 zU, .op .add zC zC cOne]))))))))

def synIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zS0 0, .const zS1 0, .const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))

def corrIR (ℓ B : ℕ) : XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq mulIndex
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)), .op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])

def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B)) (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (NTT.bfly2NIR N (ℓ + 1) (tbA B)))))))))

end Lvm6.Subfield32.FD

end ScopeSubfield32FDIR

end BroadPackedBundle0144

section BroadSubfield32FDLam
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
end Lvm6.Subfield32.FD
end BroadSubfield32FDLam

section BroadSubfield32FDLane
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
end Lvm6.Subfield32.FD
end BroadSubfield32FDLane
