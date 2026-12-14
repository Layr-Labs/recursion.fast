import Subfield32MachineOps
import Subfield32NTT
import Subfield32FDCorrect
import Lvm6FDSemLam
import Lvm6FDSemLane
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

def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (NTT.wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIR N ℓ B ℓ) (invsIR ℓ B))))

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
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR16 N ℓ (tbA B)) (.seq (fwdNIR16 N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (bflyNIR16 N (ℓ + 1) (tbA B)))))))))

def LamOk (N ℓ B : ℕ) (S : List ℕ) (M : Mem) : Prop :=
  (∀ v < N, ∀ i < N, rdK M (tbA B + N * v + i) = (wRow point N v).getD i 0) ∧
  (∀ i < S.length, rd M (sA B + i) = toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1), rdK M (tA B ℓ + i) = lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ, rdK M (iA B ℓ + j) = (lam N S ℓ (2 ^ ℓ + j))⁻¹)

end Lvm6.Subfield32.FD
