import Lvm6FDSpec
namespace Lvm6.FD
open RecursionFast Lvm.X Lvm.Nb
                        def tbA (B:ℕ):ℕ:=B
                          def sA (B:ℕ):ℕ:=B + 4096
                          def yA (B ℓ:ℕ):ℕ:=B + 4096 + 2 ^ ℓ
                           def gA (B ℓ:ℕ):ℕ:=B + 4096 + 2 * 2 ^ ℓ
                                                   def outA (B ℓ:ℕ):ℕ:=B + 4096 + 3 * 2 ^ ℓ
                         def tA (B ℓ:ℕ):ℕ:=B + 4096 + 4 * 2 ^ ℓ
                           def iA (B ℓ:ℕ):ℕ:=B + 4096 + 6 * 2 ^ ℓ
                            def xA (B ℓ:ℕ):ℕ:=B + 4096 + 7 * 2 ^ ℓ
                            def wA (B ℓ:ℕ):ℕ:=B + 4096 + 9 * 2 ^ ℓ
                              def fdEnd (B ℓ:ℕ):ℕ:=B + 4096 + 11 * 2 ^ ℓ
              def zI:ℕ:=190
                def zA:ℕ:=191
                def zB:ℕ:=192
                def zC:ℕ:=193
                def zT:ℕ:=194
              def zU:ℕ:=195
              def zV:ℕ:=196
              def zW:ℕ:=197
             def zS0:ℕ:=198
             def zS1:ℕ:=199
                       def zP:ℕ:=200
                           def zC1:ℕ:=201
                         def zN1:ℕ:=202
                           def zC2:ℕ:=203
                         def zN2:ℕ:=204
                   def zK:ℕ:=205
                def zD:ℕ:=206
                def zE:ℕ:=207
def leafBody:XIR :=
  .seq (.store zA zI) (.seq (.blk [.op .xor zT zI cOne,.op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne,.op .add zA zA cOne,.op .add zA zA cOne])))
def leavesIR (ℓ B:ℕ):XIR :=
  .seq (.blk [.const zI 0,.const zA (toWord (tA B ℓ)),.const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)
def dummyBody (ℓ B:ℕ):XIR :=
  .seq (.load zI zC) (.seq (.blk [.op .add zA zI zI,.const zD (toWord (tA B ℓ)),.op .add zA zA zD,
    .op .add zB zA cOne]) (.seq (.store zA cOne) (.seq (.store zB cOne) (.blk [.op .add zC zC cOne]))))
def dummiesIR (ℓ m B:ℕ):XIR :=
  .seq (.blk [.const zC (toWord (sA B)),.const zN1 (toWord m)]) (.loopK zC1 zN1 (toWord m) (dummyBody ℓ B))
def copyBody (c:ℕ):XIR :=
  .seq (.load zU zA) (.seq (.store zC zU) (.seq (.load zU zB) (.seq (.store zE zU)
    (.seq (.blk [.const zV 0,.const zD (toWord c),.op .add zT zC zD]) (.seq (.store zT zV)
      (.seq (.blk [.op .add zT zE zD]) (.seq (.store zT zV)
        (.blk [.op .add zA zA cOne,.op .add zB zB cOne,.op .add zC zC cOne,.op .add zE zE cOne]))))))))
def prodBody:XIR :=
  .seq (.load zU zC) (.seq (.load zV zE) (.seq (mulK zW zU zV) (.seq (.store zA zW)
    (.blk [.op .add zA zA cOne,.op .add zC zC cOne,.op .add zE zE cOne]))))
def parentBody (N ℓ B h:ℕ):XIR :=
  .seq (.blk [.op .or zA zP zP,.const zD (toWord (2 ^ (h + 1))),.op .add zB zP zD,
      .const zC (toWord (xA B ℓ)),.const zE (toWord (wA B ℓ)),.const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ))]) (.seq (bflyNIR N (h + 1) (tbA B))
    (.seq (fwdNIR N (h + 2) (tbA B)) (.seq (.blk [.const rA0 (toWord (wA B ℓ))])
    (.seq (bflyNIR N (h + 1) (tbA B)) (.seq (fwdNIR N (h + 2) (tbA B))
    (.seq (.blk [.op .or zA zP zP,.const zC (toWord (xA B ℓ)),.const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))),.op .add zP zP zD]))))))))))
def tLevelIR (N ℓ B h:ℕ):XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)),.const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBody N ℓ B h))
def treeIR (N ℓ B:ℕ):ℕ→XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIR N ℓ B h) (tLevelIR N ℓ B h)
def invBody:XIR :=
  .seq (.load zU zA) (.seq (invK zW zU) (.seq (.store zB zW)
    (.blk [.op .add zA zA cOne,.op .add zB zB cOne])))
def invsIR (ℓ B:ℕ):XIR :=
  .seq (.blk [.const zA (toWord (tA B ℓ + 2 ^ ℓ)),.const zB (toWord (iA B ℓ)),.const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) invBody)
def lamIR (N ℓ m B:ℕ):XIR :=
  .seq (wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIR N ℓ B ℓ) (invsIR ℓ B))))
def zeroBodyG:XIR := .seq (.store zA zV) (.blk [.op .add zA zA cOne])
def zeroGIR (ℓ B:ℕ):XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)),.const zV 0,.const zN1 (toWord (2 ^ (ℓ + 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ + 1))) zeroBodyG)
def synBody (ℓ B:ℕ):XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)),.op .add zA zD zI,
    .const zD (toWord (tA B ℓ)),.op .add zB zD zI,.const zD (toWord (gA B ℓ)),.op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq (mulK zU zW zI)
        (.blk [.op .xor zS1 zS1 zU,.op .add zC zC cOne]))))))))
def synIR (ℓ m B:ℕ):XIR :=
  .seq (.blk [.const zC (toWord (sA B)),.const zS0 0,.const zS1 0,.const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))
def corrIR (ℓ B:ℕ):XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq (mulK zU zS1 zW)
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)),.op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)),.op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])
def cosBody:XIR :=
  .seq (.store zA zV) (.seq (.load zU zB) (.seq (.load zW zC) (.seq (mulK zE zU zW) (.seq (.store zB zE)
    (.blk [.op .add zA zA cOne,.op .add zB zB cOne,.op .add zC zC cOne])))))
def cosIR (ℓ B:ℕ):XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)),.const zB (toWord (outA B ℓ)),.const zC (toWord (iA B ℓ)),
      .const zV 0,.const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) cosBody)
def laneIR (N ℓ m B:ℕ):XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B)) (.seq (fwdNIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (bflyNIR N (ℓ + 1) (tbA B)))))))))
def fd1IR (N ℓ m B:ℕ):XIR := .seq (lamIR N ℓ m B) (laneIR N ℓ m B)
def LamOk (N ℓ B:ℕ) (S:List ℕ) (M:Mem):Prop :=
  (∀ v < N,∀ i < N,rdK M (tbA B + N * v + i)=(wRow ptK N v).getD i 0) ∧
  (∀ i < S.length,rd M (sA B + i)=toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1),rdK M (tA B ℓ + i)=lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ,rdK M (iA B ℓ + j)=(lam N S ℓ (2 ^ ℓ + j))⁻¹)
end Lvm6.FD
