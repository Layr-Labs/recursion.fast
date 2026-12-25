import SmallCapsExtractLayout
import SmallCapsChildOut
import SmallCapsFallback
import SmallCapsDense
import Lvm6XFrontIn
import ShortFrontDenseShape

set_option autoImplicit false
set_option maxRecDepth 22000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (denseChain denseBase rDensePos rDenseTmp rDenseAux)

def relocatedSource (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true,denseBase+localOffset (8*(e.2.1-5))/8,e.2.2)

def layeredFillTab : List (Bool × Nat × Nat) := fillTab.map relocatedSource

def layeredFill : XIR := cpsIR layeredFillTab

def compactCapBase (i : Nat) : Nat :=
  let j := localOffset (8*(capW6 i-5))/8
  5+(frontSlots.getD j (0,0)).1/8

def capsKept (i : Nat) : Bool :=
  let j := localOffset (8*(capW6 i-5))/8
  (List.range (4 * 2 ^ lv6 i)).all fun k =>
    let f := frontSlots.getD (j+k) (0,0)
    f.2 == 8 && f.1 == 8*(compactCapBase i-5+k)

/-- A cap's word check from one comparison of the slots' `j`-suffix prefix with the expected compact slots (one walk
of the slot list instead of one per word). -/
theorem kfix_caps_of_take (L : List (Nat × Nat)) (j n b : Nat)
    (h : ((L.drop j).take n == (List.range n).map fun k => (8 * (b - 5 + k), 8)) = true) :
    ((List.range n).all fun k =>
      let f := L.getD (j + k) (0, 0)
      f.2 == 8 && f.1 == 8 * (b - 5 + k)) = true := by
  rw [beq_iff_eq] at h
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  have e : L.getD (j + k) (0, 0) = (8 * (b - 5 + k), 8) := by
    have := congrArg (fun l => l.getD k (0, 0)) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hk', List.getElem?_drop] using this
  simp only [e]
  simp

theorem caps_kept : (List.range 3).all capsKept = true := by
  have h : (List.range 3).all (fun i => (frontSlots.drop (localOffset (8 * (capW6 i - 5)) / 8)).take (4 * 2 ^ lv6 i) ==
      (List.range (4 * 2 ^ lv6 i)).map fun k => (8 * (compactCapBase i - 5 + k), 8)) = true := by
    decide +kernel
  rw [List.all_eq_true] at h ⊢
  intro i hi
  exact kfix_caps_of_take frontSlots _ _ _ (h i hi)

def layeredReads (pos : Nat) (cap : Nat → Nat) : XIR :=
  .seq (read6IR 0 bX6 pos (cap 0) (wB6 0))
    (.seq (read6IR 1 bX6 pos (cap 1) (wB6 1)) (read6IR 2 bX6 pos (cap 2) (wB6 2)))

def resetDense : XIR :=
  .blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]

def layeredFront (pos : Nat) (recover : XIR) (caps : Nat → Nat) : XIR :=
  .seq (idxIR4 bX6 pos)
    (.seq recover (.seq resetDense (.seq (denseChain pos (nCh6 P17) chainTable sd6) (layeredReads pos caps))))

def compactFront : XIR := layeredFront (posL packedBytes) recoverPacked compactCapBase

def fallbackFront : XIR := layeredFront (posL answerFallbackBytes) recoverFallback capW6

def layeredNodeOut : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq emitLeftChild (rightOutIR nD treeColB6 treeStride6 sLB6))))

def layeredOut : XIR :=
  .seq (readAt rB6 6) (.ite rB6 layeredNodeOut (leafOutIR nD treeColB6 treeStride6))

def layeredDec (desc : XIR) : XIR :=
  .seq (.ite rIsSz compactFront fallbackFront) (.seq layeredFill (.seq desc layeredOut))

def checkFallbackSize : XIR :=
  .blk [.const rK (toWord answerFallbackBytes), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK]

/-- The header starts with the same bytes in both encodings. A separate
size test selects their input tape offsets before the shared descent. -/
def layeredIR (desc : XIR) : XIR :=
  .seq (parseIR packedBytes) (.ite rIsK
    (.seq checkFallbackSize (.ite rB0 (layeredDec desc) (.blk [])))
    wIR)

def layeredExt (desc : XIR) : XProg := toProg mem6 mpwX (layeredIR desc)

def layeredE (desc : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then Eden mem6 mpwX (layeredIR desc) c π L else RecursionFast.WitnessSending.decode π

end Multiproof.SmallCaps
