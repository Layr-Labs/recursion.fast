import CompactBVerify
import ShortFrontBMachine
import Lvm6XBHist
import Subfield32TwinVTwBW
set_option autoImplicit false
namespace Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (idxIR4TDyn projectedReadMIRMchgDyn)
open Lvm6.BipBridge (sepChainIdx)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Inner4Ary (planPure4_t7 planLeaf4_t8)
open Lvm6.Inner4Ary.Link4 (reassemble4)
open Lvm6.Inner4Ary.Out
open scoped NNReal ENNReal
theorem log_le_input (c : Digest) (π : Proof) (L : Log) : 5 * L.length ≤ (extractorInput c π L).length := by
  have := length_logEntries L
  rw [tape_eq]
  simp only [List.length_append, logWords, List.length_cons]
  omega
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]
def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC
def chainBCDyn : XIR := denseChainDyn nChB tabBC sd6
def readPBCDyn (i : Nat) : XIR :=
  projectedReadMIRMchgDyn i (ansB + 4 * sepChainIdx i) bXB pLSlot
    (denseBase + capFrontWord i) (wBB i) (2 ^ htB i) (htB i) 0 (occB i)
def readsIRBCDyn : XIR :=
  .seq (readPBCDyn 0) (.seq (readPBCDyn 1) (readPBCDyn 2))
def bodyIRBCDyn : XIR :=
  .seq resetDenseB (.seq chainBCDyn readsIRBCDyn)
def frontAllBCDyn : XIR :=
  .seq dynPLIR (.seq (idxIR4TDyn bXB pLSlot) (.seq recoverPrefixB (.seq dynPLIR bodyIRBCDyn)))
def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)
def fillTabBC : List (Bool × Nat × Nat) := fillTabB.map mapFillEnt
def fillIRBC : XIR := cpsIR fillTabBC
def leafStmtIRConst (hW : Nat) (nVal : Word) : XIR :=
  .seq (readAt 212 hW) (.seq (readAt 213 (hW + 1)) (.seq (readAt 214 (hW + 2))
    (.seq (readAt 215 (hW + 3)) (.seq (.blk [.const 216 nVal]) (.seq (.blk kcInitPs)
      (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))))))))
def nodeOutIRBC : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 10 4)
  (.seq (leafStmtIRConst 6 (toWord 131072))
  (.seq (XB.unpackIR XB.tBA tB6)
  (.seq (child4OutIR pure4OutSpec tB6 XB.sBInner4)
  (.seq (XB.unpackIR XB.tBB tB6)
        (child4OutIR leaf4OutSpec tB6 XB.sBInner4))))))
def decBOfC (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRBC)
def hdrKey6BC (π : Proof) : Digest :=
  Vector.ofFn fun i => π.data.getD (72 + i.val) 0
end Lvm6.CompactB
