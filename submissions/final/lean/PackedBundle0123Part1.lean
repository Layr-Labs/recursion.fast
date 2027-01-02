import LvmXOut
import PackedBundle0131
import BipartiteIndex
import BipartitePotential
section
section ScopeProjectedReadMem
set_option autoImplicit false
set_option maxRecDepth 1200
namespace Multiproof.TruncatedMerkle
open RecursionFast Lvm.X
def crLd4M : XIR :=
  .seq (.load rQ0 crTA) (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ1 crTA)
    (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ2 crTA)
      (.seq (.blk [.op .add crTA crTA cOne]) (.load rQ3 crTA))))))
section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL
end PosG
end Multiproof.TruncatedMerkle
end ScopeProjectedReadMem
end
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace Lvm.Bip
open RecursionFast Lvm.X Multiproof.TruncatedMerkle Lvm6.X
open Lvm.FS Lvm.FS.Scheme
open Lvm6.Params17BS (mchgBytes)
theorem cr_child_words_ge64 {pL : ℕ} {c : Digest} {π : Proof} {L : Log} (hD : RdDom pL c π L)
    {k : ℕ} (hk : k < L.length) (h64 : 64 ≤ L[k].1.size) {b : ℕ} (hb : b ≤ 1) :
    [(crTape c π L).getD (posE4 pL L k + 1 + 4 * b) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 1) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 2) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 3) 0] =
      packBytes (if b = 0 then xWin L[k].1 0 else xWin L[k].1 32).toList := by
  have e : (if b = 0 then xWin L[k].1 0 else xWin L[k].1 32) = xWin L[k].1 (8 * (4 * b)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> rfl
  rw [e, cr_pk_digest_eq4]
  have w : ∀ m < 4, (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + m) 0 =
      (packBytes (xWin L[k].1 (8 * (4 * b))).toList).getD m 0 := fun m hm => by
    rw [cr_win_getD L[k].1 (a := 4 * b) (by omega) hm,
      ← cr_tp_q hD hk (j := 4 * b + m) (by omega)]
    congr 1; omega
  rw [← w 0 (by decide), ← w 1 (by decide), ← w 2 (by decide), ← w 3 (by decide)]
  simp only [Nat.add_zero]
def trimRegisterMchg (bw : ℕ) : XIR :=
  if bw = 23 then .blk [.const crK (BitVec.ofNat 64 0x00FFFFFFFFFFFFFF), .op .and rQ2 rQ2 crK, .const rQ3 0]
  else if bw ≤ 24 then .blk [.const rQ3 0]
  else if 32 ≤ bw then .blk []
  else .blk [.const crK (toWord (8 * (32 - bw))), .op .shr rQ3 rQ3 crK, .op .shl rQ3 rQ3 crK]
def hdr5BaseConst (tag : UInt8) (tree d : ℕ) : ℕ :=
  tag.toNat + 256 * (tree * 2 ^ 29 + 2 ^ d)
def setHdrNodePs (tree d H : ℕ) : List Prim :=
  [.const crK (toWord (H - d)), .op .shr rHdr crP crK,
   .const crK 8, .op .shl rHdr rHdr crK,
   .const crK (toWord (hdr5BaseConst (hdr5InternalTag tree d) tree d)), .op .add rHdr rHdr crK]
def setHdrLeafPs (tree H : ℕ) : List Prim :=
  [.const crK 8, .op .shl rHdr crP crK,
   .const crK (toWord (hdr5BaseConst (hdr5LeafTag tree) tree H)), .op .add rHdr rHdr crK]
def readNodeMchgDyn (tree d H bX pLAddr : ℕ) : XIR :=
  .ite crOk (.seq (.blk (setHdrNodePs tree d H))
    (.seq (lookMchgDyn 0 bX pLAddr)
      (.ite rFd (.seq (crGet bX) (.seq (.blk crChildPs) (.seq crLd4 (trimRegisterMchg (mchgBytes tree (d + 1))))))
        (.blk [.const crOk 0])))) (.blk [])
def readLeafMchgDyn (tree H bX pLAddr : ℕ) : XIR :=
  .seq (.blk [.const crQe 0])
    (.ite crOk (.seq (.blk (setHdrLeafPs tree H))
      (.seq (lookMchgDyn (mchgSortTag false tree) bX pLAddr)
        (.ite rFd (.seq (crGet bX) (.blk [.op .or crQe crQn crQn])) (.blk []))))
      (.blk []))
def walkPathMchgDyn (tree H bX pLAddr : ℕ) : ℕ → XIR
  | 0 => .blk []
  | n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeMchgDyn tree (H - (n + 1)) H bX pLAddr) (walkPathMchgDyn tree H bX pLAddr n))
def findSepIR (sepAddr bX pLAddr : ℕ) : XIR :=
  .seq (.blk [.const crTA (toWord sepAddr)])
    (.seq crLd4M (.seq (lookSepDyn bX pLAddr) (.blk [.op .or crSep rX rX])))
def projectedPosMchgDyn (tree H bX pLAddr capW z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW H)) crLd4M)
    (.seq (.blk [.const crOk 1])
      (.seq (walkPathMchgDyn tree H bX pLAddr H)
        (.seq (readLeafMchgDyn tree H bX pLAddr)
          (.seq (crCopyG z occ) (.blk [.op .add crP crP cOne])))))
def projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) : XIR :=
  .seq (findSepIR sepAddr bX pLAddr)
    (.seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
      (.loopK crCp crNp (toWord nPos) (projectedPosMchgDyn tree H bX pLAddr capW z occ)))
end Lvm.Bip
end
