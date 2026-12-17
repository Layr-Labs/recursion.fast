import DenseChainFromState
import Lvm6XFillG
import ShortFrontReadValue
import SmallCapsDense

/-!
# The seed block of a compact proof's chain scan

A compact proof carries the chain state after position `ckChain` as four words behind its stored
words. `sdCk` copies them from the tape to the scan's header cells `H[0 … 3]`.

The scan's model (`denseChainK_exact`) runs its seed block on the virtual tape too, where these
tape words are overlaid by the dense region. So the block is compared, on the physical tape, with
its tape-free twin `cpsConst` (the same statements with each tape word as a constant), and the twin
is the seed block of the model: `cpsConst_eq`, `seedOKK_ckConst`, `denseSeed_ckConst`,
`denseChainK_seed_eq`, `boundsOk_denseChainK_seed`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseChainK noTape rDensePos rDenseTmp rDenseAux)

/-! ## Tape copies with the tape words as constants -/

/-- `cp1IR` of a tape source, with the tape word `w` as a constant. -/
def cp1Const (w : Word) (e : Bool × Nat × Nat) : XIR :=
  .seq (.blk [.const rAd4 (toWord e.2.1)]) (.seq (.blk [.const rKd w])
    (.seq (.blk [.const rAd4 (toWord e.2.2)]) (.store rAd4 rKd)))

/-- `cpsIR` of tape sources, with the words of the tape `I` as constants. -/
def cpsConst (I : Array Word) : List (Bool × Nat × Nat) → XIR
  | [] => .blk []
  | e :: es => .seq (cp1Const (I.getD e.2.1 0) e) (cpsConst I es)

theorem cp1Const_eq (I : Array Word) (s : St) (hs : regs ≤ s.M.size) (e : Bool × Nat × Nat)
    (tape : e.1 = false) (h64 : e.2.1 < 2^64) :
    semXIR I (cp1IR e) s = semXIR I (cp1Const (I.getD e.2.1 0) e) s := by
  rcases e with ⟨b, src, dst⟩
  simp only at tape h64
  subst tape
  have a1 : rd (semXIR I (XIR.blk [.const rAd4 (toWord src)]) s).M rAd4 = toWord src := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [regs, rAd4] at hs ⊢; omega)]
  have step : semXIR I (.input rKd rAd4) (semXIR I (XIR.blk [.const rAd4 (toWord src)]) s) =
      semXIR I (.blk [.const rKd (I.getD src 0)]) (semXIR I (XIR.blk [.const rAd4 (toWord src)]) s) := by
    change St.mk ((semXIR I (XIR.blk [.const rAd4 (toWord src)]) s).M.setIfInBounds rKd
        (I.getD (rd (semXIR I (XIR.blk [.const rAd4 (toWord src)]) s).M rAd4).toNat 0)) _ =
      St.mk ((semXIR I (XIR.blk [.const rAd4 (toWord src)]) s).M.setIfInBounds rKd (I.getD src 0)) _
    rw [a1, toNat_toWord h64]
  simp only [cp1IR, cp1Const, semXIR_seq, Bool.false_eq_true, if_false]
  rw [step]

/-- **On the tape whose words it holds, the twin runs as the copies.** -/
theorem cpsConst_eq (I : Array Word) : ∀ (tab : List (Bool × Nat × Nat)) (s : St), regs ≤ s.M.size →
    (∀ e ∈ tab, e.1 = false ∧ e.2.1 < 2^64) → semXIR I (cpsIR tab) s = semXIR I (cpsConst I tab) s
  | [], _, _, _ => rfl
  | e :: es, s, hs, h => by
    rw [cpsIR, cpsConst, semXIR_seq, semXIR_seq,
      cp1Const_eq I s hs e (h e (List.mem_cons_self ..)).1 (h e (List.mem_cons_self ..)).2]
    exact cpsConst_eq I es _ (by rw [size_sem]; exact hs) (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem noTape_cpsConst (I : Array Word) : ∀ tab, noTape (cpsConst I tab)
  | [] => trivial
  | _ :: es => ⟨⟨trivial, trivial, trivial, trivial⟩, noTape_cpsConst I es⟩

theorem wf_cpsConst (I : Array Word) : ∀ tab, WF (cpsConst I tab)
  | [] => by simp [cpsConst, WF]
  | _ :: es => ⟨by simp +decide [cp1Const, WF, Prim.dst, rAd4, rKd], wf_cpsConst I es⟩

theorem noLoopT_cpsConst (I : Array Word) : ∀ tab, NoLoopT (cpsConst I tab)
  | [] => trivial
  | _ :: es => ⟨by simp [cp1Const, NoLoopT], noLoopT_cpsConst I es⟩

/-- The copies write the two scratch registers and the store's scratch only. -/
theorem not_writes_cpsIR {r : Nat} (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :
    ∀ tab, ¬ Writes (cpsIR tab) r
  | [] => by simp [cpsIR, Writes]
  | e :: es => by
    rcases e with ⟨b, src, dst⟩
    have rest := not_writes_cpsIR h1 h2 h3 es
    cases b <;> simp [cpsIR, cp1IR, Writes, Prim.dst, h2, h3, h1.symm, rest]

theorem not_writes_cpsConst (I : Array Word) {r : Nat} (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :
    ∀ tab, ¬ Writes (cpsConst I tab) r
  | [] => by simp [cpsConst, Writes]
  | _ :: es => by
    have rest := not_writes_cpsConst I h1 h2 h3 es
    simp [cpsConst, cp1Const, Writes, Prim.dst, h3, h1.symm, h2.symm, rest]

/-! ## The seed block -/

/-- The checkpoint's four tape words (proof byte `8k` is in tape word `5 + k`) and the header
cells of the chain scan. -/
def ckCopies : List (Bool × Nat × Nat) :=
  [(false, 5 + ckByte/8, hB), (false, 5 + ckByte/8 + 1, hB + 1), (false, 5 + ckByte/8 + 2, hB + 2),
    (false, 5 + ckByte/8 + 3, hB + 3)]

/-- **The seed block of a compact proof's chain scan**: `H[m] :=` tape word `5 + ckByte/8 + m`,
`m < 4`. -/
def sdCk : XIR := cpsIR ckCopies

theorem ckCopies_tape : ∀ e ∈ ckCopies, e.1 = false ∧ e.2.1 < 2^64 := by decide

theorem wf_sdCk : WF sdCk := wf_cpsIR _

theorem noLoopT_sdCk : NoLoopT sdCk := noLoopT_cpsIR _

theorem hasOut_sdCk : hasOut sdCk = false := hasOut_cpsIR _

theorem outs_sdCk (t : Nat) : outs sdCk t = 0 := outs_cpsIR t _

theorem cost_sdCk (t : Nat) : cost sdCk t ≤ 88 := cost_cpsIR t ckCopies

theorem sizeIR_sdCk : sizeIR sdCk ≤ 88 := sizeIR_cpsIR ckCopies

/-- **The twin of the seed block writes the state the tape `I` holds at the checkpoint**, on every
tape `J`. -/
theorem seedOKK_ckConst (I J : Array Word) (st : Digest)
    (words : ∀ m < 4, I.getD (5 + ckByte/8 + m) 0 = (packBytes st.toList).getD m 0) :
    SeedOKK (cpsConst I ckCopies) J st := by
  refine ⟨wf_cpsConst I _, not_writes_cpsConst I (by decide) (by decide) (by decide) _,
    fun s inv size => ?_⟩
  have same : semXIR J (cpsConst I ckCopies) s = semXIR I (cpsIR ckCopies) s := by
    rw [cpsConst_eq I ckCopies s inv.1 ckCopies_tape]
    exact congrFun (ShortFrontAligned.sem_other_tape J I _ (noTape_cpsConst I _)) s
  rw [same]
  obtain ⟨reads, keep, -, -, -⟩ := cpsIR_sem I hB (hB+4) ckCopies s inv
    (by unfold hB chEnd at *; omega) (by decide) (by decide)
  refine ⟨fun m hm => ?_, ?_, fun y hy out => keep y hy ?_⟩
  · have hit := reads (false, 5 + ckByte/8 + m, hB + m) (by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp [ckCopies])
    rw [hit]
    exact words m hm
  · exact frame I (cpsIR ckCopies) s (wf_cpsIR _) inv rCn5 (by decide)
      (not_writes_cpsIR (by decide) (by decide) (by decide) _)
  · simp only [ckCopies, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The twin is a seed block of the dense scan. -/
theorem denseSeed_ckConst (I physical virtual : Array Word) (st : Digest)
    (words : ∀ m < 4, I.getD (5 + ckByte/8 + m) 0 = (packBytes st.toList).getD m 0) :
    ShortFrontAligned.DenseSeed physical virtual (cpsConst I ckCopies) :=
  .of_seedOKK (seedOKK_ckConst I virtual st words) (noTape_cpsConst I _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)

/-- **The scan with the seed block is the scan with its twin**, on the tape the twin is taken
from. -/
theorem denseChainK_seed_eq (I : Array Word) (s : St) (hs : regs ≤ s.M.size) (pL N : Nat)
    (tab : List Word) (P0 tl off : Nat) :
    semXIR I (denseChainK pL N tab sdCk P0 tl off) s =
      semXIR I (denseChainK pL N tab (cpsConst I ckCopies) P0 tl off) s := by
  simp only [denseChainK, sdCk, semXIR_seq]
  rw [cpsConst_eq I ckCopies _ (by simp only [size_sem]; exact hs) ckCopies_tape]

/-- The loop bounds of the scan with the seed block, from those of the scan with its twin. -/
theorem boundsOk_denseChainK_seed (I : Array Word) (t : Nat) (s : St) (hs : regs ≤ s.M.size)
    (pL N : Nat) (tab : List Word) (P0 tl off : Nat)
    (h : BoundsOk I t (denseChainK pL N tab (cpsConst I ckCopies) P0 tl off) s) :
    BoundsOk I t (denseChainK pL N tab sdCk P0 tl off) s := by
  have pre : semXIR I (.seq (ShortFrontAligned.denseCnt pL)
        (.seq (storesIR chB tab) (.seq sdCk (.blk (startPsK pL P0 tl off))))) s =
      semXIR I (.seq (ShortFrontAligned.denseCnt pL)
        (.seq (storesIR chB tab) (.seq (cpsConst I ckCopies) (.blk (startPsK pL P0 tl off))))) s := by
    simp only [sdCk, semXIR_seq]
    rw [cpsConst_eq I ckCopies _ (by simp only [size_sem]; exact hs) ckCopies_tape]
  obtain ⟨⟨count, table, -, -⟩, loop⟩ := h
  refine ⟨⟨count, table, ShortFrontAligned.boundsOkK_of_noLoopT noLoopT_sdCk _, trivial⟩, ?_⟩
  rw [pre]
  exact loop

/-! ## The checkpoint on the tape -/

theorem wordDigest_toList (b : ByteArray) (h : b.size = 32) : (wordDigest b).toList = b.data.toList := by
  apply List.ext_getElem
  · rw [Vector.length_toList, Array.length_toList, ByteArray.size_data, h]
  · intro i h1 h2
    have hi : i < b.size := by rw [h]; simpa using h1
    simp [wordDigest, ByteArray.get!, hi]

/-- **The checkpoint's four tape words** are the packed words of `ckOf`. -/
theorem ck_tape (c : Digest) (p : Proof) (L : Log) (size : p.size = packedBytes) :
    ∀ m < 4, (extractorInput c p L).toArray.getD (5 + ckByte/8 + m) 0 =
      (packBytes (ckOf p).toList).getD m 0 := by
  intro m hm
  have hp : p.size = 145824 := size
  have cut : (p.extract ckByte (ckByte + 32)).size = 32 := by
    rw [ByteArray.size_extract, hp]
    decide
  have bytes : (ckOf p).toList = (p.data.toList.drop ckByte).take 32 := by
    rw [ckOf, wordDigest_toList _ cut, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  have idx : ckByte/8 + m < (p.size + 7)/8 := by
    change 62648/8 + m < (p.size + 7)/8
    omega
  have len : (packBytes (ckOf p).toList).length = 4 := by
    rw [packBytes_length, Vector.length_toList]
  have phys := ShortFrontAligned.physical_word_bits c p L (ckByte/8 + m) idx
  rw [Nat.add_assoc, phys, List.getD_eq_getElem _ _ (by rw [len]; exact hm)]
  have off : 8 * (ckByte/8 + m) = ckByte + 8*m := by
    change 8*(62648/8 + m) = 62648 + 8*m
    omega
  simp only [packBytes, List.getElem_map, List.getElem_range, ShortFrontAligned.eight, bytes, off]
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

end Multiproof.SmallCaps
