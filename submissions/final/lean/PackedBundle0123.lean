import PackedBundle0098
import Lvm6LeafTree
import Lvm6LeafBlock
import LvmXOut
import PackedBundle0048
import PackedBundle0043
import ProjectedTapeWords
import LvmXOutSeg

section ScopeLvm6XLeaf
-- lvm6 X2 (BLUEPRINT v3 §2.3, §3 step 3; FORMAT6 v2 §2.2, §6.2): the tree inversion. From the decoded tree
-- block (slots 0–7 of the `2^19` heap rows) rebuild the leaf data `xs` (leaf rows' slots 0–3), prove it is the
-- witness under the tree relation (T1's `tree_sound`), and output `Wit.leaf xs` (`2 + 4n` words).

/-!
# The tree inversion and the leaf witness

The extractor holds the decoded tree block as a table `q : Cols` of words, `q s r` the word of slot `s` at heap
row `r` (BLUEPRINT §2.2: slots 0–7 are the tree inputs, 4 raw words each; rows `0 … 2n − 1`, low bit first, row
`1` the root, leaf rows `n + i`).

* **`xs6 n q`**: the leaf data, block `i` the digest of the four words `q 0 (n + i) … q 3 (n + i)` (`digW`: their
  32 little-endian bytes, the contract's digest-as-four-words); **`witWords_xs6`**: the leaf witness's output
  words are `0, n` and those words in order (`leafWords`).
* **`ColTreeOk n q h`**: the relation (W), (R) of BLUEPRINT §2.3 on the columns, with every row's output digest
  the Keccak-f of its input lanes (`outD6`, (G)); **`colTree_sound`**: at `n = 2^k` it gives
  `dataRoot (xs6 n q) = h` (T1's `tree_sound` and `leafItem_block`, `dataNode_block`).
* **`leafOutIR n colB S`**: the program that outputs `witWords (.leaf xs)` from slot `m`'s words at
  `colB + m·S + r`; **`leafOutIR_sem`**, **`cost_leafOutIR`** (`22 + 28 n` steps on every tape: `7,340,054` at
  `n = 2^18`), `outs_leafOutIR` (`2 + 4n`).
-/

namespace Lvm6.X

open RecursionFast RecursionFast.Keccak Lvm.X

/-! ## The leaf data -/

/-- The decoded tree block: `q s r` is slot `s`'s word at heap row `r`. -/
abbrev Cols := ℕ → ℕ → Word

/-- Block `i`'s four words: slots `0 … 3` of leaf row `n + i`. -/
def blkW (n : ℕ) (q : Cols) (i : ℕ) : List Word := [q 0 (n + i), q 1 (n + i), q 2 (n + i), q 3 (n + i)]

/-- **The leaf data** of the decoded tree block: `n` blocks, block `i` the digest of `blkW n q i`. -/
def xs6 (n : ℕ) (q : Cols) : List Digest := (List.range n).map fun i => digW (blkW n q i)

/-- The output words of the leaf witness: `0`, `n`, then every block's four words. -/
def leafWords (n : ℕ) (q : Cols) : List Word :=
  toWord 0 :: toWord n :: (List.range n).flatMap (blkW n q)

/-- **The leaf witness's words** are `leafWords`. -/
theorem witWords_xs6 (n : ℕ) (q : Cols) : witWords (.leaf (xs6 n q)) = leafWords n q := by
  simp only [witWords, leafWords, xs6, List.length_map, List.length_range, List.flatMap_map]
  refine congrArg (fun l => toWord 0 :: toWord n :: l) ?_
  exact List.flatMap_congr fun i _ => packBytes_digW (by simp [blkW])

/-! ## Digests as four words (the bridge to T1's lanes) -/

/-- A machine word as a Keccak lane. -/
def u64 (w : Word) : UInt64 := UInt64.ofBitVec w

theorem byteOf_u64 (w : Word) {k : ℕ} (hk : k < 8) : byteOf (u64 w) k = (w.toNat / 256 ^ k).toUInt8 := by
  refine byte_ext fun r hr => ?_
  rw [byteOf_bit _ hk hr]
  simp only [u64, UInt64.toBitVec_ofBitVec, Nat.toUInt8]
  rw [show (UInt8.ofNat (w.toNat / 256 ^ k)).toBitVec = BitVec.ofNat 8 (w.toNat / 256 ^ k) from rfl,
    BitVec.getLsbD_ofNat, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [pow_mul]; norm_num,
    Nat.testBit_div_two_pow, BitVec.getLsbD, show r + 8 * k = 8 * k + r by ring]
  simp [hr]

/-- **Word `j` of the digest of four words is word `j`.** -/
theorem dLane_digW {ws : List Word} (hl : ws.length = 4) {j : ℕ} (hj : j < 4) :
    dLane (digW ws) j = u64 (ws.getD j 0) := by
  refine word_ext fun k hk => ?_
  rw [dLane, byteOf_blockLane _ _ hk, byteOf_u64 _ hk]
  have h32 : 8 * j + k < 32 := by omega
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, digW]
  rw [Vector.getElem?_ofFn, dif_pos h32, Option.getD_some, ← wordByte_eq_getD, wordByte,
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]

/-! ## The output program -/

/-- The value. -/ def rLV : ℕ := 240
/-- The row pointer (slot 0). -/ def rLP : ℕ := 241
/-- The address. -/ def rLA : ℕ := 242
/-- The column stride. -/ def rLS : ℕ := 243
/-- The block count. -/ def rLN : ℕ := 244
/-- The loop counter. -/ def rLC : ℕ := 245

/-- The next slot's word: `a += S`, output `M[a]`. -/
def lfStep : XIR := .seq (.blk [.op .add rLA rLA rLS]) (.seq (.load rLV rLA) (.out rLV))

/-- One block: the words of slots 0–3 at the row pointer, then `p += 1`. -/
def lfBody : XIR :=
  .seq (.blk [.op .or rLA rLP rLP]) (.seq (.load rLV rLA) (.seq (.out rLV)
    (.seq lfStep (.seq lfStep (.seq lfStep (.blk [.op .add rLP rLP cOne]))))))

/-- **The leaf witness's output**: `0`, `n`, then for `i < n` the words of slots 0–3 of row `n + i`, slot `m`'s
word at row `r` being `M[colB + m·S + r]`. -/
def leafOutIR (n colB S : ℕ) : XIR :=
  .seq (.blk [.const rLV 0]) (.seq (.out rLV) (.seq (.blk [.const rLV (toWord n)]) (.seq (.out rLV)
    (.seq (.blk [.const rLP (toWord (colB + n)), .const rLS (toWord S), .const rLN (toWord n)])
      (.loopK rLC rLN (toWord n) lfBody)))))

theorem wf_leafOutIR (n colB S : ℕ) : WF (leafOutIR n colB S) := by
  simp +decide [leafOutIR, lfBody, lfStep, WF, Writes, Prim.dst, rLV, rLP, rLA, rLS, rLN, rLC, regs, cTmp]

theorem noLoopT_leafOutIR (n colB S : ℕ) : NoLoopT (leafOutIR n colB S) := by
  simp [leafOutIR, lfBody, lfStep, NoLoopT]

theorem sizeIR_leafOutIR (n colB S : ℕ) : sizeIR (leafOutIR n colB S) = 50 := by
  simp [leafOutIR, lfBody, lfStep, sizeIR, blkSteps]

/-- **The exact cost**: `22 + 28 n` steps on every tape (`n < 2^64`). -/
theorem cost_leafOutIR (n colB S t : ℕ) (hn : n < 2 ^ 64) : cost (leafOutIR n colB S) t = 22 + 28 * n := by
  simp [leafOutIR, lfBody, lfStep, cost, blkSteps, toNat_toWord hn]
  ring

theorem outs_leafOutIR (n colB S t : ℕ) (hn : n < 2 ^ 64) : outs (leafOutIR n colB S) t = 2 + 4 * n := by
  simp only [leafOutIR, lfBody, lfStep, outs, toNat_toWord hn]
  omega

/-! ## Its semantics -/

section Sem

variable (I : Array Word)

/-- One block's run: the four words at `p, p + S, p + 2S, p + 3S` are output, `p` advances. -/
theorem lfBody_sem (s : St) (hM : Inv s.M) {p S : ℕ} (hp0 : regs ≤ p) (hP : rd s.M rLP = toWord p)
    (hS : rd s.M rLS = toWord S) (hp : p + 3 * S + 1 < 2 ^ 64) :
    (semXIR I lfBody s).o.toList =
      s.o.toList ++ [rd s.M p, rd s.M (p + S), rd s.M (p + 2 * S), rd s.M (p + 3 * S)] ∧
    rd (semXIR I lfBody s).M rLP = toWord (p + 1) ∧ rd (semXIR I lfBody s).M rLS = toWord S ∧
    (∀ x, regs ≤ x → rd (semXIR I lfBody s).M x = rd s.M x) ∧ Inv (semXIR I lfBody s).M := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs hp0
  have wf : WF lfBody := by simp +decide [lfBody, lfStep, WF, Prim.dst, rLV, rLP, rLA]
  refine ⟨?_, ?_, ?_, fun x hx => ?_, inv_sem I wf hM⟩
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push,
      List.append_assoc, List.cons_append, List.nil_append]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega) | (simp only [rLV, rLP, rLA, rLS]; omega))
      only [rd_set_self, rd_set_ne, hP, hS, XOp.eval, BitVec.or_self, add_toWord, toWord_add,
        toNat_toWord (show p < 2 ^ 64 by omega), toNat_toWord (show p + S < 2 ^ 64 by omega),
        toNat_toWord (show p + S + S < 2 ^ 64 by omega), toNat_toWord (show p + S + S + S < 2 ^ 64 by omega)]
    rw [show p + 2 * S = p + S + S by ring, show p + 3 * S = p + S + S + S by ring]
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega))
      only [rd_set_self, rd_set_ne, hP, h1, XOp.eval]
    exact toWord_add_one p
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega))
      only [rd_set_ne, hS]
  · simp only [regs] at hx
    simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [rLV, rLP, rLA, rLS]; omega)) only [rd_set_ne]

/-- **The leaf witness's output**: `leafOutIR n colB S` appends `witWords (.leaf (xs6 n q))` for the columns
`q m r = M[colB + m·S + r]` it reads; it writes registers only. -/
theorem leafOutIR_sem (s : St) (hM : Inv s.M) {n colB S : ℕ} (hcol : regs ≤ colB) (hS : colB + 2 * n + 3 * S < 2 ^ 64) :
    (semXIR I (leafOutIR n colB S) s).o.toList =
      s.o.toList ++ witWords (.leaf (xs6 n fun m r => rd s.M (colB + m * S + r))) ∧
    (∀ x, regs ≤ x → rd (semXIR I (leafOutIR n colB S) s).M x = rd s.M x) ∧
    Inv (semXIR I (leafOutIR n colB S) s).M := by
  rw [witWords_xs6]
  have hcol' : 256 ≤ colB := hcol
  have hs := hM.1
  simp only [regs] at hs
  have hn : n < 2 ^ 64 := by omega
  set pre : XIR := .seq (.blk [.const rLV 0]) (.seq (.out rLV) (.seq (.blk [.const rLV (toWord n)])
    (.seq (.out rLV) (.blk [.const rLP (toWord (colB + n)), .const rLS (toWord S), .const rLN (toWord n)]))))
    with hpre
  have e : semXIR I (leafOutIR n colB S) s = semXIR I (.loopK rLC rLN (toWord n) lfBody) (semXIR I pre s) := by
    simp only [leafOutIR, hpre, semXIR_seq]
  have wpre : WF pre := by simp +decide [hpre, WF, Prim.dst, rLV, rLP, rLS, rLN]
  have hM0 := inv_sem I wpre hM
  have hs0 := hM0.1
  simp only [regs] at hs0
  have o0 : (semXIR I pre s).o.toList = s.o.toList ++ [toWord 0, toWord n] := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push, List.append_assoc,
      List.cons_append, List.nil_append]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
      only [rd_set_self, rLV]
    rfl
  have r0 : rd (semXIR I pre s).M rLP = toWord (colB + n) ∧ rd (semXIR I pre s).M rLS = toWord S ∧
      rd (semXIR I pre s).M rLN = toWord n ∧ ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp only [regs] at hx
      simp (disch := first | decide | omega) only [rd_set_ne, rLV, rLP, rLS, rLN]
  obtain ⟨p0, s0', n0, k0⟩ := r0
  rw [e]
  generalize semXIR I pre s = s0 at hM0 hs0 o0 p0 s0' n0 k0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ rd s'.M rLP = toWord (colB + n + j) ∧
    rd s'.M rLS = toWord S ∧ (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    s'.o.toList = s.o.toList ++ [toWord 0, toWord n] ++ (List.range j).flatMap
      (blkW n fun m r => rd s.M (colB + m * S + r))
  have hE : ∀ i, i ≠ rLC → i ≠ cTmp → rd (entryK rLC rLN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK rLC rLN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), ?_, ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), p0, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), s0']
    · simp only [regs] at hx
      rw [hE _ (by simp only [rLC]; omega) (by simp only [cTmp]; omega), k0 x (by simp only [regs]; omega)]
    · rw [o0]; simp
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS rLC (semXIR I lfBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := lfBody_sem I s' i1 (p := colB + n + j) (S := S) (by simp only [regs]; omega) i2 i3 (by omega)
    have hd : ∀ y, y ≠ rLC → rd (decS rLC (semXIR I lfBody s')).M y = rd (semXIR I lfBody s').M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    have hx : ∀ y, regs ≤ y → y ≠ rLC := fun y hy => by simp only [regs, rLC] at *; omega
    refine ⟨inv_decS b5 (by decide), ?_, ?_, fun x hx' => ?_, ?_⟩
    · rw [hd _ (by decide), b2, Nat.add_assoc]
    · rw [hd _ (by decide), b3]
    · rw [hd _ (hx x hx'), b4 x hx', i4 x hx']
    · rw [show (decS rLC (semXIR I lfBody s')).o = (semXIR I lfBody s').o from rfl]
      have hr : ∀ a, colB ≤ a → rd s'.M a = rd s.M a := fun a ha => i4 a (by simp only [regs]; omega)
      have hb : [rd s'.M (colB + n + j), rd s'.M (colB + n + j + S), rd s'.M (colB + n + j + 2 * S),
          rd s'.M (colB + n + j + 3 * S)] = blkW n (fun m r => rd s.M (colB + m * S + r)) j := by
        have e : ∀ x y : ℕ, x = y → rd s.M x = rd s.M y := fun _ _ h => h ▸ rfl
        rw [hr _ (by omega), hr _ (by omega), hr _ (by omega), hr _ (by omega)]
        simp only [blkW, List.cons.injEq, and_true]
        exact ⟨e _ _ (by ring), e _ _ (by ring), e _ _ (by ring), e _ _ (by ring)⟩
      rw [b1, i5, hb, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [List.append_assoc]
  have hfin := loopK_run I lfBody P s0 hM0 (c := rLC) (n := rLN) (K := n)
    (by decide) (by decide) (by decide) n0 hn h0 hstep
  obtain ⟨f1, -, -, f4, f5⟩ := hfin
  refine ⟨?_, f4, f1⟩
  rw [f5, leafWords]
  simp

end Sem

end Lvm6.X

end ScopeLvm6XLeaf

section ScopeLvm6XBridge
-- lvm6 X2 (part 2): RV3 M5, the extractor's tree relation is WP S's. New.

/-!
# The extractor's columns and S's stack (RV3 M5)

`colsOf k q` reads S's stack `q` as the decoded columns `Cols` the extractor's outputs use (slot `s`'s word at heap
row `r` is `slot k q r s`). Then

* **`xs6_colsOf`**: the extracted leaf data is S's `blocksOfAt k q` (at `k = 17`: `blocksOf q`, `xs6_blocksOf`);
* **`colTreeOk_iff`**: the extractor's `ColTreeOk (2^k)` on the columns is S's `TreeOkAt k` (so K1's `TreeOkG`
  gives it through `treeOkG_treeOkAt`), and `colTree_sound` agrees with S's `treeOk_sound`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast RecursionFast.Keccak Lvm.X LeanVM.Parameters

/-- **S's stack as columns**: tree slot `s`'s word at heap row `r`. -/
def colsOf (k : ℕ) (q : Stack) : Cols := fun s r => (slot k q r s).toBitVec

/-- **The extracted leaf data is S's blocks.** -/
theorem xs6_colsOf (k : ℕ) (q : Stack) : xs6 (2 ^ k) (colsOf k q) = blocksOfAt k q := by
  simp only [xs6, blocksOfAt]
  refine List.map_congr_left fun i _ => digest_ext_dLane fun j hj => ?_
  rw [dLane_digW (by simp [blkW]) hj, dLane_ofWords _ hj]
  interval_cases j <;> rfl

end Lvm6.X

end ScopeLvm6XBridge

section ScopeLvm6XChild
-- lvm6 X2 (BLUEPRINT v3 §2.1, §3 step 3; FORMAT6 v2 §T `STREAM` map, §8): the node witness's two children read
-- off the decoded `STREAM` window. The right child (the witness-sending leaf `⟨encode (leaf xs), [], σ_leaf⟩`)
-- and both signatures are output here, with exact cost; the left child's trace and proof are specified (season 1's
-- stream reading and length-classifier reassembly, made generic in the schedule's lengths) for the next part.

/-!
# The children of the node witness

`STREAM` (slots 33–34) decoded is a table of `2^20` words, word `w = r + 2^19 (slot − 33)`; the extractor holds
it as `W : ℕ → Word` (FORMAT6 v2 §T). Three base offsets are `Shape` constants (CD): the trace stream `tB`, the
child's signature `sB` and the leaf signature `sLB` (`σ'` and `σ_leaf` adjacent: `sLB = sB + 597`).

* **`sigOf W b`**: the signature in `readSig`'s order at `b` (index, 133 chain values, 16 path digests, 4 words
  each); **`sigWords_sigOf`**: its output words are the 597 words verbatim, so any 597 words denote a signature.
* **`outCpIR src n`**: output `n` consecutive heap words; `outCpIR_sem`, `cost_outCpIR` (`12 + 8n`).
* **`rightOf n q σ`** `= ⟨encode (.leaf (xs6 n q)), [], σ⟩`, the right child of BLUEPRINT §2.1;
  **`signedWords_rightOf`**: `16 + 32n`, the leaf witness's words, `0` (the empty trace), the signature.
  **`rightOutIR`**, **`rightOutIR_sem`**, **`cost_rightOutIR`** (`4819 + 28 n`: `7,344,851` at `n = 2^18`).
* The left child (specification, program in the next part): **`readTrace6 lens W`** reads the trace off the
  stream lanes as season 1's `readTraceL` does, generic in the schedule's query lengths `lens` (the stream is the
  byte stream `traceDigest` hashes **with its tag byte `0x54`**, so `q₀` straddles lanes 1–2 and every later
  entry `|q|, q, a` is lane-aligned from lane 6); **`reassemble6 leafLs tr`** spells the proof: `HDR` from the
  seed (`a₀ ‖ HDR`, FORMAT6 v2.5: 32 bytes dropped), then per entry by its length: a node query (64 B) the half that is
  not the previous answer, a leaf query (a length in `leafLs`) its bytes, any other query its message after the
  32-byte state. **`leftOf6`**, **`nodeWit6`**: the node witness `node c' L ⟨π', tr', σ'⟩ (rightOf n q σ_leaf)`;
  **`witWords_nodeWit6`**: its words, in output order.
-/

namespace Lvm6.X

open RecursionFast Lvm.X

/-! ## Signatures in the window -/

/-- **The signature at word `b`** of the window, in `readSig`'s order. -/
def sigOf (W : ℕ → Word) (b : ℕ) : Sig :=
  ⟨(W b).toNat, (List.range wotsLen).map fun e => digW (wsAt W (b + 1 + 4 * e) 4),
    (List.range sigHeight).map fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)⟩

theorem flatMap_wsAt4 (W : ℕ → Word) (u : ℕ) :
    ∀ k, (List.range k).flatMap (fun e => wsAt W (u + 4 * e) 4) = wsAt W u (4 * k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_wsAt4 W u k, List.flatMap_singleton,
      show 4 * (k + 1) = 4 * k + 4 by ring, wsAt_add]

/-- **A signature's words are the window's 597 words.** -/
theorem sigWords_sigOf (W : ℕ → Word) (b : ℕ) : sigWords (sigOf W b) = wsAt W b 597 := by
  have e1 : (List.range wotsLen).flatMap (fun e => packBytes (digW (wsAt W (b + 1 + 4 * e) 4)).toList) =
      wsAt W (b + 1) 532 := by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)), flatMap_wsAt4 W (b + 1) wotsLen,
      show 4 * wotsLen = 532 from rfl]
  have e2 : (List.range sigHeight).flatMap
      (fun e => packBytes (digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)).toList) = wsAt W (b + 533) 64 := by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)),
      flatMap_wsAt4 W (b + 1 + 4 * wotsLen) sigHeight, show 4 * wotsLen = 532 from rfl,
      show 4 * sigHeight = 64 from rfl, show b + 1 + 532 = b + 533 by ring]
  simp only [sigWords, sigOf, List.flatMap_map, e1, e2, toWord_toNat]
  rw [show 597 = 1 + 532 + 64 from rfl, wsAt_add, wsAt_add, show b + 1 + 532 = b + 533 by ring,
    show wsAt W b 1 = [W b] by simp [wsAt]]
  simp

/-! ## The contiguous output copy -/

/-- The value. -/ def rCV : ℕ := 246
/-- The source pointer. -/ def rCP : ℕ := 247
/-- The count. -/ def rCN : ℕ := 248
/-- The loop counter. -/ def rCC : ℕ := 249

/-- One word: output `M[p]`, `p += 1`. -/
def cpBody : XIR := .seq (.load rCV rCP) (.seq (.out rCV) (.blk [.op .add rCP rCP cOne]))

/-- **Output `n` heap words** from `src`. -/
def outCpIR (src n : ℕ) : XIR :=
  .seq (.blk [.const rCP (toWord src), .const rCN (toWord n)]) (.loopK rCC rCN (toWord n) cpBody)

theorem wf_outCpIR (src n : ℕ) : WF (outCpIR src n) := by
  simp +decide [outCpIR, cpBody, WF, Writes, Prim.dst, rCV, rCP, rCN, rCC, regs, cTmp]

theorem noLoopT_outCpIR (src n : ℕ) : NoLoopT (outCpIR src n) := by
  simp [outCpIR, cpBody, NoLoopT]

theorem sizeIR_outCpIR (src n : ℕ) : sizeIR (outCpIR src n) = 20 := by
  simp [outCpIR, cpBody, sizeIR, blkSteps]

/-- **The exact cost**: `12 + 8n` steps. -/
theorem cost_outCpIR (src n t : ℕ) (hn : n < 2 ^ 64) : cost (outCpIR src n) t = 12 + 8 * n := by
  simp [outCpIR, cpBody, cost, blkSteps, toNat_toWord hn]
  ring

theorem outs_outCpIR (src n t : ℕ) (hn : n < 2 ^ 64) : outs (outCpIR src n) t = n := by
  simp [outCpIR, cpBody, outs, toNat_toWord hn]

section Sem

variable (I : Array Word)

/-- **The copy's run**: it appends the `n` heap words from `src` and writes registers only. -/
theorem outCpIR_sem (s : St) (hM : Inv s.M) {src n : ℕ} (hsrcr : regs ≤ src) (hsrc : src + n < 2 ^ 64) :
    (semXIR I (outCpIR src n) s).o.toList = s.o.toList ++ wsAt (rd s.M) src n ∧
    (∀ x, regs ≤ x → rd (semXIR I (outCpIR src n) s).M x = rd s.M x) ∧
    Inv (semXIR I (outCpIR src n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hsrcr
  have hn : n < 2 ^ 64 := by omega
  set pre : XIR := .blk [.const rCP (toWord src), .const rCN (toWord n)] with hpre
  have e : semXIR I (outCpIR src n) s = semXIR I (.loopK rCC rCN (toWord n) cpBody) (semXIR I pre s) := by
    simp only [outCpIR, hpre, semXIR_seq]
  have wpre : WF pre := by simp +decide [hpre, WF, Prim.dst, rCP, rCN]
  have hM0 := inv_sem I wpre hM
  have r0 : rd (semXIR I pre s).M rCP = toWord src ∧ rd (semXIR I pre s).M rCN = toWord n ∧
      (semXIR I pre s).o = s.o ∧ ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCP, rCN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCP, rCN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [rCP, rCN]; omega)) only [rd_set_ne]
  obtain ⟨p0, n0, o0, k0⟩ := r0
  rw [e]
  generalize semXIR I pre s = s0 at hM0 p0 n0 o0 k0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ rd s'.M rCP = toWord (src + j) ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧ s'.o.toList = s.o.toList ++ wsAt (rd s.M) src j
  have hE : ∀ i, i ≠ rCC → i ≠ cTmp → rd (entryK rCC rCN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK rCC rCN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), p0, Nat.add_zero]
    · simp only [regs] at hx
      rw [hE _ (by simp only [rCC]; omega) (by simp only [cTmp]; omega), k0 x (by simp only [regs]; omega)]
    · rw [o0]; simp [wsAt]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS rCC (semXIR I cpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4⟩
    have hs' := i1.1
    have h1 : rd s'.M cOne = 1 := i1.2 0 (by decide)
    simp only [regs] at hs'
    have wb : WF cpBody := by simp +decide [cpBody, WF, Prim.dst, rCV, rCP]
    have hd : ∀ y, y ≠ rCC → rd (decS rCC (semXIR I cpBody s')).M y = rd (semXIR I cpBody s').M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS (inv_sem I wb i1) (by decide), ?_, fun x hx => ?_, ?_⟩
    · rw [hd _ (by decide)]
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCV, rCP]; omega))
        only [rd_set_self, rd_set_ne, i2, h1, XOp.eval]
      rw [toWord_add_one, Nat.add_assoc]
    · rw [hd _ (by simp only [regs, rCC] at *; omega)]
      simp only [regs] at hx
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [rCV, rCP]; omega)) only [rd_set_ne]
      exact i3 x (by simp only [regs]; omega)
    · rw [show (decS rCC (semXIR I cpBody s')).o = (semXIR I cpBody s').o from rfl]
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCV, rCP]; omega))
        only [rd_set_self, rd_set_ne, i2, toNat_toWord (show src + j < 2 ^ 64 by omega)]
      rw [i4, i3 _ (by simp only [regs]; omega), wsAt_add, List.append_assoc]
      simp [wsAt]
  have hfin := loopK_run I cpBody P s0 hM0 (c := rCC) (n := rCN) (K := n)
    (by decide) (by decide) (by decide) n0 hn h0 hstep
  obtain ⟨f1, -, f3, f4⟩ := hfin
  exact ⟨f4, f3, f1⟩

end Sem

/-! ## The left child (specification) -/

/-- **The trace on the stream lanes `W`** (FORMAT6 v2 §T, with the tag byte; season 1's `readTraceL` with the
schedule's query lengths `lens` of entries `1 … qS − 1`): `q₀` from lane 1's bytes 1–7 and lanes 2–5, then each
entry `|q|, q, a` from lane 6 on at its static lane (the length lanes are not read). -/
def readTrace6 (lens : List ℕ) (W : ℕ → Word) : Trace :=
  q0Ent W :: (walk 6 lens).map fun x => entAt W x.1 x.2

end Lvm6.X

end ScopeLvm6XChild

section ScopeLvm6XLeft
-- lvm6 X3 (extractor): the left child's output from the `STREAM` window (FORMAT6 v2.5.2 §T: slot 33, stride 1,
-- `tB = 0`, `sB = 2^18`). New; the output segments and their compiled code are season 1's (`LvmXOutSeg`: `Seg`,
-- `segIR`, `segIR_sem`), the segments are generic in the trace's query lengths.

/-!
# The left child's signed file

The left child is `⟨reassemble6 leafLs tr', tr', σ'⟩` with `tr' = readTrace6 lens (W (tB + ·))` and `σ' = sigOf W sB`
(`leftOf6`). Its words are one segment over the stream lanes (season 1's `Seg`), then `σ'`'s 597 words:

* **`trSeg6 lens`**: the trace: its count, `q₀`'s entry (`7`, lane 1 shifted, lanes 2–5), then each entry's length
  (static) and its query's and answer's lanes (`trSegs6`); **`logWords_readTrace6`**.
* **`pSeg6 leafLs lens`**: the proof: the seed's message (`HDR`, the seed's query after its 32-byte state), then per
  entry by its length a node's sibling (`sibc`: the half that is not the previous answer), a leaf's lanes, or a
  message's lanes after the state (`pieceSeg`); **`reassemble6_words`**.
* **`leftSeg`** (the proof's byte length, the proof, the trace), **`segOut_leftSeg`**.
* **Compressed** (X6a, F-X5: unrolled per entry, `leftSeg` at `P18` is 1,525,793 statements, over `progCap`):
  **`leftSegB leafLs len0 bs`**, the entries as blocks `(t, rs)` of runs `(c, len)`, one `rep` per run and per block
  (season 1's `Seg.rep`, as its `blkTSeg`/`blkPSeg`); **`segOut_leftSegB`**: it denotes `leftSeg` of the unrolled
  lengths (`segOut_blksF`, for units whose words shift with the base: `entSeg`, `pieceSeg`).
* **`leftOutIR sg tB sB`**: a segment `sg` from base `tB` (season 1's contiguous `apC`), then `outCpIR sB 597`;
  **`leftOutIR_sem`**: for `sg` denoting `leftSeg leafLs lens` (and `okX`, depth `≤ 9`), it appends
  `signedWords (leftOf6 lens leafLs (rd M) tB sB)`; **`cost_leftOutIR`** (exact: `4795 + segCost sg`; `okX` admits
  `rep`, `cost_segIR_okX` is exact for it).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## Segments with exact cost -/

/-- The segments the left child uses: no `kite` or `shw`; counts below `2^32`; a sibling after an answer. -/
def okX : Seg → Bool
  | .nil | .wd _ | .sh8 _ => true
  | .cat x y => okX x && okX y
  | .cp _ n => decide (n < 2 ^ 32)
  | .rep c _ x => decide (c < 2 ^ 32) && okX x
  | .sibc o => decide (4 ≤ o)
  | _ => false

theorem okSeg_of_okX : ∀ (s : Seg), okX s = true → okSeg s = true
  | .nil, _ => rfl
  | .cat x y, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [okSeg, okSeg_of_okX x h.1, okSeg_of_okX y h.2, Bool.and_self]
  | .wd _, _ => rfl
  | .cp _ _, h => h
  | .rep _ _ x, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [okSeg, h.1, okSeg_of_okX x h.2, Bool.and_self]
  | .shw _, h => by simp [okX] at h
  | .sh8 _, _ => rfl
  | .kite _ _, h => by simp [okX] at h
  | .sibc _, h => h

/-- **The exact cost** of such a segment is `segCost`. -/
theorem cost_segIR_okX (ap : AP) (t : ℕ) : ∀ (s : Seg) (d : ℕ), okX s = true → cost (segIR ap d s) t = segCost s
  | .nil, _, _ => by simp [segIR, cost, segCost, blkSteps]
  | .cat x y, d, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [segIR, cost, segCost, cost_segIR_okX ap t x d h.1, cost_segIR_okX ap t y d h.2]
  | .wd _, _, _ => by simp [segIR, cost, segCost, blkSteps]
  | .cp _ n, _, h => by
    simp only [okX, decide_eq_true_eq] at h
    simp [segIR, cpIR, ldw, ldPs, cost, segCost, blkSteps, toNat_toWord (show n < 2 ^ 64 by omega)] <;> omega
  | .rep c _ x, d, h => by
    simp only [okX, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [segIR, cost, segCost, blkSteps, List.length_cons, List.length_nil, cost_segIR_okX ap t x (d + 1) h.2,
      toNat_toWord (show c < 2 ^ 64 by omega)]
    norm_num
    ring
  | .shw _, _, h => by simp [okX] at h
  | .sh8 _, _, _ => by simp [segIR, ldw, ldPs, cost, segCost, blkSteps]
  | .kite _ _, _, h => by simp [okX] at h
  | .sibc _, _, _ => by simp [segIR, sibcIR, cmpW, cmpMask, cpIR, ldw, ldPs, cost, segCost, blkSteps, toNat_toWord]

/-! ## The segments -/

/-- An entry's trace words at lane `u`: its length, its query's and answer's lanes. -/
def entSeg (u len : ℕ) : Seg := .cat (.wd (toWord len)) (.cp (u + 1) (len / 8 + 4))

/-- The trace words of the entries from lane `u`. -/
def trSegs6 : ℕ → List ℕ → Seg
  | _, [] => .nil
  | u, len :: r => .cat (entSeg u len) (trSegs6 (u + 5 + len / 8) r)

/-- **The trace's segment**: the count, `q₀`'s entry, the entries from lane 6. -/
def trSeg6 (lens : List ℕ) : Seg :=
  .cat (.wd (toWord (lens.length + 1))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (trSegs6 6 lens))))

/-! ## Their words -/

section Words

variable (W : ℕ → Word)

theorem trW6 : ∀ (u : ℕ) (r : List ℕ), (∀ len ∈ r, len % 8 = 0) →
    ((walk u r).map fun x => entAt W x.1 x.2).flatMap
        (fun e => bytesWords e.1.data.toList ++ packBytes e.2.toList) = segOut W false 0 (trSegs6 u r)
  | _, [], _ => rfl
  | u, len :: r, h8 => by
    simp only [walk, List.map_cons, List.flatMap_cons]
    rw [entryWords_entAt W u len (h8 len (by simp)), trW6 _ r (fun l hl => h8 l (List.mem_cons_of_mem _ hl))]
    simp only [trSegs6, entSeg, segOut, entW, wsAt, Nat.zero_add, List.cons_append, List.nil_append,
      List.append_assoc]

/-- **The trace's words.** -/
theorem logWords_readTrace6 (lens : List ℕ) (h8 : ∀ len ∈ lens, len % 8 = 0) :
    logWords (readTrace6 lens W) = segOut W false 0 (trSeg6 lens) := by
  rw [logWords, readTrace6, List.flatMap_cons, entryWords_q0, trW6 W 6 lens h8]
  simp only [trSeg6, segOut, List.length_cons, List.length_map, length_walk, wsAt, Nat.zero_add,
    List.cons_append, List.nil_append]

end Words

/-- The trace reads lanes below `6 + lanesOf lens` only. -/
theorem readTrace6_congr {W W' : ℕ → Word} (lens : List ℕ) (h : ∀ v < 6 + lanesOf lens, W v = W' v) :
    readTrace6 lens W = readTrace6 lens W' := by
  have hq : q0Ent W = q0Ent W' := by
    have e1 : W 1 = W' 1 := h 1 (by omega)
    have e2 : wsAt W 2 4 = wsAt W' 2 4 := List.map_congr_left fun j hj => h _ (by simp at hj; omega)
    simp only [q0Ent, e1, e2]
  rw [readTrace6, readTrace6, hq]
  congr 1
  exact List.map_congr_left fun x hx => entAt_congr fun v hv => h v (by have := walk_lt 6 lens x hx; omega)

/-! ## Compressed segments (F-X5): runs of equal lengths and repeated patterns as `rep`s

A **run** `(c, len)` is `c` entries of length `len`; a **block** `(t, rs)` is `t` repetitions of the runs `rs`.
`blksF f u bs` emits, from lane `u`, a unit `f v len` per entry at its lane `v` (`entSeg` for the trace,
`pieceSeg` for the proof), as a `rep` per run and a `rep` per block (a count of `1` emits the body once, `rep1`).
**`segOut_blksF`**: it denotes the unrolled `segsF f u (blkLens bs)`, for a unit `f` whose words shift with the base
(`Shift f`). -/

/-- The unrolled units of the entries from lane `u`. -/
def segsF (f : ℕ → ℕ → Seg) : ℕ → List ℕ → Seg
  | _, [] => .nil
  | u, len :: r => .cat (f u len) (segsF f (u + 5 + len / 8) r)

theorem trSegs6_eq : ∀ (u : ℕ) (r : List ℕ), trSegs6 u r = segsF entSeg u r
  | _, [] => rfl
  | u, len :: r => by rw [trSegs6, segsF, trSegs6_eq _ r]

/-- `x` `c` times at stride `s`; once without a loop. -/
def rep1 (c s : ℕ) (x : Seg) : Seg := if c = 1 then x else .rep c s x

/-- The entries of the runs `rs`. -/
def runLens (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap fun r => List.replicate r.1 r.2

/-- The runs from lane `u`, one `rep` each. -/
def runsF (f : ℕ → ℕ → Seg) : ℕ → List (ℕ × ℕ) → Seg
  | _, [] => .nil
  | u, r :: rs => .cat (rep1 r.1 (5 + r.2 / 8) (f u r.2)) (runsF f (u + r.1 * (5 + r.2 / 8)) rs)

/-- The entries of the blocks `bs`. -/
def blkLens (bs : List (ℕ × List (ℕ × ℕ))) : List ℕ :=
  bs.flatMap fun b => (List.replicate b.1 (runLens b.2)).flatten

/-- **The blocks from lane `u`**, one `rep` each over its runs. -/
def blksF (f : ℕ → ℕ → Seg) : ℕ → List (ℕ × List (ℕ × ℕ)) → Seg
  | _, [] => .nil
  | u, b :: bs => .cat (rep1 b.1 (lanesOf (runLens b.2)) (runsF f u b.2))
      (blksF f (u + b.1 * lanesOf (runLens b.2)) bs)

theorem lanesOf_append (l₁ l₂ : List ℕ) : lanesOf (l₁ ++ l₂) = lanesOf l₁ + lanesOf l₂ := by
  simp only [lanesOf, List.map_append, List.sum_append]

theorem lanesOf_replicate (c len : ℕ) : lanesOf (List.replicate c len) = c * (5 + len / 8) := by
  simp only [lanesOf, List.map_replicate, List.sum_replicate, smul_eq_mul]

theorem lanesOf_flatten_replicate (L : List ℕ) : ∀ t, lanesOf (List.replicate t L).flatten = t * lanesOf L
  | 0 => by simp [lanesOf]
  | t + 1 => by rw [List.replicate_succ, List.flatten_cons, lanesOf_append, lanesOf_flatten_replicate L t]; ring

section Comp

variable (W : ℕ → Word)

/-- A unit whose words shift with the base. -/
def Shift (f : ℕ → ℕ → Seg) : Prop := ∀ b u len, segOut W false b (f u len) = segOut W false 0 (f (b + u) len)

theorem shift_entSeg : Shift W entSeg := fun b u len => by
  simp only [entSeg, segOut, Nat.zero_add, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc b u 1]

theorem segOut_rep_succ (b c s : ℕ) (x : Seg) :
    segOut W false b (.rep (c + 1) s x) = segOut W false b x ++ segOut W false (b + s) (.rep c s x) := by
  simp only [segOut]
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.mul_zero, Nat.add_zero]
  congr 1
  exact List.flatMap_congr fun j _ => by congr 1; simp only [Nat.succ_eq_add_one]; ring

theorem segOut_rep1 (b c s : ℕ) (x : Seg) : segOut W false b (rep1 c s x) = segOut W false b (.rep c s x) := by
  unfold rep1
  split_ifs with h
  · subst h; rw [segOut_rep_succ]; simp [segOut]
  · rfl

theorem segOut_segsF_append (f : ℕ → ℕ → Seg) : ∀ (u : ℕ) (l₁ l₂ : List ℕ),
    segOut W false 0 (segsF f u (l₁ ++ l₂)) =
      segOut W false 0 (segsF f u l₁) ++ segOut W false 0 (segsF f (u + lanesOf l₁) l₂)
  | u, [], l₂ => by simp [segsF, segOut, lanesOf]
  | u, len :: r, l₂ => by
    rw [List.cons_append, segsF, segsF, segOut, segOut, segOut_segsF_append f _ r l₂, List.append_assoc]
    simp only [lanesOf, List.map_cons, List.sum_cons]
    rw [show u + 5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum =
      u + (5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum) by omega]

theorem segOut_rep_run {f : ℕ → ℕ → Seg} (hf : Shift W f) (u len : ℕ) : ∀ (c b : ℕ),
    segOut W false b (.rep c (5 + len / 8) (f u len)) = segOut W false 0 (segsF f (b + u) (List.replicate c len))
  | 0, _ => by simp [segOut, segsF]
  | c + 1, b => by
    rw [segOut_rep_succ, segOut_rep_run hf u len c, hf, List.replicate_succ, segsF, segOut,
      show b + (5 + len / 8) + u = b + u + 5 + len / 8 by omega]

theorem segOut_runsF {f : ℕ → ℕ → Seg} (hf : Shift W f) : ∀ (rs : List (ℕ × ℕ)) (b u : ℕ),
    segOut W false b (runsF f u rs) = segOut W false 0 (segsF f (b + u) (runLens rs))
  | [], _, _ => rfl
  | r :: rs, b, u => by
    have e : runLens (r :: rs) = List.replicate r.1 r.2 ++ runLens rs := by simp [runLens]
    rw [runsF, segOut, segOut_rep1, segOut_rep_run W hf, segOut_runsF hf rs, e, segOut_segsF_append,
      lanesOf_replicate, show b + (u + r.1 * (5 + r.2 / 8)) = b + u + r.1 * (5 + r.2 / 8) by omega]

theorem segOut_rep_blk {f : ℕ → ℕ → Seg} (hf : Shift W f) (u : ℕ) (rs : List (ℕ × ℕ)) : ∀ (t b : ℕ),
    segOut W false b (.rep t (lanesOf (runLens rs)) (runsF f u rs)) =
      segOut W false 0 (segsF f (b + u) (List.replicate t (runLens rs)).flatten)
  | 0, _ => by simp [segOut, segsF]
  | t + 1, b => by
    rw [segOut_rep_succ, segOut_rep_blk hf u rs t, segOut_runsF W hf, List.replicate_succ, List.flatten_cons,
      segOut_segsF_append, show b + lanesOf (runLens rs) + u = b + u + lanesOf (runLens rs) by omega]

/-- **The blocks denote the unrolled units.** -/
theorem segOut_blksF {f : ℕ → ℕ → Seg} (hf : Shift W f) : ∀ (bs : List (ℕ × List (ℕ × ℕ))) (u : ℕ),
    segOut W false 0 (blksF f u bs) = segOut W false 0 (segsF f u (blkLens bs))
  | [], _ => rfl
  | b :: bs, u => by
    have e : blkLens (b :: bs) = (List.replicate b.1 (runLens b.2)).flatten ++ blkLens bs := by simp [blkLens]
    rw [blksF, segOut, segOut_rep1, segOut_rep_blk W hf, segOut_blksF hf bs, e, segOut_segsF_append,
      lanesOf_flatten_replicate, Nat.zero_add]

end Comp

/-! ## The program -/

/-- The source base `oR := tB`, the segment base `0`, the kind flag `0`. -/
def leftPre (tB : ℕ) : XIR := .blk [.const oR (toWord tB), .const (oBd 0) (toWord 0), .const oKF 0]

end Lvm6.X

end ScopeLvm6XLeft
