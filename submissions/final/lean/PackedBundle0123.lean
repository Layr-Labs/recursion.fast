import PackedBundle0098
import Lvm6LeafTree
import Lvm6LeafBlock
import LvmXOut
import PackedBundle0048
import PackedBundle0043
import ProjectedTapeWords
import LvmXOutSeg

section ScopeProjectedReadResource

set_option maxRecDepth 1200

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

theorem wf_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) : WF (walkPath bX pL mode D) := by
  induction D generalizing mode with
  | zero => simp [walkPath, WF]
  | succ n ih => simp +decide [walkPath, WF, Prim.dst, crHc, wf_readNode, ih]

theorem nw_walkPath_counter (bX pL : Nat) (mode : Bool) (D : Nat) :
    ¬ Writes (walkPath bX pL mode D) crCp := by
  induction D generalizing mode with
  | zero => simp [walkPath, Writes]
  | succ n ih =>
    have hl := nw_readLook mode bX pL (show 117 ≤ crCp by decide)
    simp +decide [walkPath, Writes, Prim.dst, readNode, crGet, crChkPs, crChildPs, crLd4,
      trimRegister, crAd, crX, crQn, crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3, crHc, crK, crCp]
    exact ⟨hl, ih true⟩

theorem wf_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    WF (projectedReadIR bX pL capW wB nPos D z occ) := by
  have hl := nw_readLook (decide (0 < D)) bX pL (show 117 ≤ crCp by decide)
  simp +decide [projectedReadIR, projectedPos, crLd4, crCapGPs, readLeaf, crGet,
    crCopyBody, crCopyG, crZeroG, crZeroBody, WF, Writes, Prim.dst, crP, crOk, crX, crQn,
    crB, crTA, crWA, cr8, crMk, crCw, crNw, crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3,
    cTmp, regs, wf_readLook, wf_walkPath]
  exact ⟨nw_walkPath_counter bX pL false D, hl⟩

theorem noLoop_readLook (mode : Bool) (bX pL : Nat) : NoLoopT (readLook mode bX pL) := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, NoLoopT]

theorem noLoop_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) : NoLoopT (walkPath bX pL mode D) := by
  induction D generalizing mode with
  | zero => simp [walkPath, NoLoopT]
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, NoLoopT, noLoop_readLook, ih]

theorem noLoop_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    NoLoopT (projectedReadIR bX pL capW wB nPos D z occ) := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, NoLoopT, noLoop_walkPath, noLoop_readLook]

theorem outs_readLook (mode : Bool) (bX pL t : Nat) : outs (readLook mode bX pL) t = 0 := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, outs]

theorem outs_walkPath (bX pL : Nat) (mode : Bool) (D t : Nat) : outs (walkPath bX pL mode D) t = 0 := by
  induction D generalizing mode with
  | zero => simp [walkPath, outs]
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, outs, outs_readLook, ih]

theorem outs_projectedReadIR (bX pL capW wB nPos D z occ t : Nat) :
    outs (projectedReadIR bX pL capW wB nPos D z occ) t = 0 := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, outs, outs_walkPath, outs_readLook]


theorem sizes_readNode (bX pL : Nat) (mode : Bool) :
    sizeIR (readNode mode bX pL) = (if mode then 246 else 240) := by
  cases mode <;> rfl

theorem costs_readLook (bX pL t : Nat) (mode : Bool) :
    cost (readLook mode bX pL) t = (if mode then 6492 else 6486) := by
  cases mode
  · exact cr_cost_look bX pL t
  · simp only [readLook, if_true, lookProjectedIR, lookPre4, foundProjectedIR, eqProjectedWord,
      bsBody4, ansLtIR, cmpTWord, eqTWord, aposIR, ceil8Ps, readAt, cost, blkSteps,
      List.length_append, List.length_cons, List.length_nil]
    decide

theorem costs_readNode (bX pL t : Nat) (mode : Bool) :
    cost (readNode mode bX pL) t = (if mode then 6541 else 6535) := by
  simp only [readNode, costs_readLook, crLd4, crGet, crChkPs, crChildPs, trimRegister,
    cost, blkSteps, List.length_cons, List.length_nil]
  cases mode <;> decide

theorem sizes_readLeaf (bX pL : Nat) (mode : Bool) :
    sizeIR (readLeaf mode bX pL) = (if mode then 210 else 204) := by
  cases mode <;> rfl

theorem costs_readLeaf (bX pL t : Nat) (mode : Bool) :
    cost (readLeaf mode bX pL) t = (if mode then 6506 else 6500) := by
  simp only [readLeaf, costs_readLook, crGet, cost, blkSteps, List.length_cons, List.length_nil]
  cases mode <;> decide

theorem size_walkPath (bX pL D : Nat) (mode : Bool) :
    sizeIR (walkPath bX pL mode D) = 1 + 249 * D - (if D = 0 ∨ mode = true then 0 else 6) := by
  induction D generalizing mode with
  | zero => simp [walkPath,sizeIR,blkSteps]
  | succ n ih =>
    simp only [walkPath,sizeIR,sizes_readNode,ih, List.length_cons,List.length_nil,blkSteps]
    cases mode <;> simp <;> omega

theorem cost_walkPath (bX pL D t : Nat) (mode : Bool) :
    cost (walkPath bX pL mode D) t = 1 + 6544 * D - (if D = 0 ∨ mode = true then 0 else 6) := by
  induction D generalizing mode with
  | zero => simp [walkPath,cost,blkSteps]
  | succ n ih =>
    simp only [walkPath,cost,costs_readNode,ih,List.length_cons,List.length_nil,blkSteps]
    cases mode <;> simp <;> omega

theorem size_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    sizeIR (projectedReadIR bX pL capW wB nPos D z occ) = 317 + 249 * D := by
  simp only [projectedReadIR,projectedPos,sizeIR,size_walkPath,sizes_readLeaf,crCapGPs,
    crLd4,crCopyG,crZeroG,crZeroBody,crCopyBody,blkSteps,List.length_cons,List.length_nil]
  cases D <;> simp <;> omega

theorem cost_projectedReadIR (bX pL capW wB nPos D z occ t : Nat)
    (hn : nPos < 2^64) (hz : z < 2^64) (ho : occ < 2^64) :
    cost (projectedReadIR bX pL capW wB nPos D z occ) t =
      14 + nPos * (6563 + 6544 * D + 9 * z + 25 * occ) := by
  simp only [projectedReadIR,projectedPos,cost,cost_walkPath,costs_readLeaf,crCapGPs,
    crLd4,crCopyG,crZeroG,crZeroBody,crCopyBody,blkSteps,List.length_cons,List.length_nil,
    toNat_toWord hn,toNat_toWord hz,toNat_toWord ho]
  cases D with
  | zero => simp; ring
  | succ n =>
    simp
    ring_nf
    rw [show 6545 + n * 6544 - 6 = 6539 + n * 6544 by omega]
    ring

end Multiproof.TruncatedMerkle

end ScopeProjectedReadResource

section ScopeLvm6XRead
-- lvm6 X2 (BLUEPRINT v3 §3 step 1; FORMAT6 v2 §5): the v6 extractor's Merkle inversion, the five trees of the
-- opening read off the log from their caps with season 1's generic first-preimage reader (`readGIR`,
-- `Lvm6XReadG`), at the geometry of FORMAT6 §5; the caps read from `π` at a byte offset.


set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

/-!
# Reading the committed rows from the extractor log

At each level the cap carries full digests. The reader locates the cap digest
with the full sorted-log lookup, then follows projected children to the row.
A missing step yields an erasure. Each position contributes its row in hashed
word order, with no output or change to the rest of the heap.

For depth `D` and `nPos` positions with `occ` row words, the program uses
`317 + 249 * D` statements and `14 + nPos * (6563 + 6544 * D + 25 * occ)` steps.
-/

namespace Lvm6.X

open RecursionFast Lvm.X Multiproof.TruncatedMerkle

/-! ## The geometry of FORMAT6 §5 -/

/-- Level `i`'s tree height: `2^ht` positions. -/
def ht6 : ℕ → ℕ
  | 0 => 21
  | 1 => 19
  | 2 => 17
  | 3 => 17
  | _ => 16

/-- Level `i`'s cap level: `2^lv` cap nodes. -/
def lv6 : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | _ => 5

/-- Level `i`'s leaf words: 32 at level 0 (256 bytes), 32 at level 1 (256 bytes), 64 at level 2 (512 bytes). -/
def occ6 : ℕ → ℕ
  | 0 => 32
  | 2 => 64
  | _ => 32

/-! ## The pure reading -/

/-- **The row the log holds at position `p` of level `i`** under the cap `cap` (`occ6 i` words, hashed order;
the zero row for an erasure). -/
def rows6 (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  projectedRow (ht6 i) (lv6 i) 0 (occ6 i) L cap p

/-- **The symbol of slot `s < 32`** in a level-0 row (FORMAT6 §5: word `j` of the leaf is slot `31 − j`). -/
def slot6 (row : List BF64) (s : ℕ) : BF64 := row.getD (31 - s) 0

/-- **The cap carried by `π`** at byte offset `off`: `2^lv` digests, node 0 first. -/
def capOf6 (π : Proof) (off lv : ℕ) : List Digest :=
  (List.range (2 ^ lv)).map fun e => xWin π (off + 32 * e)

@[simp] theorem capOf6_length (π : Proof) (off lv : ℕ) : (capOf6 π off lv).length = 2 ^ lv := by
  simp [capOf6]

/-! ## The program -/

/-- **The reads of level `i`**: row word `t` of position `p` at `wB + occ6 i · p + t`. -/
def read6IR (i bX pL capW wB : ℕ) : XIR :=
  projectedReadIR bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

theorem wf_read6IR (i bX pL capW wB : ℕ) : WF (read6IR i bX pL capW wB) :=
  wf_projectedReadIR ..

theorem noLoopT_read6IR (i bX pL capW wB : ℕ) : NoLoopT (read6IR i bX pL capW wB) :=
  noLoop_projectedReadIR ..

theorem outs_read6IR (i bX pL capW wB t : ℕ) : outs (read6IR i bX pL capW wB) t = 0 :=
  outs_projectedReadIR ..

def readSize6 : Nat → Nat
  | 0 => 5048
  | 1 => 4550
  | 2 => 4052
  | 3 => 3305
  | _ => 3056

theorem sizeIR_read6IR (i bX pL capW wB : ℕ) : sizeIR (read6IR i bX pL capW wB) = readSize6 i := by
  rw [read6IR, size_projectedReadIR]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6,lv6,readSize6]

theorem ht6_le (i : ℕ) : ht6 i ≤ 21 := by
  unfold ht6; split <;> omega

theorem lv6_le_ht6 (i : ℕ) : lv6 i ≤ ht6 i := by
  unfold lv6 ht6; split <;> split <;> omega

theorem occ6_le (i : ℕ) : occ6 i ≤ 64 := by
  unfold occ6; split <;> omega

def readCost6 : Nat → Nat
  | 0 => 276192821262
  | 1 => 62186323982
  | 2 => 13935968270
  | 3 => 11257905166
  | _ => 5200085006

theorem cost_read6IR (i bX pL capW wB t : ℕ) :
    cost (read6IR i bX pL capW wB) t = readCost6 i := by
  have h1 : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := occ6_le i
  rw [read6IR, cost_projectedReadIR _ _ _ _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6,lv6,occ6,readCost6]

theorem cost6_reads (bX pL : ℕ) (capW wB : ℕ → ℕ) (t : ℕ) :
    (List.range 3).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 = 352315113514 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
    List.foldr_nil, cost_read6IR]
  decide

/-! ## The caps on the tape -/

/-- **The cap's words on the tape**: entry `e`'s packed word `m` is tape word `5 + a + 4e + m`, for a cap at byte
`8a` of `π` that `π` holds whole. -/
theorem capOf6_tape (c : Digest) (π : Proof) (L : Log) {a lv : ℕ} (hπ : 8 * a + 32 * 2 ^ lv ≤ π.size)
    (e : ℕ) (he : e < (capOf6 π (8 * a) lv).length) (m : ℕ) (hm : m < 4) :
    (extractorInput c π L).toArray.getD (5 + a + 4 * e + m) 0 =
      (packBytes (capOf6 π (8 * a) lv)[e].toList).getD m 0 := by
  rw [capOf6_length] at he
  have hw : 8 * (a + 4 * e) + 32 ≤ π.size := by
    have : 32 * (e + 1) ≤ 32 * 2 ^ lv := Nat.mul_le_mul_left _ he
    omega
  have hj : a + 4 * e + m < (π.size + 7) / 8 := by omega
  simp only [capOf6, List.getElem_map, List.getElem_range]
  rw [show 8 * a + 32 * e = 8 * (a + 4 * e) by ring, cr_win_getD π hw hm, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, ← List.getD_eq_getElem?_getD, show 5 + a + 4 * e + m = 5 + (a + 4 * e + m) by ring,
    tape_getD_proof c π L hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

/-! ## The semantics -/

/-- **The reads of level `i` compute `rows6`**: after the index (`idxIR4`), `read6IR i` stores row word `t` of
position `p` as `rows6 i L cap p`'s word `t` at `wB + occ6 i · p + t`, for the cap `cap` at tape word `capW`; the
index and every heap cell outside the rows are kept. -/
theorem read6IR_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswer).Nodup) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {capW wB : ℕ} {cap : List Digest} (hcl : cap.length = 2 ^ lv6 i)
    (hcw : capW + 4 * 2 ^ lv6 i < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + occ6 i * 2 ^ ht6 i ≤ bX) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (wB + occ6 i * p + t) =
        (rows6 i L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + occ6 i * 2 ^ ht6 i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M := by
  have hlh := lv6_le_ht6 i
  have hh := ht6_le i
  have hh2 : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := projectedReadIR_sem hbX hbX2 hpL c π L hlabels hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := ht6 i) (lv := lv6 i) (z := 0)
    (occ := occ6 i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occ6_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

end Lvm6.X

end ScopeLvm6XRead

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

@[simp] theorem xs6_length (n : ℕ) (q : Cols) : (xs6 n q).length = n := by simp [xs6]

/-- **The leaf witness's words** are `leafWords`. -/
theorem witWords_xs6 (n : ℕ) (q : Cols) : witWords (.leaf (xs6 n q)) = leafWords n q := by
  simp only [witWords, leafWords, xs6, List.length_map, List.length_range, List.flatMap_map]
  refine congrArg (fun l => toWord 0 :: toWord n :: l) ?_
  exact List.flatMap_congr fun i _ => packBytes_digW (by simp [blkW])

/-- **The leaf witness is read back** from `leafWords`. -/
theorem decodeWit_leafWords {n : ℕ} (hn : n < 2 ^ 64) (q : Cols) :
    decodeWit (leafWords n q) = some (.leaf (xs6 n q)) := by
  rw [← witWords_xs6]
  exact decodeWit_witWords _ (by simpa [Wit.Fits] using hn)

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

theorem itemLanes_congr {w w' : ℕ → UInt64} (h : ∀ j < 4, w j = w' j) : itemLanes w = itemLanes w' := by
  simp only [itemLanes, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

theorem nodeLanes_congr {l l' r r' : ℕ → UInt64} (hl : ∀ j < 4, l j = l' j) (hr : ∀ j < 4, r j = r' j) :
    nodeLanes l r = nodeLanes l' r' := by
  simp only [nodeLanes, hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num),
    hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num)]

/-! ## The tree relation on the columns -/

/-- **Row `κ`'s input lanes** (BLUEPRINT §2.3): a parent row `κ < n` hashes `0x44 ‖ slots 0–3 ‖ slots 4–7`, a
leaf row `κ ≥ n` hashes `0x48 ‖ slots 0–3` (T1's `nodeLanes`, `itemLanes`). -/
def inLanes6 (n : ℕ) (q : Cols) (κ : ℕ) : State :=
  if κ < n then nodeLanes (fun j => u64 (q j κ)) (fun j => u64 (q (4 + j) κ))
  else itemLanes (fun j => u64 (q j κ))

/-- **Row `κ`'s output digest** `D(κ)`: output lanes 0–3 of Keccak-f of its input lanes ((G)). -/
def outD6 (n : ℕ) (q : Cols) (κ : ℕ) : Digest := outDigest (keccakF (inLanes6 n q κ))

/-- **The tree relation** (W), (R) of BLUEPRINT §2.3 on the decoded columns: a parent row `k ≠ 0` holds its
children's digests in slots 0–3 (left, row `2k`) and 4–7 (right, row `2k + 1`), row 0's slots 4–7 hold `D(1)`,
and row 0's slots 4–7 are the four words of `h`. -/
structure ColTreeOk (n : ℕ) (q : Cols) (h : Digest) : Prop where
  /-- (W), left child, `k ≠ 0`. -/
  wl : ∀ k, 1 ≤ k → k < n → ∀ m < 4, u64 (q m k) = dLane (outD6 n q (2 * k)) m
  /-- (W), right child, every `k` (row 0 included). -/
  wr : ∀ k, k < n → ∀ m < 4, u64 (q (4 + m) k) = dLane (outD6 n q (2 * k + 1)) m
  /-- (R): row 0's slots 4–7 are `h`. -/
  root : ∀ m < 4, u64 (q (4 + m) 0) = dLane h m

/-- **The tree inversion is sound**: on `n = 2^k` leaves, the tree relation on the decoded columns makes the
extracted leaf data a witness of `h`. -/
theorem colTree_sound {k n : ℕ} (hn : n = 2 ^ k) {q : Cols} {h : Digest} (hT : ColTreeOk n q h) :
    dataRoot (xs6 n q) = h := by
  have hn1 : 0 < n := hn ▸ Nat.two_pow_pos k
  have hH : Lvm6.HeapOk (xs6 n q) (outD6 n q) := by
    refine ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [xs6_length] at hi
      rw [show (xs6 n q).length + i = n + i by simp, Lvm6.leafItem_block, outD6, inLanes6, if_neg (by omega)]
      congr 2
      refine itemLanes_congr fun j hj => ?_
      simp only [xs6, List.getElem_map, List.getElem_range]
      rw [dLane_digW (by simp [blkW]) hj]
      interval_cases j <;> rfl
    · rw [xs6_length] at h2
      rw [Lvm6.dataNode_block, outD6, inLanes6, if_pos h2]
      congr 2
      exact nodeLanes_congr (fun j hj => hT.wl i h1 h2 j hj) (fun j hj => hT.wr i h2 j hj)
  have h1 := Lvm6.tree_sound (by rw [xs6_length]; exact hn) hH
  rw [← h1]
  exact (Lvm6.digest_ext_dLane fun j hj => by rw [← hT.wr 0 hn1 j hj, hT.root j hj]).symm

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

theorem u64_colsOf (k : ℕ) (q : Stack) (s r : ℕ) : u64 (colsOf k q s r) = slot k q r s := rfl

/-- **The extracted leaf data is S's blocks.** -/
theorem xs6_colsOf (k : ℕ) (q : Stack) : xs6 (2 ^ k) (colsOf k q) = blocksOfAt k q := by
  simp only [xs6, blocksOfAt]
  refine List.map_congr_left fun i _ => digest_ext_dLane fun j hj => ?_
  rw [dLane_digW (by simp [blkW]) hj, dLane_ofWords _ hj]
  interval_cases j <;> rfl

/-- At `N★ = 2^17` (`blocksOf = blocksOfAt 17`), tree slots start at 0. -/
theorem xs6_blocksOf (q : Stack) :
    xs6 (2 ^ 17) (fun s r => (K.lane (q (r + 2 ^ 18 * s))).toBitVec) = blocksOf q :=
  xs6_colsOf 17 q

theorem inLanes6_colsOf (k : ℕ) (q : Stack) (κ : ℕ) : inLanes6 (2 ^ k) (colsOf k q) κ = rowIn k q κ := by
  simp only [inLanes6, rowIn, u64_colsOf]

theorem dLane_outD6 (k : ℕ) (q : Stack) (κ : ℕ) {m : ℕ} (hm : m < 4) :
    dLane (outD6 (2 ^ k) (colsOf k q) κ) m = rowOut k q κ m := by
  rw [outD6, dLane_outDigest _ hm, inLanes6_colsOf, rowOut, laneOf]
  simp [Array.getD, show m < 25 by omega]

/-- **The extractor's tree relation is S's.** -/
theorem colTreeOk_iff (k : ℕ) (q : Stack) (h : Digest) : ColTreeOk (2 ^ k) (colsOf k q) h ↔ TreeOkAt k q h := by
  constructor
  · intro H
    refine ⟨fun r h1 h2 m hm => (H.wl r h1 h2 m hm).trans (dLane_outD6 k q _ hm),
      fun r h2 m hm => ?_, fun m hm => ?_⟩
    · have h0 := (H.wr r h2 m hm).trans (dLane_outD6 k q _ hm)
      rwa [u64_colsOf] at h0
    · have h0 := H.root m hm
      rwa [u64_colsOf] at h0
  · intro H
    refine ⟨fun r h1 h2 m hm => (H.left r h1 h2 m hm).trans (dLane_outD6 k q _ hm).symm,
      fun r h2 m hm => ?_, fun m hm => ?_⟩
    · have h0 := (H.right r h2 m hm).trans (dLane_outD6 k q _ hm).symm
      rwa [u64_colsOf]
    · have h0 := H.root m hm
      rwa [u64_colsOf]

/-- `colTree_sound` on S's stack: the blocks of a stack satisfying `TreeOkAt` have root `h`. -/
theorem dataRoot_blocksOfAt {k : ℕ} {q : Stack} {h : Digest} (hT : TreeOkAt k q h) :
    dataRoot (blocksOfAt k q) = h := by
  rw [← xs6_colsOf]; exact colTree_sound rfl ((colTreeOk_iff k q h).2 hT)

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

/-! ## The right child -/

/-- **The right child** of the node witness (BLUEPRINT §2.1): the witness-sending leaf proof of the extracted data,
the empty trace, the leaf signature. -/
def rightOf (n : ℕ) (q : Cols) (σ : Sig) : Signed := ⟨WitnessSending.encode (.leaf (xs6 n q)), [], σ⟩

theorem length_leafWords (n : ℕ) (q : Cols) : (leafWords n q).length = 2 + 4 * n := by
  simp only [leafWords, List.length_cons, List.length_flatMap, List.length_range, blkW, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- **The right child's words**: the proof's length `16 + 32n` and its words (the leaf witness's), the empty
trace, the signature. -/
theorem signedWords_rightOf (n : ℕ) (q : Cols) (σ : Sig) :
    signedWords (rightOf n q σ) = toWord (16 + 32 * n) :: leafWords n q ++ [toWord 0] ++ sigWords σ := by
  simp only [signedWords, rightOf, bytesWords, WitnessSending.encode_data, packBytes_wordsBytes, witWords_xs6,
    wordsBytes_length, length_leafWords, logWords, List.length_nil, List.flatMap_nil, List.cons_append,
    List.append_assoc, List.singleton_append]
  rw [show 8 * (2 + 4 * n) = 16 + 32 * n by ring]

/-- **The right child's output**: `16 + 32n`, the leaf witness from the columns at `colB` (stride `S`), `0`, then
the 597 window words of `σ_leaf` from `sLB`. -/
def rightOutIR (n colB S sLB : ℕ) : XIR :=
  .seq (.blk [.const rLV (toWord (16 + 32 * n))]) (.seq (.out rLV) (.seq (leafOutIR n colB S)
    (.seq (.blk [.const rLV 0]) (.seq (.out rLV) (outCpIR sLB 597)))))

theorem wf_rightOutIR (n colB S sLB : ℕ) : WF (rightOutIR n colB S sLB) :=
  ⟨by simp +decide [WF, Prim.dst, rLV], trivial, wf_leafOutIR n colB S, by simp +decide [WF, Prim.dst, rLV],
    trivial, wf_outCpIR sLB 597⟩

theorem noLoopT_rightOutIR (n colB S sLB : ℕ) : NoLoopT (rightOutIR n colB S sLB) :=
  ⟨trivial, trivial, noLoopT_leafOutIR n colB S, trivial, trivial, noLoopT_outCpIR sLB 597⟩

/-- **The exact cost**: `4819 + 28 n` steps. -/
theorem cost_rightOutIR (n colB S sLB t : ℕ) (hn : n < 2 ^ 64) :
    cost (rightOutIR n colB S sLB) t = 4819 + 28 * n := by
  simp [rightOutIR, cost, cost_leafOutIR n colB S t hn, cost_outCpIR sLB 597 t (by norm_num), blkSteps]
  omega

theorem outs_rightOutIR (n colB S sLB t : ℕ) (hn : n < 2 ^ 64) :
    outs (rightOutIR n colB S sLB) t = 601 + 4 * n := by
  simp only [rightOutIR, outs, outs_leafOutIR n colB S t hn, outs_outCpIR sLB 597 t (by norm_num)]
  omega

/-- **The right child's run**: it appends `signedWords (rightOf n q (sigOf M sLB))` for the columns
`q m r = M[colB + m·S + r]`, and writes registers only. -/
theorem rightOutIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n colB S sLB : ℕ} (hcol : regs ≤ colB)
    (hS : colB + 2 * n + 3 * S < 2 ^ 64) (hslr : regs ≤ sLB) (hsl : sLB + 597 < 2 ^ 64) :
    (semXIR I (rightOutIR n colB S sLB) s).o.toList = s.o.toList ++
      signedWords (rightOf n (fun m r => rd s.M (colB + m * S + r)) (sigOf (rd s.M) sLB)) ∧
    (∀ x, regs ≤ x → rd (semXIR I (rightOutIR n colB S sLB) s).M x = rd s.M x) ∧
    Inv (semXIR I (rightOutIR n colB S sLB) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  rw [signedWords_rightOf, sigWords_sigOf]
  simp only [rightOutIR, semXIR_seq]
  -- the length word
  have hM1 := inv_sem I (P := .blk [.const rLV (toWord (16 + 32 * n))]) (by simp +decide [WF, Prim.dst, rLV]) hM
  have k1 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).M x = rd s.M x :=
    fun x hx => by
      simp only [regs] at hx
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_ne (by simp only [rLV]; omega)
  have v1 : rd (semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).M rLV = toWord (16 + 32 * n) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [rLV]; omega)
  have o1 : (semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s = s1 at hM1 k1 v1 o1
  have e2 : semXIR I (.out rLV) s1 = ⟨s1.M, s1.o.push (toWord (16 + 32 * n))⟩ := by
    simp only [semXIR, v1]
  rw [e2]
  -- the leaf witness
  obtain ⟨l1, l2, l3⟩ := leafOutIR_sem I ⟨s1.M, s1.o.push (toWord (16 + 32 * n))⟩ hM1 hcol hS
  dsimp only at l1 l2 l3
  generalize semXIR I (leafOutIR n colB S) ⟨s1.M, s1.o.push (toWord (16 + 32 * n))⟩ = s2 at l1 l2 l3
  have hcolr : ∀ m r, rd s1.M (colB + m * S + r) = rd s.M (colB + m * S + r) :=
    fun m r => k1 _ (by simp only [regs] at hcol ⊢; omega)
  simp only [hcolr] at l1
  -- the zero word
  have hs2 := l3.1
  simp only [regs] at hs2
  have hM3 := inv_sem I (P := .blk [.const rLV 0]) (by simp +decide [WF, Prim.dst, rLV]) l3
  have k3 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rLV 0]) s2).M x = rd s2.M x := fun x hx => by
    simp only [regs] at hx
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (by simp only [rLV]; omega)
  have v3 : rd (semXIR I (.blk [.const rLV 0]) s2).M rLV = 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [rLV]; omega)
  have o3 : (semXIR I (.blk [.const rLV 0]) s2).o = s2.o := rfl
  generalize semXIR I (.blk [.const rLV 0]) s2 = s3 at hM3 k3 v3 o3
  have e4 : semXIR I (.out rLV) s3 = ⟨s3.M, s3.o.push 0⟩ := by simp only [semXIR, v3]
  rw [e4]
  -- the signature
  obtain ⟨c1, c2, c3⟩ := outCpIR_sem I ⟨s3.M, s3.o.push 0⟩ hM3 hslr hsl
  dsimp only at c1 c2 c3
  have hsig : wsAt (rd s3.M) sLB 597 = wsAt (rd s.M) sLB 597 := by
    simp only [wsAt]
    refine List.map_congr_left fun j _ => ?_
    have hx : regs ≤ sLB + j := by simp only [regs] at hslr ⊢; omega
    exact (k3 _ hx).trans ((l2 _ hx).trans (k1 _ hx))
  refine ⟨?_, fun x hx => (c2 x hx).trans ((k3 x hx).trans ((l2 x hx).trans (k1 x hx))), c3⟩
  rw [c1, Array.toList_push, o3, l1, Array.toList_push, o1, hsig]
  simp [toWord_zero', witWords_xs6]

/-! ## The left child (specification) -/

/-- **The trace on the stream lanes `W`** (FORMAT6 v2 §T, with the tag byte; season 1's `readTraceL` with the
schedule's query lengths `lens` of entries `1 … qS − 1`): `q₀` from lane 1's bytes 1–7 and lanes 2–5, then each
entry `|q|, q, a` from lane 6 on at its static lane (the length lanes are not read). -/
def readTrace6 (lens : List ℕ) (W : ℕ → Word) : Trace :=
  q0Ent W :: (walk 6 lens).map fun x => entAt W x.1 x.2

/-- One entry's contribution to the proof after the previous answer `prev`: a node query its half that is not
`prev`, a leaf query (a length in `leafLs`) its bytes, any other query its message after the 32-byte state. -/
def piece6 (leafLs : List ℕ) (prev : Digest) (e : ByteArray × Digest) : List UInt8 :=
  if e.1.data.toList.length = 64 then
    (if e.1.data.toList.take 32 = (Multiproof.TruncatedMerkle.trimDigest prev).toList then e.1.data.toList.drop 32 else e.1.data.toList.take 32)
  else if e.1.data.toList.length ∈ leafLs then e.1.data.toList
  else e.1.data.toList.drop 32

/-- The contributions of a run of entries. -/
def pieces6 (leafLs : List ℕ) : Digest → Trace → List UInt8
  | _, [] => []
  | prev, e :: tr => piece6 leafLs prev e ++ pieces6 leafLs e.2 tr

/-- **The proof a trace spells** (FORMAT6 v2.5 §3, §6): `HDR` from the seed `a₀ ‖ HDR` (its first 32 bytes
dropped), then every later entry's contribution; `q₀` contributes nothing. -/
def reassemble6 (leafLs : List ℕ) : Trace → Proof
  | _ :: sd :: tr => bArr (sd.1.data.toList.drop 32 ++ pieces6 leafLs sd.2 tr)
  | _ => bArr []

/-- **The left child**: the proof the stream's trace spells, the trace, the signature `σ'` at `sB`. The stream's
lanes are window words from `tB`. -/
def leftOf6 (lens leafLs : List ℕ) (W : ℕ → Word) (tB sB : ℕ) : Signed :=
  ⟨reassemble6 leafLs (readTrace6 lens fun u => W (tB + u)), readTrace6 lens (fun u => W (tB + u)), sigOf W sB⟩

/-- **The node witness** of BLUEPRINT §2.1 from the child's statement `c'`, the leaf statement `L`, the decoded tree
columns `q` and the decoded window `W`. -/
def nodeWit6 (lens leafLs : List ℕ) (c' L : Digest) (n : ℕ) (q : Cols) (W : ℕ → Word) (tB sB sLB : ℕ) : Wit :=
  .node c' L (leftOf6 lens leafLs W tB sB) (rightOf n q (sigOf W sLB))

/-- **The node witness's words**, in output order: tag, `c'`, `L`, the left child, the right child. -/
theorem witWords_nodeWit6 (lens leafLs : List ℕ) (c' L : Digest) (n : ℕ) (q : Cols) (W : ℕ → Word)
    (tB sB sLB : ℕ) :
    witWords (nodeWit6 lens leafLs c' L n q W tB sB sLB) = toWord 1 :: packBytes c'.toList ++
      packBytes L.toList ++ signedWords (leftOf6 lens leafLs W tB sB) ++
      (toWord (16 + 32 * n) :: leafWords n q ++ [toWord 0] ++ wsAt W sLB 597) := by
  rw [nodeWit6, witWords, signedWords_rightOf, sigWords_sigOf]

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

/-- An entry's proof words at lane `u`, by its length: a node's sibling, a leaf's lanes, a message's lanes. -/
def pieceSeg (leafLs : List ℕ) (u len : ℕ) : Seg :=
  if len = 64 then .sibc u else if len ∈ leafLs then .cp (u + 1) (len / 8) else .cp (u + 5) ((len - 32) / 8)

/-- The proof words of the entries from lane `u`. -/
def pSegs6 (leafLs : List ℕ) : ℕ → List ℕ → Seg
  | _, [] => .nil
  | u, len :: r => .cat (pieceSeg leafLs u len) (pSegs6 leafLs (u + 5 + len / 8) r)

/-- **The proof's segment**: the seed's message (lane 6's entry after its state), then the later entries. -/
def pSeg6 (leafLs : List ℕ) : List ℕ → Seg
  | [] => .nil
  | len :: r => .cat (.cp (6 + 5) ((len - 32) / 8)) (pSegs6 leafLs (6 + 5 + len / 8) r)

/-- **The left child's segment**: the proof's byte length, the proof, the trace. -/
def leftSeg (leafLs lens : List ℕ) : Seg :=
  .cat (.wd (toWord (8 * segLen false (pSeg6 leafLs lens)))) (.cat (pSeg6 leafLs lens) (trSeg6 lens))

/-! ## Their words -/

section Words

variable (W : ℕ → Word)

theorem segOut_cp0 (o n : ℕ) : segOut W false 0 (.cp o n) = wsAt W o n := by
  simp only [segOut, wsAt, Nat.zero_add]

theorem segOut_cat (x y : Seg) : segOut W false 0 (.cat x y) = segOut W false 0 x ++ segOut W false 0 y := rfl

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

/-- One entry's contribution, after the previous entry's answer (lanes `u − 4 … u − 1`). -/
theorem piece6_entAt (leafLs : List ℕ) (u len : ℕ) (h8 : len % 8 = 0) :
    piece6 leafLs (digW (wsAt W (u - 4) 4)) (entAt W u len) =
      wordsBytes (segOut W false 0 (pieceSeg leafLs u len)) := by
  have hq : (entAt W u len).1.data.toList = wordsBytes (wsAt W (u + 1) (len / 8)) := rfl
  have hl : (wordsBytes (wsAt W (u + 1) (len / 8))).length = len := by
    rw [wordsBytes_length, length_wsAt]; omega
  rw [piece6, hq, hl, pieceSeg]
  by_cases h64 : len = 64
  · subst h64
    have e8 : (64 : ℕ) / 8 = 8 := rfl
    simp only [e8, ↓reduceIte]
    have t1 : (wordsBytes (wsAt W (u + 1) 8)).take 32 = wordsBytes (wsAt W (u + 1) 4) := by
      rw [show (32 : ℕ) = 8 * 4 from rfl, wordsBytes_take, wsAt_take _ _ _ _ (by norm_num)]
    have t2 : (wordsBytes (wsAt W (u + 1) 8)).drop 32 = wordsBytes (wsAt W (u + 5) 4) := by
      rw [show (32 : ℕ) = 8 * 4 from rfl, wordsBytes_drop, wsAt_drop, show u + 1 + 4 = u + 5 by omega]
    let d := digW (wsAt W (u - 4) 4)
    let projected := (List.range 4).map (fun j => projectSiblingWord j (W (u - 4 + j)))
    have full : packBytes d.toList = wsAt W (u - 4) 4 := by
      rw [show d.toList = wordsBytes (wsAt W (u - 4) 4) from digW_toList (length_wsAt _ _ _),
        packBytes_wordsBytes]
    have pack : packBytes (Multiproof.TruncatedMerkle.trimDigest d).toList = projected := by
      apply List.ext_getElem
      · simp [projected, packBytes_digest_length]
      · intro k hk hk'
        have k4 : k < 4 := by simpa [projected] using hk'
        have eq := Multiproof.TruncatedMerkle.packed_trim_lane d k k4
        rw [full, List.getD_eq_getElem _ _ hk] at eq
        simp only [projected, List.getElem_map,List.getElem_range,projectSiblingWord]
        rw [eq]
        congr 1
        simp [wsAt,List.getD_eq_getElem?_getD,k4,Multiproof.TruncatedMerkle.projectLane]
    have t3 : (Multiproof.TruncatedMerkle.trimDigest d).toList = wordsBytes projected := by
      rw [← pack, Multiproof.TruncatedMerkle.wordsBytes_pack_digest]
    have hsib : segOut W false 0 (.sibc u) =
        if wsAt W (u + 1) 4 = projected then wsAt W (u + 5) 4 else wsAt W (u + 1) 4 := by
      simp only [segOut, wsAt, Nat.zero_add, projected]
      rfl
    rw [t1, t2, t3, hsib]
    by_cases he : wsAt W (u + 1) 4 = projected
    · rw [if_pos (congrArg wordsBytes he), if_pos he]
    · rw [if_neg (fun e => he (wordsBytes_inj e)), if_neg he]
  · simp only [h64, ↓reduceIte]
    by_cases hL : len ∈ leafLs
    · simp only [hL, ↓reduceIte, segOut_cp0]
    · simp only [hL, ↓reduceIte, segOut_cp0]
      rw [show (32 : ℕ) = 8 * 4 from rfl, wordsBytes_drop, wsAt_drop]
      congr 2 <;> omega

theorem pieces6_walk (leafLs : List ℕ) : ∀ (u : ℕ) (r : List ℕ), 4 ≤ u → (∀ len ∈ r, len % 8 = 0) →
    pieces6 leafLs (digW (wsAt W (u - 4) 4)) ((walk u r).map fun x => entAt W x.1 x.2) =
      wordsBytes (segOut W false 0 (pSegs6 leafLs u r))
  | _, [], _, _ => rfl
  | u, len :: r, hu, h8 => by
    have hn : (entAt W u len).2 = digW (wsAt W (u + 5 + len / 8 - 4) 4) := by
      rw [show u + 5 + len / 8 - 4 = u + 1 + len / 8 by omega]; rfl
    simp only [walk, List.map_cons]
    rw [pieces6, hn, pieces6_walk leafLs _ r (by omega) (fun l hl => h8 l (List.mem_cons_of_mem _ hl)),
      piece6_entAt W leafLs u len (h8 len (by simp)), pSegs6, segOut_cat, wordsBytes_append]

/-- **The proof's words**: the reassembled proof is the proof segment's words. -/
theorem reassemble6_words (leafLs lens : List ℕ) (h8 : ∀ len ∈ lens, len % 8 = 0) :
    (reassemble6 leafLs (readTrace6 lens W)).data.toList = wordsBytes (segOut W false 0 (pSeg6 leafLs lens)) := by
  cases lens with
  | nil => rfl
  | cons len0 r =>
    show (bArr ((entAt W 6 len0).1.data.toList.drop 32 ++ pieces6 leafLs (entAt W 6 len0).2
        ((walk (6 + 5 + len0 / 8) r).map fun x => entAt W x.1 x.2))).data.toList = _
    have hs : (entAt W 6 len0).1.data.toList.drop 32 = wordsBytes (wsAt W (6 + 5) ((len0 - 32) / 8)) := by
      rw [show (entAt W 6 len0).1.data.toList = wordsBytes (wsAt W (6 + 1) (len0 / 8)) from rfl,
        show (32 : ℕ) = 8 * 4 from rfl, wordsBytes_drop, wsAt_drop]
      congr 2 <;> omega
    have hp : pieces6 leafLs (entAt W 6 len0).2 ((walk (6 + 5 + len0 / 8) r).map fun x => entAt W x.1 x.2) =
        wordsBytes (segOut W false 0 (pSegs6 leafLs (6 + 5 + len0 / 8) r)) := by
      rw [← pieces6_walk W leafLs _ r (by omega) (fun l hl => h8 l (List.mem_cons_of_mem _ hl)),
        show 6 + 5 + len0 / 8 - 4 = 6 + 1 + len0 / 8 by omega]
      rfl
    rw [bArr_data, hs, hp, pSeg6, segOut_cat, segOut_cp0, wordsBytes_append]

/-- **The left child's words** from the segment (the proof's length, the proof, the trace). -/
theorem segOut_leftSeg (leafLs lens : List ℕ) (h8 : ∀ len ∈ lens, len % 8 = 0) :
    segOut W false 0 (leftSeg leafLs lens) =
      bytesWords (reassemble6 leafLs (readTrace6 lens W)).data.toList ++ logWords (readTrace6 lens W) := by
  rw [logWords_readTrace6 W lens h8, bytesWords, reassemble6_words W leafLs lens h8, packBytes_wordsBytes,
    wordsBytes_length, segOut_length]
  simp only [leftSeg, segOut, List.cons_append, List.nil_append]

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

theorem pSegs6_eq (leafLs : List ℕ) : ∀ (u : ℕ) (r : List ℕ), pSegs6 leafLs u r = segsF (pieceSeg leafLs) u r
  | _, [] => rfl
  | u, len :: r => by rw [pSegs6, segsF, pSegs6_eq leafLs _ r]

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

theorem shift_pieceSeg (leafLs : List ℕ) : Shift W (pieceSeg leafLs) := fun b u len => by
  unfold pieceSeg
  split_ifs
  · simp only [segOut, Nat.zero_add, Nat.add_assoc]
  · simp only [segOut, Nat.zero_add, Nat.add_assoc]
  · simp only [segOut, Nat.zero_add, Nat.add_assoc]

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

theorem segOut_segsF_shift {f : ℕ → ℕ → Seg} (hf : Shift W f) : ∀ (b u : ℕ) (L : List ℕ),
    segOut W false b (segsF f u L) = segOut W false 0 (segsF f (b + u) L)
  | _, _, [] => rfl
  | b, u, len :: r => by
    rw [segsF, segsF, segOut, segOut, hf, segOut_segsF_shift hf b _ r,
      show b + (u + 5 + len / 8) = b + u + 5 + len / 8 by omega]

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

/-- **The compressed proof segment**: the seed's message, then the blocks' pieces. -/
def pSegB (leafLs : List ℕ) (len0 : ℕ) (bs : List (ℕ × List (ℕ × ℕ))) : Seg :=
  .cat (.cp (6 + 5) ((len0 - 32) / 8)) (blksF (pieceSeg leafLs) (6 + 5 + len0 / 8) bs)

/-- **The compressed trace segment**: the count, `q₀`'s entry, the seed's entry, the blocks' entries. -/
def trSegB (len0 : ℕ) (bs : List (ℕ × List (ℕ × ℕ))) : Seg :=
  .cat (.wd (toWord ((len0 :: blkLens bs).length + 1))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4)
    (.cat (entSeg 6 len0) (blksF entSeg (6 + 5 + len0 / 8) bs)))))

/-- **The compressed left segment**: the proof's byte length, the proof, the trace. -/
def leftSegB (leafLs : List ℕ) (len0 : ℕ) (bs : List (ℕ × List (ℕ × ℕ))) : Seg :=
  .cat (.wd (toWord (8 * segLen false (pSegB leafLs len0 bs)))) (.cat (pSegB leafLs len0 bs) (trSegB len0 bs))

/-- **`segOut_leftSegB`**: the compressed segment denotes `leftSeg` of the unrolled lengths. -/
theorem segOut_leftSegB (W : ℕ → Word) (leafLs : List ℕ) (len0 : ℕ) (bs : List (ℕ × List (ℕ × ℕ))) :
    segOut W false 0 (leftSegB leafLs len0 bs) = segOut W false 0 (leftSeg leafLs (len0 :: blkLens bs)) := by
  have hp : ∀ W, segOut W false 0 (pSegB leafLs len0 bs) = segOut W false 0 (pSeg6 leafLs (len0 :: blkLens bs)) :=
    fun W => by
      rw [pSegB, pSeg6, segOut, segOut, segOut_blksF W (shift_pieceSeg W leafLs), pSegs6_eq]
  have ht : segOut W false 0 (trSegB len0 bs) = segOut W false 0 (trSeg6 (len0 :: blkLens bs)) := by
    simp only [trSegB, trSeg6, segOut_cat, trSegs6_eq, segsF, segOut_blksF W (shift_entSeg W)]
  have hl : segLen false (pSegB leafLs len0 bs) = segLen false (pSeg6 leafLs (len0 :: blkLens bs)) := by
    rw [← segOut_length (fun _ => 0) false _ 0, ← segOut_length (fun _ => 0) false _ 0, hp]
  rw [leftSegB, leftSeg, segOut_cat, segOut_cat, segOut_cat, segOut_cat, ht, hp, hl]

/-! ## The program -/

/-- The source base `oR := tB`, the segment base `0`, the kind flag `0`. -/
def leftPre (tB : ℕ) : XIR := .blk [.const oR (toWord tB), .const (oBd 0) (toWord 0), .const oKF 0]

/-- **The left child's output**: the segment `sg` over the stream from `tB` (at `P18` the compressed
`leftSegB`, which denotes `leftSeg`), then `σ'`'s 597 words from `sB`. -/
def leftOutIR (sg : Seg) (tB sB : ℕ) : XIR :=
  .seq (leftPre tB) (.seq (segIR apC 0 sg) (outCpIR sB 597))

/-- **`leftOutIR_sem`**: for a segment `sg` that denotes `leftSeg leafLs lens`, the program appends the left child's
signed file `signedWords (leftOf6 …)` and writes registers only. -/
theorem leftOutIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {sg : Seg} {lens leafLs : List ℕ} {tB sB : ℕ}
    (hX : okX sg = true) (hD : depthSeg sg ≤ 9)
    (hsg : ∀ W, segOut W false 0 sg = segOut W false 0 (leftSeg leafLs lens))
    (hl : ∀ len ∈ lens, len % 8 = 0 ∧ len < 2 ^ 32) (htr : regs ≤ tB) (htw : tB + (6 + lanesOf lens) < 2 ^ 40)
    (hsr : regs ≤ sB) (hsw : sB + 597 < 2 ^ 64) :
    (semXIR I (leftOutIR sg tB sB) s).o.toList =
      s.o.toList ++ signedWords (leftOf6 lens leafLs (rd s.M) tB sB) ∧
    (∀ x, regs ≤ x → rd (semXIR I (leftOutIR sg tB sB) s).M x = rd s.M x) ∧
    Inv (semXIR I (leftOutIR sg tB sB) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  have wpre : WF (leftPre tB) := by simp +decide [leftPre, WF, Prim.dst, oR, oBd, oKF]
  have r0 : rd (semXIR I (leftPre tB) s).M oR = toWord tB ∧ rd (semXIR I (leftPre tB) s).M (oBd 0) = toWord 0 ∧
      rd (semXIR I (leftPre tB) s).M oKF = 0 ∧ (semXIR I (leftPre tB) s).o = s.o ∧
      ∀ x, regs ≤ x → rd (semXIR I (leftPre tB) s).M x = rd s.M x := by
    simp only [leftPre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [oR, oBd, oKF]; omega)) only [rd_set_ne]
  obtain ⟨p0, b0, k0, o0, h0⟩ := r0
  have hc1 : Ctx s.M tB false (semXIR I (leftPre tB) s) :=
    ⟨inv_sem I wpre hM, size_sem I _ s, h0, p0, by simp [k0]⟩
  have hd : depthSeg sg + 0 ≤ 9 := hD
  have e2 := segIR_sem I apC (hA_apC htr (by omega)) sg 0 0 _ (okSeg_of_okX _ hX) hd hc1 b0
  have hc2 := ctx_segIR I apC sg 0 hd hc1
  simp only [leftOutIR, semXIR_seq]
  generalize semXIR I (segIR apC 0 sg) (semXIR I (leftPre tB) s) = s2 at e2 hc2
  obtain ⟨c1, c2, c3⟩ := outCpIR_sem I s2 hc2.inv hsr hsw
  refine ⟨?_, fun x hx => (c2 x hx).trans (hc2.heap x hx), c3⟩
  have hsig : wsAt (rd s2.M) sB 597 = wsAt (rd s.M) sB 597 := by
    simp only [wsAt]
    exact List.map_congr_left fun j _ => hc2.heap _ (by simp only [regs] at hsr ⊢; omega)
  have htr' : readTrace6 lens (src s.M apC tB) = readTrace6 lens fun u => rd s.M (tB + u) :=
    readTrace6_congr lens fun v hv => src_apC s.M (by omega)
  rw [c1, e2, o0, hsig, hsg, segOut_leftSeg _ leafLs lens fun len h => (hl len h).1, htr']
  simp only [signedWords, leftOf6, sigWords_sigOf, List.append_assoc]

/-! ## The exact cost -/

/-- **The exact cost**: the setup, the segment, `σ'`'s copy. -/
theorem cost_leftOutIR (sg : Seg) (tB sB t : ℕ) (hX : okX sg = true) :
    cost (leftOutIR sg tB sB) t = 4795 + segCost sg := by
  simp only [leftOutIR, leftPre, cost, cost_segIR_okX apC t _ 0 hX,
    cost_outCpIR sB 597 t (by norm_num), blkSteps, List.length_cons, List.length_nil]
  have h5 : (if 0 + 1 + 1 + 1 = 0 then 1 else 2 * (0 + 1 + 1 + 1) - 1) = 5 := rfl
  omega

end Lvm6.X

end ScopeLvm6XLeft
