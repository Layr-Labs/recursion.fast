-- New for H6 (L2, shape B): the shape-B branch's front (the log index, the Fiat–Shamir chain scan of `sched6B P17B`,
-- the four Merkle inversions at the caps `capWB`, read off `sched6B P17B`'s layout) and the branch's obligations
-- `DecOkB (decBOf frontIRB descB)`.
import Lvm6XBDesc
import Lvm6UnionBExt
import Lvm6FormatP17B

/-!
# The front at shape B

* `msgsB` (the chain's messages over `sched6B P17B`), `nChB` (`554`), `tabB`, **`chainB`**, **`chainOKB`**.
* `occB` (`lanesB = 23`, then `32`), `zpB` (`64 − lanesB = 41`, then `0`: `levsB`, a 64-word level-0 row),
  **`capWB`** `= 194, 2637, 7638, 10822` (byte offsets 1,512, 21,056, 61,064, 86,536: §6.1's cap after `HDR` and
  `p_B`, then the caps of levels 1–3), `pLB = posL pzB = 15,145`, rows at `XGB.wB6`.
* **`frontDB`** (kernel): the walk at `P17B`: messages are the chain's, contiguous, caps `(ht i, zpB i + occB i)` at
  `8 (capWB i − 5)`, cap level `lv i`, `occB i` occupied words.
* **`frontIRB`** `= idxIR4 bX6 pLB ; chainB ; readsIRB`; `wf`, `cost_readsIRB`, sizes.
* **`cost_decBOf_le`**, **`decOkB_of`**: `DescOkG descB → DecOkB (decBOf frontIRB descB)`;
  **`computesU3B`**, **`sizeU3B`**.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-! ## The chain at shape B -/

/-- **The chain's messages at shape B**: the seed (`HDR`), then `sched6B P17B`'s draws. -/
def msgsB : List (ℕ × ℕ) := seedMsg6 P17B :: msgsAux (levsB P17B) (sched6B P17B) (hdrLen P17B) 0

/-- The message of chain position `p ≥ 1`. -/
def msgB (p : ℕ) : ℕ × ℕ := msgsB.getD (p - 1) (0, 0)

/-- The scan's targets: `q₀` and one per message. -/
def nChB : ℕ := msgsB.length + 1

/-- A message is lane-aligned, inside a `pzB`-byte proof and its query within `queryCap`. -/
def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzB && 32 + m.2 ≤ queryCap

/-- One table entry (`chain6`'s at shape B). -/
def tabEntB (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + (msgB p).1 / 8), 0, 0]

/-- **The table at shape B.** -/
def tabB : List Word := (List.range (nChB + 1)).flatMap tabEntB

/-- **The chain program at shape B.** -/
def chainB : XIR := chainIR (posL pzB) nChB tabB sd6

/-- `pzB` is `P17B`'s proof length. -/
theorem pzB_eq : pzB = piLenOfB P17B := piLen_P17B.symm

/-- **The chain's static facts at shape B.** -/
theorem chainOKB : msgsB.all msgOkB = true ∧ nChB = 554 ∧ pzB < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel

theorem tabB_length : tabB.length = 4 * (nChB + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap tabEntB).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntB p).length = 4 := fun p => by unfold tabEntB; split <;> rfl
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

/-! ## The geometry at shape B -/

/-- Level `i`'s occupied words at shape B (`lanesB = 23` lanes at level 0, SPEC-B′ T0 §4). -/
def occB : ℕ → ℕ
  | 0 => lanesB
  | _ => 32

/-- Level `i`'s zero words before the occupied ones (`levsB`: level 0's committed row is 64 words, the `lanesB` lanes
at its end, so `41` zero words). -/
def zpB : ℕ → ℕ
  | 0 => 64 - lanesB
  | _ => 0

/-- Level `i`'s cap at shape B: tape word `5 + off/8`. -/
def capWB : ℕ → ℕ
  | 0 => 194
  | 1 => 2637
  | 2 => 7638
  | _ => 10822

/-- Level `i`'s tree height at shape B. -/
def htB : ℕ → ℕ
  | 0 => 23
  | 1 => 22
  | 2 => 21
  | _ => 20

/-- Level `i`'s cap level at shape B. -/
def lvB : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- Level `i`'s rows at shape B (identical to `XGB.wB6`). -/
def wBB : ℕ → ℕ
  | 0 => 134217728
  | 1 => 327155712
  | 2 => 595591168
  | _ => 662700032

/-- The log index base at shape B (`wBB 3 + 32 · 2^20`). -/
def bXB : ℕ := 696254464

theorem htB_le (i : ℕ) : htB i ≤ 23 := by unfold htB; split <;> omega

theorem lvB_le_htB (i : ℕ) : lvB i ≤ htB i := by
  match i with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [lvB, htB]

/-- The tape word of the log count at shape B. -/
def pLB : ℕ := 15145

theorem pLB_eq : pLB = posL pzB := rfl

/-- The openings of level `i` at shape B. -/
def tPB (i : ℕ) : ℕ := ((levsB P17B).getD i default).t

/-- **The walk at shape B** (kernel): the chain's messages, contiguity, the caps at `capWB`, their levels. -/
theorem frontDB :
    msgsB.drop 1 = msgsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
      (hdrLen P17B) 0 (opsOf (levsB P17B) (sched6B P17B)) ∧
    contigOp (V.capOfL (levsB P17B)) [] (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)) = true ∧
    capsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) (hdrLen P17B)
      (opsOf (levsB P17B) (sched6B P17B)) = (List.range 4).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) ∧
    (List.range 4).all (fun i => V.capOfL (levsB P17B) (htB i) (zpB i + occB i) == lvB i &&
      V.occL (levsB P17B) (htB i) (zpB i + occB i) == occB i && 5 ≤ capWB i) = true := by
  unfold msgsB
  decide +kernel

theorem occB_le (i : ℕ) : occB i ≤ 32 := by unfold occB lanesB; split <;> omega

/-- **The rows' layout at shape B**: level `i`'s block `[wBB i, wBB i + occB i · 2^htB i)` below `bXB`. -/
theorem rowsB_layout : regs ≤ wBB 0 ∧ (∀ i < 3, wBB i + occB i * 2 ^ htB i ≤ wBB (i + 1)) ∧
    wBB 3 + occB 3 * 2 ^ htB 3 ≤ bXB := by
  refine ⟨by decide, fun i hi => ?_, by decide⟩
  interval_cases i <;> decide

/-! ## The program -/

/-- **The reads of level `i` at shape B.** -/
def readGB (i bX pL capW wB : ℕ) : XIR := readGIR bX pL capW wB (2 ^ htB i) (htB i - lvB i) 0 (occB i)

/-- The four Merkle inversions at shape B. -/
def readsIRB : XIR :=
  .seq (readGB 0 bXB pLB (capWB 0) (wBB 0)) (.seq (readGB 1 bXB pLB (capWB 1) (wBB 1))
    (.seq (readGB 2 bXB pLB (capWB 2) (wBB 2)) (readGB 3 bXB pLB (capWB 3) (wBB 3))))

/-- **The shape-B replay**: the log index, the chain scan, the Merkle inversions. -/
def frontIRB : XIR := .seq (idxIR4 bXB pLB) (.seq chainB readsIRB)

theorem cost_readGB (i bX pL capW wB t : ℕ) :
    cost (readGB i bX pL capW wB) t = 14 + 2 ^ htB i * (6572 + 6532 * (htB i - lvB i) + 25 * occB i) := by
  have h1 : 2 ^ htB i ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (htB_le i)
  have h2 := htB_le i
  have h3 := occB_le i
  rw [readGB, cost_readGIR _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp

/-- **The four reads at shape B**, on every tape. -/
theorem cost_readsIRB (t : ℕ) : cost readsIRB t = 2374332579896 + 3 := by
  simp only [readsIRB, cost, cost_readGB]
  norm_num [htB, lvB, occB, lanesB]

theorem wf_readsIRB : WF readsIRB := ⟨wf_readGIR .., wf_readGIR .., wf_readGIR .., wf_readGIR ..⟩

theorem noLoopT_readsIRB : NoLoopT readsIRB :=
  ⟨noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR ..⟩

theorem wf_chainB : WF chainB := wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_frontIRB : WF frontIRB := ⟨wf_idxIR4 _ _, wf_chainB, wf_readsIRB⟩

theorem sizeIR_readsIRB : sizeIR readsIRB = 2255 := by
  simp only [readsIRB, readGB, sizeIR, sizeIR_readGIR]

theorem sizeIR_chainB : sizeIR chainB ≤ 27500 := by
  have hn := chainOKB.2.1
  rw [chainB, sizeIR_chainIR, tabB_length, hn]
  have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
  omega

/-- **The shape-B branch** is at most `73,114` statements more than its descent. -/
theorem sizeIR_decBOf_le (descB : XIR) : sizeIR (decBOf frontIRB descB) ≤ sizeIR descB + 73114 := by
  have hc := sizeIR_chainB
  have hi : sizeIR (idxIR4 bXB pLB) = 294 := by
    simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    norm_num
  rw [decBOf, frontIRB, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIRB, sizeIR_nodeOutIRB, hi]
  omega

/-! ## The branch's obligations -/

/-- **The shape-B branch is within `cost_dec6_le`'s bound** whenever the descent meets `DescOkGB`. -/
theorem cost_decBOf_le {descB : XIR} (hD : DescOkGB descB) (t : ℕ) :
    cost (decBOf frontIRB descB) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hr := cost_readsIRB t
  have hd := hD.cost t
  have hc : cost chainB t = 34 + 9 * tabB.length + cost sd6 t + t / 5 * 24 + t * 168 := cost_chainIR _ _ _ _ _
  rw [cost_sd6, tabB_length, chainOKB.2.1] at hc
  have e : cost (decBOf frontIRB descB) t = cost (idxIR4 bXB pLB) t + (cost chainB t + cost readsIRB t + 1) +
      1 + (cost descB t + cost nodeOutIRB t + 1) + 1 := rfl
  rw [e, cost_idxIR4, hr, cost_nodeOutIRB, hc]
  have h47 : (2 : ℕ) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
  have h47b : (2 : ℕ) ^ 47 - 2 ^ 42 = 136339441844224 := by norm_num
  rw [h47]
  rw [h47b] at hd
  generalize cost descB t = cd at hd ⊢
  omega

/-- **The shape-B branch's obligations from the descent's**: `DecOkB (decBOf frontIRB descB)`. -/
theorem decOkB_of {descB : XIR} (hD : DescOkGB descB) : DecOkB (decBOf frontIRB descB) where
  wf := ⟨wf_frontIRB, hD.wf, wf_nodeOutIRB⟩
  safe c π L hs hq ht := by
    refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIRB)))
      (.seq (safe_of_noLoopT hD.noLoopT) (safe_of_noLoopT noLoopT_nodeOutIRB))
    · exact safe_idxIR4 _ _ (by simp only [pLB]; norm_num) (tape_count_le4 c π L (hs_posL hs) ht)
    · exact safe_chainIR c π L (hs_posL hs) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
        (nw_sd6 _ (by decide) (by decide) (by decide))
  cost := cost_decBOf_le hD
  outs t := by
    have h1 := outs_nodeOutIRB t
    simp only [decBOf, frontIRB, readsIRB, readGB, chainB, outs, outs_idxIR4, outs_readGIR, hD.outs,
      outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
    omega

/-- **`computesU3` with the shape-B front.** -/
theorem computesU3B (A : Digest → Digest → Signed → Bool) {DD decG descB : XIR} (hD : DescOk6 DD)
    (hG : DecOkG decG) (hB : DescOkGB descB) :
    Computes (extXU3 DD decG (decBOf frontIRB descB)) (EXU3 A DD decG (decBOf frontIRB descB)) fuel6 :=
  computesU3 A hD hG (decOkB_of hB)

/-- The deployed `P17` descent's statements (kernel evaluation; the docstring of `sizeUG` gives `192,674`). -/
theorem sizeIR_descX6D : sizeIR (descX6 (LvD FDep) finX) ≤ 200000 := by decide +kernel

/-- **`sizeU3` at the deployed `P17` and `P17H` descents with the shape-B front**: a shape-B descent of at most
`300,000` statements fits `progCap`. -/
theorem sizeU3B {descB : XIR} (h : sizeIR descB ≤ 300000) :
    (extXU3 (.seq fillIR (descX6 (LvD FDep) finX)) (decGOf frontIRG XG.descG) (decBOf frontIRB descB)).body.size ≤
      progCap := by
  refine sizeU3 ?_
  have h1 := sizeIR_dec6_le (.seq fillIR (descX6 (LvD FDep) finX))
  have h2 : sizeIR (.seq fillIR (descX6 (LvD FDep) finX)) = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 :=
    sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := sizeIR_descX6D
  have h3 := sizeIR_decGOf_le XG.descG
  have h4 := XG.sizeIR_descG
  have h4a := XG.sizeIR_fillIR
  have h4b := XG.sizeIR_descX6G
  have h4e : sizeIR XG.descG = sizeIR XG.fillIR + sizeIR (XG.descX6 (XG.LvD FDep) XG.finX) + 1 := by rw [XG.descG, sizeIR_seq]
  have h5 := sizeIR_decBOf_le descB
  generalize sizeIR (dec6 (.seq fillIR (descX6 (LvD FDep) finX))) = a at h1 ⊢
  generalize sizeIR (.seq fillIR (descX6 (LvD FDep) finX)) = b at h1 h2
  generalize sizeIR (decGOf frontIRG XG.descG) = g at h3 ⊢
  generalize sizeIR XG.descG = gd at h3 h4 h4e
  generalize sizeIR (decBOf frontIRB descB) = e at h5 ⊢
  omega

end Lvm6.XB
