-- New for P17F (LEAN stream, X): the final shape's replay front `frontIRG` (the twin of `Lvm6XTop.frontIR6`: the log
-- index, the chain scan `chain6 P17H`, the five Merkle inversions at `P17H`'s heights `22 … 18`, caps `2^[6,5,5,6,5]`,
-- cap offsets kernel-checked against the schedule), its structural facts and cost, the final shape's branch
-- `decGOf frontIRG descG` with `DecOkG` from the descent's obligations `DescOkG`, the level budget at `P17H`'s heights,
-- and the level-0 memory finding.
import Lvm6FXUnion
import Lvm6FXLen
import Lvm6XCostG
import Lvm6XFront6P18

/-!
# The front at `P17H`

* `htG = 22, 21, 20, 19, 18`, `lvG = 6, 5, 5, 6, 5`, `occG65` (46, 32, …), `capWG = 108, 7741, 13857, 17009, 19337`
  (byte offsets 824, 61,888, 110,816, 136,032, 154,656), `pLG = posL pzG = 22,304`, rows at `wBG` (inside `[2^27, 2^30)`).
* **`frontDG`** (kernel): `P17H`'s walk: messages are the chain's, contiguous, caps `(htG i, zp6 i + occG65 i)` at
  `8 (capWG i − 5)`, cap level `lvG i`, `occG65 i` occupied words. **`chainOK6_P17H`**, **`nCh6_P17H = 1045`**.
* **`frontIRG`** `= idxIR4 bX6 pLG ; chain6 P17H ; readsIRG`; `wf_frontIRG`, `noLoopT`, `outs`, **`cost_readsIRG`**
  (`888,429,084,742 + 4`, `≈ 2^39.7`), `sizeIR_frontIRG_le`, **`readG_sem`** (`read6IR_sem` at `P17H`).
* **`DescOkG descG`** (the descent's structural obligations, budget `descCostAt htG + 2^44`), **`decOkG_of`**:
  `DecOkG (decGOf frontIRG descG)`, so `computesU` applies; **`descCostG_le`** (`descCostAt htG ≈ 5.88·10^13 ≤ 2^46`),
  **`budgetG`**: the P17 level structure (6 rounds/191 columns, 4/128) at `htG` fits `descCostAt htG + 2^43`.
* **`level0G_overflow`**: the P17 descent's level-0 layout at height 22 does not fit `2^30` words; **`level0G_fits`**:
  a level-0 layout at height 22 fits `mem6 = 2^31`.
-/

set_option autoImplicit false

namespace Lvm6.X
def occG65 : ℕ → ℕ
  | 0 => 46
  | _ => 32
theorem occG65_le (i : ℕ) : occG65 i ≤ 46 := by unfold occG65; split <;> omega

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD

/-! ## The geometry at `P17H` -/

/-- Level `i`'s tree height at `P17H`. -/
def htG : ℕ → ℕ
  | 0 => 22
  | 1 => 21
  | 2 => 20
  | _ => 19

/-- Level `i`'s cap level at `P17H`. -/
def lvG : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 5
  | _ => 6

/-- Level `i`'s cap at `P17H`: tape word `5 + off/8` (`off` = 824, 61,888, 110,816, 136,032). -/
def capWG : ℕ → ℕ
  | 0 => 108
  | 1 => 7741
  | 2 => 13857
  | _ => 17009

/-- Level `i`'s rows at `P17H`: `occG65 i · 2^htG i` words from `wBG i`. -/
def wBG : ℕ → ℕ
  | 0 => 134217728
  | 1 => 327155712
  | 2 => 394264576
  | _ => 427819008

/-- The tape word of the log count at `P17H`. -/
def pLG : ℕ := 21008

/-- `pLG` is the log-count word of `pzG`-byte proofs. -/
theorem pLG_eq : pLG = posL pzG := rfl

/-- **The walk at `P17H`** (kernel): the chain's messages, contiguity, the caps at `capWG`, their levels. -/
theorem frontDG :
    (msgs6 P17H).drop 1 = msgsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H))
      (hdrLen P17H) 0 (opsOf P17H.levs (sched6 P17H)) ∧
    contigOp (V.capOfL P17H.levs) [] (V.widths (sched6 P17H)) 0 (opsOf P17H.levs (sched6 P17H)) = true ∧
    capsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H)) (hdrLen P17H)
      (opsOf P17H.levs (sched6 P17H)) = (List.range 4).map (fun i => (htG i, zp6 i + occG65 i, 8 * (capWG i - 5))) ∧
    (List.range 4).all (fun i => V.capOfL P17H.levs (htG i) (zp6 i + occG65 i) == lvG i &&
      V.occL P17H.levs (htG i) (zp6 i + occG65 i) == occG65 i && 5 ≤ capWG i) = true := by
  unfold msgs6
  decide +kernel

/-- **The chain's static facts at `P17H`.** -/
theorem chainOK6_P17H : ChainOK6 P17H := by
  refine ⟨?_, ?_, ?_⟩
  · unfold msgs6 msgOk6; decide +kernel
  · unfold nCh6 msgs6; decide +kernel
  · rw [piLen_P17H]; decide

/-- The chain has 1,030 targets at `P17H`. -/
theorem nCh6_P17H : nCh6 P17H = 1030 := by
  unfold nCh6 msgs6; decide +kernel

/-- **The rows' layout at `P17H`**: level `i`'s block `[wBG i, wBG i + occG65 i · 2^htG i)` is above `regs`, the blocks
are in increasing order, and the last ends below the log index `bX6 = 2^30`. -/
theorem rowsG_layout : regs ≤ wBG 0 ∧ (∀ i < 3, wBG i + occG65 i * 2 ^ htG i ≤ wBG (i + 1)) ∧
    wBG 3 + occG65 3 * 2 ^ htG 3 ≤ bX6 := by
  refine ⟨by decide, fun i hi => ?_, by decide⟩
  interval_cases i <;> decide

/-! ## The program -/

/-- **The reads of level `i` at `P17H`.** -/
def readGG (i bX pL capW wB : ℕ) : XIR := readGIR bX pL capW wB (2 ^ htG i) (htG i - lvG i) 0 (occG65 i)

/-- The four Merkle inversions at `P17H`. -/
def readsIRG : XIR :=
  .seq (readGG 0 bX6 pLG (capWG 0) (wBG 0)) (.seq (readGG 1 bX6 pLG (capWG 1) (wBG 1))
    (.seq (readGG 2 bX6 pLG (capWG 2) (wBG 2)) (readGG 3 bX6 pLG (capWG 3) (wBG 3))))

/-- **The final shape's replay**: the log index, the chain scan, the Merkle inversions. -/
def frontIRG : XIR := .seq (idxIR4 bX6 pLG) (.seq (chain6 P17H) readsIRG)

/-- Heights at `P17H` are at most `22`. -/
theorem htG_le (i : ℕ) : htG i ≤ 22 := by unfold htG; split <;> omega

/-- Cap levels are below the heights. -/
theorem lvG_le_htG (i : ℕ) : lvG i ≤ htG i := by
  match i with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [lvG, htG]

/-- **The exact cost of level `i`'s reads at `P17H`.** -/
theorem cost_readGG (i bX pL capW wB t : ℕ) :
    cost (readGG i bX pL capW wB) t = 14 + 2 ^ htG i * (6572 + 6532 * (htG i - lvG i) + 25 * occG65 i) := by
  have h1 : 2 ^ htG i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (htG_le i)
  have h2 := htG_le i
  have h3 := occG65_le i
  rw [readGG, cost_readGIR _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp

/-- **The four reads at `P17H`**: `864,236,339,256` steps (`≈ 2^39.65`), on every tape. -/
theorem cost_readsIRG (t : ℕ) : cost readsIRG t = 864236339256 + 3 := by
  simp only [readsIRG, cost, cost_readGG]
  norm_num [htG, lvG, occG65]

/-- The reads are well formed. -/
theorem wf_readsIRG : WF readsIRG :=
  ⟨wf_readGIR .., wf_readGIR .., wf_readGIR .., wf_readGIR ..⟩

/-- The reads have no tape loop. -/
theorem noLoopT_readsIRG : NoLoopT readsIRG :=
  ⟨noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR ..⟩

/-- The chain at `P17H` is well formed. -/
theorem wf_chain6G : WF (chain6 P17H) :=
  wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

/-- The front at `P17H` is well formed. -/
theorem wf_frontIRG : WF frontIRG := ⟨wf_idxIR4 _ _, wf_chain6G, wf_readsIRG⟩

/-- `sizeIR readsIRG`. -/
theorem sizeIR_readsIRG : sizeIR readsIRG = 2255 := by
  simp only [readsIRG, readGG, sizeIR, sizeIR_readGIR]

/-- The chain at `P17H` has at most `82,203` statements (`10 · 4 · 1046 + 283`). -/
theorem sizeIR_chain6G_le : sizeIR (chain6 P17H) ≤ 82203 := by
  have hn := chainOK6_P17H.nCh
  rw [chain6, sizeIR_chainIR, tab6_length]
  have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
  generalize nCh6 P17H = N at hn ⊢
  generalize sizeIR sd6 = D at hs ⊢
  omega

/-- **The final shape's branch** is at most `112,285` statements more than its descent. -/
theorem sizeIR_decGOf_le (descG : XIR) : sizeIR (decGOf frontIRG descG) ≤ sizeIR descG + 112285 := by
  have hc := sizeIR_chain6G_le
  have hi : sizeIR (idxIR4 bX6 pLG) = 294 := by
    simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    norm_num
  rw [decGOf, frontIRG, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIRG, sizeIR_outIR6, hi]
  omega

/-! ## The reads' semantics at `P17H` -/

/-- **The reads of level `i` at `P17H` compute the committed rows** (`read6IR_sem`'s twin at `htG`, `lvG`). -/
theorem readG_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {capW wB : ℕ} {cap : List Digest} (hcl : cap.length = 2 ^ lvG i)
    (hcw : capW + 4 * 2 ^ lvG i < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + occG65 i * 2 ^ htG i ≤ bX) :
    (∀ p < 2 ^ htG i, ∀ t < occG65 i,
      rdK (semXIR (extractorInput c π L).toArray (readGG i bX pL capW wB) s₂).M (wB + occG65 i * p + t) =
        (readRowG (htG i) (lvG i) 0 (occG65 i) L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + occG65 i * 2 ^ htG i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readGG i bX pL capW wB) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (readGG i bX pL capW wB) s₂).M (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readGG i bX pL capW wB) s₂).M := by
  have hlh := lvG_le_htG i
  have hh := htG_le i
  have hh2 : 2 ^ htG i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ htG i, q / 2 ^ (htG i - lvG i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := readGIR_sem hbX hbX2 hpL c π L hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := htG i) (lv := lvG i) (z := 0)
    (occ := occG65 i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occG65_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

/-! ## The final shape's branch -/

/-- The separate P17H budget retains its earlier five-term overestimate, independent of the P17S ladder. -/
def rdsG : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | _ => 4

/-- `K`-lanes decoded at level `i` (an upper bound at levels 1–4). -/
def lnsG : ℕ → ℕ
  | 0 => 130
  | 1 => 320
  | _ => 256

def descLvlGAt (ht : ℕ → ℕ) (i m : ℕ) : ℕ :=
  rdsG i * lamCost (ht i + 1) (ht i) m + lnsG i * laneCost (ht i + 1) (ht i) m

/-- **The descent's cost** over the five levels at heights `ht`, at `|S| = 2^ht i`. -/
def descCostGAt (ht : ℕ → ℕ) : ℕ :=
  descLvlGAt ht 0 (2 ^ ht 0) + descLvlGAt ht 1 (2 ^ ht 1) + descLvlGAt ht 2 (2 ^ ht 2) + descLvlGAt ht 3 (2 ^ ht 3) +
    descLvlGAt ht 4 (2 ^ ht 4)

/-- **The descent's structural obligations at `P17H`** (`DescOk6`'s twin, budget `descCostGAt htG + 2^44`). -/
structure DescOkG (descG : XIR) : Prop where
  wf : WF descG
  noLoopT : NoLoopT descG
  outs : ∀ t, outs descG t = 0
  cost : ∀ t, cost descG t ≤ descCostGAt htG + 2 ^ 44

/-- Level 0's decoder cost at `P17H`. -/
theorem descLvlG_0 : descLvlGAt htG 0 (2 ^ htG 0) ≤ 28000000000000 := by
  simp only [descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 1's decoder cost at `P17H`. -/
theorem descLvlG_1 : descLvlGAt htG 1 (2 ^ htG 1) ≤ 25000000000000 := by
  simp only [descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 2's decoder cost at `P17H`. -/
theorem descLvlG_2 : descLvlGAt htG 2 (2 ^ htG 2) ≤ 8300000000000 := by
  simp only [descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 3's decoder cost at `P17H`. -/
theorem descLvlG_3 : descLvlGAt htG 3 (2 ^ htG 3) ≤ 3800000000000 := by
  simp only [descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 4's decoder cost at `htG 4 = 19` (no level 4 at `P17H`; `descCostGAt` sums five levels, an overcount). -/
theorem descLvlG_4 : descLvlGAt htG 4 (2 ^ htG 4) ≤ 3800000000000 := by
  simp only [descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- **The descent budget at `P17H` fits `2^46`** (`descCostGAt htG` counts a fifth level at height 19). -/
theorem descCostG_le : descCostGAt htG ≤ 2 ^ 46 := by
  have := descLvlG_0; have := descLvlG_1; have := descLvlG_2; have := descLvlG_3; have := descLvlG_4
  simp only [descCostGAt]; omega

/-- **The level budget at `P17H`'s heights** with `P17`'s level structure (6 rounds and 191 columns at level 0, 4 and
128 at levels 1–4) and `finCap`: `65,833,957,740,816 ≤ descCostGAt htG + 2^43 = 67,642,697,975,930`. -/
theorem budgetG :
    lvBAt htG 0 6 191 6 + lvBAt htG 1 4 128 1 + lvBAt htG 2 4 128 1 + lvBAt htG 3 4 128 1 +
      finCap + 5 ≤ descCostGAt htG + 2 ^ 43 := by
  simp only [lvBAt, descCostGAt, descLvlGAt, rdsG, lnsG, htG, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC,
    wtabC, trCap, ldCap, finCap]
  norm_num

/-- **The final shape's branch is within `cost_dec6_le`'s bound** whenever the descent is within its budget. -/
theorem cost_decGOf_le {descG : XIR} (hD : DescOkG descG) (t : ℕ) :
    cost (decGOf frontIRG descG) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hr := cost_readsIRG t
  have hd := hD.cost t
  have hc := cost_chain6 P17H t
  have hn := chainOK6_P17H.nCh
  have hdl := descCostG_le
  rw [cost_sd6] at hc
  have e : cost (decGOf frontIRG descG) t = cost (idxIR4 bX6 pLG) t + (cost (chain6 P17H) t + cost readsIRG t + 1) +
      1 + (cost descG t + cost outIR6 t + 1) + 1 := rfl
  rw [e, cost_idxIR4, hr, cost_outIR6, hc]
  have h47 : (2 : ℕ) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
  have h46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num
  have h44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have h11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  rw [h47]
  rw [h46] at hdl
  rw [h44] at hd
  rw [h11] at hn
  generalize descCostGAt htG = D at hd hdl
  generalize nCh6 P17H = N at hn ⊢
  generalize cost descG t = cd at hd ⊢
  omega

/-- **The final shape's branch obligations from the descent's**: `DecOkG (decGOf frontIRG descG)`. -/
theorem decOkG_of {descG : XIR} (hD : DescOkG descG) : DecOkG (decGOf frontIRG descG) where
  wf := ⟨wf_frontIRG, hD.wf, wf_outIR6⟩
  safe c π L hs hq ht := by
    refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIRG)))
      (.seq (safe_of_noLoopT hD.noLoopT) (safe_of_noLoopT noLoopT_outIR6))
    · exact safe_idxIR4 _ _ (by simp only [pLG]; norm_num) (tape_count_le4 c π L (hs_posL hs) ht)
    · exact safe_chainIR c π L (hs_posL (hs.trans pzG_eq)) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
        (nw_sd6 _ (by decide) (by decide) (by decide))
  cost := cost_decGOf_le hD
  outs t := by
    have h1 := outs_outIR6 t
    simp only [decGOf, frontIRG, readsIRG, readGG, chain6, outs, outs_idxIR4, outs_readGIR, hD.outs,
      outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
    omega

/-- **`computesU` with the final shape's front**: for any `P17` descent with `DescOk6` and any `P17H` descent with
`DescOkG`, the union extractor computes `EXU` within `fuel6`. -/
theorem computesUG (A : Digest → Digest → Signed → Bool) {DD descG : XIR} (hD : DescOk6 DD) (hG : DescOkG descG) :
    Computes (extXU DD (decGOf frontIRG descG)) (EXU A DD (decGOf frontIRG descG)) fuel6 :=
  computesU A hD (decOkG_of hG)

/-- **`sizeU` with the deployed `P17` descent and the final shape's front**: a `P17H` descent of at most `287,715`
statements fits `progCap` (the deployed `P17` descent has `192,674`). -/
theorem sizeUG {descG : XIR} (h : sizeIR descG ≤ 287715) :
    (extXU (.seq fillIR (descX6 (LvD FDep) finX)) (decGOf frontIRG descG)).body.size ≤ progCap :=
  sizeU_FDep (by have := sizeIR_decGOf_le descG; omega)

/-! ## The level-0 memory finding -/

/-- **The `P17` descent's level-0 layout does not fit `2^30` words at height 22.** In `LvD`/`grpsOK`, round `r` of
level 0 (domain `2^ℓ`, `ℓ = ht`) reads buffer `J − r` (`2 · 2^r · 2^ℓ` words) and writes buffer `J − 1 − r`
(`n + 2 · 2^(1+r) · (2^ℓ − 1)` words), both below the scratch `B`; the 67 columns of stride `strD ≥ 2^ℓ` lie above
`fdEnd B ℓ ≤ colBD`, and `colBD + 67 · strD ≤ 2^30` (`layoutD`). At `ℓ = 22` the last round (`r = 5`) alone needs
`2^28 + (2^29 − 128)` buffer words, and the columns `67 · 2^22`: `1,086,324,608 > 2^30 = 1,073,741,824`, before the
level-0 rows (`46 · 2^22`) and the scratch. So the twin descent at `P17H` does not fit the former `2^30`-word memory;
`mem6` is now `2^31` (`level0G_fits`). -/
theorem level0G_overflow :
    2 * 2 ^ 5 * 2 ^ 22 + 2 * 2 ^ (1 + 5) * (2 ^ 22 - 1) + 67 * 2 ^ 22 = 1086324608 ∧ 2 ^ 30 < 1086324608 := by
  decide

/-- **A level-0 layout at height 22 inside `mem6 = 2^31`** (all regions disjoint and ascending, as `LvD` orders them):
rows `[2^27, 2^27 + 46·2^22)`, the seven buffers `bsz 22 0 6 k` contiguous from `2^29`, the tables (64 words), the
scratch `[B, fdEnd B 22)` and the 67 columns of stride `2^22`, ending at `1,929,384,064 < 2^31` (`218,099,584` words to
spare, for levels 1–4's columns, whose buffers may overlap level 0's as at `P17`). -/
theorem level0G_fits :
    2 ^ 27 + 46 * 2 ^ 22 ≤ 2 ^ 29 ∧
    2 ^ 29 + (bsz 22 0 6 0 + bsz 22 0 6 1 + bsz 22 0 6 2 + bsz 22 0 6 3 + bsz 22 0 6 4 + bsz 22 0 6 5 +
      bsz 22 0 6 6) + 128 = 1602224256 ∧
    fdEnd 1602224256 22 = 1648365696 ∧ 1648365696 + 67 * 2 ^ 22 = 1929384064 ∧ 1929384064 < mem6 := by
  decide

end Lvm6.X
