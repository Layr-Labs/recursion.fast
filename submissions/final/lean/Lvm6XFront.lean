import PackedBundle0208
import Lvm6XCost
import PackedBundle0156Part1
import PackedBundle0123
import Lvm6VHdr
import PackedBundle0116
import PackedBundle0116Part1
import Lvm6StmtPhase
import LvmVEqCodec

section BroadLvm6XTop
-- lvm6 X5 (BLUEPRINT v3 §3, §5 T8; X2 §4 item 3): the whole extractor program of lvm6, its specification `EX6`,
-- `computes6` (fuel `2^47 + 8192 t`, memory `2^31 + 3t`) and `ext_eq6` against `ExtSpec6` (the pinned member of
-- the opening's candidates). The frame is season 1's `LvmXComputes` (`extIRWith`, `Safe`, `den_of_run`) and
-- `Lvm6WOnly.eden_W`, with lvm6's memory and fuel.







/-!
# The extractor `extX6`, `computes6`, `ext_eq6`

**The program** (`extIRWith pz6 (dec6 descX)`, season 1's parse: the `W` branch on byte 0 `≠ 'S'`, which is
`isS`; the `S` branch at `|π| = pz6 = piLenOf P17 = 230,424`; PORT17 X1):

1. `frontIR6`: the log index (`idxIR4` at `bX6 = 2^31`), the chain scan `chain6 P17` (1,055 targets), the Merkle
   inversion of the five commitments (`read6IR i` at `capW6 i`, rows from `wB6 i`);
2. `descX`: the descent over FD1 per level (X4's `roundIR` per round, with the loaders and level transitions not yet
   written): **a parameter** with the structural facts `DescOk6` (well formed, no `loopT`, no output, cost
   `≤ descCost6 + 2^43`);
3. `outIR6`: the tree inversion's output, by header word `b`: `leafOutIR 2^17 colB6 2^18` or `nodeOutIR`.

**`computes6`** (`DescOk6 descX →`): `Computes (extX6 descX) (EX6 descX) fuel6`, through `budget6`.
**`ext_eq6`** (`K.ext = ExtSpec6 I`, `SFront6 … →`): `ExtEq6 (EX6 descX) K`. `SFront6` holds the facts not
proved here, as named fields: the accepted length (V1), the header words on the tape (V1/F1, pure bytes), the
goodness of every level's challenges on accepting logs (`goodL`: W1's doom chain, X4's `GoodL`) and the descent's
result under it (`descends`: X2's readers and chain, X4's `descD_correct`/`roundIR_sem`, W1's deployed instance
`hdom`/`E2` basis/`TailIface`, the loaders, the level transitions). Everything else (dispatch, output stage,
stack-to-witness bridge, decoding of the output words) is proved.

**`size_extX6`** (X6a, F-X5 fixed: the left segment is `rep`s over runs and blocks, `leftSegD`, 16,223 statements
instead of 1,525,793): `extX6 descX` is within `progCap = 2^20` statements whenever the descent has at most `2^19`
(the rest is at most 112,285 statements: the chain scan at most 82,203, the node output 26,849; `P17`).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile (Ev)

/-! ## Constants -/

/-- The fixed memory `2^31` words. -/ def mem6 : ℕ := 2147483648
/-- The `S` proof size at `P17` (Strike 2B-RMFE: `M = 22`, zero-midstate `16:1` RMFE tree + multi-segment sponge). -/ def pz6 : ℕ := 170616
/-- The tape word of the log count. -/ def pL6 : ℕ := 21332
/-- The log index's base (above the fixed memory). -/ def bX6 : ℕ := 2147483648

theorem pz6_eq : pz6 = piLenOf P17 := Lvm6.piLen_P17.symm
theorem pL6_eq : pL6 = posL pz6 := rfl

/-- Level `i`'s rows: `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 268435456
  | 2 => 301989888
  | 3 => 318767104
  | _ => 327155712

/-- Level `i`'s cap: tape word `5 + off/8`, `off` its byte offset in `π` (`hdrLen P17 + bytesOf` of the items
before `cap i`: 824, 59,968, 133,616, 159,216, 179,440 at `P17`, all `≡ 0 mod 8`; `frontD`). -/
def capW6 : ℕ → ℕ
  | 0 => 108
  | 1 => 7568
  | 2 => 13680
  | 3 => 19907
  | _ => 22435

/-! ## The program -/

/-- The five Merkle inversions. -/
def readsIR6 : XIR :=
  .seq (read6IR 0 bX6 pL6 (capW6 0) (wB6 0)) (.seq (read6IR 1 bX6 pL6 (capW6 1) (wB6 1))
    (read6IR 2 bX6 pL6 (capW6 2) (wB6 2)))

/-- **Replay**: the log index, the chain scan, the Merkle inversions. -/
def frontIR6 : XIR := .seq (idxIR4 bX6 pL6) (.seq (chain6 P17) readsIR6)

/-- The header word `b`. -/ def rB6 : ℕ := 236

/-- **The output**: by `b` (tape word 6), the leaf witness or the node witness. -/
def outIR6 : XIR := .seq (readAt rB6 6) (.ite rB6 nodeOutIR (leafOutIR nD treeColB6 treeStride6))

/-- **The `S` branch** with the descent `descX`. -/
def dec6 (descX : XIR) : XIR := .seq frontIR6 (.seq descX outIR6)

/-- The extractor's IR. -/
def extIR6 (descX : XIR) : XIR := extIRWith pz6 (dec6 descX)

/-- **The extractor program** (`2^31 + 3t` words). -/
def extX6 (descX : XIR) : XProg := toProg mem6 mpwX (extIR6 descX)

/-- **The extractor specification**: the program's denotation on an `S` proof, the witness-sending decoder on a
`W` proof. -/
def EX6 (descX : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then Eden mem6 mpwX (extIR6 descX) c π L else decode π

/-- **The descent's structural obligations** (X4's `roundIR` per round, the loaders, the copies to `colB6`). -/
structure DescOk6 (descX : XIR) : Prop where
  wf : WF descX
  noLoopT : NoLoopT descX
  outs : ∀ t, outs descX t = 0
  cost : ∀ t, cost descX t ≤ descCost6 + 2 ^ 43

/-! ## Structure -/

theorem wf_readsIR6 : WF readsIR6 :=
  ⟨wf_read6IR .., wf_read6IR .., wf_read6IR ..⟩

theorem noLoopT_readsIR6 : NoLoopT readsIR6 :=
  ⟨noLoopT_read6IR .., noLoopT_read6IR .., noLoopT_read6IR ..⟩

theorem wf_chain6 : WF (chain6 P17) :=
  wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_frontIR6 : WF frontIR6 := ⟨wf_idxIR4 _ _, wf_chain6, wf_readsIR6⟩

theorem wf_outIR6 : WF outIR6 :=
  ⟨by simp +decide [readAt, WF, Prim.dst, rA, rB6], wf_nodeOutIR, wf_leafOutIR _ _ _⟩

theorem noLoopT_outIR6 : NoLoopT outIR6 :=
  ⟨by simp [readAt, NoLoopT], noLoopT_nodeOutIR, noLoopT_leafOutIR _ _ _⟩

theorem wf_dec6 {descX : XIR} (hD : DescOk6 descX) : WF (dec6 descX) := ⟨wf_frontIR6, hD.wf, wf_outIR6⟩

theorem cost_readsIR6 (t : ℕ) : cost readsIR6 t = 352315113514 + 2 := by
  simp only [readsIR6, cost, cost_read6IR]
  norm_num [readCost6]

theorem cost_outIR6 (t : ℕ) : cost outIR6 t = 6944105 := by
  simp only [outIR6, readAt, cost, cost_nodeOutIR, cost_leafOutIR nD treeColB6 treeStride6 t (by simp only [nD]; norm_num),
    blkSteps, List.length_cons, List.length_nil]
  simp only [nD]
  norm_num

theorem outs_outIR6 (t : ℕ) : outs outIR6 t ≤ 597035 := by
  have h := outs_nodeOutIR t
  simp only [outIR6, readAt, outs, outs_leafOutIR nD treeColB6 treeStride6 t (by simp only [nD]; norm_num)]
  simp only [nD]
  omega

/-- **The `S` branch's cost**: the readers (`cost6_reads`), the descent within `descCost6 + 2^43` (`descCost6_le`), the
rest in `budget6`'s `x ≤ 2^44` and `8000 t`. -/
theorem cost_dec6_le {descX : XIR} (hD : DescOk6 descX) (t : ℕ) :
    cost (dec6 descX) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hr := cost_readsIR6 t
  have hd := hD.cost t
  have hc := cost_chain6 P17 t
  have hn := chainOK6_P17.nCh
  have hdl := descCost6_le
  rw [cost_sd6] at hc
  have e : cost (dec6 descX) t = cost (idxIR4 bX6 pL6) t + (cost (chain6 P17) t + cost readsIR6 t + 1) + 1 +
      (cost descX t + cost outIR6 t + 1) + 1 := rfl
  rw [e, cost_idxIR4, hr, cost_outIR6, hc]
  have h47 : (2 : ℕ) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
  have h45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have h43 : (2 : ℕ) ^ 43 = 8796093022208 := by norm_num
  have h11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  rw [h47]
  rw [h45] at hdl
  rw [h43] at hd
  rw [h11] at hn
  generalize descCost6 = D at hd hdl
  generalize nCh6 P17 = N at hn ⊢
  generalize cost descX t = cd at hd ⊢
  omega

theorem outs_dec6 {descX : XIR} (hD : DescOk6 descX) (t : ℕ) : outs (dec6 descX) t ≤ outCap := by
  have h1 := outs_outIR6 t
  simp only [dec6, frontIR6, readsIR6, chain6, chain6At, outs, outs_idxIR4, outs_read6IR, hD.outs,
    outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
  omega

/-! ## The program's size -/

theorem sizeIR_idxIR6 : sizeIR (idxIR4 bX6 pL6) = 294 := by
  simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
    stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]
  norm_num

theorem sizeIR_chain6_le : sizeIR (chain6 P17) ≤ 82203 := by
  have hn := chainOK6_P17.nCh
  rw [chain6, chain6At, sizeIR_chainIR, tab6_length]
  have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
  generalize nCh6 P17 = N at hn ⊢
  generalize sizeIR sd6 = D at hs ⊢
  omega

/-! The main size proofs below (`size_extX6`, and `sizeIR_F` downstream) rewrite with `rw` and generic equations
only. A `simp only [def]` on a goal that holds a closed `sizeIR` of a large part (`chain6 P18`, `fillIR`) leaves
a definitional step that the kernel's replay checks by evaluating that size (`Nat` addition reduces both arguments
to literals): seconds to a minute of kernel time a proof. -/

/-- `sizeIR` of a sequence (the defining equation, for `rw`). -/
theorem sizeIR_seq (p q : XIR) : sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := rfl

/-- The compiled program's statement count: the prologue's `7`, `P`'s, and the sequence's `1`. -/
theorem body_size_toProg (mem mpw : ℕ) (P : XIR) : (toProg mem mpw P).body.size = 7 + sizeIR P + 1 := by
  simp only [toProg, size_compile, sizeIR, initPs, blkSteps, List.length_cons, List.length_nil]
  rfl

theorem sizeIR_readsIR6 : sizeIR readsIR6 = 13652 := by
  simp only [readsIR6, sizeIR, sizeIR_read6IR, readSize6]

theorem sizeIR_outIR6 : sizeIR outIR6 = 20420 := by
  simp only [outIR6, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, sizeIR_nodeOutIR,
    sizeIR_leafOutIR]
  norm_num

/-- **`Open6.size`**: the extractor is within `progCap` statements when the descent has at most `2^19`. -/
theorem size_extX6 {descX : XIR} (h : sizeIR descX ≤ 2 ^ 19) : (extX6 descX).body.size ≤ progCap := by
  have hc := sizeIR_chain6_le
  rw [extX6, body_size_toProg, extIR6, sizeIR_extIRWith, dec6, frontIR6, sizeIR_seq, sizeIR_seq, sizeIR_seq,
    sizeIR_seq, sizeIR_readsIR6, sizeIR_outIR6, sizeIR_idxIR6]
  generalize sizeIR (chain6 P17) = C at hc ⊢
  generalize sizeIR descX = D at h ⊢
  simp only [progCap]
  omega

/-! ## Loop bounds and `Computes` -/

theorem safe_dec6 {descX : XIR} (hD : DescOk6 descX) (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length (dec6 descX) := by
  refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIR6)))
    (.seq (safe_of_noLoopT hD.noLoopT) (safe_of_noLoopT noLoopT_outIR6))
  · exact safe_idxIR4 _ _ (by simp only [pL6]; norm_num) (tape_count_le4 c π L (hs_posL hs) ht)
  · exact safe_chainIR c π L (hs_posL (hs.trans pz6_eq)) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
      (nw_sd6 _ (by decide) (by decide) (by decide))

/-- What the `S` branch may cost under the fuel `2^47 + 8192 t` and the memory `2^31 + 3t`. -/
theorem fuel_covers6 {dec : XIR} (h : ∀ t, cost dec t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (t : ℕ) :
    mem6 + mpwX * t + cost (extIRWith pz6 dec) t + 8 ≤ fuel6 t := by
  have := h t
  rw [cost_extIRWith]
  simp only [mem6, mpwX, fuel6] at *
  (clear * - this; omega)

/-- **The program halts within the fuel with at most `outCap` words** (season 1's `halts_of_tape`). -/
theorem halts6 {descX : XIR} (hD : DescOk6 descX) (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extX6 descX).run (extractorInput c π L) (fuel6 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRWith (pz := pz6) (wf_dec6 hD)
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem6 + mpwX * inp.length) = s0 at h0
  generalize hI : inp.toArray = I at h4
  have h1 : Inv (semXIR I (parseIR pz6) s0).M := inv_sem I hwf.1 h0
  have hpi : rd (semXIR I (parseIR pz6) s0).M rIsSz ≠ 0 → π.size = pz6 := by
    intro h
    rw [parse_regs pz6 I s0 h0, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne ?_)
    have := congrArg BitVec.toNat he
    rwa [toNat_toWord (by (clear * - ha; omega)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pz6 < 2 ^ 64 by simp only [pz6]; norm_num)] at this
  have hpo : (semXIR I (parseIR pz6) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  generalize hs1 : semXIR I (parseIR pz6) s0 = s1 at h1 hpi hpo
  have hB : BoundsOk I inp.length (extIRWith pz6 (dec6 descX)) s0 := by
    rw [extIRWith, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6 _ _) hwf.1 _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) hwf.2.2 _ h1
    · rw [if_neg hk, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz]; trivial
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRWith pz6 (dec6 descX)) (input := inp) (f := fuel6 inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB) (fuel_covers6 (cost_dec6_le hD) _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRWith pz6 (dec6 descX)) s0 = semXIR I wIR s1 := by
      rw [extIRWith, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · have e : semXIR I (extIRWith pz6 (dec6 descX)) s0 = semXIR I (.blk []) s1 := by
        rw [extIRWith, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_pos hz]
      have hl : (semXIR I (extIRWith pz6 (dec6 descX)) s0).o.toList.length = 0 := by
        rw [e]; simp [semXIR, hpo]
      rw [hl]; exact Nat.zero_le _
    · have e : semXIR I (extIRWith pz6 (dec6 descX)) s0 = semXIR I (dec6 descX) s1 := by
        rw [extIRWith, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6 descX) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h2 := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h2

/-- **The extractor on a `W` proof** is the witness-sending decoder, on every log (`Lvm6WOnly.eden_W`). -/
theorem eden6_W (descX : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden mem6 mpwX (extIR6 descX) c π L = decode π := by
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (mem6 + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIR6]
  generalize initSt (mem6 + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz6) := (wf_extIRWith (pz := pz6) (dec := .blk []) (by simp [WF])).1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz6 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz6 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).o = s0.o := parse_o _ _ _
  rw [extIRWith, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [if_neg hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, if_neg (by simp only [pz6]; decide)]
    rw [if_pos hz]
    simp [semXIR, hpo, WitnessSending.decode, he, packBytes]

/-- **T8 `computes6`**: the extractor halts within `2^47 + 8192 t` with at most `outCap` words on the contract's
domain, and its output denotes `EX6`. -/
theorem computes6 {descX : XIR} (hD : DescOk6 descX) : Stmt.computes6 (extX6 descX) (EX6 descX) := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts6 hD c π L h1 h2 h3
  have hwf := wf_extIRWith (pz := pz6) (wf_dec6 hD)
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, mem6]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EX6, if_pos hS, Eden, extIR6, ← hd]
  · rw [EX6, if_neg hS, ← eden6_W descX c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, extIR6, ← hd]

/-- **The `W` branch** (`Open6.wBranch`). -/
theorem wBranch6 (descX : XIR) (c : Digest) (π : Proof) (L : Log) (hW : isS π = false) :
    EX6 descX c π L = decode π := by
  rw [EX6, if_neg (by simp [hW])]

end Lvm6.X
end BroadLvm6XTop

section BroadLvm6XExt
-- lvm6 X5 (BLUEPRINT v3 §3 step 3, §5 T8; X2 §1b; CAND-decision §3): the extraction map `ExtSpec6` (the witness of the
-- pinned member of the opening's candidates), the output stage `outIR6_sem`, the stack-to-witness bridge and
-- `ext_eq6` from the named facts `SFront6`; X4's `foldsQX` is W1's `foldsQ`.





/-!
# `ExtSpec6` and `ext_eq6`

* **`ExtSpec6 I c x h`** `= witOf6 (hdrView P17 x) q (child6 q) (sigLeaf6 q)`, `q = pick6 I h` the member of
  `I.cands h` (any, by choice: on a pinned history there is at most one, `pinned_sub`). The children are read off the
  stack's slot 33 (`STREAM`, CD §0): `child6 q = leftOf6 lensD leafLsD (stW q) (33·2^18) (33·2^18 + 2^17)`,
  `sigLeaf6 q = sigOf (stW q) (33·2^18 + 2^17 + 597)` (`P17`).
* **`outIR6_sem`**: by header word `b` the program appends the leaf witness or the node witness (proved).
* **`out_witOf6`**: when the heap holds the stack `q` from `colB6` (`HeapHolds`), that witness is
  `witOf6 x q (child6 q) (sigLeaf6 q)` (X2's `xs6_blocksOf`, `leftOf6_congr`, `sigOf_congr`).
* **`SFront6`**: the facts this WP does not prove, as fields: `len` (V1: an accepted proof has `piLenOf P17`
  bytes), `hdrTape` (V1/F1, pure: tape words 6–15 are the parsed header's `b, n, h, c'`), `childFits` (pure: the
  left child fits the output format), `goodL` (W1's doom chain: on an available log every level's challenges are
  outside `excSet`, X4's `GoodL`, as the predicate `G`), `descends` (deterministic: under `G`, the state before the
  output holds `pick6 I h`; X2's readers/chain, X4's `descD_correct`/`roundIR_sem`, W1's deployed `hdom`, lane reads,
  level transitions and the loaders).
* **`ext_eq6`** (`K.ext = ExtSpec6 I`): `ExtEq6 (EX6 descX) K`.
* **`foldsQ_eq_foldsQX`**: X4 §4 item 5 (W1's `foldsQ` on `Rnd`s is X4's `foldsQX` on their `(α, β)`).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (K)

/-! ## X4 §4 item 5 -/

theorem foldsQ_eq_foldsQX {F : Type} [Field F] {n m : ℕ} (dom : Fin n ↪ F) :
    ∀ (j : ℕ) (rs : List (Lvm6.Whir.Rnd F)) (Q : Lvm6.Whir.Wd F n (m + j)),
      Lvm6.Whir.foldsQ dom j rs Q = foldsQX dom j (rs.map fun r => (r.α, r.β)) Q
  | 0, _, _ => rfl
  | j + 1, [], Q => by
    rw [Lvm6.Whir.foldsQ, foldsQX]
    exact foldsQ_eq_foldsQX dom j [] _
  | j + 1, r :: rs, Q => by
    rw [Lvm6.Whir.foldsQ, foldsQX]
    exact foldsQ_eq_foldsQX dom j rs _

/-! ## The output stage -/

theorem readAt_sem (I : Array Word) (s : St) (hM : Inv s.M) (d pos : ℕ) (hd : 4 ≤ d) (hdr : d < regs)
    (hdA : d ≠ rA) (hpos : pos < 2 ^ 64) :
    rd (semXIR I (readAt d pos) s).M d = I.getD pos 0 ∧
    (∀ y, regs ≤ y → rd (semXIR I (readAt d pos) s).M y = rd s.M y) ∧
    (semXIR I (readAt d pos) s).o = s.o := by
  have hs := hM.1
  simp only [regs] at hs hdr
  refine ⟨?_, fun y hy => ?_, rfl⟩
  · simp only [readAt, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | (simp only [size_set, rA]; omega) | (simp only [rA]; omega))
      [rd_set_self, rd_set_ne, rA]
    rw [Nat.mod_eq_of_lt (show pos < 18446744073709551616 by omega)]
  · simp only [regs] at hy
    simp only [readAt, semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by omega), rd_set_ne (by simp only [rA]; omega)]

/-- The output stage with node program `P`. -/
def outIRG (P : XIR) : XIR := .seq (readAt rB6 6) (.ite rB6 P (leafOutIR nD treeColB6 treeStride6))

theorem outIR6_eq : outIR6 = outIRG nodeOutIR := rfl

/-- **The output stage**: by header word `b`, the leaf witness or the node witness of the heap's columns. -/
theorem outIRG_sem {P : XIR} {wn : Mem → Wit} (I : Array Word)
    (hP : ∀ s : St, Inv s.M → (semXIR I P s).o.toList = s.o.toList ++ witWords (wn s.M))
    (hwn : ∀ M M' : Mem, (∀ x, regs ≤ x → rd M' x = rd M x) → wn M' = wn M)
    (s : St) (hM : Inv s.M) {b : ℕ} (hb : I.getD 6 0 = toWord b)
    (hb64 : b < 2 ^ 64) :
    (semXIR I (outIRG P) s).o.toList = s.o.toList ++ witWords (if b = 0 then
      .leaf (xs6 nD fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) else wn s.M) := by
  obtain ⟨r1, f1, o1⟩ := readAt_sem I s hM rB6 6 (by decide) (by decide) (by decide) (by norm_num)
  have i1 := inv_sem I (P := readAt rB6 6) (by simp +decide [readAt, WF, Prim.dst, rA, rB6]) hM
  simp only [outIRG, semXIR_seq, semXIR_ite]
  generalize semXIR I (readAt rB6 6) s = s1 at r1 f1 o1 i1
  have hq : (fun m r => rd s1.M (treeColB6 + m * treeStride6 + r)) = (fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) :=
    funext fun m => funext fun r => f1 (treeColB6 + m * treeStride6 + r) (by simp only [regs, treeColB6]; omega)
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos (by rw [r1, hb]; rfl), if_pos rfl, (leafOutIR_sem I s1 i1 (by simp only [regs, treeColB6]; omega)
      (by simp only [treeColB6, nD, treeStride6]; norm_num)).1, o1, hq]
  · have hne : rd s1.M rB6 ≠ 0 := by
      rw [r1, hb]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [toNat_toWord hb64] at this
      exact hb0 this
    rw [if_neg hne, if_neg hb0, hP s1 i1, o1, hwn s.M s1.M f1]

theorem nodeWit6_frame (c' L : Digest) (M M' : Mem) (hf : ∀ x, regs ≤ x → rd M' x = rd M x) :
    nodeWit6 lensD leafLsD c' L nD (fun m r => rd M' (treeColB6 + m * treeStride6 + r)) (rd M') tB6 sB6 sLB6 =
      nodeWit6 lensD leafLsD c' L nD (fun m r => rd M (treeColB6 + m * treeStride6 + r)) (rd M) tB6 sB6 sLB6 := by
  have hq : (fun m r => rd M' (treeColB6 + m * treeStride6 + r)) = (fun m r => rd M (treeColB6 + m * treeStride6 + r)) :=
    funext fun m => funext fun r => hf (treeColB6 + m * treeStride6 + r) (by simp only [regs, treeColB6]; omega)
  have hl : leftOf6 lensD leafLsD (rd M') tB6 sB6 = leftOf6 lensD leafLsD (rd M) tB6 sB6 :=
    leftOf6_congr (fun u _ => hf (tB6 + u) (by simp only [regs, tB6]; omega))
      (fun j _ => hf (sB6 + j) (by simp only [regs, sB6]; omega))
  have hσ : sigOf (rd M') sLB6 = sigOf (rd M) sLB6 :=
    sigOf_congr fun j _ => hf (sLB6 + j) (by simp only [regs, sLB6]; omega)
  simp only [nodeWit6, hq, hl, hσ]

/-- **The output stage**: by header word `b`, the leaf witness or the node witness of the heap's columns. -/
theorem outIR6_sem (I : Array Word) (s : St) (hM : Inv s.M) {b : ℕ} (hb : I.getD 6 0 = toWord b)
    (hb64 : b < 2 ^ 64) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I outIR6 s).o.toList = s.o.toList ++ witWords (if b = 0 then
      .leaf (xs6 nD fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) else nodeWit6 lensD leafLsD c' (leafStmt h n) nD
        (fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) (rd s.M) tB6 sB6 sLB6) := by
  rw [outIR6_eq]
  exact outIRG_sem (wn := fun M => nodeWit6 lensD leafLsD c' (leafStmt h n) nD
    (fun m r => rd M (treeColB6 + m * treeStride6 + r)) (rd M) tB6 sB6 sLB6) I
    (fun s hM => (nodeOutIR_sem I s hM c' h n hc hh hn hn64).1) (nodeWit6_frame c' (leafStmt h n)) s hM hb hb64

/-! ## The extraction map -/

/-- The stack as a word table: slot `s`'s word at row `r` is word `r + 2^17 s` (`P17`, `M = 22`). -/
def stW (q : Stack) (w : ℕ) : Word := (K.lane (q w)).toBitVec

/-- **The left child** of a stack: the trace and `σ'` in its `STREAM` region (`45 * 2^16`). -/
def child6 (q : Stack) : Signed := leftOf6 lensD leafLsD (stW q) (45 * 2 ^ 16) (45 * 2 ^ 16 + 31 * 2 ^ 11)

/-- **The leaf signature** of a stack: `σ_leaf` in its `STREAM` region. -/
def sigLeaf6 (q : Stack) : Sig := sigOf (stW q) (45 * 2 ^ 16 + 31 * 2 ^ 11 + 597)

open Classical in
/-- **A member of the candidates** (the pinned one on a pinned history), the zero stack if there is none. -/
noncomputable def pick6 (I : OpeningIface) (h : List Ev) : Stack :=
  if hq : ∃ q, q ∈ I.cands h then hq.choose else fun _ => 0

theorem pick6_mem {I : OpeningIface} {h : List Ev} (hq : ∃ q, q ∈ I.cands h) : pick6 I h ∈ I.cands h := by
  rw [pick6, dif_pos hq]; exact hq.choose_spec

/-- **The extraction map `ExtSpec6`** (X2 §1b): the witness of the pinned member of `I.cands h`. -/
noncomputable def ExtSpec6 (I : OpeningIface) : Digest → List UInt8 → List Ev → Wit :=
  fun _ x h => witOf6 (hdrView P17 x) (pick6 I h) (child6 (pick6 I h)) (sigLeaf6 (pick6 I h))

/-- The heap holds the stack `q` (all 32 half-slots = `2^22` words) from `colB6`. -/
def HeapHolds (M : Mem) (q : Stack) : Prop := ∀ w < 32 * stride6, rd M (colB6 + w) = stW q w

theorem xs6_congr {n : ℕ} {q q' : Cols} (h : ∀ m < 4, ∀ i < n, q m (n + i) = q' m (n + i)) : xs6 n q = xs6 n q' := by
  simp only [xs6, blkW]
  exact List.map_congr_left fun i hi => by
    have := List.mem_range.mp hi
    rw [h 0 (by omega) i this, h 1 (by omega) i this, h 2 (by omega) i this, h 3 (by omega) i this]

/-- **The output's witness is the stack's**: on a heap holding `q`, the leaf or node witness of `outIR6_sem` is
`witOf6 x q (child6 q) (sigLeaf6 q)`. -/
theorem out_witOf6 {M : Mem} {q : Stack} (hH : HeapHolds M q) (x : Hdr) :
    (if x.b.toNat = 0 then .leaf (xs6 nD fun m r => rd M (treeColB6 + m * treeStride6 + r)) else nodeWit6 lensD leafLsD
      x.c' (leafStmt x.h x.n.toNat) nD (fun m r => rd M (treeColB6 + m * treeStride6 + r)) (rd M) tB6 sB6 sLB6) =
      witOf6 x q (child6 q) (sigLeaf6 q) := by
  have hx : xs6 nD (fun m r => rd M (treeColB6 + m * treeStride6 + r)) = blocksOf q := by
    rw [← xs6_blocksOf q, show nD = 2 ^ 17 from rfl]
    refine xs6_congr fun m hm i hi => ?_
    rw [show treeColB6 + m * treeStride6 + (2 ^ 17 + i) = colB6 + (m * treeStride6 + (2 ^ 17 + i))
      by simp only [treeColB6, colB6]; ring,
      hH _ (by simp only [stride6, treeStride6]; omega), stW]
    congr 3
    simp only [treeStride6]; ring
  have hb : (x.b.toNat = 0) ↔ x.b = 0 := by
    constructor
    · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h; simp [h]
  by_cases h0 : x.b = 0
  · rw [if_pos (hb.mpr h0), witOf6, if_pos h0, hx]
  · rw [if_neg (fun h => h0 (hb.mp h)), witOf6, if_neg h0, nodeWit6, rightOf, hx]
    have hl : leftOf6 lensD leafLsD (rd M) tB6 sB6 = child6 q :=
      leftOf6_congr (fun u hu => by
        rw [lanesD] at hu
        rw [show tB6 + u = colB6 + (45 * 2 ^ 16 + u) by simp only [tB6, colB6]; ring,
          hH _ (by simp only [stride6]; omega)])
        (fun j hj => by
          rw [show sB6 + j = colB6 + (45 * 2 ^ 16 + 31 * 2 ^ 11 + j) by simp only [sB6, colB6]; ring,
            hH _ (by simp only [stride6]; omega)])
    have hσ : sigOf (rd M) sLB6 = sigLeaf6 q :=
      sigOf_congr fun j hj => by
        rw [show sLB6 + j = colB6 + (45 * 2 ^ 16 + 31 * 2 ^ 11 + 597 + j) by simp only [sLB6, colB6]; ring,
          hH _ (by simp only [stride6]; omega)]
    rw [hl, hσ]

/-! ## `ext_eq6` -/

/-- The state before the output: parse, replay, descent. -/
def preOut6 (descX : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descX (semXIR inp.toArray frontIR6
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))

/-- The header's words on the tape (FORMAT6 §2 offsets 8, 16, 24, 56: tape words 6, 7, 8–11, 12–15). -/
def HdrTape (I : Array Word) (x : Hdr) : Prop :=
  I.getD 6 0 = toWord x.b.toNat ∧ I.getD 7 0 = toWord x.n.toNat ∧
    (∀ i < 4, I.getD (8 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes x.c'.toList

/-- **The extractor's open facts** (named; see the module docstring for the owner of each). `G x h` is the
goodness of every level's challenges in the accepting history `h` (X4's `GoodL` at W1's deployed levels). -/
structure SFront6 {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    {R : Digest → Wit → Prop} (K : KCert (schemeOf prog P17 vk) R) (I : OpeningIface) (descX : XIR)
    (G : List UInt8 → List Ev → Prop) : Prop where
  /-- V1: an accepted proof has the schedule's length. -/
  len : ∀ c π L, Avail K c π L → π.size = pz6
  /-- V1/F1 (pure bytes): the replayed header's fields are on the tape. -/
  hdrTape : ∀ c π L x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
    HdrTape (extractorInput c π L).toArray (hdrView P17 x)
  /-- Pure: the left child of a stack fits the output format. -/
  childFits : ∀ q, (child6 q).Fits
  /-- W1's doom chain (X4's `GoodL`): on an available log the replayed history's challenges are good. -/
  goodL : ∀ c π L, Avail K c π L → ∀ x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
    G x h
  /-- The descent (X2's readers and chain, X4's `descD_correct`/`roundIR_sem`, W1's deployed `hdom`, lane reads,
  level transitions, the loaders): under `G`, the state before the output holds the pinned member. -/
  descends : ∀ c π L x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
    π.size = pz6 → G x h → Inv (preOut6 descX (extractorInput c π L)).M ∧
      (preOut6 descX (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)

/-- `Ex` is its history's image. -/
theorem Ex_map {S : Scheme} {W' : Type} (ext : Digest → S.Stmt → List Ev → W') (c : Digest) (π : Proof)
    (L : Log) : S.Ex ext c π L = (S.Ex (fun _ x h => (x, h)) c π L).map (fun p => ext c p.1 p.2) := by
  unfold Scheme.Ex
  rcases S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only
    split_ifs
    · simp [Option.map_bind, apply_ite]
    · rfl

theorem fits_witOf6 (hF : ∀ q, (child6 q).Fits) (x : Hdr) (q : Stack) :
    (witOf6 x q (child6 q) (sigLeaf6 q)).Fits := by
  have hlen : (blocksOf q).length = 2 ^ 17 := length_blocksOfAt 17 q
  unfold witOf6
  split_ifs
  · show (blocksOf q).length < 2 ^ 64
    rw [hlen]; norm_num
  · refine ⟨hF q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (WitnessSending.encode (.leaf (blocksOf q))).size < 2 ^ 64
      rw [WitnessSending.size_encode_leaf, hlen]; norm_num
    · show ([] : Trace).length < 2 ^ 64
      norm_num
    · intro e he; exact absurd he List.not_mem_nil
    · show (sigLeaf6 q).idx < 2 ^ 64
      simp only [sigLeaf6, sigOf]; exact BitVec.isLt _
    · show (sigLeaf6 q).ots.length = wotsLen
      simp only [sigLeaf6, sigOf, List.length_map, List.length_range]
    · show (sigLeaf6 q).path.length = sigHeight
      simp only [sigLeaf6, sigOf, List.length_map, List.length_range]

/-- **T8 `ext_eq6`**: with the extraction map `ExtSpec6 I`, on every available log the program's specification is
the ideal extractor, given the named facts `SFront6`. -/
theorem ext_eq6 {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    {R : Digest → Wit → Prop} (K : KCert (schemeOf prog P17 vk) R)
    (hCap : (schemeOf prog P17 vk).CapCommitOK) (I : OpeningIface) {descX : XIR}
    {G : List UInt8 → List Ev → Prop} (hK : K.ext = ExtSpec6 I) (hF : SFront6 K I descX G) :
    ExtEq6 (EX6 descX) K := by
  intro c π L hA
  have hA' := hA
  obtain ⟨hS, -, hμ, hacc⟩ := hA'
  obtain ⟨w, hw, -⟩ := Scheme.final_law K hCap L c π hμ hacc
  rw [Eideal, hw]
  rw [Ex_map] at hw
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hlen := hF.len c π L hA
  obtain ⟨hI, hO, hH⟩ := hF.descends c π L x h hp hlen (hF.goodL c π L hA x h hp)
  obtain ⟨t6, t7, t8, t12⟩ := hF.hdrTape c π L x h hp
  rw [EX6, if_pos hS, Eden, den, extIR6, hK]
  set inp := extractorInput c π L
  -- the parse takes the `S` branch at `|π| = pz6`
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen]; simp only [pz6]; norm_num
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [if_pos hK5] at hk5
  rw [if_pos hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), semXIR_ite,
    if_neg (by rw [hz5]; decide), dec6, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descX (semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6)
    (initSt (mem6 + mpwX * inp.length)))) = preOut6 descX inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17 x).c' (hdrView P17 x).h
    (hdrView P17 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 hF.childFits _ _)

end Lvm6.X
end BroadLvm6XExt

section BroadLvm6XFront
-- lvm6 X6a: the pure fields of X5's `SFront6`, proved: `childFits6` (the left child of every stack fits the output
-- format) and `hdrTape6` (the replayed header's `b, n, h, c'` are tape words 6, 7, 8–11, 12–15). New.



/-!
# The pure fields of `SFront6`

* **`childFits6`**: `(child6 q).Fits` for every stack `q`: the reassembled proof is `8 · 25,673` bytes (`pLen`, `P17`),
  the trace has `3,685` entries of fewer than `2^32` bytes, the signature's counts are fixed.
* **`hdrTape6`**: when the scheme's replay `Ex` returns the header bytes `x` (the first `hdrLen` bytes of `π`, V1's
  `hdr6`), the tape holds `hdrView P17 x`'s fields: `b` (offset 8) at word 6, `n` (16) at word 7, `h` (24) at words
  8–11, `c'` (56) at words 12–15 (the tape is `c`, `|π|`, then `π` packed from word 5).
* **`SFront6.ofOpen`**: `SFront6` from its three other fields (`len`, `goodL`, `descends`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS

/-! ## `childFits6` -/

theorem length_lensD : lensD.length = P17.qS - 1 := by
  rw [lensD_blocks]; decide +kernel

theorem walk_snd_mem : ∀ (u : ℕ) (l : List ℕ), ∀ x ∈ walk u l, x.2 ∈ l
  | _, [], _, hx => by cases hx
  | u, len :: r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (walk_snd_mem _ r x hx)

/-- **The left child of every stack fits the output format.** -/
theorem childFits6 (q : Stack) : (child6 q).Fits := by
  unfold child6 leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, (stW q _).isLt, by simp [sigOf], by simp [sigOf]⟩
  · show (reassemble6 leafLsD (readTrace6 lensD fun u => stW q (45 * 2 ^ 16 + u))).data.size < 2 ^ 64
    rw [← Array.length_toList, reassemble6_words _ leafLsD lensD (fun l h => (lensOK l h).1),
      wordsBytes_length, segOut_length, pLen]
    norm_num
  · simp only [readTrace6, List.length_cons, List.length_map, length_walk, length_lensD, P17]
    norm_num
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]
      norm_num
    · have := (lensOK _ (walk_snd_mem _ _ x hx)).2
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

/-! ## `hdrTape6` -/

theorem ofLE_take (l : List UInt8) : ∀ n, ofLE (l.take n) = ∑ i ∈ Finset.range n, (l.getD i 0).toNat * 256 ^ i := by
  induction l with
  | nil => intro n; simp [ofLE]
  | cons a r ih =>
    intro n
    cases n with
    | zero => simp [ofLE]
    | succ n =>
      rw [List.take_succ_cons, Finset.sum_range_succ', ofLE, List.foldr_cons, ← ofLE, ih n, Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem getD_drop' (l : List UInt8) (m k : ℕ) : (l.drop m).getD k 0 = l.getD (m + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take' (l : List UInt8) {n k : ℕ} (h : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

/-- Word `j` of packed bytes. -/
theorem packBytes_getElem (l : List UInt8) (j : ℕ) (hj : j < (packBytes l).length) :
    (packBytes l)[j] = toWord (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  simp only [packBytes, List.getElem_map, List.getElem_range, ofLE_take, getD_drop']

theorem toNat_rdU64' (x : List UInt8) (o : ℕ) :
    (rdU64 x o).toNat = ∑ i ∈ Finset.range 8, (x.getD (o + i) 0).toNat * 256 ^ i := by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat = _
  rw [Lvm.VEq.toNat_kOfBytes, Fin.sum_univ_eq_sum_range (fun i => ((x.drop o).getD i 0).toNat * 256 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [getD_drop']

section Tape

variable {c : Digest} {π : Proof} {L : Log} {H j : ℕ}

/-- Tape word `5 + j` of a proof of at least `8 (j + 1)` bytes is its packed word `j`. -/
theorem tape_word (hH : 8 * (j + 1) ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + j) 0 =
      toWord (∑ i ∈ Finset.range 8, (π.data.toList.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  have hj : j < (π.size + 7) / 8 := by omega
  rw [getD_toArray, tape_getD_proof c π L hj, packBytes_getElem]

/-- A `u64` header field at a word-aligned offset is its tape word. -/
theorem tape_u64 {o : ℕ} (ho : o % 8 = 0) (hoH : o + 8 ≤ H) (hH : H ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + o / 8) 0 = toWord (rdU64 (π.data.toList.take H) o).toNat := by
  rw [tape_word (by omega), toNat_rdU64']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega), show 8 * (o / 8) + i = o + i by omega]

/-- A digest's bytes. -/
theorem getD_rdD (x : List UInt8) (o : ℕ) {k : ℕ} (hk : k < 32) : (rdD x o).toList.getD k 0 = x.getD (o + k) 0 := by
  rw [rdD, Lvm.FS.dg, Vector.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, dite_true, Option.getD_some]
  rw [getD_drop']

/-- A digest header field at a word-aligned offset is four tape words. -/
theorem tape_digest {o : ℕ} (ho : o % 8 = 0) (hoH : o + 32 ≤ H) (hH : H ≤ π.size) {i : ℕ} (hi : i < 4) :
    (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0 =
      (packBytes (rdD (π.data.toList.take H) o).toList).getD i 0 := by
  have hl : (rdD (π.data.toList.take H) o).toList.length = 32 := by simp
  have hp : i < (packBytes (rdD (π.data.toList.take H) o).toList).length := by rw [packBytes_length, hl]; omega
  rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o / 8 + i = 5 + (o / 8 + i) by omega,
    tape_word (by omega)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [getD_rdD _ _ (by omega), getD_take' _ (by omega), show 8 * (o / 8 + i) + k = o + (8 * i + k) by omega]

end Tape

/-- The header bytes `Ex` replays are the first `hdrLen` bytes of the proof. -/
theorem Ex_hdr {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List LeanVM.Protocol.Compile.Ev}
    (hE : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeOf prog P17 vk).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- **`hdrTape6`**: the replayed header's fields are on the tape. -/
theorem hdrTape6 {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List LeanVM.Protocol.Compile.Ev)
    (hE : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdr hE
  have h136 : 136 ≤ V.hdrLen (toV P17) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17 (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

/-- **`SFront6` from its three non-pure fields**: `childFits6` and `hdrTape6` fill the pure ones. -/
theorem SFront6.ofOpen {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} {R : Digest → Wit → Prop} {K : KCert (schemeOf prog P17 vk) R} {I : OpeningIface} {descX : XIR}
    {G : List UInt8 → List LeanVM.Protocol.Compile.Ev → Prop}
    (len : ∀ c π L, Avail K c π L → π.size = pz6)
    (goodL : ∀ c π L, Avail K c π L → ∀ x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      G x h)
    (descends : ∀ c π L x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      π.size = pz6 → G x h → Inv (preOut6 descX (extractorInput c π L)).M ∧
        (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)) :
    SFront6 K I descX G :=
  ⟨len, fun c π L x h hE => hdrTape6 c π L x h hE, childFits6, goodL, descends⟩

end Lvm6.X
end BroadLvm6XFront
