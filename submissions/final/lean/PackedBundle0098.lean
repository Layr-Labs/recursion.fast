import PackedBundle0062
import ProjectedTapeWords
import PackedBundle0083
import LvmMPXLayout

section ScopeLvm6QP17
-- New for lvm6 (PORT17 L1). FORMAT6 v2.6 §6's fixed part at `P17` as CA items, and the kernel's check of its counts
-- (`Lvm6QP18`'s form).


/-!
# The plan of FORMAT6's fixed schedule at `P17` (CA-1 instance)

`sched17 mid`: FORMAT6 v2.6 §6.1, §6.2, the §6.3 core, then `mid` (the §T sub-schedules), then §6.5 and §6.6,
transcribed from v2.6 (P17-freeze §2.2) with `P18`'s blocks (`R`, `rep`, `layer`, `core`, `s63`, `s65`). `lv17` is
v2.6 §5's table. Kernel checks (`plan17_ok`): with `mid = []` the walk's static conditions hold, every link points
backwards, and the plan has `2 + 3,626 + 298` entries (v2.6 §7's `qS` without `Q_sp + Q_ty + Q_mb`); `body17`: the
fixed `BODY` is 197,784 + 23,688 = 221,472 bytes.
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- FORMAT6 v2.6 §5's levels (`gap`: `λ` between the positions and the openings at levels 0–3). -/
def lv17 : ℕ → Lv
  | 0 => ⟨20, 7, 368, 110, 1⟩
  | 1 => ⟨19, 6, 256, 45, 1⟩
  | 2 => ⟨18, 5, 256, 28, 1⟩
  | 3 => ⟨17, 5, 256, 21, 1⟩
  | _ => ⟨16, 5, 256, 18, 0⟩

/-- §6.1 at `P17`: the commitment (`z₀ ∈ E^24`). -/
def s61P17 : List It := [.cap 0, .B, .G 18, .D 23, .E 1]

/-- §6.2 at `P17`: the tree batch (`ρ ∈ E^17`, 15 eq-mode rounds a layer). -/
def s62P17 : List It := [.K 4, .G 5, .D 16, .E 8, .G 1, .E 21] ++ core 15 11

/-- §6.6 at `P17`, level `i < 4` (fold `ℓ`, OOD point `ν`, query grind `gq`; `lv17`'s draws). -/
def lvlMid17 (i ℓ ν gq : ℕ) : List It :=
  rep ℓ [.E 4, .G 10, .D 1] ++
    [.E ℓ, .cap (i + 1), .B, .G 18, .D (ν - 1), .E 1, .G gq, .D ((lv17 i).d - 1), .D 1, .open i]

/-- §6.6 at `P17`, level 4 (final polynomial of 8 scalars, position grind 18, three draws, two tail rounds). -/
def lvlEnd17 : List It := rep 4 [.E 4, .G 10, .D 1] ++ [.E 8, .G 18, .D 2, .open 4] ++ rep 2 (R 2 2)

/-- §6.6 at `P17`: the opening. -/
def s66P17 : List It :=
  lvlMid17 0 6 18 19 ++ lvlMid17 1 4 14 17 ++ lvlMid17 2 4 10 18 ++ lvlMid17 3 4 6 17 ++ lvlEnd17

/-- **FORMAT6 v2.6 §6 at `P17`**, with the §T sub-schedules `mid`. -/
def sched17 (mid : List It) : List It := s61P17 ++ s62P17 ++ s63 ++ mid ++ s65 ++ s66P17

/-- **FORMAT6 v2.6 §7's fixed `BODY`**: 197,784 + 23,688 = 221,472 bytes (the seed carries `HDR`). -/
theorem body17 : bodyBytes (walk lv17 w06 (sched17 [])).1 = 221472 := by decide +kernel

/-- **FORMAT6 v2.6's fixed schedule is a well-formed plan of `2 + 3,626 + 298` entries** (any `|HDR|`). -/
theorem plan17_ok (v : ℕ) :
    walkOK lv17 (sched17 []) = true ∧ refsOK (plan6 lv17 (hdrLen v) (sched17 [])) = true ∧
      (plan6 lv17 (hdrLen v) (sched17 [])).length = 2 + 3626 + 298 := by
  have hr : refsFrom 2 (walk lv17 w06 (sched17 [])).1 = true := by decide +kernel
  have hl : (walk lv17 w06 (sched17 [])).1.length = 3626 + 298 := by decide +kernel
  refine ⟨by decide +kernel, ?_, ?_⟩
  · simp only [refsOK, plan6, refsFrom, refsOK1, hr, hdrLen]; simp
  · simp only [plan6, List.length_cons, hl]

end Lvm6.Q

end ScopeLvm6QP17

section ScopeProjectedLookup


set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-- The log's first projected preimage. Under the soundness invariant there
is at most one, regardless of the entry order in the full-width index. -/
def projectedIdx (L : Log) (d : Digest) : Option Nat :=
  L.findIdx? fun entry => decide (logicalAnswer entry = d)

theorem projected_lookup_pure {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size+7)/8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    {X : Nat → Word} (ordered : Sorted4 pL (extractorInput c π L).toArray L X)
    (hn : (L.map logicalAnswer).Nodup) (t : Digest) (trimmed : trimDigest t = t) :
    let I := (extractorInput c π L).toArray
    let search := ltT I X (lanes t)
    ∀ b ≤ L.length, (∀ a < b, search a = true) →
      (∀ a, b ≤ a → a < L.length → search a = false) →
      (∀ k, projectedIdx L t = some k → b < L.length ∧ X b = toWord (posE4 pL L k)) ∧
      (projectedIdx L t = none → ∀ a < L.length, ∃ k, ∃ hk : k < L.length,
        X a = toWord (posE4 pL L k) ∧ logicalAnswer L[k] ≠ t) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  have answers (a : Nat) (ha : a < L.length) :
      ∃ k, ∃ hk : k < L.length, X a = toWord (posE4 pL L k) ∧ ansW I (X a) = lanes L[k].2 := by
    obtain ⟨k,hk,e⟩ := ordered.cov a ha
    exact ⟨k,hk,e,by rw [e]; exact ansW_entry4 c π L hs hq ht hk⟩
  intro b hb lo hi
  constructor
  · intro k found
    obtain ⟨hk,label,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    simp only [decide_eq_true_eq] at label
    obtain ⟨a,ha,entry⟩ := ordered.all k hk
    have aAns : ansW I (X a) = lanes L[k].2 := by rw [entry]; exact ansW_entry4 c π L hs hq ht hk
    have haFalse : ltT I X (lanes t) a = false := by
      rw [ltT,aAns,trimmed_lex_compare _ _ trimmed, show trimDigest L[k].2 = t from label,lexW_irrefl]
    have before (j : Nat) (hj : j < a) : ltT I X (lanes t) j = true := by
      obtain ⟨l,hl,key,ans⟩ := answers j (hj.trans ha)
      have lex := ordered.srt j a hj ha
      rw [keyLt,keyW_eq,keyW_eq,lexW_append _ _ (by rw [ansW_length,ansW_length]), ans,aAns] at lex
      have diffIndex : l ≠ k := by
        intro e
        subst l
        have bad := ordered.srt j a hj ha
        rw [key,entry,keyLt,lexW_irrefl] at bad
        exact Bool.noConfusion bad
      have diff : logicalAnswer L[l] ≠ logicalAnswer L[k] := by
        intro e
        apply diffIndex
        exact (List.Nodup.getElem_inj_iff hn (hi := by simpa using hl) (hj := by simpa using hk)).mp
          (by simpa using e)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at lex
      rcases lex with less | ⟨same,_⟩
      · rw [ltT,ans,← label]
        exact projected_before less diff
      · exact (diff (congrArg trimDigest (packBytes_digest_inj same))).elim
    have ordered₁ : b ≤ a := by
      by_contra h
      have bad := lo a (by omega)
      rw [haFalse] at bad
      contradiction
    have ordered₂ : a ≤ b := by
      by_contra h
      have bad := before b (by omega)
      rw [hi b le_rfl (by omega)] at bad
      contradiction
    rw [Nat.le_antisymm ordered₁ ordered₂]
    exact ⟨ha,entry⟩
  · intro none a ha
    obtain ⟨k,hk,e,_⟩ := answers a ha
    refine ⟨k,hk,e,?_⟩
    have miss := List.findIdx?_eq_none_iff.mp none L[k] (List.getElem_mem hk)
    simpa only [decide_eq_false_iff_not] using miss

end Multiproof.TruncatedMerkle

end ScopeProjectedLookup

section ScopeLvmMPXRead
-- New for lvm2 roll 11 (M′, R11-X, part 2(b)): the column reads of `C_main`'s three words, generic in the tree.
-- Adapted from `LvmXReadDefs.lean` (`crCapPs`, `crZero`, `crCopy`, `crPos`, `readIR`, their WF/cost) and
-- `LvmXRead1Defs.lean` (`cr1CapPs`, `cr1Copy`, `cr1Pos`, `read1IR`): the shipped reads at `(2^15, 8, 29, 35)` and
-- `(2^12, 5, 0, 48)` become `readGIR … nPos D z occ`; the walk's pieces (`crLd4`, `crNode`, `crLeaf`, `crCopyBody`,
-- `crZeroBody`, `lookIR4`) are reused unchanged.



-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmMPXReadOff`, outside its import closure.)

/-!
# The column reads of `C_main` (`S2GM`)

`readGIR bX pL capW wB nPos D z occ`: for every position `p < nPos`, from the cap node `p >> D` (tape word
`capW + 4 (p >> D)`), `D` first-preimage steps down, the leaf; its row of `z + occ` words at `wB + (z + occ) p`:
`z` zero words, then the leaf's first `occ` words (missing bytes as zero; an erasure is the zero row).

* `readGIR_rec`, `read1GIR_rec`: the shipped `readIR`, `read1IR` are the instances `(2^15, 8, 29, 35)`, `(2^12, 5,
  0, 48)` (`rfl`).
* `C_main`'s words at `P20` (`layoutM_P20`): level 0 `(2^19, 11, 17, 47)` (rows of 64 words, the root leaf of 47
  words; row word `t` is lane `63 − t`), level 1 `(2^16, 9, 0, 48)`, level 2 `(2^13, 6, 0, 48)`.
* Exact cost: `14 + nPos (6572 + 6532 D + 9 z + 25 occ)`; at `C_main`'s words `2^35.28`, `2^32.02`, `2^28.52`.
-/

namespace Lvm.X

open RecursionFast

/-! ## The program -/

/-- The cap node of position `p`: `crTA := capW + 4 (p >> D)`. -/
def crCapGPs (capW D : ℕ) : List Prim :=
  [.const crK (toWord D), .op .shr crB crP crK, .const crK 2, .op .shl crB crB crK,
   .const crK (toWord capW), .op .add crTA crB crK]

/-- The row's zero prefix: `z` zero words from `crWA`. -/
def crZeroG (z : ℕ) : XIR :=
  .seq (.blk [.const crV 0, .const crNw (toWord z)]) (.loopK crCw crNw (toWord z) crZeroBody)

/-- The row: the zero prefix, then the leaf's first `occ` words from tape word `X + 1`. -/
def crCopyG (z occ : ℕ) : XIR :=
  .seq (crZeroG z)
    (.seq (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
      (.loopK crCw crNw (toWord occ) crCopyBody))

/-- **One position**: the cap node, `D` steps down, the leaf, its row, `p += 1`. -/
def crPosG (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1, .const crNH (toWord D)])
    (.seq (.loopK crHc crNH (toWord D) (crNode bX pL)) (.seq (crLeaf bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

/-- **The column reads**: positions `0 … nPos − 1`, row word `t` of position `p` at `wB + (z + occ) p + t`. -/
def readGIR (bX pL capW wB nPos D z occ : ℕ) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (crPosG bX pL capW D z occ))

/-! ## The shipped reads are instances -/

/-! ## Well formed, no tape loop, no output, size -/

theorem wf_readGIR (bX pL capW wB nPos D z occ : ℕ) : WF (readGIR bX pL capW wB nPos D z occ) := by
  have h1 := cr_wf_look bX pL
  have h2 : ¬ Writes (lookIR4 bX pL) 130 := cr_look_nw bX pL (by omega)
  have h3 : ¬ Writes (lookIR4 bX pL) 119 := cr_look_nw bX pL (by omega)
  simp +decide [readGIR, crPosG, crLd4, crCapGPs, crGet, crChkPs, crChildPs, crNode, crLeaf,
    crCopyBody, crCopyG, crZeroG, crZeroBody, WF, Writes, Prim.dst, crP, crOk, crHc, crNH, crX, crQn,
    crB, crTA, crWA, cr8, crMk, crCw, crNw, crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3,
    cTmp, regs, h1, h2, h3]

theorem noLoopT_readGIR (bX pL capW wB nPos D z occ : ℕ) : NoLoopT (readGIR bX pL capW wB nPos D z occ) := by
  simp [readGIR, crPosG, crLd4, crGet, crNode, crLeaf, crCopyBody, crCopyG, crZeroG, crZeroBody,
    lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR, readAt, NoLoopT]

theorem outs_readGIR (bX pL capW wB nPos D z occ t : ℕ) : outs (readGIR bX pL capW wB nPos D z occ) t = 0 := by
  simp [readGIR, crPosG, crLd4, crGet, crNode, crLeaf, crCopyBody, crCopyG, crZeroG, crZeroBody,
    lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR, readAt, outs]

theorem sizeIR_readGIR (bX pL capW wB nPos D z occ : ℕ) : sizeIR (readGIR bX pL capW wB nPos D z occ) = 563 := by
  simp only [readGIR, crPosG, crLd4, crCapGPs, crGet, crChkPs, crChildPs, crNode, crLeaf, crCopyBody,
    crCopyG, crZeroG, crZeroBody, lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR,
    ceil8Ps, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, List.length_append]
  norm_num

/-! ## Cost -/

/-- **One position's cost**: `D` node steps of `6,532`, the leaf, the row (`27 + 9 z + 25 occ`), the rest. -/
theorem cost_crPosG (bX pL capW D z occ t : ℕ) (hD : D < 2 ^ 64) (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (crPosG bX pL capW D z occ) t = 6569 + 6532 * D + 9 * z + 25 * occ := by
  simp only [crPosG, crCapGPs, crLd4, crNode, crGet, crChkPs, crChildPs, crLeaf, crCopyG, crZeroG,
    crZeroBody, crCopyBody, cost, cr_cost_look, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hD, toNat_toWord hz, toNat_toWord ho]
  norm_num; ring

/-- **The read's cost** on every tape. -/
theorem cost_readGIR (bX pL capW wB nPos D z occ t : ℕ) (hn : nPos < 2 ^ 64) (hD : D < 2 ^ 64)
    (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (readGIR bX pL capW wB nPos D z occ) t = 14 + nPos * (6572 + 6532 * D + 9 * z + 25 * occ) := by
  simp only [readGIR, cost, cost_crPosG bX pL capW D z occ t hD hz ho, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hn]
  norm_num; ring

/-! ## `C_main`'s three words -/

/-- **Level 0's word** (`2^19` positions, 11 steps below the cap of `2^8`, rows of 64: 17 zero words, the 47-word
leaf). -/
def read0M (bX pL capW wB : ℕ) : XIR := readGIR bX pL capW wB (2 ^ 19) 11 17 47
/-- **Level 1's word** (`2^16` positions, 9 steps, 48-word leaves). -/
def read1M (bX pL capW wB : ℕ) : XIR := readGIR bX pL capW wB (2 ^ 16) 9 0 48
/-- **Level 2's word** (`2^13` positions, 6 steps, 48-word leaves). -/
def read2M (bX pL capW wB : ℕ) : XIR := readGIR bX pL capW wB (2 ^ 13) 6 0 48

theorem cost_read0M (bX pL capW wB t : ℕ) : cost (read0M bX pL capW wB) t = 41813016590 := by
  rw [read0M, cost_readGIR _ _ _ _ _ _ _ _ t (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
theorem cost_read1M (bX pL capW wB t : ℕ) : cost (read1M bX pL capW wB) t = 4362076174 := by
  rw [read1M, cost_readGIR _ _ _ _ _ _ _ _ t (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
theorem cost_read2M (bX pL capW wB t : ℕ) : cost (read2M bX pL capW wB) t = 384729102 := by
  rw [read2M, cost_readGIR _ _ _ _ _ _ _ _ t (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Lvm.X

end ScopeLvmMPXRead

section ScopeProjectedMachineLookup


set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-- Compare the fourth word using its projected value. The target register
already holds the projected child label, so the search itself stays unchanged. -/
def eqProjectedWord : XIR :=
  .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
    (.blk [.const rKc (BitVec.ofNat 64 trimShift), .op .shr rKa rKa rKc, .op .shl rKa rKa rKc,
      .op .eq rH rKa rQ3, .op .and rFd rFd rH]))

theorem eqProjectedWord_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I eqProjectedWord s).M rFd = XOp.and.eval (rd s.M rFd)
      (XOp.eq.eval (wordLabel (I.getD (rd s.M rPa + 3).toNat 0)) (rd s.M rQ3)) := by
  have size := hM.1
  simp only [regs] at size
  simp only [eqProjectedWord, semXIR, runPrims, List.foldl, Prim.run,
    rKc, rAd, rPa, rKa, rH, rFd, rQ3]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self,rd_set_ne]
  congr 1

theorem wf_eqProjectedWord : WF eqProjectedWord := by
  simp +decide [eqProjectedWord, WF, Prim.dst, rKc, rAd, rKa, rH, rFd]

theorem eqProjectedWord_frame (I : Array Word) (s : St) (hM : Inv s.M) {q : Nat}
    (hq : q ∈ [rPa] ++ srL) :
    rd (semXIR I eqProjectedWord s).M q = rd s.M q :=
  frame I _ s wf_eqProjectedWord hM q
    ((by decide : ∀ i ∈ [rPa] ++ srL, i < regs) q hq)
    (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [eqProjectedWord,Writes,Prim.dst,rKc,rAd,rKa,rH,rFd,rPa,rLo,rLn,rN,rQ0,rQ1,rQ2,rQ3])

def lanesLabel (a : List Word) : List Word := a.take 3 ++ [wordLabel (a.getD 3 0)]

theorem lanesLabel_digest (d : Digest) : lanesLabel (lanes d) = lanes (trimDigest d) := by
  unfold lanesLabel lanes
  conv_lhs => arg 1; arg 2; rw [cr_pk_digest_eq4 d]
  rw [cr_pk_digest_eq4 (trimDigest d), packed_trim_early _ (by decide : 0 < 3),
    packed_trim_early _ (by decide : 1 < 3), packed_trim_early _ (by decide : 2 < 3), packed_trim_last]
  rfl

theorem decide_lanesLabel (A : List Word) (hA : A.length = 4) (t0 t1 t2 t3 : Word) (p : Bool) :
    (p && decide (A.getD 0 0 = t0) && decide (A.getD 1 0 = t1) && decide (A.getD 2 0 = t2) &&
      decide (wordLabel (A.getD 3 0) = t3)) = (p && decide (lanesLabel A = [t0,t1,t2,t3])) := by
  match A, hA with
  | [a0,a1,a2,a3], _ => simp [lanesLabel,Bool.and_assoc]

def foundProjectedIR (bX : Nat) : XIR :=
  .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.seq (.load rX rAd)
    (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN]) (.seq (eqTWord 0 rQ0)
      (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord))))))

def lookProjectedIR (bX pL : Nat) : XIR :=
  .seq (lookPre4 pL) (.seq (.loopK rCB rNB 64 (bsBody4 bX)) (foundProjectedIR bX))

theorem foundProjectedIR_sem {bX : Nat} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    rd (semXIR I (foundProjectedIR bX) s).M rFd =
      bW (decide (lo < n) && decide (lanesLabel (ansW I (rd s.M (bX + lo))) = T)) ∧
    rd (semXIR I (foundProjectedIR bX) s).M rLo = toWord lo := by
  have hs := hM.1
  simp only [regs] at hs
  set x := rd s.M (bX + lo)
  -- the address and the load
  have hwf1 : WF (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) := by simp +decide [WF, Prim.dst, rKc, rAd, rX, and_true]
  have hx1 : rd (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) s).M rX = x := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; (clear * - hs; omega))]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; (clear * - s bX n lo hs; omega))) only [rd_set_self,
      rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from
      add_toWord _ _, toNat_toWord (by (clear * - hbX2 hlo hn; omega)), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; (clear * - hbX hbX2; omega)),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; (clear * - hbX hbX2; omega)), show lo + bX = bX + lo by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  have hR1 := hR.sem (I := I) hM hwf1 (by
    simp +decide [srL, Writes, Prim.dst, rKc, rAd, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true])
  have hM1 := inv_sem I hwf1 hM
  have e : semXIR I (foundProjectedIR bX) s = semXIR I (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN])
      (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord)))))
      (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
        (.load rX rAd)) s) := rfl
  rw [e]
  generalize semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) s = s1 at hx1 hR1 hM1
  -- the answer position
  rw [semXIR_seq]
  have ha2 := aposIR_sem I s1 hM1 (.inl ⟨rfl, rfl⟩)
  rw [hx1] at ha2
  have hR2 := hR1.sem (I := I) (P := aposIR rPa rX) hM1 wf_aposIR' (by
    simp only [srL, aposIR, ceil8Ps, Writes, List.cons_append, List.nil_append]; decide)
  have hM2 := inv_sem I wf_aposIR' hM1
  generalize semXIR I (aposIR rPa rX) s1 = s2 at ha2 hR2 hM2
  -- `lo < n`
  rw [semXIR_seq]
  have hs2 := hM2.1
  simp only [regs] at hs2
  have hwf3 : WF (.blk [.op .ltu rFd rLo rN]) := by simp +decide [WF, Prim.dst, rFd]
  have hf3 : rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M rFd = bW (decide (lo < n)) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rFd]; (clear * - hs2; omega)), hR2.lo, hR2.n, ltW_toWord (by (clear * - hlo hn; omega)) (by (clear * - hn; omega))]
  have hfr3 : ∀ q ∈ [rPa] ++ srL, rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M q =
      rd s2.M q := fun q hq => by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne ((by decide : ∀ r ∈ [rPa] ++ srL, rFd ≠ r) q hq)
  have hM3 := inv_sem I hwf3 hM2
  generalize semXIR I (.blk [.op .ltu rFd rLo rN]) s2 = s3 at hf3 hfr3 hM3
  have step : ∀ (s' : St), Inv s'.M → (∀ q ∈ [rPa] ++ srL, rd s'.M q = rd s2.M q) →
      ∀ (w r : ℕ) (p : Bool), w < 4 → (r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3) →
      rd s'.M rFd = bW p →
      rd (semXIR I (eqTWord w r) s').M rFd = bW (p && decide ((ansW I x).getD w 0 = rd s2.M r)) ∧
      Inv (semXIR I (eqTWord w r) s').M ∧
      (∀ q ∈ [rPa] ++ srL, rd (semXIR I (eqTWord w r) s').M q = rd s2.M q) :=
    fun s' hM' hq w r p hw hr hf => by
      have hrq : rd s'.M r = rd s2.M r := hq r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      refine ⟨?_, inv_sem I (wf_eqTWord w r) hM', fun q hqm => by
        rw [eqTWord_frame I s' hM' w r hqm, hq q hqm]⟩
      rw [eqTWord_sem I s' hM' hr, hf, hrq, hq rPa (by decide), ha2, ansW_getD I x hw, eq_bW,
        bW_and]
  rw [semXIR_seq]
  obtain ⟨f0, m0, q0⟩ := step s3 hM3 hfr3 0 rQ0 _ (by decide) (.inl rfl) hf3
  generalize semXIR I (eqTWord 0 rQ0) s3 = s4 at f0 m0 q0
  rw [semXIR_seq]
  obtain ⟨f1, m1, q1⟩ := step s4 m0 q0 1 rQ1 _ (by decide) (.inr (.inl rfl)) f0
  generalize semXIR I (eqTWord 1 rQ1) s4 = s5 at f1 m1 q1
  rw [semXIR_seq]
  obtain ⟨f2, m2, q2⟩ := step s5 m1 q1 2 rQ2 _ (by decide) (.inr (.inr (.inl rfl))) f1
  generalize semXIR I (eqTWord 2 rQ2) s5 = s6 at f2 m2 q2
  have f3 : rd (semXIR I eqProjectedWord s6).M rFd =
      bW (decide (lo < n) && decide ((ansW I x).getD 0 0 = rd s2.M rQ0) &&
        decide ((ansW I x).getD 1 0 = rd s2.M rQ1) && decide ((ansW I x).getD 2 0 = rd s2.M rQ2) &&
        decide (wordLabel ((ansW I x).getD 3 0) = rd s2.M rQ3)) := by
    rw [eqProjectedWord_sem I s6 m2, f2, q2 rPa (by decide), ha2,
      q2 rQ3 (by decide), eq_bW, bW_and]
    have answer := ansW_getD I x (by decide : 3 < 4)
    change (ansW I x).getD 3 0 = I.getD (aposW I x + 3).toNat 0 at answer
    rw [answer]
  refine ⟨?_, by rw [eqProjectedWord_frame I s6 m2 (by decide),q2 rLo (by decide),hR2.lo]⟩
  rw [f3, ← hR2.q, decide_lanesLabel _ (ansW_length I x)]

theorem lookProjectedIR_sem {bX pL : Nat} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (I : Array Word) (s : St) (hM : Inv s.M) {n : ℕ} {T : List Word}
    {X : ℕ → Word} (hn : I.getD pL 0 = toWord n) (hn2 : n < 2 ^ 62)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = T)
    (hX : ∀ a < n, rd s.M (bX + a) = X a) :
    rd (semXIR I (lookProjectedIR bX pL) s).M rLo = toWord (bsRun (ltT I X T) 64 (0, n)).1 ∧
    rd (semXIR I (lookProjectedIR bX pL) s).M rFd = bW (decide ((bsRun (ltT I X T) 64 (0, n)).1 < n) &&
      decide (lanesLabel (ansW I (rd s.M (bX + (bsRun (ltT I X T) 64 (0, n)).1))) = T)) ∧
    ∀ x, regs ≤ x → rd (semXIR I (lookProjectedIR bX pL) s).M x = rd s.M x := by
  have hs := hM.1
  simp only [regs] at hs
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn,
    rNB, and_true]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo,
    rLn, rNB, and_true]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M n 0 n T ∧ rd (semXIR I (lookPre4 pL) s).M rNB = 64 := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by (clear * - hpL; omega))
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA, and_true]
    have hM' := inv_sem I hwfr hM
    have hq' : [rd (semXIR I (readAt rN pL) s).M rQ0, rd (semXIR I (readAt rN pL) s).M rQ1,
        rd (semXIR I (readAt rN pL) s).M rQ2, rd (semXIR I (readAt rN pL) s).M rQ3] = T := by
      have hf := fun r (hr : r ∈ [rQ0, rQ1, rQ2, rQ3]) => Lvm.X.frame I _ s hwfr hM r
        ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [readAt, Writes, Prim.dst, rN,
            rA, rQ0, rQ1, rQ2, rQ3, or_false])
      rw [hf rQ0 (by simp), hf rQ1 (by simp), hf rQ2 (by simp), hf rQ3 (by simp)]
      exact hT
    rw [hn] at hN
    rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hq'
    have hs' := hM'.1
    simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB]; (clear * - s' bX pL s n hs'; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · exact hq'
  have hM0 := inv_sem I hwf0 hM
  have hH0 := hframe I (lookPre4 pL) s hlo0
  rw [lookProjectedIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (lookPre4 pL) s = s0 at hR0 hM0 hH0
  obtain ⟨hR0, hB0⟩ := hR0
  have e : semXIR I (.loopK rCB rNB 64 (bsBody4 bX)) s0 =
      iterL (semXIR I (bsBody4 bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0 hB0]
    rfl
  rw [e]
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → rd (entryK rCB rNB 64 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; (clear * - hi; omega)) (by simp only [cTmp]; (clear * - hi; omega))
  have hRE : SRegs (entryK rCB rNB 64 s0.M) n 0 n T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → rd (entryK rCB rNB 64 s0.M) x = rd s.M x := fun x hx => by
    rw [hE x (by (clear * - hx; (try simp only [rCB, regs] at *); omega)) (by (clear * - hx; (try simp only [cTmp, regs] at *); omega)),
      hH0 x hx]
  obtain ⟨l1, l2, l3⟩ := bsLoop4 hbX hbX2 hpL I (X := X) hn2 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 n (by dsimp only; exact hME) (by dsimp only; exact hRE)
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega))) (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hX a ha])
  generalize iterL (semXIR I (bsBody4 bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 l3
  have hle := bsRun_le (p := ltT I X T) (n := n) 64 0 n (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega)))
  obtain ⟨f1, f2⟩ := foundProjectedIR_sem hbX hbX2 I s1 l1 l2 (le_trans (Nat.le_add_right _ _) hle) hn2
  have hH1 : ∀ x, regs ≤ x → rd s1.M x = rd s.M x := fun x hx => (l3 x hx).trans (hHE x hx)
  refine ⟨f2, ?_, fun x hx => (hframe I (foundProjectedIR bX) s1 (by
    simp +decide [foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, Lo, Prim.dst, regs, rKc, rAd, rX, rQL,
      rT2, rPa, rFd, rKa, rH, and_true, List.cons_append, List.nil_append]) x hx).trans (hH1 x hx)⟩
  rw [f1, hH1 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))]


theorem wf_lookProjectedIR (bX pL : Nat) : WF (lookProjectedIR bX pL) := by
  have old := cr_wf_look bX pL
  rw [lookIR4_eq] at old
  refine ⟨old.1,old.2.1,?_⟩
  simp +decide [foundProjectedIR,eqProjectedWord,eqTWord,aposIR,ceil8Ps,WF,Prim.dst,
    rKc,rAd,rX,rPa,rFd,rKa,rH,rQL,rT2]

theorem nw_lookProjectedIR (bX pL : Nat) {r : Nat} (hr : 117 ≤ r) :
    ¬ Writes (lookProjectedIR bX pL) r := by
  simp [lookProjectedIR,lookPre4,bsBody4,ansLtIR,cmpTWord,foundProjectedIR,
    eqProjectedWord,eqTWord,aposIR,ceil8Ps,readAt,Writes,Prim.dst,rN,rA,rLo,rLn,rNB,rKc,rHf,rMd,
    rAd,rX,rPa,rKa,rF,rG,rH,rFd,rQL,rT2,rQ0,rQ1,rQ2,rQ3,cTmp,rCB]
  omega

theorem projected_cr_look_spec {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest)
    (fixed : trimDigest t = t) (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    (∀ k, projectedIdx L t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (projectedIdx L t = none → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M r = rd s.M r) := by
  set I := crTape c π L with hI
  obtain ⟨l1, l2, l3⟩ := lookProjectedIR_sem hbX hbX2 hpL I s hM (n := L.length) (X := Xi) (cr_tp_posL hD)
    hD.small hT hXs
  have hmono := (lookup_pure4 c π L hD.hs hD.hq hD.ht hX t).1
  have hpure := projected_lookup_pure c π L hD.hs hD.hq hD.ht hX hlabels t fixed
  obtain ⟨b1, b2, b3⟩ := bsRun_spec (p := ltT I Xi (packBytes t.toList)) (n := L.length)
    (by have := hD.small; (clear * - this; omega)) hmono
  obtain ⟨hsome, hnone⟩ := hpure _ b1 b2 b3
  refine ⟨fun k hk => ?_, fun hk => ?_, l3, inv_sem I (wf_lookProjectedIR bX pL) hM,
    fun r hr hr2 => frame I _ s (wf_lookProjectedIR bX pL) hM r hr2 (nw_lookProjectedIR bX pL hr)⟩
  · obtain ⟨hb, e⟩ := hsome k hk
    obtain ⟨hkl, hkc, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hkc
    change trimDigest L[k].2 = t at hkc
    refine ⟨_, hb, l1, ?_, e⟩
    rw [l2, hXs _ hb, e, ansW_entry4 c π L hD.hs hD.hq hD.ht hkl]
    change bW (decide (_ < L.length) && decide (lanesLabel (lanes L[k].2) = lanes t)) = 1
    rw [lanesLabel_digest, hkc]
    simp [hb, bW]
  · rw [l2]
    by_cases hb : (bsRun (ltT I Xi (packBytes t.toList)) 64 (0, L.length)).1 < L.length
    · rw [hXs _ hb]
      obtain ⟨k,hkl,e,miss⟩ := hnone hk _ hb
      rw [e,ansW_entry4 c π L hD.hs hD.hq hD.ht hkl]
      change bW (decide (_ < L.length) && decide (lanesLabel (lanes L[k].2) = lanes t)) = 0
      rw [lanesLabel_digest]
      have neq : lanes (trimDigest L[k].2) ≠ lanes t := fun eq => miss (packBytes_digest_inj eq)
      simp [hb, bW, neq]
    · simp [hb, bW]


end Multiproof.TruncatedMerkle

end ScopeProjectedMachineLookup

section ScopeLvm6XReadG
-- lvm6 X2: the generic column reads' semantics (`readGIR_sem`), moved verbatim out of season 1's
-- `LvmMPXNodeSem` (section `LvmMPXReadSem`, parked in `lean-s1-parked/` with the chain table it also held),
-- so that the v6 extractor reads its five Merkle trees without the parked node cone. Text unchanged.



section
-- New for lvm2 roll 11 (M′, R11-X, `ext_eqM20` step (ii)): the semantics of the generic column reads `readGIR`.
-- Adapted from `LvmXRead.lean` (`cr_zero_sem`, `cr_copy_sem`) and `LvmXRead1.lean` (`cr1_capLd_sem`, `cr1_pos_sem`,
-- `cr1_posLoop`, `read1IR_sem4`, `read1IR_sem`) at a generic tree: `nPos` positions, `D` steps below the cap, rows of
-- `z` zero words and `occ` leaf words.

/-!
# `readGIR_sem`: the generic column reads compute `readRowG`

After the index (`idxIR4`), `readGIR bX pL capW wB (2^ht) (ht − lv) z occ` stores `readRowG ht lv z occ L cap p` at
`wB + (z + occ) p + t` (`p < 2^ht`, `t < z + occ`); the index and the heap outside `[wB, wB + (z + occ) 2^ht)` are
kept. `readRowG` is the first-preimage reading of WP-5's `leafBytes` under `⟨ht, z + occ, lv, cap⟩`: `z` zero words,
then the leaf's first `occ` words.
-/

namespace Lvm.X

open RecursionFast

attribute [local irreducible] entryK storeM

/-! ## The pure reading -/

/-- The leaf bytes the log holds under the cap `cap` of a tree of height `ht` with a cap at level `lv`
(`none`: an erasure); WP-5's `leafBytes L ⟨ht, _, lv, cap⟩ p`. -/
def xLeafBytesG (ht lv : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p % 2 ^ ht / 2 ^ (ht - lv)]?).bind fun v =>
    (xDescend L (ht - lv) v (p % 2 ^ ht)).bind fun d => (xFindA L d).map fun e => xQb e.1

/-- **The row the log holds** at position `p`: `z` zero words, then the leaf's first `occ` words; an erasure reads
as the row of the empty byte string. -/
def readRowG (ht lv z occ : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((xLeafBytesG ht lv L cap p).getD [])

@[simp] theorem readRowG_length (ht lv z occ : ℕ) (L : Log) (cap : List Digest) (p : ℕ) :
    (readRowG ht lv z occ L cap p).length = z + occ := by
  simp [readRowG, xRowOf]

theorem readRowG_getD (ht lv z occ : ℕ) (L : Log) (cap : List Digest) (p : ℕ) {t : ℕ} (ht' : t < z + occ) :
    (readRowG ht lv z occ L cap p).getD t 0 = if t < z then 0 else
      decLE ((((xLeafBytesG ht lv L cap p).getD []).drop (8 * (t - z))).take 8) := by
  rw [List.getD_eq_getElem _ _ (by rw [readRowG_length]; exact ht')]
  simp only [readRowG, xRowOf]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp
  · simp only [List.length_replicate] at h1; (clear * - h2 h1; omega)
  · simp only [List.length_replicate] at h1; omega
  · simp

/-- The reading at position `p` under the cap node `p / 2^D`, `D` steps down (`none` past the cap). -/
def crRdG (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v => crRdN D L v p

theorem crRdG_eq {D : ℕ} {L : Log} {cap : List Digest} {p : ℕ} (hpc : p / 2 ^ D < cap.length) :
    crRdG D L cap p = crRdN D L (cap[p / 2 ^ D]'hpc) p := by
  unfold crRdG
  rw [List.getElem?_eq_getElem hpc]
  rfl

/-- On a position of the tree, the leaf bytes are the machine's reading. -/
theorem xLeafBytesG_eq {ht lv : ℕ} {L : Log} {cap : List Digest} {p : ℕ} (hp : p < 2 ^ ht) :
    xLeafBytesG ht lv L cap p = crRdG (ht - lv) L cap p := by
  unfold xLeafBytesG crRdG crRdN
  rw [Nat.mod_eq_of_lt hp]

/-- **Row word `t` of a reading** as the machine stores it: `z` zero words, then the leaf words. -/
def crGRowW (z : ℕ) (o : Option (List UInt8)) (t : ℕ) : Word :=
  if t < z then 0 else crLeafW o (t - z)

/-- **The stored word as a `K` element is the row's word.** -/
theorem crGRowW_readRowG {ht lv z occ : ℕ} (L : Log) (cap : List Digest) {p : ℕ} (hp : p < 2 ^ ht)
    {t : ℕ} (ht' : t < z + occ) :
    wK (crGRowW z (crRdG (ht - lv) L cap p) t) = (readRowG ht lv z occ L cap p).getD t 0 := by
  rw [readRowG_getD ht lv z occ L cap p ht', crGRowW, xLeafBytesG_eq hp]
  split_ifs
  · rfl
  · rw [wK_crLeafW]

/-! ## The cap node -/

/-- **The cap node's words**: after `crCapGPs capW D ; crLd4`, `rQ0 … rQ3` hold `cap[p / 2^D]`. -/
theorem crG_capLd_sem (I : Array Word) (s : St) (hM : Inv s.M) {capW D : ℕ} {cap : List Digest}
    (hD : D < 64) (hcw : capW + 4 * cap.length < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      I.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    {p : ℕ} (hp : p < 2 ^ 62) (he : p / 2 ^ D < cap.length) (hP : rd s.M crP = toWord p) :
    [rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M rQ0,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M rQ1,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M rQ2,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M rQ3] =
      packBytes (cap[p / 2 ^ D]'he).toList := by
  have hs := hM.1
  simp only [regs] at hs
  have hw : WF (.blk (crCapGPs capW D)) := by simp +decide only [crCapGPs, WF, Prim.dst, crK, crB,
    crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]
  have hle : p / 2 ^ D ≤ p := Nat.div_le_self _ _
  have hA : rd (semXIR I (.blk (crCapGPs capW D)) s).M crTA = toWord (capW + 4 * (p / 2 ^ D)) := by
    simp only [crCapGPs, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crK, crB, crTA]; (clear * - s capW D cap p hs; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hP, shr_toWord (by (clear * - hp; omega)) hD, show (2 : Word) = toWord 2 from rfl]
    generalize p / 2 ^ D = e at hle ⊢
    rw [shl_toWord (by norm_num) (by (clear * - hp hle; omega)), add_toWord]
    congr 1
    (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
  rw [semXIR_seq, cr_ld4_sem _ _ (inv_sem _ hw hM) (by (clear * - hcw he; omega)) hA, cr_pk_digest_eq4,
    ← hcap _ he 0 (by decide), ← hcap _ he 1 (by decide), ← hcap _ he 2 (by decide),
    ← hcap _ he 3 (by decide)]
  simp only [Nat.add_zero]

/-! ## The row: zero prefix and copy -/

theorem crG_wf_zero (z : ℕ) : WF (crZeroG z) := by
  simp +decide only [crZeroG, crZeroBody, WF, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, regs,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]

/-- The registers the zero prefix keeps. -/
theorem crG_zero_nw (z : ℕ) {r : ℕ} (hr : r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) :
    ¬ Writes (crZeroG z) r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  simp +decide only [crZeroG, crZeroBody, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, crX, crQe,
    crP, crTA, cr8, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false,
    not_or, exists_false, not_false_eq_true, and_self]

/-- **The row's zero prefix**: from `crWA = a`, cells `a … a + z − 1` get `0`; every other heap cell is kept;
`crWA` ends at `a + z`. -/
theorem crZeroG_sem (I : Array Word) (s : St) (hM : Inv s.M) {z a : ℕ} (ha : regs ≤ a)
    (ha2 : a + z < 2 ^ 64) (hsz : a + z ≤ s.M.size) (hA : rd s.M crWA = toWord a) :
    (∀ i < z, rd (semXIR I (crZeroG z) s).M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z) ≤ y) → rd (semXIR I (crZeroG z) s).M y = rd s.M y) ∧
    Inv (semXIR I (crZeroG z) s).M ∧ rd (semXIR I (crZeroG z) s).M crWA = toWord (a + (z)) := by
  have hs := hM.1
  simp only [regs] at hs ha
  rw [crZeroG, semXIR_seq]
  have w0 : WF (.blk [.const crV 0, .const crNw (toWord (z))]) := by
    simp +decide only [WF, Prim.dst, crV, crNw, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
      forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const crV 0, .const crNw (toWord (z))]) s
  have r0 : rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crV = 0 ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crNw =
        toWord (z) ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crWA =
        toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crV, crNw, crWA]; (clear * - s I z a hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hA
  have k0 : ∀ y, regs ≤ y →
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M y = rd s.M y :=
    hframe I _ s (by simp +decide only [Lo, Prim.dst, regs, crV, crNw, List.mem_cons,
      List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  generalize semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s = s0
    at hM0 z0 r0 k0
  obtain ⟨v0, n0, a0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M crV = 0 ∧ rd s'.M crWA = toWord (a + j) ∧ (∀ i < j, rd s'.M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + j ≤ y) → rd s'.M y = rd s.M y)
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp →
      rd (entryK crCw crNw (toWord (z)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK crCw crNw (toWord (z)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun y hy _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), v0]
    · rw [hE _ (by decide) (by decide), a0, Nat.add_zero]
    · simp only [regs] at hy
      rw [hE _ (by simp only [crCw]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega)),
        k0 y (by simp only [regs]; (clear * - hy; omega))]
  have hstep : ∀ j s', j < z → P j s' →
      P (j + 1) (decS crCw (semXIR I crZeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [crZeroBody, semXIR_seq]
    obtain ⟨c1, c2, hM1⟩ := store_sem I s' i1 (p := crWA) (v := crV) (x := a + j) (by decide)
      (by decide) i4 (by simp only [regs]; (clear * - ha; omega)) (by (clear * - ha2 hj; omega)) (by (clear * - hsz z0 h0 hj i2; omega))
    have z1 := size_sem I (.store crWA crV) s'
    generalize semXIR I (.store crWA crV) s' = s1 at c1 c2 hM1 z1
    have hs1 := hM1.1
    simp only [regs] at hs1
    have hdr : ∀ r, r < regs → r ≠ a + j := fun r hr => by simp only [regs] at hr; (clear * - ha ha2 hr; omega)
    have b2 : ∀ r, r ≠ crWA → rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M r = rd s1.M r :=
      fun r hr => by
        simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
    have hM2 := inv_sem I (P := .blk [.op .add crWA crWA cOne])
      (by simp +decide only [WF, Prim.dst, crWA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
        forall_eq, or_false, and_true]) hM1
    have hd : ∀ y, y ≠ crCw → rd (decS crCw (semXIR I (.blk [.op .add crWA crWA cOne]) s1)).M y =
        rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M y := fun y hy => rd_decS (Ne.symm hy) _
    have hx : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ crWA ∧ y ≠ cTmp := fun y hy => by
      simp only [regs, crCw, crWA, cTmp] at *; (clear * - hy; omega)
    refine ⟨inv_decS hM2 (by decide), by rw [size_decS, size_sem, z1, i2], ?_, ?_,
      fun i hi => ?_, fun y hy hy2 => ?_⟩
    · rw [hd _ (by decide), b2 _ (by decide), c2 _ (hdr _ (by decide)) (by decide), i3]
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [crWA]; (clear * - hs z0 h0 i2 z1; omega)), c2 _ (hdr _ (by decide)) (by decide), i4,
        c2 _ (hdr _ (by decide)) (by decide), show rd s'.M cOne = 1 from i1.2 0 (by decide),
        add_one_toWord, Nat.add_assoc]
    · obtain ⟨x1, x2, x3⟩ := hx (a + i) (by simp only [regs]; (clear * - ha; omega))
      rw [hd _ x1, b2 _ x2]
      by_cases hij : i = j
      · subst hij; rw [c1, i3]
      · rw [c2 _ (by (clear * - hij; omega)) x3, i5 i (by (clear * - hi hij; omega))]
    · obtain ⟨x1, x2, x3⟩ := hx y hy
      rw [hd _ x1, b2 _ x2, c2 _ (by (clear * - hy2 x1 x2 x3; omega)) x3, i6 y hy (by (clear * - hy2 x1 x2 x3; omega))]
  have hfin := loopK_run I crZeroBody P s0 hM0 (c := crCw) (n := crNw) (K := z)
    (by decide) (by decide) (by decide) n0 (by (clear * - ha ha2; omega)) h0 hstep
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2, hfin.1, hfin.2.2.2.1⟩


/-- What the copy stores at row cell `i`: `0` in the first `z` cells, then copy word `i − z`. -/
def crCpRowG (I : Array Word) (x : Word) (ql z i : ℕ) : Word :=
  if i < z then 0 else crCpW I x ql (i - z)

/-- **The copy**: from `crX = x`, `crQe = ql`, `crWA = a`, cells `a … a + z + occ − 1` get `crCpRowG I x ql z ·`
(`z` zero words, then copy words `0 … occ − 1`); every other heap cell is kept; `crWA` ends at `a + z + occ`. -/
theorem crCopyG_sem (I : Array Word) (s : St) (hM : Inv s.M) {x : Word} {ql z occ a : ℕ}
    (hql : ql < 2 ^ 64) (ho : occ < 2 ^ 60) (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64)
    (hsz : a + (z + occ) ≤ s.M.size)
    (hX : rd s.M crX = x) (hQ : rd s.M crQe = toWord ql) (hA : rd s.M crWA = toWord a) :
    (∀ i < z + occ, rd (semXIR I (crCopyG z occ) s).M (a + i) = crCpRowG I x ql z i) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) → rd (semXIR I (crCopyG z occ) s).M y = rd s.M y) ∧
    Inv (semXIR I (crCopyG z occ) s).M ∧ rd (semXIR I (crCopyG z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR I (crCopyG z occ) s).M crP = rd s.M crP := by
  -- the zero prefix
  obtain ⟨z1, z2, hMz, az⟩ := crZeroG_sem I s hM (z := z) ha (by (clear * - ho ha2; omega)) (by (clear * - ho hsz; omega)) hA
  have fz : ∀ r, (r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) →
      rd (semXIR I (crZeroG z) s).M r = rd s.M r := fun r hr =>
    frame I _ s (crG_wf_zero z) hM r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (crG_zero_nw z hr)
  have hszz := size_sem I (crZeroG z) s
  rw [crCopyG, semXIR_seq]
  generalize semXIR I (crZeroG z) s = s1 at z1 z2 hMz az fz hszz
  have hX1 : rd s1.M crX = x := (fz _ (.inl rfl)).trans hX
  have hQ1 : rd s1.M crQe = toWord ql := (fz _ (.inr (.inl rfl))).trans hQ
  have hP1 : rd s1.M crP = rd s.M crP := fz _ (.inr (.inr (.inl rfl)))
  -- the copy of `occ` words to `a + z`
  have hs := hMz.1
  have h1 : rd s1.M cOne = 1 := hMz.2 0 (by decide)
  simp only [regs] at hs
  have wf0 : WF (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) := by
    simp +decide only [WF, Prim.dst, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I wf0 hMz
  have hH0 := hframe I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) s1
    (by simp +decide only [Lo, Prim.dst, regs, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hsz0 := size_sem I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1
  have r0 : rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crTA = x + toWord (1 + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M cr8 = toWord (8 * 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crNw = toWord occ ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crQe = toWord ql ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crWA = toWord (a + z + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crP = rd s1.M crP := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; (clear * - s1 I s ql z occ a hs hsz0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hQ1 | exact az | (rw [hX1, h1]; all_goals rfl)
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1 = s0 at hM0 hH0 hsz0 r0
  obtain ⟨t0, e0, n0, q0, a0, p0⟩ := r0
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp → rd (entryK crCw crNw (toWord occ) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCw crNw (toWord occ) s0.M) crCw = toWord occ :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCw) (n := crNw) (K := toWord occ) hM0 (by decide)
  have e : semXIR I (.loopK crCw crNw (toWord occ) crCopyBody) s0 =
      iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show occ < 2 ^ 64 by (clear * - ho; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ cTmp := fun y hy => by
    simp only [crCw, cTmp, regs] at *; (clear * - hy; omega)
  obtain ⟨d1, d2, d3, d4, d5⟩ := cr_copyLoop I (a := a + z) (nw := occ) hql
    (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (by (clear * - ha2; omega)) ho occ 0 ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - occ; omega))) hME (by simp only [size_entryK]; (clear * - hsz hszz hsz0; omega)) (by rw [hE _ (by decide) (by decide), a0])
    (by rw [hE _ (by decide) (by decide), t0]) (by rw [hE _ (by decide) (by decide), e0])
    (by rw [hE _ (by decide) (by decide), q0])
  have back : ∀ y, regs ≤ y → (y < a + z ∨ a + (z + occ) ≤ y) →
      rd (iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩).M y =
        rd s1.M y := fun y hy1 hy2 => by
    rw [d2 y hy1 (by (clear * - hy2; omega))]
    show rd (entryK crCw crNw (toWord occ) s0.M) y = rd s1.M y
    rw [hE y (hy y hy1).1 (hy y hy1).2, hH0 y hy1]
  refine ⟨fun i hi => ?_, fun y hy1 hy2 => ?_, d3, ?_, ?_⟩
  · rw [crCpRowG]
    split_ifs with h
    · rw [back _ (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (.inl (by (clear * - h; omega))), z1 i h]
    · rw [show a + i = a + z + (i - z) by (clear * - h; omega)]
      exact d1 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i z; omega))) (by (clear * - hi h; omega))
  · rw [back y hy1 (by (clear * - ho hy2; omega)), z2 y hy1 (by (clear * - ho hy2; omega))]
  · rw [d4, show a + z + (0 + occ) = a + (z + occ) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  · rw [d5]
    show rd (entryK crCw crNw (toWord occ) s0.M) crP = rd s.M crP
    rw [hE _ (by decide) (by decide), p0, hP1]

section PosG

variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

/-- **One position**: the row of position `p` at `a … a + z + occ − 1`; `crP := p + 1`,
`crWA := a + (z + occ)`; every other heap cell kept. -/
theorem crPosG_sem (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : rd s.M crP = toWord p) (hA : rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < (z + occ), rd (semXIR (crTape c π L) (crPosG bX pL capW D z occ) s).M (a + t) =
      crGRowW z (crRdG D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      rd (semXIR (crTape c π L) (crPosG bX pL capW D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (crPosG bX pL capW D z occ) s).M ∧
    rd (semXIR (crTape c π L) (crPosG bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR (crTape c π L) (crPosG bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1
  simp only [regs] at hs
  -- the cap node
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_lo_ld4⟩
  have q1 := crG_capLd_sem I s hM hD64 hcw hcap (by (clear * - hn hp; omega)) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M r =
      rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4) s
  rw [crPosG, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s = s1 at q1 hH1 f1 hM1 hsz1
  -- `crOk := 1`, the height count
  have wf2 : WF (.blk [.const crOk 1, .const crNH (toWord D)]) := by simp +decide only [WF,
    Prim.dst, crOk, crNH, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false,
    and_true]
  have hs1 := hM1.1
  simp only [regs] at hs1
  have r2 : ∀ r, r ≠ crOk → r ≠ crNH →
      rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord D)]) s1).M r = rd s1.M r :=
    fun r h1 h2 => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
  have o2 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord D)]) s1).M crOk = 1 ∧
      rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord D)]) s1).M crNH = toWord D := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crOk, crNH]; (clear * - s1 nPos D z occ bX pL s capW cap p a hs hsz1; omega))) only
      [rd_set_self, rd_set_ne]
  have hM2 := inv_sem I wf2 hM1
  have hsz2 := size_sem I (.blk [.const crOk 1, .const crNH (toWord D)]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crOk 1, .const crNH (toWord D)]) s1 = s2 at r2 o2 hM2 hsz2
  have hW2 : crWalkN D L (cap[p / 2 ^ D]'hpc) p D s2.M := by
    refine .inl ⟨o2.1, cap[p / 2 ^ D]'hpc, ?_, rfl⟩
    rw [r2 rQ0 (by decide) (by decide), r2 rQ1 (by decide) (by decide),
      r2 rQ2 (by decide) (by decide), r2 rQ3 (by decide) (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → rd s2.M y = rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; (clear * - hy; omega)) (by simp only [crNH, regs] at *; (clear * - hy; omega)),
      hH1 y hy]
  -- the height loop
  have hE : ∀ i, i ≠ crHc → i ≠ cTmp → rd (entryK crHc crNH (toWord D) s2.M) i = rd s2.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crHc crNH (toWord D) s2.M) crHc = toWord D :=
    entryK_count hM2 (by decide) (by decide) (by decide) o2.2
  have hME := inv_entryK (c := crHc) (n := crNH) (K := toWord D) hM2 (by decide)
  have e : semXIR I (.loopK crHc crNH (toWord D) (crNode bX pL)) s2 =
      iterL (semXIR I (crNode bX pL)) crHc D ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show D < 2 ^ 64 by (clear * - hD64; omega))]
  have hyE : ∀ y, regs ≤ y → y ≠ crHc ∧ y ≠ cTmp := fun y hy => by
    simp only [crHc, cTmp, regs] at *; (clear * - hy; omega)
  have hWE : crWalkN D L (cap[p / 2 ^ D]'hpc) p D (entryK crHc crNH (toWord D) s2.M) := by
    unfold crWalkN at hW2 ⊢
    rw [hE crOk (by decide) (by decide), hE rQ0 (by decide) (by decide),
      hE rQ1 (by decide) (by decide), hE rQ2 (by decide) (by decide),
      hE rQ3 (by decide) (by decide)]
    exact hW2
  have hxr : ∀ a', regs ≤ bX + a' := fun a' => by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)
  have hXE : ∀ a' < L.length, rd (entryK crHc crNH (toWord D) s2.M) (bX + a') = Xi a' :=
    fun a' ha' => by
      rw [hE _ (hyE _ (hxr a')).1 (hyE _ (hxr a')).2, hH2 _ (hxr a'), hXs a' ha']
  have hPE : rd (entryK crHc crNH (toWord D) s2.M) crP = toWord p := by
    rw [hE _ (by decide) (by decide), r2 _ (by decide) (by decide), f1 _ (.inl rfl), hP]
  obtain ⟨n1, n2, n3, n4, n5⟩ := cr_nodeLoopN hbX hbX2 hpL hD hX (by (clear * - hn hp; omega)) D
    ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩ hD64 hME hXE hPE hcnt hWE
  have hH3 : ∀ y, regs ≤ y →
      rd (iterL (semXIR I (crNode bX pL)) crHc D ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩).M y =
        rd s.M y := fun y hy => by
    rw [n3 y hy]
    show rd (entryK crHc crNH (toWord D) s2.M) y = _
    rw [hE y (hyE y hy).1 (hyE y hy).2, hH2 y hy]
  have hP3 : rd (iterL (semXIR I (crNode bX pL)) crHc D
      ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩).M crP = toWord p := by
    rw [n4]
    show rd (entryK crHc crNH (toWord D) s2.M) crP = _
    rw [hE _ (by decide) (by decide), r2 _ (by decide) (by decide), f1 _ (.inl rfl), hP]
  have hA3 : rd (iterL (semXIR I (crNode bX pL)) crHc D
      ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩).M crWA = toWord a := by
    rw [n5]
    show rd (entryK crHc crNH (toWord D) s2.M) crWA = _
    rw [hE _ (by decide) (by decide), r2 _ (by decide) (by decide), f1 _ (.inr rfl), hA]
  have hsz3 : (iterL (semXIR I (crNode bX pL)) crHc D
      ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩).M.size = s.M.size := by
    rw [size_iterL (fun s' => size_sem I (crNode bX pL) s')]
    show (entryK crHc crNH (toWord D) s2.M).size = _
    rw [size_entryK, hsz2, hsz1]
  rw [semXIR_seq, e]
  generalize iterL (semXIR I (crNode bX pL)) crHc D ⟨entryK crHc crNH (toWord D) s2.M, s2.o⟩ = s3
    at n1 n2 hH3 hP3 hA3 hsz3
  -- the leaf
  obtain ⟨ql, hql, c1, c2⟩ := cr_leaf_semN hbX hbX2 hpL hD hX s3 n2 (fun a' ha' => by
    rw [hH3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a' ha']) n1
  have hH4 := hframeK I (crLeaf bX pL) s3 cr_loK_leaf
  have hP4 : rd (semXIR I (crLeaf bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (cr_wf_leaf (bX := bX) (pL := pL)) n2 crP (by decide)
      (cr_leaf_nw (.inl rfl)), hP3]
  have hA4 : rd (semXIR I (crLeaf bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (cr_wf_leaf (bX := bX) (pL := pL)) n2 crWA (by decide)
      (cr_leaf_nw (.inr rfl)), hA3]
  have hM4 := inv_sem I (cr_wf_leaf (bX := bX) (pL := pL)) n2
  have hsz4 := size_sem I (crLeaf bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (crLeaf bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
  -- the copy
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by (clear * - hsz hsz1 hsz2 hsz3 hsz4; omega)) rfl c1 hA4
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5
  have hs5 := k3.1
  simp only [regs] at hs5
  have hc5 : rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = rd s5.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - ha; omega)), k1 t ht, crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, crRdG_eq hpc]
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - hy1; omega)), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; (clear * - hs5; omega)), k5, hP4, hc5, add_one_toWord]

/-- **The position loop**: `m` positions from `j` fill their rows (`z` zero words, then the leaf words) at
`wB + (z + occ) q`. -/
theorem crPosG_loop (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, rd s.M (bX + a) = Xi a) → rd s.M crP = toWord j →
      rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < (z + occ),
        rd (iterL (semXIR (crTape c π L) (crPosG bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (crRdG D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        rd (iterL (semXIR (crTape c π L) (crPosG bX pL capW D z occ)) crCp m s).M y = rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (crPosG bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _ => ⟨fun q h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega))
    obtain ⟨b1, b2, b3, b4, b5⟩ := crPosG_sem (z := z) (occ := occ) hbX hbX2 hpL hD hX s hM hXs hcl hcw hn hD64 ho hcap (p := j)
      (a := wB + (z + occ) * j) (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega)) hP hA (by (clear * - wB z occ j nPos D bX pL capW cap hwB m s; omega)) (by (clear * - wB z occ j nPos D bX pL hbX2 capW cap hwB2 m s e1 hmj; omega)) (by (clear * - wB z occ j s nPos D bX pL capW cap hwB2 m hsz e1 hmj; omega))
    have hM' : Inv (decS crCp (semXIR I (crPosG bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → rd (decS crCp (semXIR I (crPosG bX pL capW D z occ) s)).M r =
        rd (semXIR I (crPosG bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; (clear * - y nPos D z occ bX pL capW wB cap m j s hy; omega)
    have hsz' : bX ≤ (decS crCp (semXIR I (crPosG bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := crPosG_loop hD hX hcl hcw hn hD64 ho hcap hwB hwB2 m (j + 1) _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s hjm; omega)) hM'
      hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega))),
          b2 _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega)) (.inr (by (clear * - wB z occ j bX a nPos D c π L pL capW cap hwB2 m s e1 hmj; omega))), hXs a ha])
      (by rw [dk _ (by decide), b5])
      (by rw [dk _ (by decide), b4, e1, Nat.add_assoc])
    have e3 : (z + occ) * (j + 1 + m) = (z + occ) * (j + (m + 1)) := by
      rw [show j + 1 + m = j + (m + 1) by (clear * - j m nPos D z occ c π L bX pL capW wB cap s; omega)]
    rw [e3] at d2
    simp only [iterL]
    refine ⟨fun q h1 h2 t ht => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega)) (.inl (by (clear * - wB z occ q t nPos D c π L bX pL capW cap m s ht e1; omega))), dk _ (hy _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega))), b1 t ht]
      · exact d1 q (by (clear * - j q nPos D z occ c π L bX pL capW wB cap m s h1 t hq; omega)) (by (clear * - q j m nPos D z occ c π L bX pL capW wB cap s h2 t; omega)) t ht
    · have h2 : y < wB + (z + occ) * (j + 1) ∨ wB + (z + occ) * (j + (m + 1)) ≤ y := by
        rcases hy2 with h | h
        · exact .inl (by rw [e1]; (clear * - y wB z occ j nPos D c π L bX pL capW cap ho m s e1 h; omega))
        · exact .inr h
      have h3 : y < wB + (z + occ) * j ∨ wB + (z + occ) * j + (z + occ) ≤ y := by
        rcases hy2 with h | h
        · exact .inl h
        · refine .inr (le_trans ?_ h)
          rw [Nat.add_assoc, ← e1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s y; omega))) _
      rw [d2 _ hy1 h2, dk _ (hy _ hy1), b2 _ hy1 h3]

/-- **The column reads on a sorted index**: `readGIR bX pL capW wB nPos D z occ` stores at `wB + (z + occ) p + t`
row word `t` of the reading at position `p < nPos` and keeps every heap cell outside `[wB, wB + (z + occ) nPos)`. -/
theorem readGIR_sem4 (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < (z + occ),
      rd (semXIR (crTape c π L) (readGIR bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (crRdG D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      rd (semXIR (crTape c π L) (readGIR bX pL capW wB nPos D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (readGIR bX pL capW wB nPos D z occ) s).M := by
  set I := crTape c π L
  have hs := hM.1
  simp only [regs] at hs
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (nPos))]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crP = toWord 0 ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crWA = toWord (wB + (z + occ) * 0) ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crNp = toWord (nPos) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; (clear * - s nPos D z occ bX pL capW wB cap hs; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals rfl
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 hM
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
  rw [readGIR, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp →
      rd (entryK crCp crNp (toWord (nPos)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCp crNp (toWord (nPos)) s0.M) crCp = toWord (nPos) :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord (nPos)) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord (nPos)) (crPosG bX pL capW D z occ)) s0 =
      iterL (semXIR I (crPosG bX pL capW D z occ)) crCp (nPos)
        ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by (clear * - hn; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by
    simp only [crCp, cTmp, regs] at *; (clear * - hy; omega)
  have hHE : ∀ y, regs ≤ y → rd (entryK crCp crNp (toWord (nPos)) s0.M) y = rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := crPosG_loop hbX hbX2 hpL hD hX hcl hcw hn hD64 ho hcap hwB hwB2 (nPos) 0
    ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - nPos; omega))) hME (by simp only [size_entryK]; (clear * - hsz hsz0; omega))
    (fun a ha => by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) (bX + a) = _
      rw [hHE _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crP = _
      rw [hE _ (by decide) (by decide), p0])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crWA = _
      rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))) (by (clear * - hq; omega)) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by (clear * - hy2; omega))]
  show rd (entryK crCp crNp (toWord (nPos)) s0.M) y = _
  rw [hHE y hy1]

end PosG

/-- **The column reads** of a tree of height `ht` with its cap at level `lv` (`2^ht` positions, `ht − lv` steps):
row word `t` of position `p` is `readRowG ht lv z occ L cap p`'s word `t`; the index and the heap outside the rows
are kept. -/
theorem readGIR_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {ht' lv z occ capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < 2 ^ ht', q / 2 ^ (ht' - lv) < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : 2 ^ ht' < 2 ^ 62) (hD64 : ht' - lv < 64)
    (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 =
        (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ ht' ≤ bX) :
    (∀ p < 2 ^ ht', ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (readGIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (wB + (z + occ) * p + t) = (readRowG ht' lv z occ L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ ht' ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readGIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M y =
        rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (readGIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readGIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M := by
  obtain ⟨r1, r2, r3⟩ := idxIR4_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  have hSX : Sorted4 pL (crTape c π L) L
      (fun a => rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a)) :=
    ⟨r1, r2, r3⟩
  obtain ⟨w1, w2, w3⟩ := readGIR_sem4 hbX hbX2 hpL ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂ hcl hcw hn hD64 ho hcap hwB
    hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))
    (.inr (by (clear * - hwB2; omega))), w3⟩
  rw [rdK, w1 p hp t ht'', crGRowW_readRowG L cap hp ht'']

end Lvm.X
end

end ScopeLvm6XReadG

section ScopeProjectedRows



set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

def trimRegister : XIR :=
  .blk [.const crK (BitVec.ofNat 64 trimShift), .op .shr rQ3 rQ3 crK, .op .shl rQ3 rQ3 crK]

theorem wf_trimRegister : WF trimRegister := by
  simp +decide [trimRegister,WF,Prim.dst,crK,rQ3]

theorem trimRegister_last (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I trimRegister s).M rQ3 = wordLabel (rd s.M rQ3) := by
  have size := hM.1
  simp only [regs] at size
  simp only [trimRegister,semXIR,runPrims,List.foldl,Prim.run,crK,rQ3]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self,rd_set_ne]
  unfold XOp.eval wordLabel trimShift
  split_ifs <;> rfl

theorem trimRegister_targets (I : Array Word) (s : St) (hM : Inv s.M) (d : Digest)
    (h : [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3] = lanes d) :
    [rd (semXIR I trimRegister s).M rQ0,rd (semXIR I trimRegister s).M rQ1,
      rd (semXIR I trimRegister s).M rQ2,rd (semXIR I trimRegister s).M rQ3] = lanes (trimDigest d) := by
  have preserve (r : Nat) (hr : r = rQ0 ∨ r = rQ1 ∨ r = rQ2) :
      rd (semXIR I trimRegister s).M r = rd s.M r :=
    frame I _ s wf_trimRegister hM r (by rcases hr with rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl <;>
        simp +decide [trimRegister,Writes,Prim.dst,crK,rQ3,rQ0,rQ1,rQ2])
  rw [trimRegister_last I s hM,preserve rQ0 (.inl rfl),preserve rQ1 (.inr (.inl rfl)),preserve rQ2 (.inr (.inr rfl))]
  rw [← lanesLabel_digest]
  exact congrArg lanesLabel h

def readFind (projected : Bool) (L : Log) (d : Digest) : Option (ByteArray × Digest) :=
  if projected then L.find? (fun e => decide (logicalAnswer e = d)) else xFindA L d

def readIdx (projected : Bool) (L : Log) (d : Digest) : Option Nat :=
  if projected then projectedIdx L d else ansIdx L d

def readLook (projected : Bool) (bX pL : Nat) : XIR :=
  if projected then lookProjectedIR bX pL else lookIR4 bX pL

theorem readFind_eq_idx (projected : Bool) (L : Log) (d : Digest) :
    readFind projected L d = (readIdx projected L d).bind fun k => L[k]? := by
  cases projected
  · exact xFindA_eq_ansIdx L d
  · simp only [readFind,readIdx,ite_true,projectedIdx]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons,List.findIdx?_cons] at ih ⊢
      by_cases h : logicalAnswer e = d
      · simp [h]
      · simp only [h,decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (logicalAnswer e = d)) <;> simp

theorem readFind_some {b : Bool} {L : Log} {d : Digest} {k : Nat} (h : readIdx b L d = some k) :
    ∃ hk : k < L.length, readFind b L d = some L[k] := by
  have hk : k < L.length := by
    cases b
    · exact (ansIdx_lt h).1
    · exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  exact ⟨hk,by rw [readFind_eq_idx,h,Option.bind_some,List.getElem?_eq_getElem hk]⟩

theorem readFind_none {b : Bool} {L : Log} {d : Digest} (h : readIdx b L d = none) :
    readFind b L d = none := by rw [readFind_eq_idx,h,Option.bind_none]

def readStep (projected : Bool) (L : Log) (p h : Nat) (d : Digest) : Option Digest :=
  (readFind projected L d).bind fun e =>
    if e.1.size = 64 then some (trimDigest (if p / 2^h % 2 = 0 then xWin e.1 0 else xWin e.1 32))
    else none

def readNode (projected : Bool) (bX pL : Nat) : XIR :=
  .ite crOk (.seq (readLook projected bX pL) (.ite rFd (.seq (crGet bX) (.seq (.blk crChkPs)
    (.ite crB (.seq (.blk crChildPs) (.seq crLd4 trimRegister)) (.blk [.const crOk 0])))) (.blk [.const crOk 0])))
    (.blk [])

theorem readLook_spec {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest) (fix : mode = true → trimDigest t = t)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    (∀ k, readIdx mode L t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (readIdx mode L t = none → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (readLook mode bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M r = rd s.M r) := by
  cases mode
  · exact cr_look_spec hbX hbX2 hpL hD hX s hM hXs t hT
  · exact projected_cr_look_spec hbX hbX2 hpL hlabels hD hX s hM hXs t (fix rfl) hT

set_option maxHeartbeats 700000 in
theorem readNode_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {p h : ℕ}
    (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : rd s.M crP = toWord p)
    (hH : rd s.M crHc = toWord (h + 1)) (hOk : rd s.M crOk = 1) {d : Digest}
    (fix : mode = true → trimDigest d = d) (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes d.toList) :
    (∀ d', readStep mode L p h d = some d' → rd (semXIR (crTape c π L) (readNode mode bX pL) s).M crOk = 1 ∧
      [rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ0,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ1,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ2,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ3] = packBytes d'.toList) ∧
    (readStep mode L p h d = none → rd (semXIR (crTape c π L) (readNode mode bX pL) s).M crOk = 0) := by
  set I := crTape c π L with hI
  have hs := hM.1
  simp only [regs] at hs
  rw [readNode, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := readLook_spec hbX hbX2 hpL mode hlabels hD hX s hM hXs d fix hT
  have hP1 := (lk5 crP (by decide) (by decide)).trans hP
  have hH1 := (lk5 crHc (by decide) (by decide)).trans hH
  have hO1 := (lk5 crOk (by decide) (by decide)).trans hOk
  generalize semXIR I (readLook mode bX pL) s = s1 at lk1 lk2 lk3 lk4 hP1 hH1 hO1
  have hs1 := lk4.1
  simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : readIdx mode L d with
  | none =>
    have hn : readStep mode L p h d = none := by simp [readStep, readFind_none hk]
    rw [lk2 hk, if_pos rfl]
    refine ⟨fun d' h' => (by rw [hn] at h'; cases h'), fun _ => ?_⟩
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crOk]; (clear * - hs1; omega))
  | some k =>
    obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
    obtain ⟨hkL, hpre⟩ := readFind_some hk
    rw [hfd, if_neg (by decide)]
    have hxl := hD.posE_lt hkL
    have hsm := hD.small
    obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by (clear * - hb hkL hsm; omega))
      (by (clear * - hkL hxl; omega)) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2 hkL; omega)), hXs b hb, hxb])
    have fG : ∀ r, r = crOk ∨ r = crP ∨ r = crHc → rd (semXIR I (crGet bX) s1).M r = rd s1.M r :=
      fun r hr => frame I _ s1 (cr_wf_get (bX := bX)) lk4 r
        (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;>
          simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crP, crHc, or_false])
    have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
    rw [semXIR_seq]
    generalize semXIR I (crGet bX) s1 = s2 at g1 g2 fG hM2
    have hB := cr_chk_sem I s2 hM2
    rw [g2, cr_nodeFlag hD hkL] at hB
    have fC : ∀ r, r = crOk ∨ r = crP ∨ r = crHc ∨ r = crX →
        rd (semXIR I (.blk crChkPs) s2).M r = rd s2.M r :=
      fun r hr => frame I _ s2 cr_wf_chk hM2 r
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide only [crChkPs, Writes, Prim.dst, crK, crB, crOk, crP, crHc, crX,
            List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
    have hM3 := inv_sem I cr_wf_chk hM2
    rw [semXIR_seq]
    generalize semXIR I (.blk crChkPs) s2 = s3 at hB fC hM3
    have hs3 := hM3.1
    simp only [regs] at hs3
    rw [semXIR_ite, hB]
    by_cases hC : L[k].1.size = 64
    · rw [decide_eq_true hC, if_neg bW_ne_zero]
      have hsome : readStep mode L p h d =
          some (trimDigest (if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32)) := by
        simp only [readStep, hpre, Option.bind_some, if_pos hC]
      refine ⟨fun d' h' => ?_, fun h' => by rw [hsome] at h'; cases h'⟩
      rw [hsome] at h'
      have target := Option.some.inj h'
      subst d'
      rw [semXIR_seq]
      have hA := cr_child_sem I s3 hM3 (x := posE4 pL L k) (p := p) (h := h) (by (clear * - hp hkL; omega)) hh
        (by rw [fC _ (.inr (.inr (.inr rfl))), g1])
        (by rw [fC _ (.inr (.inl rfl)), fG _ (.inr (.inl rfl)), hP1])
        (by rw [fC _ (.inr (.inr (.inl rfl))), fG _ (.inr (.inr rfl)), hH1])
      have hM4 := inv_sem I cr_wf_child hM3
      have hO4 : rd (semXIR I (.blk crChildPs) s3).M crOk = 1 := by
        rw [frame I _ s3 cr_wf_child hM3 crOk (by decide) (by
          simp +decide only [crChildPs, Writes, Prim.dst, crK, crB, crTA, crOk]), fC _ (.inl rfl),
          fG _ (.inl rfl), hO1]
      generalize semXIR I (.blk crChildPs) s3 = s4 at hA hM4 hO4
      have hbt : p / 2 ^ h % 2 ≤ 1 := by (clear * - hkL; omega)
      rw [semXIR_seq]
      let picked := if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32
      let loaded := semXIR I crLd4 s4
      have valid := inv_sem I cr_wf_ld4 hM4
      have output : [rd loaded.M rQ0, rd loaded.M rQ1, rd loaded.M rQ2, rd loaded.M rQ3] = lanes picked := by
        rw [show loaded = semXIR I crLd4 s4 from rfl,
          cr_ld4_sem I s4 hM4 (by (clear * - hkL hxl hC hbt; omega)) hA]
        exact cr_child_words hD hkL hC hbt
      refine ⟨?_, trimRegister_targets I loaded valid picked output⟩
      rw [frame I _ loaded wf_trimRegister valid crOk (by decide) (by
        simp +decide [trimRegister,Writes,Prim.dst,crK,rQ3,crOk])]
      unfold loaded
      rw [frame I _ s4 cr_wf_ld4 hM4 crOk (by decide) (by
        simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false])]
      exact hO4
    · rw [decide_eq_false hC, if_pos bW_false]
      have hnone : readStep mode L p h d = none := by
        simp only [readStep, hpre, Option.bind_some, if_neg hC]
      refine ⟨fun d' h' => (by rw [hnone] at h'; cases h'), fun _ => ?_⟩
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [crOk]; (clear * - hkL hs3; omega))

def ReadWalk (target : Option Digest) (M : Mem) : Prop :=
  (rd M crOk = 1 ∧ ∃ d, [rd M rQ0,rd M rQ1,rd M rQ2,rd M rQ3] = lanes d ∧ target = some d) ∨
  (rd M crOk = 0 ∧ target = none)

def readLeaf (mode : Bool) (bX pL : Nat) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (readLook mode bX pL) (.ite rFd (.seq (crGet bX)
    (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

theorem readLeaf_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (target : Option Digest)
    (hW : ReadWalk target s.M)
    (fixed : ∀ d, target = some d → mode = true → trimDigest d = d) :
    ∃ ql < 2^64, rd (semXIR (crTape c π L) (readLeaf mode bX pL) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (rd (semXIR (crTape c π L) (readLeaf mode bX pL) s).M crX) ql t =
        crLeafW ((target.bind (readFind mode L)).map fun e => xQb e.1) t := by
  set I := crTape c π L with hI
  have hs := hM.1
  simp only [regs] at hs
  rw [readLeaf, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const crQe 0]) (by simp +decide only [WF, Prim.dst, crQe]) hM
  have hQ0 : rd (semXIR I (.blk [.const crQe 0]) s).M crQe = toWord 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; (clear * - hs; omega))
  have fr0 : ∀ r, r ≠ crQe → rd (semXIR I (.blk [.const crQe 0]) s).M r = rd s.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  have hXs0 : ∀ a < L.length, rd (semXIR I (.blk [.const crQe 0]) s).M (bX + a) = Xi a :=
    fun a ha => by rw [fr0 _ (by simp only [crQe, regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha]
  have hW0 : ReadWalk target (semXIR I (.blk [.const crQe 0]) s).M := by
    unfold ReadWalk at hW ⊢
    rw [fr0 crOk (by decide), fr0 rQ0 (by decide), fr0 rQ1 (by decide), fr0 rQ2 (by decide),
      fr0 rQ3 (by decide)]
    exact hW
  generalize semXIR I (.blk [.const crQe 0]) s = s0 at hM0 hQ0 hXs0 hW0
  have hs0 := hM0.1
  simp only [regs] at hs0
  rw [semXIR_ite]
  rcases hW0 with ⟨hOk, d, hT, hc⟩ | ⟨hOk, hc⟩
  · rw [hOk, if_neg (by decide), semXIR_seq]
    rw [hc, Option.bind_some]
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ :=
      readLook_spec hbX hbX2 hpL mode hlabels hD hX s0 hM0 hXs0 d (fixed d hc) hT
    have hQ1 := (lk5 crQe (by decide) (by decide)).trans hQ0
    generalize semXIR I (readLook mode bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQ1
    have hs1 := lk4.1
    simp only [regs] at hs1
    rw [semXIR_ite]
    cases hk : readIdx mode L d with
    | none =>
      rw [lk2 hk, if_pos rfl, readFind_none hk]
      refine ⟨0, by norm_num, hQ1, fun t => ?_⟩
      simp [crCpW_zero, crLeafW_none]
    | some k =>
      obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, hpre⟩ := readFind_some hk
      rw [hfd, if_neg (by decide), hpre, Option.map_some]
      have hxl := hD.posE_lt hkL
      have hsm := hD.small
      have hq := hD.hq _ (List.getElem_mem hkL)
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by (clear * - hb hkL hsm; omega))
        (by (clear * - hkL hxl hq; omega)) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2 hkL; omega)), hXs0 b hb, hxb])
      have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
      rw [semXIR_seq]
      generalize semXIR I (crGet bX) s1 = s2 at g1 g2 hM2
      have hs2 := hM2.1
      simp only [regs] at hs2
      refine ⟨L[k].1.size, hq, ?_, fun t => ?_⟩
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [crQe]; (clear * - hkL hs2; omega)), g2, cr_tp_len hD hkL, or_self_eval]
      · have e : rd (semXIR I (.blk [.op .or crQe crQn crQn]) s2).M crX =
            toWord (posE4 pL L k) := by
          simp only [semXIR, runPrims, List.foldl, Prim.run]
          rw [rd_set_ne (by decide), g1]
        rw [e, cr_cpW_entry hD hkL t]
  · rw [hOk, if_pos rfl]
    rw [hc, Option.bind_none, Option.map_none]
    refine ⟨0, by norm_num, by
      show rd (runPrims [] s0.M) crQe = _
      rw [runPrims_nil, hQ0], fun t => ?_⟩
    rw [crCpW_zero, crLeafW_none]

theorem wf_readLook (mode : Bool) (bX pL : Nat) : WF (readLook mode bX pL) := by
  cases mode
  · exact cr_wf_look bX pL
  · exact wf_lookProjectedIR bX pL

theorem nw_readLook (mode : Bool) (bX pL : Nat) {r : Nat} (hr : 117 ≤ r) :
    ¬ Writes (readLook mode bX pL) r := by
  cases mode
  · exact cr_look_nw bX pL (.inl hr)
  · exact nw_lookProjectedIR bX pL hr

theorem wf_readNode (mode : Bool) (bX pL : Nat) : WF (readNode mode bX pL) := by
  simp +decide [readNode, WF, wf_readLook, cr_wf_get, cr_wf_chk, cr_wf_child,
    cr_wf_ld4, wf_trimRegister,Prim.dst,crOk]

theorem nw_readNode (mode : Bool) (bX pL : Nat) {r : Nat} (hr : r = crP ∨ r = crWA ∨ r = crHc) :
    ¬ Writes (readNode mode bX pL) r := by
  have keep := nw_readLook mode bX pL (show 117 ≤ r by rcases hr with rfl|rfl|rfl <;> decide)
  rcases hr with rfl|rfl|rfl <;>
    simp only [crP,crWA,crHc] at keep <;>
    simp +decide [readNode, Writes, keep, crGet, crChkPs, crChildPs, crLd4, trimRegister,
      Prim.dst, crK, crAd, crX, crQn, crTA, crB, crOk, rQ0,rQ1,rQ2,rQ3,crP,crWA,crHc]

def followPath (L : Log) : Bool → Nat → Nat → Digest → Option Digest
  | _, 0, _, d => some d
  | projected, n+1, p, d => (readStep projected L p n d).bind (followPath L true n p)

def walkPath (bX pL : Nat) : Bool → Nat → XIR
  | _, 0 => .blk []
  | projected, n+1 =>
    .seq (.blk [.const crHc (toWord (n+1))])
      (.seq (readNode projected bX pL) (walkPath bX pL true n))

theorem readStep_fixed (mode : Bool) (L : Log) (p n : Nat) (d a : Digest)
    (h : readStep mode L p n d = some a) : trimDigest a = a := by
  unfold readStep at h
  cases hf : readFind mode L d with
  | none => simp [hf] at h
  | some e =>
    by_cases he : e.1.size = 64
    · simp only [hf,Option.bind_some,ite_eq_left he,Option.some.injEq] at h
      rw [← h,trimDigest_idempotent]
    · simp [hf,he] at h

theorem followPath_fixed (L : Log) (mode : Bool) (n p : Nat) (d a : Digest)
    (success : followPath L mode (n+1) p d = some a) : trimDigest a = a := by
  induction n generalizing mode d with
  | zero =>
    cases step : readStep mode L p 0 d with
    | none => simp [followPath, step] at success
    | some b =>
      have eq : b = a := by simpa only [followPath,step,Option.bind_some,Option.some.injEq] using success
      rw [← eq]
      exact readStep_fixed mode L p 0 d b step
  | succ n ih =>
    obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp success
    exact ih true b tail

theorem loK_readLook (mode : Bool) (bX pL : Nat) : LoK (readLook mode bX pL) := by
  cases mode
  · exact cr_loK_look bX pL
  · have old := cr_loK_look bX pL
    rw [lookIR4_eq] at old
    refine ⟨old.1,old.2.1,?_⟩
    simp +decide [foundProjectedIR,eqProjectedWord,eqTWord,aposIR,ceil8Ps,LoK,Prim.dst,regs,
      rKc,rAd,rX,rPa,rFd,rKa,rH,rQL,rT2]

theorem loK_readNode (mode : Bool) (bX pL : Nat) : LoK (readNode mode bX pL) := by
  simp +decide [readNode,LoK,loK_readLook,crGet,crChkPs,crChildPs,crLd4,trimRegister,
    Prim.dst,regs,crK,crAd,crX,crQn,crTA,crB,crOk,rQ0,rQ1,rQ2,rQ3]

theorem readNode_walk {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    {p h : Nat} (hp : p < 2^62) (hh : h+1 < 64) (hP : rd s.M crP = toWord p)
    (hH : rd s.M crHc = toWord (h+1)) {target : Option Digest}
    (prev : ReadWalk target s.M)
    (fix : ∀ d, target = some d → mode = true → trimDigest d = d) :
    ReadWalk (target.bind (readStep mode L p h))
      (semXIR (crTape c π L) (readNode mode bX pL) s).M := by
  rcases prev with ⟨ok,d,words,found⟩ | ⟨miss,absent⟩
  · rw [found,Option.bind_some]
    have step := readNode_sem hbX hbX2 hpL mode hlabels hD hX s hM hXs hp hh hP hH ok (fix d found) words
    cases next : readStep mode L p h d with
    | none => exact Or.inr ⟨step.2 next,rfl⟩
    | some a => exact Or.inl ⟨(step.1 a next).1,a,(step.1 a next).2,rfl⟩
  · rw [absent,Option.bind_none]
    right
    rw [readNode,semXIR_ite,miss,ite_eq_left rfl]
    exact ⟨by simpa [semXIR,runPrims] using miss,rfl⟩

theorem walkPath_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60)
    (hlabels : (L.map logicalAnswer).Nodup)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {p : Nat} (hp : p < 2^62) :
    ∀ (n : Nat), n < 64 → ∀ (mode : Bool) (target : Option Digest) (s : St),
      Inv s.M → (∀ a < L.length, rd s.M (bX+a) = Xi a) → rd s.M crP = toWord p →
      ReadWalk target s.M → (∀ d, target = some d → mode = true → trimDigest d = d) →
      let after := semXIR (crTape c π L) (walkPath bX pL mode n) s
      Inv after.M ∧ ReadWalk (target.bind (followPath L mode n p)) after.M ∧
      (∀ x, regs ≤ x → rd after.M x = rd s.M x) ∧
      rd after.M crP = rd s.M crP ∧ rd after.M crWA = rd s.M crWA := by
  intro n
  induction n with
  | zero =>
    intro hn mode target s inv indexed hp0 state fix
    simpa [walkPath,followPath,semXIR,runPrims] using
      (show Inv s.M ∧ ReadWalk target s.M ∧ (∀ x, regs ≤ x → rd s.M x = rd s.M x) ∧
        rd s.M crP = rd s.M crP ∧ rd s.M crWA = rd s.M crWA from
        ⟨inv,state,fun _ _ => rfl,rfl,rfl⟩)
  | succ n ih =>
    intro hn mode target s inv indexed hp0 state fix
    let I := crTape c π L
    let setHeight : XIR := .blk [.const crHc (toWord (n+1))]
    let head := semXIR I setHeight s
    let mid := semXIR I (readNode mode bX pL) head
    have wfHeight : WF setHeight := by simp +decide [setHeight,WF,Prim.dst,crHc]
    have invHead : Inv head.M := inv_sem I wfHeight inv
    have keeps (r : Nat) (ne : crHc ≠ r) : rd head.M r = rd s.M r := by
      exact rd_set_ne ne
    have hHead : rd head.M crHc = toWord (n+1) := by
      have size := inv.1
      exact rd_set_self (by change 119 < s.M.size; change 256 ≤ s.M.size at size; omega)
    have stateHead : ReadWalk target head.M := by
      unfold ReadWalk at state ⊢
      rwa [keeps crOk (by decide),keeps rQ0 (by decide),keeps rQ1 (by decide),
        keeps rQ2 (by decide),keeps rQ3 (by decide)]
    have dataHead : ∀ a < L.length, rd head.M (bX+a) = Xi a := by
      intro a ha
      rw [keeps _ (by change 119 ≠ bX+a; change 256 ≤ bX at hbX; omega),indexed _ ha]
    have proofHead := readNode_walk hbX hbX2 hpL mode hlabels hD hX head invHead dataHead
      hp hn ((keeps _ (by decide)).trans hp0) hHead stateHead fix
    have invMid : Inv mid.M := inv_sem I (wf_readNode ..) invHead
    have keepHeap (r : Nat) (hr : regs ≤ r) : rd mid.M r = rd s.M r := by
      rw [hframeK I _ head (loK_readNode ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : Nat) (hr : r = crP ∨ r = crWA) : rd mid.M r = rd s.M r := by
      rw [frame I _ head (wf_readNode ..) invHead _ (by rcases hr with rfl|rfl <;> decide)
        (nw_readNode mode bX pL (hr.elim Or.inl (fun t => Or.inr (Or.inl t))))]
      exact keeps r (by rcases hr with rfl|rfl <;> decide)
    have nextIndex : ∀ j < L.length, rd mid.M (bX+j) = Xi j :=
      fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj)
    have nextFix : ∀ d, target.bind (readStep mode L p n) = some d →
        true = true → trimDigest d = d := by
      intro d ok _
      obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp ok
      exact readStep_fixed mode L p n a d done
    obtain ⟨valid,found,heap,regP,regWA⟩ := ih (by omega) true _
      mid invMid nextIndex ((keepRegs _ (.inl rfl)).trans hp0) proofHead nextFix
    simp only [walkPath,semXIR_seq]
    refine ⟨valid,?_,fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr rfl))⟩
    have bind : target.bind (followPath L mode (n+1) p) =
        (target.bind (readStep mode L p n)).bind (followPath L true n p) := by
      rw [Option.bind_assoc]
      rfl
    rw [bind]
    exact found

end Multiproof.TruncatedMerkle

end ScopeProjectedRows

section ScopeProjectedReadCols


namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

theorem wf_readLeaf (mode : Bool) (bX pL : Nat) : WF (readLeaf mode bX pL) := by
  simp +decide [readLeaf, crGet, WF, Prim.dst, crK, crAd, crX, crQn, crQe, wf_readLook]

theorem loK_readLeaf (mode : Bool) (bX pL : Nat) : LoK (readLeaf mode bX pL) := by
  simp +decide [readLeaf, crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn, crQe, loK_readLook]

theorem nw_readLeaf (mode : Bool) (bX pL : Nat) {r : Nat}
    (hr : r = crP ∨ r = crWA) : ¬ Writes (readLeaf mode bX pL) r := by
  have hl := nw_readLook mode bX pL (show 117 ≤ r by rcases hr with rfl | rfl <;> decide)
  simp only [readLeaf, Writes, not_or]
  refine ⟨?_, ⟨hl, ?_⟩, ?_⟩ <;>
    rcases hr with rfl | rfl <;>
    simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crQe, crP, crWA]

def projectedPos (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1])
    (.seq (walkPath bX pL false D) (.seq (readLeaf (decide (0 < D)) bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedRead (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v => ((followPath L false D p v).bind (readFind (decide (0 < D)) L)).map
    fun e => xQb e.1


def projectedReadIR (bX pL capW wB nPos D z occ : Nat) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPos bX pL capW D z occ))

def projectedRow (ht lv z occ : Nat) (L : Log) (cap : List Digest) (p : Nat) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((projectedRead (ht - lv) L cap (p % 2 ^ ht)).getD [])

theorem projectedRow_word {ht lv z occ : Nat} (L : Log) (cap : List Digest) {p : Nat}
    (hp : p < 2 ^ ht) {t : Nat} (ht' : t < z + occ) :
    wK (crGRowW z (projectedRead (ht - lv) L cap p) t) = (projectedRow ht lv z occ L cap p).getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [projectedRow,xRowOf] using ht')]
  simp only [projectedRow, Nat.mod_eq_of_lt hp, xRowOf, crGRowW]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp; rfl
  · simp only [List.length_replicate] at h2
    omega
  · simp only [List.length_replicate] at h2
    omega
  · simp [wK_crLeafW]

section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

/-- **One position**: the row of position `p` at `a … a + z + occ − 1`; `crP := p + 1`,
`crWA := a + (z + occ)`; every other heap cell kept. -/
theorem projectedPos_sem (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : rd s.M crP = toWord p) (hA : rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < (z + occ), rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M (a + t) =
      crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M ∧
    rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1
  simp only [regs] at hs
  -- the cap node
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_lo_ld4⟩
  have q1 := crG_capLd_sem I s hM hD64 hcw hcap (by (clear * - hn hp; omega)) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M r =
      rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4) s
  rw [projectedPos, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s = s1 at q1 hH1 f1 hM1 hsz1
  have wf2 : WF (.blk [.const crOk 1]) := by simp +decide [WF, Prim.dst, crOk]
  have hs1 := hM1.1
  simp only [regs] at hs1
  have r2 : ∀ r, r ≠ crOk →
      rd (semXIR I (.blk [.const crOk 1]) s1).M r = rd s1.M r :=
    fun r hr => rd_set_ne (Ne.symm hr)
  have o2 : rd (semXIR I (.blk [.const crOk 1]) s1).M crOk = 1 :=
    rd_set_self (by simp only [crOk]; omega)
  have hM2 := inv_sem I wf2 hM1
  have hsz2 := size_sem I (.blk [.const crOk 1]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crOk 1]) s1 = s2 at r2 o2 hM2 hsz2
  have hW2 : ReadWalk (some cap[p / 2 ^ D]) s2.M := by
    refine .inl ⟨o2, cap[p / 2 ^ D], ?_, rfl⟩
    rw [r2 rQ0 (by decide), r2 rQ1 (by decide),
      r2 rQ2 (by decide), r2 rQ3 (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → rd s2.M y = rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; (clear * - hy; omega)),
      hH1 y hy]
  have hP2 : rd s2.M crP = toWord p := by
    rw [r2 _ (by decide), f1 _ (.inl rfl), hP]
  have hA2 : rd s2.M crWA = toWord a := by
    rw [r2 _ (by decide), f1 _ (.inr rfl), hA]
  let target := followPath L false D p cap[p / 2 ^ D]
  obtain ⟨n2, n1, hHeap, hPos, hAddr⟩ := walkPath_sem hbX hbX2 hpL hlabels hD hX
    (by (clear * - hn hp; omega)) D hD64 false (some cap[p / 2 ^ D]) s2 hM2
    (fun j hj => by rw [hH2 _ (by omega), hXs j hj]) hP2 hW2 (by simp)
  change ReadWalk target _ at n1
  have fixTarget : ∀ d, target = some d → decide (0 < D) = true → trimDigest d = d := by
    intro d hd mode
    cases D with
    | zero => simp at mode
    | succ n => exact followPath_fixed L false n p _ d hd
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hsz3 := size_sem I (walkPath bX pL false D) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPath bX pL false D) s2 = s3 at n1 n2 hH3 hP3 hA3 hsz3
  -- the leaf
  obtain ⟨ql, hql, c1, c2⟩ := readLeaf_sem hbX hbX2 hpL (decide (0 < D)) hlabels hD hX s3 n2 (fun a' ha' => by
    rw [hH3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a' ha']) target n1 fixTarget
  have hH4 := hframeK I (readLeaf (decide (0 < D)) bX pL) s3 (loK_readLeaf ..)
  have hP4 : rd (semXIR I (readLeaf (decide (0 < D)) bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeaf ..) n2 crP (by decide)
      (nw_readLeaf _ _ _ (.inl rfl)), hP3]
  have hA4 : rd (semXIR I (readLeaf (decide (0 < D)) bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeaf ..) n2 crWA (by decide)
      (nw_readLeaf _ _ _ (.inr rfl)), hA3]
  have hM4 := inv_sem I (wf_readLeaf (decide (0 < D)) bX pL) n2
  have hsz4 := size_sem I (readLeaf (decide (0 < D)) bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeaf (decide (0 < D)) bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
  -- the copy
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by (clear * - hsz hsz1 hsz2 hsz3 hsz4; omega)) rfl c1 hA4
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5
  have hs5 := k3.1
  simp only [regs] at hs5
  have hc5 : rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = rd s5.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - ha; omega)), k1 t ht, crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, projectedRead, List.getElem?_eq_getElem hpc]; rfl
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - hy1; omega)), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; (clear * - hs5; omega)), k5, hP4, hc5, add_one_toWord]

/-- **The position loop**: `m` positions from `j` fill their rows (`z` zero words, then the leaf words) at
`wB + (z + occ) q`. -/
theorem projectedPos_loop (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, rd s.M (bX + a) = Xi a) → rd s.M crP = toWord j →
      rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < (z + occ),
        rd (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (projectedRead D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        rd (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M y = rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _ => ⟨fun q h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega))
    obtain ⟨b1, b2, b3, b4, b5⟩ := projectedPos_sem (z := z) (occ := occ) hbX hbX2 hpL hlabels hD hX s hM hXs hcl hcw hn hD64 ho hcap (p := j)
      (a := wB + (z + occ) * j) (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega)) hP hA (by (clear * - wB z occ j nPos D bX pL capW cap hwB m s; omega)) (by (clear * - wB z occ j nPos D bX pL hbX2 capW cap hwB2 m s e1 hmj; omega)) (by (clear * - wB z occ j s nPos D bX pL capW cap hwB2 m hsz e1 hmj; omega))
    have hM' : Inv (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → rd (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M r =
        rd (semXIR I (projectedPos bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; (clear * - y nPos D z occ bX pL capW wB cap m j s hy; omega)
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPos_loop hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 m (j + 1) _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s hjm; omega)) hM'
      hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega))),
          b2 _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega)) (.inr (by (clear * - wB z occ j bX a nPos D c π L pL capW cap hwB2 m s e1 hmj; omega))), hXs a ha])
      (by rw [dk _ (by decide), b5])
      (by rw [dk _ (by decide), b4, e1, Nat.add_assoc])
    have e3 : (z + occ) * (j + 1 + m) = (z + occ) * (j + (m + 1)) := by
      rw [show j + 1 + m = j + (m + 1) by (clear * - j m nPos D z occ c π L bX pL capW wB cap s; omega)]
    rw [e3] at d2
    simp only [iterL]
    refine ⟨fun q h1 h2 t ht => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega)) (.inl (by (clear * - wB z occ q t nPos D c π L bX pL capW cap m s ht e1; omega))), dk _ (hy _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega))), b1 t ht]
      · exact d1 q (by (clear * - j q nPos D z occ c π L bX pL capW wB cap m s h1 t hq; omega)) (by (clear * - q j m nPos D z occ c π L bX pL capW wB cap s h2 t; omega)) t ht
    · have h2 : y < wB + (z + occ) * (j + 1) ∨ wB + (z + occ) * (j + (m + 1)) ≤ y := by
        rcases hy2 with h | h
        · exact .inl (by rw [e1]; (clear * - y wB z occ j nPos D c π L bX pL capW cap ho m s e1 h; omega))
        · exact .inr h
      have h3 : y < wB + (z + occ) * j ∨ wB + (z + occ) * j + (z + occ) ≤ y := by
        rcases hy2 with h | h
        · exact .inl h
        · refine .inr (le_trans ?_ h)
          rw [Nat.add_assoc, ← e1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s y; omega))) _
      rw [d2 _ hy1 h2, dk _ (hy _ hy1), b2 _ hy1 h3]

/-- **The column reads on a sorted index**: `projectedReadIR bX pL capW wB nPos D z occ` stores at `wB + (z + occ) p + t`
row word `t` of the reading at position `p < nPos` and keeps every heap cell outside `[wB, wB + (z + occ) nPos)`. -/
theorem projectedReadIR_sem4 (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < (z + occ),
      rd (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      rd (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M := by
  set I := crTape c π L
  have hs := hM.1
  simp only [regs] at hs
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (nPos))]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crP = toWord 0 ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crWA = toWord (wB + (z + occ) * 0) ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crNp = toWord (nPos) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; (clear * - s nPos D z occ bX pL capW wB cap hs; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals rfl
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 hM
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
  rw [projectedReadIR, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp →
      rd (entryK crCp crNp (toWord (nPos)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCp crNp (toWord (nPos)) s0.M) crCp = toWord (nPos) :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord (nPos)) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord (nPos)) (projectedPos bX pL capW D z occ)) s0 =
      iterL (semXIR I (projectedPos bX pL capW D z occ)) crCp (nPos)
        ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by (clear * - hn; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by
    simp only [crCp, cTmp, regs] at *; (clear * - hy; omega)
  have hHE : ∀ y, regs ≤ y → rd (entryK crCp crNp (toWord (nPos)) s0.M) y = rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPos_loop hbX hbX2 hpL hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 (nPos) 0
    ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - nPos; omega))) hME (by simp only [size_entryK]; (clear * - hsz hsz0; omega))
    (fun a ha => by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) (bX + a) = _
      rw [hHE _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crP = _
      rw [hE _ (by decide) (by decide), p0])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crWA = _
      rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))) (by (clear * - hq; omega)) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by (clear * - hy2; omega))]
  show rd (entryK crCp crNp (toWord (nPos)) s0.M) y = _
  rw [hHE y hy1]

end PosG

/-- **The column reads** of a tree of height `ht` with its cap at level `lv` (`2^ht` positions, `ht − lv` steps):
row word `t` of position `p` is `projectedRow ht lv z occ L cap p`'s word `t`; the index and the heap outside the rows
are kept. -/
theorem projectedReadIR_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswer).Nodup) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {ht' lv z occ capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < 2 ^ ht', q / 2 ^ (ht' - lv) < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : 2 ^ ht' < 2 ^ 62) (hD64 : ht' - lv < 64)
    (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 =
        (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ ht' ≤ bX) :
    (∀ p < 2 ^ ht', ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (wB + (z + occ) * p + t) = (projectedRow ht' lv z occ L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ ht' ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M y =
        rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M := by
  obtain ⟨r1, r2, r3⟩ := idxIR4_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  have hSX : Sorted4 pL (crTape c π L) L
      (fun a => rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a)) :=
    ⟨r1, r2, r3⟩
  obtain ⟨w1, w2, w3⟩ := projectedReadIR_sem4 hbX hbX2 hpL hlabels ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂ hcl hcw hn hD64 ho hcap hwB
    hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))
    (.inr (by (clear * - hwB2; omega))), w3⟩
  rw [rdK, w1 p hp t ht'', projectedRow_word L cap hp ht'']

end Multiproof.TruncatedMerkle

end ScopeProjectedReadCols
