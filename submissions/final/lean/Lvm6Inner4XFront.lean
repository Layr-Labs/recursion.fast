-- Concrete `VInner4` (`0x02`) extractor front (`frontIRLeaf4` & `frontIRPure4`):
-- `idxIR4` + 4-ary `lv = 6` Merkle column reader `read4IR` (`word4Of` exact inversion) +
-- `chainLeaf4`/`chainPure4` (`nCh = 823`/`483`) + compact tape-copy `tcpMemIR` + challenge fill `fillIR4`.
import Lvm6Inner4XSpec
import PackedBundle0083
import Lvm6XFillG
import PackedBundle0245Part1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Lvm6.Inner4Ary.XFront

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.XSpec
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word

attribute [local irreducible] entryK storeM

/-! ## 1. Layout Constants & `FDep4` (`[2^25, 2^26)`) -/

/-- Log index base (`5.6B`, identical to `bXB`, well below `mem6B = 2^36`). -/
def bX4 : ℕ := 5600000000

/-- Level `i`'s committed row base (`wB4 0 = 2^27` for `98 * 2^22`, `wB4 1 = 33 * 2^24` for `64 * 2^20`). -/
def wB4 : ℕ → ℕ
  | 0 => 134217728
  | _ => 553648128

/-- Level `i`'s cap tape word (`5 + co / 8`) for `Leaf4` (`824`, `53200`). -/
def capW4Leaf : ℕ → ℕ
  | 0 => 108
  | _ => 6655

/-- Level `i`'s cap tape word (`5 + co / 8`) for `Pure4` (`840`, `19120`). -/
def capW4Pure : ℕ → ℕ
  | 0 => 110
  | _ => 2395

/-- Shared front address layout for `VInner4` (`FDep4` in `[33554432, 33555850) ⊂ [2^25, 2^26)`). -/
def FDep4 : FrontA where
  ch i k := 33554432 + 4 * (16 * i + k)
  hi i := 33554688 + 32 * i
  s := 33554816

/-! ## 2. 4-ary `lv = 6` Merkle Column Reader (`read4IR`) -/

/-- Cap root tape pointer for 4-ary tree (`rem` internal steps): `crTA := capW + 4 * (p >> (2 * rem))`. -/
def cr4CapPs (capW rem : ℕ) : List Prim :=
  [.const crK (toWord (2 * rem)), .op .shr crB crP crK, .const crK 2, .op .shl crB crB crK,
   .const crK (toWord capW), .op .add crTA crB crK]

/-- Node size test: `crB := [|q| = 128]` (`nodePayloadBytes4W = 128`). -/
def cr4ChkPs : List Prim := [.const crK 128, .op .eq crB crQn crK]

/-- 4-ary child tape offset at step `h = crHc - 1`: `crTA := X + 1 + 4 * ((p >> (2 * h)) & 3)`. -/
def cr4ChildPs : List Prim :=
  [.op .sub crB crHc cOne, .op .add crB crB crB, .op .shr crB crP crB,
   .const crK 3, .op .and crB crB crK, .const crK 2, .op .shl crB crB crK,
   .op .add crTA crX crB, .op .add crTA crTA cOne]

/-- One 4-ary step down the tree matching `walkDown4S`. -/
def cr4Node (bX pL : ℕ) : XIR :=
  .ite crOk (.seq (lookIR4 bX pL) (.ite rFd (.seq (crGet bX) (.seq (.blk cr4ChkPs)
    (.ite crB (.seq (.blk cr4ChildPs) crLd4) (.blk [.const crOk 0])))) (.blk [.const crOk 0])))
    (.blk [])

/-- Exact-size leaf lookup (`leafQ.size = lb` -> `crQe := lb`, else `0`), matching `word4Of`. -/
def cr4Leaf (bX pL lb : ℕ) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (lookIR4 bX pL) (.ite rFd (.seq (crGet bX)
    (.seq (.blk [.const crK (toWord lb), .op .eq crB crQn crK])
      (.ite crB (.blk [.op .or crQe crQn crQn]) (.blk [])))) (.blk []))) (.blk []))

/-- Copy `occ` leaf words (`crCopyBody` from `LvmXRead2`, zeros when `crQe = 0`). -/
def cr4Copy (occ : ℕ) : XIR :=
  .seq (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    (.loopK crCw crNw (toWord occ) crCopyBody)

/-- One position of a 4-ary `lv = 6` committed word (`rem = (ht - 6) / 2`, `occ = lb / 8`). -/
def cr4Pos (bX pL capW rem lb occ : ℕ) : XIR :=
  .seq (.seq (.blk (cr4CapPs capW rem)) crLd4)
    (.seq (.blk [.const crOk 1, .const crNH (toWord rem)])
      (.seq (.loopK crHc crNH (toWord rem) (cr4Node bX pL))
        (.seq (cr4Leaf bX pL lb) (.seq (cr4Copy occ) (.blk [.op .add crP crP cOne])))))

/-- **4-ary `lv = 6` Merkle column reader (`read4IR`)**: writes `word4Of L capBytes ht lb p`
(all `lb / 8` words) into `wB + (lb / 8) * p + t` for all `p < 2 ^ ht`! -/
def read4IR (bX pL capW wB ht lb : ℕ) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (2 ^ ht))])
    (.loopK crCp crNp (toWord (2 ^ ht)) (cr4Pos bX pL capW ((ht - 6) / 2) lb (lb / 8)))

theorem wf_cr4Node (bX pL : ℕ) : WF (cr4Node bX pL) := by
  have := cr_wf_look bX pL
  simp +decide only [cr4Node, crGet, cr4ChkPs, cr4ChildPs, crLd4, WF, Prim.dst, crK, crAd, crX, crQn,
    crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3, this, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true]

theorem wf_cr4Leaf (bX pL lb : ℕ) : WF (cr4Leaf bX pL lb) := by
  have := cr_wf_look bX pL
  simp +decide only [cr4Leaf, crGet, WF, Prim.dst, crK, crAd, crX, crQn, crQe, crB, this,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]

theorem cr4_node_nw (bX pL : ℕ) {r : ℕ} (hr : r = crP ∨ r = crWA ∨ r = crHc ∨ r = crCp) :
    ¬ Writes (cr4Node bX pL) r := by
  have hl : ¬ Writes (lookIR4 bX pL) r :=
    cr_look_nw bX pL (.inl (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  simp only [cr4Node, Writes, not_or]
  refine ⟨⟨hl, ?_⟩, ?_⟩ <;>
  rcases hr with rfl | rfl | rfl | rfl <;>
  simp +decide only [crGet, cr4ChkPs, cr4ChildPs, crLd4, Writes, Prim.dst, crK, crAd, crX, crQn,
    crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3, crP, crWA, crHc, crCp, List.mem_cons, List.mem_nil_iff,
    exists_eq_or_imp, exists_eq_left, or_false, and_true, not_or, exists_false, not_false_eq_true,
    and_self]

theorem cr4_leaf_nw (bX pL lb : ℕ) {r : ℕ} (hr : r = crP ∨ r = crWA ∨ r = crCp) :
    ¬ Writes (cr4Leaf bX pL lb) r := by
  have hl : ¬ Writes (lookIR4 bX pL) r :=
    cr_look_nw bX pL (.inl (by rcases hr with rfl | rfl | rfl <;> decide))
  simp only [cr4Leaf, Writes, not_or]
  refine ⟨?_, ⟨hl, ?_⟩, ?_⟩ <;>
  rcases hr with rfl | rfl | rfl <;>
  simp +decide only [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crQe, crB, crP, crWA, crCp,
    List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false, and_true, not_or,
    exists_false, not_false_eq_true, and_self]

theorem wf_read4IR (bX pL capW wB ht lb : ℕ) : WF (read4IR bX pL capW wB ht lb) := by
  have h1 := wf_cr4Node bX pL
  have h2 := wf_cr4Leaf bX pL lb
  have h3 := cr4_node_nw bX pL (r := crHc) (.inr (.inr (.inl rfl)))
  have h4 := cr4_node_nw bX pL (r := crCp) (.inr (.inr (.inr rfl)))
  have h5 := cr4_leaf_nw bX pL lb (r := crCp) (.inr (.inr rfl))
  simp +decide [read4IR, cr4Pos, cr4CapPs, crLd4, cr4Copy, crCopyBody,
    crP, crWA, crNp, crCp, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3, crOk, crNH, crHc,
    crX, cr8, crNw, crCw, crV, crMk, crQe, WF, Writes, Prim.dst, h1, h2]
  exact ⟨⟨h4, h5⟩, h3⟩

private theorem outs_of_hasOut_false : ∀ (p : XIR) (t : ℕ), hasOut p = false → outs p t = 0
  | .blk _, _, _ => rfl
  | .input _ _, _, _ => rfl
  | .load _ _, _, _ => rfl
  | .store _ _, _, _ => rfl
  | .out _, _, h => by simp [hasOut] at h
  | .seq p q, t, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    simp [outs, outs_of_hasOut_false p t h.1, outs_of_hasOut_false q t h.2]
  | .ite _ p q, t, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    simp [outs, outs_of_hasOut_false p t h.1, outs_of_hasOut_false q t h.2]
  | .loopK _ _ _ b, t, h => by
    simp only [hasOut] at h
    simp [outs, outs_of_hasOut_false b t h]
  | .loopT _ _ _ b, t, h => by
    simp only [hasOut] at h
    simp [outs, outs_of_hasOut_false b t h]

theorem noLoopT_read4IR (bX pL capW wB ht lb : ℕ) : NoLoopT (read4IR bX pL capW wB ht lb) := by
  simp only [read4IR, cr4Pos, crLd4, cr4Node, lookIR4, readAt, bsBody4, ansLtIR, aposIR, cmpTWord,
    foundIR4, eqTWord, crGet, cr4Leaf, cr4Copy, crCopyBody, NoLoopT, and_self]

theorem hasOut_read4IR (bX pL capW wB ht lb : ℕ) : hasOut (read4IR bX pL capW wB ht lb) = false := by
  simp only [read4IR, cr4Pos, crLd4, cr4Node, lookIR4, readAt, bsBody4, ansLtIR, aposIR, cmpTWord,
    foundIR4, eqTWord, crGet, cr4Leaf, cr4Copy, crCopyBody, hasOut, Bool.or_self]

theorem outs_read4IR (bX pL capW wB ht lb t : ℕ) : outs (read4IR bX pL capW wB ht lb) t = 0 :=
  outs_of_hasOut_false _ t (hasOut_read4IR bX pL capW wB ht lb)

theorem sizeIR_read4IR (bX pL capW wB ht lb : ℕ) : sizeIR (read4IR bX pL capW wB ht lb) ≤ 1000 := by
  simp only [read4IR, cr4Pos, cr4CapPs, crLd4, cr4Node, crGet, cr4ChkPs, cr4ChildPs,
    cr4Leaf, cr4Copy, crCopyBody, lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR,
    ceil8Ps, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, List.length_append]
  norm_num

theorem cost_cr4Pos (bX pL capW rem lb occ t : ℕ) (hrem : rem < 2 ^ 64) (hocc : occ < 2 ^ 64) :
    cost (cr4Pos bX pL capW rem lb occ) t ≤
      20000 + rem * 7000 + occ * 30 := by
  have h1 : cost (lookIR4 bX pL) t = 6486 := cr_cost_look bX pL t
  simp only [cr4Pos, cr4CapPs, crLd4, cr4Node, crGet, cr4ChkPs, cr4ChildPs,
    cr4Leaf, cr4Copy, crCopyBody, cost, h1, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hrem, toNat_toWord hocc]
  norm_num; omega

theorem cost_read4IR (bX pL capW wB ht lb t : ℕ) (hht : ht ≤ 24) (_hlb : lb ≤ 1024) :
    cost (read4IR bX pL capW wB ht lb) t ≤ 20 + 2 ^ ht * (cost (cr4Pos bX pL capW ((ht - 6) / 2) lb (lb / 8)) t + 3) := by
  have h2 : 2 ^ ht < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hht) (by decide)
  simp only [read4IR, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord h2]
  norm_num; omega

/-! ### 2a. Exact Semantics of `read4IR` (`read4IR_sem`) matching `word4Of` -/

private theorem and_three_toWord {m : ℕ} (hm : m < 2 ^ 64) :
    (toWord m &&& toWord 3) = toWord (m % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_toWord hm, toNat_toWord (by decide), toNat_toWord (by omega),
    show (3 : ℕ) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem cr4_chk_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (.blk cr4ChkPs) s).M crB = bW (decide (rd s.M crQn = toWord 128)) := by
  have hs := hM.1; simp only [regs] at hs
  simp only [cr4ChkPs, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, crK, crB]; omega)) only [rd_set_self, rd_set_ne]
  rw [eq_bW]; rfl

private theorem cr4_child_sem (I : Array Word) (s : St) (hM : Inv s.M) {x p h : ℕ}
    (hp : p < 2 ^ 64) (hh : 2 * h < 64) (hX : rd s.M crX = toWord x)
    (hP : rd s.M crP = toWord p) (hH : rd s.M crHc = toWord (h + 1)) :
    rd (semXIR I (.blk cr4ChildPs) s).M crTA = toWord (x + 1 + 4 * (p / 4 ^ h % 4)) := by
  have hs := hM.1; have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [cr4ChildPs, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, crK, crB, crTA]; omega)) only [rd_set_self, rd_set_ne]
  have hsh : p / 2 ^ (2 * h) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hp
  have hpow : 2 ^ (2 * h) = 4 ^ h := by rw [pow_mul]; rfl
  have hsl : p / 4 ^ h % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [hH, h1, hP, hX, show (1 : Word) = toWord 1 from rfl,
    sub_toWord (by omega) (by omega), Nat.add_sub_cancel,
    add_toWord, show h + h = 2 * h by omega,
    shr_toWord hp hh, show (3 : Word) = toWord 3 from rfl,
    show XOp.and.eval (toWord (p / 2 ^ (2 * h))) (toWord 3) = toWord (p / 2 ^ (2 * h) % 4) from and_three_toWord hsh,
    hpow, show (2 : Word) = toWord 2 from rfl, shl_toWord (by decide) (by omega),
    add_toWord, add_toWord]
  congr 1; omega

private theorem cr4_child_words {pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hD : RdDom pL c π L) {k : ℕ} (hk : k < L.length) (h128 : L[k].1.size = 128) {slot : ℕ} (hs : slot < 4) :
    [(crTape c π L).getD (posE4 pL L k + 1 + 4 * slot) 0,
     (crTape c π L).getD (posE4 pL L k + 1 + 4 * slot + 1) 0,
     (crTape c π L).getD (posE4 pL L k + 1 + 4 * slot + 2) 0,
     (crTape c π L).getD (posE4 pL L k + 1 + 4 * slot + 3) 0] =
      packBytes (Lvm.FS.win L[k].1 (32 * slot)).toList := by
  have hwinEq : Lvm.FS.win L[k].1 (32 * slot) = xWin L[k].1 (8 * (4 * slot)) := by
    unfold Lvm.FS.win xWin Lvm.FS.dg xDg Lvm.FS.qb xQb
    rw [show 8 * (4 * slot) = 32 * slot by omega]
  rw [hwinEq, cr_pk_digest_eq4]
  have w : ∀ m < 4, (crTape c π L).getD (posE4 pL L k + 1 + 4 * slot + m) 0 =
      (packBytes (xWin L[k].1 (8 * (4 * slot))).toList).getD m 0 := fun m hm => by
    rw [cr_win_getD L[k].1 (a := 4 * slot) (by omega) hm,
      ← cr_tp_q hD hk (j := 4 * slot + m) (by omega)]
    congr 1; omega
  rw [← w 0 (by decide), ← w 1 (by decide), ← w 2 (by decide), ← w 3 (by decide)]
  simp only [Nat.add_zero]

private theorem findA4_eq_xFindA (L : Log) (d : Digest) :
    findA4 L d = (xFindA L d).map Prod.fst := rfl

private theorem cr4_node_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a)
    {p h : ℕ} (hp : p < 2 ^ 62) (hh : 2 * h < 64)
    (hP : rd s.M crP = toWord p) (hH : rd s.M crHc = toWord (h + 1)) (hOk : rd s.M crOk = 1)
    {d : Digest} (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes d.toList) :
    let step := match findA4 L d with
      | none => none
      | some q => if q.size = 128 then some (Lvm.FS.win q (32 * (p / 4 ^ h % 4))) else none
    (∀ d', step = some d' → rd (semXIR (crTape c π L) (cr4Node bX pL) s).M crOk = 1 ∧
      [rd (semXIR (crTape c π L) (cr4Node bX pL) s).M rQ0,
       rd (semXIR (crTape c π L) (cr4Node bX pL) s).M rQ1,
       rd (semXIR (crTape c π L) (cr4Node bX pL) s).M rQ2,
       rd (semXIR (crTape c π L) (cr4Node bX pL) s).M rQ3] = packBytes d'.toList) ∧
    (step = none → rd (semXIR (crTape c π L) (cr4Node bX pL) s).M crOk = 0) := by
  intro step
  set I := crTape c π L with hI
  rw [cr4Node, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := cr_look_spec hbX hbX2 hpL hD hX s hM hXs d hT
  have hP1 := (lk5 crP (by decide) (by decide)).trans hP
  have hH1 := (lk5 crHc (by decide) (by decide)).trans hH
  have hO1 := (lk5 crOk (by decide) (by decide)).trans hOk
  generalize semXIR I (lookIR4 bX pL) s = s1 at lk1 lk2 lk3 lk4 hP1 hH1 hO1
  have hs1 := lk4.1; simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : ansIdx L d with
  | none =>
    have hn : step = none := by simp [step, findA4_eq_xFindA, xFindA_none hk]
    rw [lk2 hk, if_pos rfl]
    refine ⟨fun d' h' => (by rw [hn] at h'; cases h'), fun _ => ?_⟩
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crOk]; omega)
  | some k =>
    obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
    obtain ⟨hkL, hpre⟩ := xFindA_some hk
    rw [hfd, if_neg (by decide)]
    have hxl := hD.posE_lt hkL; have hsm := hD.small
    obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by omega)
      (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs b hb, hxb])
    have fG : ∀ r, r = crOk ∨ r = crP ∨ r = crHc → rd (semXIR I (crGet bX) s1).M r = rd s1.M r :=
      fun r hr => frame I _ s1 (cr_wf_get (bX := bX)) lk4 r
        (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;>
          simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crP, crHc, or_false])
    have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
    rw [semXIR_seq]
    generalize semXIR I (crGet bX) s1 = s2 at g1 g2 fG hM2
    have hB := cr4_chk_sem I s2 hM2
    have hflag : decide (rd s2.M crQn = toWord 128) = decide (L[k].1.size = 128) := by
      rw [g2, cr_tp_len hD hkL]
      have hq := hD.hq _ (List.getElem_mem hkL)
      exact decide_eq_decide.mpr ⟨fun e => by
        have := congrArg BitVec.toNat e
        rwa [toNat_toWord hq, toNat_toWord (by norm_num)] at this, fun e => by rw [e]⟩
    rw [hflag] at hB
    have fC : ∀ r, r = crOk ∨ r = crP ∨ r = crHc ∨ r = crX →
        rd (semXIR I (.blk cr4ChkPs) s2).M r = rd s2.M r :=
      fun r hr => frame I _ s2 (by simp +decide [cr4ChkPs, WF, Prim.dst, crK, crB]) hM2 r
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide only [cr4ChkPs, Writes, Prim.dst, crK, crB, crOk, crP, crHc, crX,
            List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
    have hM3 := inv_sem I (P := .blk cr4ChkPs) (by
      simp +decide only [cr4ChkPs, WF, Prim.dst, crK, crB, List.mem_cons, List.mem_nil_iff,
        forall_eq_or_imp, forall_eq, or_false, and_true]) hM2
    rw [semXIR_seq]
    generalize semXIR I (.blk cr4ChkPs) s2 = s3 at hB fC hM3
    have hs3 := hM3.1; simp only [regs] at hs3
    rw [semXIR_ite, hB]
    have hfa : findA4 L d = some L[k].1 := by simp [findA4_eq_xFindA, hpre]
    by_cases hC : L[k].1.size = 128
    · rw [decide_eq_true hC, if_neg bW_ne_zero]
      have hsome : step = some (Lvm.FS.win L[k].1 (32 * (p / 4 ^ h % 4))) := by
        simp only [step, hfa, if_pos hC]
      refine ⟨fun d' h' => ?_, fun h' => by rw [hsome] at h'; cases h'⟩
      have hd' : Lvm.FS.win L[k].1 (32 * (p / 4 ^ h % 4)) = d' := Option.some.inj (hsome.symm.trans h')
      subst hd'
      rw [semXIR_seq]
      have hwfCh : WF (.blk cr4ChildPs) := by
        simp +decide only [cr4ChildPs, WF, Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff,
          forall_eq_or_imp, forall_eq, or_false, and_true]
      have hA := cr4_child_sem I s3 hM3 (x := posE4 pL L k) (p := p) (h := h) (by omega) hh
        (by rw [fC _ (.inr (.inr (.inr rfl))), g1])
        (by rw [fC _ (.inr (.inl rfl)), fG _ (.inr (.inl rfl)), hP1])
        (by rw [fC _ (.inr (.inr (.inl rfl))), fG _ (.inr (.inr rfl)), hH1])
      have hM4 := inv_sem I hwfCh hM3
      have hO4 : rd (semXIR I (.blk cr4ChildPs) s3).M crOk = 1 := by
        rw [frame I _ s3 hwfCh hM3 crOk (by decide) (by
          simp +decide only [cr4ChildPs, Writes, Prim.dst, crK, crB, crTA, crOk, List.mem_cons,
            List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false]),
          fC _ (.inl rfl), fG _ (.inl rfl), hO1]
      generalize semXIR I (.blk cr4ChildPs) s3 = s4 at hA hM4 hO4
      have hsl : p / 4 ^ h % 4 < 4 := Nat.mod_lt _ (by decide)
      refine ⟨by
        rw [frame I _ s4 cr_wf_ld4 hM4 crOk (by decide) (by
          simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false])]
        exact hO4, ?_⟩
      rw [cr_ld4_sem I s4 hM4 (by omega) hA]
      exact cr4_child_words hD hkL hC hsl
    · rw [decide_eq_false hC, if_pos bW_false]
      have hnone : step = none := by simp only [step, hfa, if_neg hC]
      refine ⟨fun d' h' => (by rw [hnone] at h'; cases h'), fun _ => ?_⟩
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [crOk]; omega)

private theorem cr4_loK_node (bX pL : ℕ) : LoK (cr4Node bX pL) := by
  have := cr_loK_look bX pL
  simp +decide only [cr4Node, crGet, cr4ChkPs, cr4ChildPs, crLd4, LoK, Prim.dst, regs, crK, crAd,
    crX, crQn, crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3, this, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true]

private theorem cr4_loK_leaf (bX pL lb : ℕ) : LoK (cr4Leaf bX pL lb) := by
  have := cr_loK_look bX pL
  simp +decide only [cr4Leaf, crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn, crQe, crB, this,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]

private theorem cr4_node_out_nil (bX pL : ℕ) (I : Array Word) (s : St) :
    (semXIR I (cr4Node bX pL) s).o = s.o :=
  sem_o I _ s (by
    simp only [cr4Node, lookIR4, readAt, bsBody4, ansLtIR, aposIR, cmpTWord, foundIR4, eqTWord,
      crGet, crLd4, hasOut, Bool.or_self])

private theorem cr4_nodeLoop {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {p : ℕ} (hp : p < 2 ^ 62) :
    ∀ (rem : ℕ) (s : St) (v : Option Digest),
      2 * rem < 64 → Inv s.M → (∀ a < L.length, rd s.M (bX + a) = Xi a) →
      rd s.M crP = toWord p → rd s.M crHc = toWord rem →
      (match v with
       | none => rd s.M crOk = 0
       | some d => rd s.M crOk = 1 ∧ [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes d.toList) →
      let res := v.bind fun d => walkDown4S L rem d (p % 4 ^ rem)
      let s' := iterL (semXIR (crTape c π L) (cr4Node bX pL)) crHc rem s
      (match res with
       | none => rd s'.M crOk = 0
       | some d => rd s'.M crOk = 1 ∧ [rd s'.M rQ0, rd s'.M rQ1, rd s'.M rQ2, rd s'.M rQ3] = packBytes d.toList) ∧
      Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      rd s'.M crP = toWord p ∧ rd s'.M crWA = rd s.M crWA ∧
      ∀ y, regs ≤ y → rd s'.M y = rd s.M y
  | 0, s, v, _, hM, _, hP, _, hV => by
    refine ⟨?_, hM, rfl, rfl, hP, rfl, fun _ _ => rfl⟩
    cases v with
    | none => simpa [iterL] using hV
    | some d => simpa [iterL, walkDown4S] using hV
  | rem + 1, s, v, hrem, hM, hXs, hP, hH, hV => by
    set I := crTape c π L
    have hfrH : ∀ y, regs ≤ y → rd (semXIR I (cr4Node bX pL) s).M y = rd s.M y :=
      hframeK I _ s (cr4_loK_node bX pL)
    have hM1 := inv_sem I (wf_cr4Node bX pL) hM
    have hO1 := cr4_node_out_nil bX pL I s
    have hS1 := size_sem I (cr4Node bX pL) s
    have hP1 : rd (semXIR I (cr4Node bX pL) s).M crP = toWord p :=
      (frame I _ s (wf_cr4Node bX pL) hM crP (by decide) (cr4_node_nw bX pL (.inl rfl))).trans hP
    have hWA1 : rd (semXIR I (cr4Node bX pL) s).M crWA = rd s.M crWA :=
      frame I _ s (wf_cr4Node bX pL) hM crWA (by decide) (cr4_node_nw bX pL (.inr (.inl rfl)))
    have hH1 : rd (semXIR I (cr4Node bX pL) s).M crHc = toWord (rem + 1) :=
      (frame I _ s (wf_cr4Node bX pL) hM crHc (by decide) (cr4_node_nw bX pL (.inr (.inr (.inl rfl))))).trans hH
    set s1 := decS crHc (semXIR I (cr4Node bX pL) s)
    have hM1' : Inv s1.M := inv_decS hM1 (by decide)
    have hH1' : rd s1.M crHc = toWord rem := by
      have h1 : rd (semXIR I (cr4Node bX pL) s).M cOne = 1 := hM1.2 0 (by decide)
      have hs1 := hM1.1; simp only [regs] at hs1
      change rd ((semXIR I (cr4Node bX pL) s).M.setIfInBounds crHc
        (XOp.sub.eval (rd (semXIR I (cr4Node bX pL) s).M crHc) (rd (semXIR I (cr4Node bX pL) s).M cOne))) crHc = toWord rem
      rw [rd_set_self (by simp only [crHc]; omega), hH1, h1,
        show (1 : Word) = toWord 1 from rfl, sub_toWord (by omega) (by omega), Nat.add_sub_cancel]
    have hdk : ∀ r, r ≠ crHc → rd s1.M r = rd (semXIR I (cr4Node bX pL) s).M r :=
      fun r hr => rd_decS (Ne.symm hr) _
    have hXs1 : ∀ a < L.length, rd s1.M (bX + a) = Xi a := fun a ha => by
      rw [hdk _ (by simp only [crHc, regs] at hbX ⊢; omega), hfrH _ (by omega), hXs a ha]
    have hdivMod : (p % 4 ^ (rem + 1)) / 4 ^ rem % 4 = p / 4 ^ rem % 4 := by
      rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
    have hmodMod : (p % 4 ^ (rem + 1)) % 4 ^ rem = p % 4 ^ rem :=
      Nat.mod_mod_of_dvd p (pow_dvd_pow 4 (Nat.le_succ rem))
    cases v with
    | none =>
      have hOk1 : rd s1.M crOk = 0 := by
        rw [hdk _ (by decide), cr4Node, semXIR_ite, hV, if_pos rfl]; exact hV
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := cr4_nodeLoop hbX hbX2 hpL hD hX hp rem s1 none (by omega)
        hM1' hXs1 (by rw [hdk _ (by decide), hP1]) hH1' hOk1
      refine ⟨by simpa [iterL] using r1, r2, r3.trans hO1, r4.trans ((size_decS ..).trans hS1),
        r5, r6.trans ((hdk _ (by decide)).trans hWA1), fun y hy => ?_⟩
      simp only [iterL]
      rw [r7 y hy, hdk _ (by simp only [crHc, regs] at hy ⊢; omega), hfrH y hy]
    | some d =>
      obtain ⟨hOk0, hT0⟩ := hV
      obtain ⟨hnSome, hnNone⟩ := cr4_node_sem hbX hbX2 hpL hD hX s hM hXs hp (by omega) hP hH hOk0 hT0
      let v' : Option Digest := match findA4 L d with
        | none => none
        | some q => if q.size = 128 then some (Lvm.FS.win q (32 * (p / 4 ^ rem % 4))) else none
      have hV1 : match v' with
          | none => rd s1.M crOk = 0
          | some d' => rd s1.M crOk = 1 ∧ [rd s1.M rQ0, rd s1.M rQ1, rd s1.M rQ2, rd s1.M rQ3] = packBytes d'.toList := by
        dsimp only [v']
        cases hfa : findA4 L d with
        | none =>
          rw [hdk _ (by decide)]; exact hnNone (by rw [hfa])
        | some q =>
          dsimp only
          by_cases h128 : q.size = 128
          · rw [if_pos h128]
            obtain ⟨a1, a2⟩ := hnSome _ (by rw [hfa]; dsimp only; rw [if_pos h128])
            rw [hdk crOk (by decide), hdk rQ0 (by decide), hdk rQ1 (by decide), hdk rQ2 (by decide), hdk rQ3 (by decide)]
            exact ⟨a1, a2⟩
          · rw [if_neg h128, hdk _ (by decide)]; exact hnNone (by rw [hfa]; dsimp only; rw [if_neg h128])
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := cr4_nodeLoop hbX hbX2 hpL hD hX hp rem s1 v' (by omega)
        hM1' hXs1 (by rw [hdk _ (by decide), hP1]) hH1' hV1
      have hresEq : (some d).bind (fun d0 => walkDown4S L (rem + 1) d0 (p % 4 ^ (rem + 1))) =
          v'.bind (fun d0 => walkDown4S L rem d0 (p % 4 ^ rem)) := by
        simp only [Option.bind_some, walkDown4S, hdivMod, hmodMod, v', nodePayloadBytes4W]
        cases findA4 L d with
        | none => rfl
        | some q => dsimp only; split_ifs <;> rfl
      refine ⟨by simpa [iterL, hresEq] using r1, r2, r3.trans hO1, r4.trans ((size_decS ..).trans hS1),
        r5, r6.trans ((hdk _ (by decide)).trans hWA1), fun y hy => ?_⟩
      simp only [iterL]
      rw [r7 y hy, hdk _ (by simp only [crHc, regs] at hy ⊢; omega), hfrH y hy]

private theorem cr4_leaf_sem {bX pL lb : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60) (hlb : lb < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (v : Option Digest)
    (hV : match v with
      | none => rd s.M crOk = 0
      | some d => rd s.M crOk = 1 ∧ [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes d.toList) :
    let s' := semXIR (crTape c π L) (cr4Leaf bX pL lb) s
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    rd s'.M crP = rd s.M crP ∧ rd s'.M crWA = rd s.M crWA ∧
    (∀ y, regs ≤ y → rd s'.M y = rd s.M y) ∧
    (match v.bind (findA4 L) with
     | some q =>
       if q.size = lb then
         ∃ k, ∃ hk : k < L.length, L[k].1 = q ∧ rd s'.M crQe = toWord lb ∧ rd s'.M crX = toWord (posE4 pL L k)
       else rd s'.M crQe = 0
     | none => rd s'.M crQe = 0) := by
  set I := crTape c π L
  have hwf := wf_cr4Leaf bX pL lb
  have hM' := inv_sem I hwf hM
  have hO' : (semXIR I (cr4Leaf bX pL lb) s).o = s.o :=
    sem_o I _ s (by simp only [cr4Leaf, lookIR4, readAt, bsBody4, ansLtIR, aposIR, cmpTWord,
      foundIR4, eqTWord, crGet, hasOut, Bool.or_self])
  have hS' := size_sem I (cr4Leaf bX pL lb) s
  have hP' := frame I _ s hwf hM crP (by decide) (cr4_leaf_nw bX pL lb (.inl rfl))
  have hWA' := frame I _ s hwf hM crWA (by decide) (cr4_leaf_nw bX pL lb (.inr (.inl rfl)))
  have hH' := hframeK I _ s (cr4_loK_leaf bX pL lb)
  refine ⟨hM', hO', hS', hP', hWA', hH', ?_⟩
  rw [cr4Leaf, semXIR_seq]
  set s0 := semXIR I (.blk [.const crQe 0]) s
  have hM0 : Inv s0.M := inv_sem I (by simp +decide [WF, Prim.dst, crQe]) hM
  have hQe0 : rd s0.M crQe = 0 := by
    have hs := hM.1; simp only [regs] at hs
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; omega)
  have hf0 : ∀ r, r ≠ crQe → r < regs → rd s0.M r = rd s.M r := fun r hr1 hr2 =>
    frame I _ s (by simp +decide [WF, Prim.dst, crQe]) hM r hr2 (by simp [Writes, Prim.dst, hr1.symm])
  have hXs0 : ∀ a < L.length, rd s0.M (bX + a) = Xi a := fun a ha => by
    rw [hframe I _ s (by simp +decide [Lo, Prim.dst, regs, crQe]) _ (by simp only [regs] at hbX ⊢; omega), hXs a ha]
  cases v with
  | none =>
    simp only [Option.bind_none, semXIR_ite]
    rw [hf0 crOk (by decide) (by decide), hV, if_pos rfl]
    exact hQe0
  | some d =>
    obtain ⟨hOk0, hT0⟩ := hV
    rw [semXIR_ite, hf0 crOk (by decide) (by decide), hOk0, if_neg (by decide), semXIR_seq]
    have hT0' : [rd s0.M rQ0, rd s0.M rQ1, rd s0.M rQ2, rd s0.M rQ3] = packBytes d.toList := by
      rw [hf0 rQ0 (by decide) (by decide), hf0 rQ1 (by decide) (by decide),
          hf0 rQ2 (by decide) (by decide), hf0 rQ3 (by decide) (by decide)]
      exact hT0
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := cr_look_spec hbX hbX2 hpL hD hX s0 hM0 hXs0 d hT0'
    have hQe1 : rd (semXIR I (lookIR4 bX pL) s0).M crQe = 0 := (lk5 crQe (by decide) (by decide)).trans hQe0
    generalize semXIR I (lookIR4 bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQe1
    rw [semXIR_ite]
    cases hk : ansIdx L d with
    | none =>
      have hfn : findA4 L d = none := by simp [findA4_eq_xFindA, xFindA_none hk]
      simp only [Option.bind_some, hfn]
      rw [lk2 hk, if_pos rfl]; exact hQe1
    | some k =>
      obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, hpre⟩ := xFindA_some hk
      have hfa : findA4 L d = some L[k].1 := by simp [findA4_eq_xFindA, hpre]
      simp only [Option.bind_some, hfa]
      rw [hfd, if_neg (show (1 : Word) ≠ 0 by decide), semXIR_seq]
      have hxl := hD.posE_lt hkL; have hsm := hD.small
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by omega)
        (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs0 b hb, hxb])
      have hQe2 : rd (semXIR I (crGet bX) s1).M crQe = 0 :=
        (frame I _ s1 (cr_wf_get (bX := bX)) lk4 crQe (by decide)
          (by simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crQe])).trans hQe1
      have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
      generalize semXIR I (crGet bX) s1 = s2 at g1 g2 hQe2 hM2
      have hwfB : WF (.blk [.const crK (toWord lb), .op .eq crB crQn crK]) := by
        simp +decide [WF, Prim.dst, crK, crB]
      have hB : rd (semXIR I (.blk [.const crK (toWord lb), .op .eq crB crQn crK]) s2).M crB =
          bW (decide (L[k].1.size = lb)) := by
        have hs2 := hM2.1; simp only [regs] at hs2
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, crK, crB]; omega)) only [rd_set_self, rd_set_ne]
        rw [eq_bW, g2, cr_tp_len hD hkL]
        have hq := hD.hq _ (List.getElem_mem hkL)
        congr 1
        exact decide_eq_decide.mpr ⟨fun e => by
          have := congrArg BitVec.toNat e; rwa [toNat_toWord hq, toNat_toWord hlb] at this, fun e => by rw [e]⟩
      have f2 : ∀ r, r = crQe ∨ r = crX ∨ r = crQn →
          rd (semXIR I (.blk [.const crK (toWord lb), .op .eq crB crQn crK]) s2).M r = rd s2.M r :=
        fun r hr => frame I _ s2 hwfB hM2 r (by rcases hr with rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, crK, crB, crQe, crX, crQn])
      have hM3 := inv_sem I hwfB hM2
      rw [semXIR_seq]
      generalize semXIR I (.blk [.const crK (toWord lb), .op .eq crB crQn crK]) s2 = s3 at hB f2 hM3
      rw [semXIR_ite, hB]
      by_cases hC : L[k].1.size = lb
      · rw [if_pos hC, decide_eq_true hC, if_neg bW_ne_zero]
        refine ⟨k, hkL, rfl, ?_, ?_⟩
        · have hs3 := hM3.1; simp only [regs] at hs3
          simp only [semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
          rw [rd_set_self (by simp only [crQe]; omega), f2 crQn (.inr (.inr rfl)), g2, cr_tp_len hD hkL, hC]
          exact BitVec.or_self
        · rw [frame I _ s3 (by simp +decide [WF, Prim.dst, crQe]) hM3 crX (by decide)
            (by simp +decide [Writes, Prim.dst, crQe, crX]), f2 crX (.inr (.inl rfl)), g1]
      · rw [if_neg hC, decide_eq_false hC, if_pos bW_false]
        exact (f2 crQe (.inl rfl)).trans hQe2

private theorem cr4_cap_sem {pL co capW ht : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hD : RdDom pL c π L) (hco8 : co % 8 = 0) (hcoEnd : co + 2048 ≤ π.size)
    (hcapW : capW = 5 + co / 8) (hht : ht = 22 ∨ ht = 20)
    {p : ℕ} (hp : p < 2 ^ ht) :
    let rem := (ht - 6) / 2
    let idx := p / 4 ^ rem
    [(crTape c π L).getD (capW + 4 * idx) 0,
     (crTape c π L).getD (capW + 4 * idx + 1) 0,
     (crTape c π L).getD (capW + 4 * idx + 2) 0,
     (crTape c π L).getD (capW + 4 * idx + 3) 0] =
      packBytes (Lvm.FS.win (π.extract co (co + 2048)) (32 * idx)).toList := by
  intro rem idx
  have hidx64 : idx < 64 := by
    rcases hht with rfl | rfl <;> (simp only [idx, rem] at *; omega)
  have hwinEq : Lvm.FS.win (π.extract co (co + 2048)) (32 * idx) =
      xWin (π.extract co (co + 2048)) (8 * (4 * idx)) := by
    unfold Lvm.FS.win xWin Lvm.FS.dg xDg Lvm.FS.qb xQb
    rw [show 8 * (4 * idx) = 32 * idx by omega]
  rw [hwinEq, cr_pk_digest_eq4]
  have hszE : (π.extract co (co + 2048)).size = 2048 := by rw [ByteArray.size_extract]; omega
  obtain ⟨a, ha⟩ : ∃ a, co = 8 * a := ⟨co / 8, by omega⟩
  have hcapA : capW = 5 + a := by rw [hcapW, ha]; omega
  have w : ∀ m < 4, (crTape c π L).getD (capW + 4 * idx + m) 0 =
      (packBytes (xWin (π.extract co (co + 2048)) (8 * (4 * idx))).toList).getD m 0 := fun m hm => by
    rw [cr_win_getD _ (a := 4 * idx) (by omega) hm, crTape, getD_toArray, hcapA,
      show 5 + a + 4 * idx + m = 5 + (a + (4 * idx + m)) by omega,
      tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0]
    have hex := extract_words π (a := a) (n := 256) (by omega) (j := 4 * idx + m) (by omega)
    rw [← ha, show co + 8 * 256 = co + 2048 by omega] at hex
    exact hex.symm
  rw [← w 0 (by decide), ← w 1 (by decide), ← w 2 (by decide), ← w 3 (by decide)]
  simp only [Nat.add_zero]

private theorem getD_drop4 (l : List UInt8) (k i : ℕ) : (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem ofLE_take4 (l : List UInt8) :
    RecursionFast.ofLE (l.take 8) = ∑ i ∈ Finset.range 8, (l.getD i 0).toNat * 256 ^ i := by
  have h : ∀ (n : ℕ) (xs : List UInt8),
      RecursionFast.ofLE (xs.take n) = ∑ i ∈ Finset.range n, (xs.getD i 0).toNat * 256 ^ i := by
    intro n; induction n with
    | zero => intro xs; simp [RecursionFast.ofLE]
    | succ n ih =>
      intro xs; cases xs with
      | nil => simp [RecursionFast.ofLE]
      | cons a xs =>
        have hstep : RecursionFast.ofLE ((a :: xs).take (n + 1)) = a.toNat + 256 * RecursionFast.ofLE (xs.take n) := rfl
        rw [hstep, ih xs, Finset.sum_range_succ', List.getD_cons_zero,
          Nat.pow_zero, Nat.mul_one, Finset.mul_sum, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.getD_cons_succ, pow_succ', Nat.mul_left_comm]
  exact h 8 l

private theorem wK_packBytes_getD (l : List UInt8) {j : ℕ} (hj : j < (packBytes l).length) :
    wK ((packBytes l).getD j 0) = Lvm.FS.kOfBytes (l.drop (8 * j)) := by
  have hp : (packBytes l)[j]'hj = toWord (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) := by
    simp only [packBytes, List.getElem_map, List.getElem_range, ofLE_take4, getD_drop4]
  rw [List.getD_eq_getElem _ _ hj, hp]
  unfold Lvm.FS.kOfBytes wK
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) < 2 ^ 64 := by
    have h1 : ∀ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i ≤ 255 * 256 ^ i := fun i _ =>
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (UInt8.toNat_lt _))
    exact (Finset.sum_le_sum h1).trans_lt (by decide)
  rw [toNat_toWord hlt, ← Fin.sum_univ_eq_sum_range (fun i => (l.getD (8 * j + i) 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply, getD_drop4]
  rfl

private theorem word4Of_eq_wK {L : Log} {capBytes : ByteArray} {ht lb p t : ℕ}
    (hp : p < 2 ^ ht) (ht8 : lb = 8 * (lb / 8)) (htlt : t < lb / 8)
    (v : Option Digest) (hv : v = walkDown4S L ((ht - 6) / 2)
      (Lvm.FS.win capBytes (32 * (p / 4 ^ ((ht - 6) / 2)))) (p % 4 ^ ((ht - 6) / 2))) :
    (word4Of L capBytes ht lb p).getD t 0 =
      match v.bind (findA4 L) with
      | some q => if q.size = lb then wK ((packBytes q.data.toList).getD t 0) else 0
      | none => 0 := by
  unfold word4Of
  dsimp only [capLog4]
  rw [Nat.mod_eq_of_lt hp, ← hv]
  cases v with
  | none => simp
  | some d0 =>
    simp only [Option.bind_some]
    cases hfa : findA4 L d0 with
    | none => simp
    | some q =>
      dsimp only
      split_ifs with hq
      · simp only [padRowOf, rowOf, Nat.min_self, Nat.sub_self, List.replicate_zero, List.nil_append,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htlt, Option.map_some, Option.getD_some]
        have hlen : (packBytes q.data.toList).length = lb / 8 := by
          rw [packBytes_length, Array.length_toList, ByteArray.size_data, hq]; omega
        have htake : Lvm.FS.kOfBytes (((Lvm.Replay.bl q).drop (8 * t)).take 8) = Lvm.FS.kOfBytes (q.data.toList.drop (8 * t)) := by
          unfold Lvm.FS.kOfBytes; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Lvm.Replay.bl, List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, ↓reduceIte]
        rw [htake]
        exact (wK_packBytes_getD q.data.toList (by rw [hlen]; exact htlt)).symm
      · simp

/-- **End-to-end semantics of `read4IR`**: writes `word4Of L (π.extract co (co + 2048)) ht lb p`
for every `p < 2 ^ ht` and `t < lb / 8` into `wB + (lb / 8) * p + t`, keeping `Inv`, `o`, and all
heap cells outside `[wB, wB + (lb / 8) * 2 ^ ht)`! -/
theorem read4IR_sem {bX pL capW wB co ht lb : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hht : ht = 22 ∨ ht = 20) (hlb : lb = 768 ∨ lb = 784 ∨ lb = 512)
    (hwB : regs ≤ wB) (hwBEnd : wB + (lb / 8) * 2 ^ ht ≤ bX)
    (hco8 : co % 8 = 0) (hcoEnd : co + 2048 ≤ π.size) (hcapW : capW = 5 + co / 8)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length ≤ s.M.size)
    (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) :
    let s' := semXIR (crTape c π L) (read4IR bX pL capW wB ht lb) s
    (∀ p < 2 ^ ht, ∀ t < lb / 8,
      rdK s'.M (wB + (lb / 8) * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ y, regs ≤ y → (y < wB ∨ wB + (lb / 8) * 2 ^ ht ≤ y) → rd s'.M y = rd s.M y := by
  set I := crTape c π L
  set rem := (ht - 6) / 2
  set occ := lb / 8
  have hlb8 : lb = 8 * occ := by rcases hlb with rfl | rfl | rfl <;> decide
  have hrem2 : 2 * rem < 64 := by rcases hht with rfl | rfl <;> decide
  have hoccLt : occ < 2 ^ 60 := by rcases hlb with rfl | rfl | rfl <;> decide
  have hcapLt : capW + 4 * 64 < 2 ^ 64 := by
    have := hD.hs; omega
  -- Prove one position `cr4Pos`
  have hpos1 : ∀ (p : ℕ) (sp : St), p < 2 ^ ht → Inv sp.M → bX + L.length ≤ sp.M.size →
      (∀ a < L.length, rd sp.M (bX + a) = Xi a) →
      rd sp.M crP = toWord p → rd sp.M crWA = toWord (wB + occ * p) →
      let sp' := semXIR I (cr4Pos bX pL capW rem lb occ) sp
      (∀ t < occ, rdK sp'.M (wB + occ * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
      Inv sp'.M ∧ sp'.o = sp.o ∧ sp'.M.size = sp.M.size ∧
      rd sp'.M crP = toWord (p + 1) ∧ rd sp'.M crWA = toWord (wB + occ * (p + 1)) ∧
      ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) → rd sp'.M y = rd sp.M y := by
    intro p sp hp hMp hszp hXsp hPp hWAp
    have hpLt : p < 2 ^ 62 := by rcases hht with rfl | rfl <;> omega
    have hremLt : rem < 2 ^ 64 := by omega
    have hpow : 2 ^ (2 * rem) = 4 ^ rem := by rw [pow_mul]; rfl
    -- Step 1: cap root load
    dsimp only
    simp only [cr4Pos, semXIR_seq]
    have hwfCap : WF (.blk (cr4CapPs capW rem)) := by
      simp +decide only [cr4CapPs, WF, Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff,
        forall_eq_or_imp, forall_eq, or_false, and_true]
    have hCapA : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crTA = toWord (capW + 4 * (p / 4 ^ rem)) := by
      have hsp := hMp.1; simp only [regs] at hsp
      simp only [cr4CapPs, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, crK, crB, crTA]; omega)) only [rd_set_self, rd_set_ne]
      have hidx64 : p / 4 ^ rem < 64 := by rcases hht with rfl | rfl <;> (simp only [rem] at *; omega)
      rw [hPp, shr_toWord (by omega) hrem2, hpow,
        show (2 : Word) = toWord 2 from rfl, shl_toWord (by decide) (by omega), add_toWord]
      congr 1; omega
    have hfr1 : ∀ y, regs ≤ y → rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M y = rd sp.M y :=
      hframe I _ sp (by simp +decide [cr4CapPs, Lo, Prim.dst, regs, crK, crB, crTA])
    have hP1 : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crP = toWord p :=
      (frame I _ sp hwfCap hMp crP (by decide) (by simp +decide [cr4CapPs, Writes, Prim.dst, crK, crB, crTA, crP])).trans hPp
    have hWA1 : rd (semXIR I (.blk (cr4CapPs capW rem)) sp).M crWA = toWord (wB + occ * p) :=
      (frame I _ sp hwfCap hMp crWA (by decide) (by simp +decide [cr4CapPs, Writes, Prim.dst, crK, crB, crTA, crWA])).trans hWAp
    have hM1 := inv_sem I hwfCap hMp
    have hO1 : (semXIR I (.blk (cr4CapPs capW rem)) sp).o = sp.o := sem_o I _ sp (by simp [hasOut])
    have hS1 : (semXIR I (.blk (cr4CapPs capW rem)) sp).M.size = sp.M.size := size_sem ..
    generalize semXIR I (.blk (cr4CapPs capW rem)) sp = s1 at hCapA hfr1 hP1 hWA1 hM1 hO1 hS1 ⊢
    have hidx64 : p / 4 ^ rem < 64 := by rcases hht with rfl | rfl <;> (simp only [rem] at *; omega)
    have hQ2 := cr_ld4_sem I s1 hM1 (a := capW + 4 * (p / 4 ^ rem)) (by omega) hCapA
    rw [cr4_cap_sem hD hco8 hcoEnd hcapW hht hp] at hQ2
    have hM2 := inv_sem I cr_wf_ld4 hM1
    have hO2 : (semXIR I crLd4 s1).o = s1.o := sem_o I crLd4 s1 (by simp [crLd4, hasOut])
    have hS2 : (semXIR I crLd4 s1).M.size = s1.M.size := size_sem ..
    have hfr2 : ∀ y, regs ≤ y → rd (semXIR I crLd4 s1).M y = rd sp.M y := fun y hy =>
      (hframe I crLd4 s1 cr_lo_ld4 y hy).trans (hfr1 y hy)
    have hP2 : rd (semXIR I crLd4 s1).M crP = toWord p :=
      (frame I crLd4 s1 cr_wf_ld4 hM1 crP (by decide)
        (by simp +decide [crLd4, Writes, rQ0, rQ1, rQ2, rQ3, crTA, crP])).trans hP1
    have hWA2 : rd (semXIR I crLd4 s1).M crWA = toWord (wB + occ * p) :=
      (frame I crLd4 s1 cr_wf_ld4 hM1 crWA (by decide)
        (by simp +decide [crLd4, Writes, rQ0, rQ1, rQ2, rQ3, crTA, crWA])).trans hWA1
    generalize semXIR I crLd4 s1 = s2 at hQ2 hM2 hO2 hS2 hfr2 hP2 hWA2 ⊢
    -- Step 2: init crOk = 1, crNH = rem
    have hwfInit : WF (.blk [.const crOk 1, .const crNH (toWord rem)]) := by
      simp +decide [WF, Prim.dst, crOk, crNH]
    have hM3 := inv_sem I hwfInit hM2
    have hO3 : (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).o = s2.o := rfl
    have hS3 : (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M.size = s2.M.size := size_sem ..
    have hfr3 : ∀ y, regs ≤ y → rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M y = rd sp.M y := fun y hy =>
      (hframe I _ s2 (by simp +decide [Lo, Prim.dst, regs, crOk, crNH]) y hy).trans (hfr2 y hy)
    have hOk3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crOk = 1 := by
      have hs2 : 256 ≤ s2.M.size := hM2.1
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by simp only [crOk]; omega)]
    have hNH3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crNH = toWord rem := by
      have hs2 : 256 ≤ s2.M.size := hM2.1
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [size_set, crNH]; omega)
    have hQ3 : [rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ0,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ1,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ2,
        rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M rQ3] =
        packBytes (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem))).toList := by
      have f : ∀ r, r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3 →
          rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M r = rd s2.M r := fun r hr =>
        frame I _ s2 hwfInit hM2 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, crOk, crNH, rQ0, rQ1, rQ2, rQ3])
      rw [f _ (.inl rfl), f _ (.inr (.inl rfl)), f _ (.inr (.inr (.inl rfl))), f _ (.inr (.inr (.inr rfl)))]
      exact hQ2
    have hP3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crP = toWord p :=
      (frame I _ s2 hwfInit hM2 crP (by decide) (by simp +decide [Writes, Prim.dst, crOk, crNH, crP])).trans hP2
    have hWA3 : rd (semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2).M crWA = toWord (wB + occ * p) :=
      (frame I _ s2 hwfInit hM2 crWA (by decide) (by simp +decide [Writes, Prim.dst, crOk, crNH, crWA])).trans hWA2
    generalize semXIR I (.blk [.const crOk 1, .const crNH (toWord rem)]) s2 = s3 at hM3 hO3 hS3 hfr3 hOk3 hNH3 hQ3 hP3 hWA3 ⊢
    -- Step 3: 4-ary walk loop (`cr4_nodeLoop`)
    have hHc3e_raw : rd (entryK crHc crNH (toWord rem) s3.M) crHc = toWord rem :=
      entryK_count hM3 (by decide) (by decide) (by decide) hNH3
    have hEnt : semXIR I (.loopK crHc crNH (toWord rem) (cr4Node bX pL)) s3 =
        iterL (semXIR I (cr4Node bX pL)) crHc rem ⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ := by
      simp only [semXIR, hHc3e_raw, toNat_toWord hremLt]
    rw [hEnt]
    have hM3e : Inv (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M := inv_entryK hM3 (by decide)
    have hO3e : (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).o = s3.o := rfl
    have hS3e : (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M.size = s3.M.size := size_entryK ..
    have hE0 : ∀ r, r ≠ crHc → r ≠ cTmp → rd (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M r = rd s3.M r := fun r h1 h2 =>
      entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hHc3e : rd (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St).M crHc = toWord rem := hHc3e_raw
    generalize (⟨entryK crHc crNH (toWord rem) s3.M, s3.o⟩ : St) = s3e at hM3e hO3e hS3e hE0 hHc3e ⊢
    set v0 := walkDown4S L rem (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem))) (p % 4 ^ rem)
    obtain ⟨nV, nM, nO, nS, nP, nWA, nH⟩ := cr4_nodeLoop hbX hbX2 hpL hD hX hpLt rem s3e
      (some (Lvm.FS.win (π.extract co (co + 2048)) (32 * (p / 4 ^ rem)))) hrem2 hM3e
      (fun a ha => by rw [hE0 _ (by simp only [crHc, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
        hfr3 _ (by omega), hXsp a ha])
      (by rw [hE0 _ (by decide) (by decide), hP3]) hHc3e
      ⟨by rw [hE0 _ (by decide) (by decide), hOk3], by
        rw [hE0 _ (by decide) (by decide), hE0 _ (by decide) (by decide),
            hE0 _ (by decide) (by decide), hE0 _ (by decide) (by decide)]; exact hQ3⟩
    generalize iterL (semXIR I (cr4Node bX pL)) crHc rem s3e = s4 at nV nM nO nS nP nWA nH ⊢
    have hfr4 : ∀ y, regs ≤ y → rd s4.M y = rd sp.M y := fun y hy => by
      rw [nH y hy, hE0 y (by simp only [crHc, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr3 y hy]
    -- Step 4: leaf lookup (`cr4_leaf_sem`)
    obtain ⟨lM, lO, lS, lP, lWA, lH, lRes⟩ := cr4_leaf_sem (lb := lb) hbX hbX2 hpL (by omega) hD hX s4 nM
      (fun a ha => by rw [hfr4 _ (by omega), hXsp a ha]) v0 nV
    generalize semXIR I (cr4Leaf bX pL lb) s4 = s5 at lM lO lS lP lWA lH lRes ⊢
    have hfr5 : ∀ y, regs ≤ y → rd s5.M y = rd sp.M y := fun y hy => (lH y hy).trans (hfr4 y hy)
    have hsz5 : bX + L.length ≤ s5.M.size := by
      rw [lS, nS, hS3e, hS3, hS2, hS1]; exact hszp
    have hWA5 : rd s5.M crWA = toWord (wB + occ * p) := lWA.trans (nWA.trans ((hE0 _ (by decide) (by decide)).trans hWA3))
    have hP5 : rd s5.M crP = toWord p := lP.trans nP
    -- Step 5: copy `occ` words (`cr_copyLoop`)
    have hcp : ∀ (ql : ℕ) (xW : Word), ql < 2 ^ 64 → rd s5.M crQe = toWord ql → rd s5.M crX = xW →
        let s6 := semXIR I (cr4Copy occ) s5
        (∀ t < occ, rd s6.M (wB + occ * p + t) = crCpW I xW ql t) ∧
        Inv s6.M ∧ s6.o = s5.o ∧ s6.M.size = s5.M.size ∧
        rd s6.M crP = toWord p ∧ rd s6.M crWA = toWord (wB + occ * (p + 1)) ∧
        ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) → rd s6.M y = rd sp.M y := by
      intro ql xW hql hQe5 hX5
      rw [cr4Copy, semXIR_seq]
      have hwfP : WF (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) := by
        simp +decide [WF, Prim.dst, crTA, cr8, crNw]
      set s5a := semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) s5
      have hM5a := inv_sem I hwfP lM
      have h15 : rd s5.M cOne = 1 := lM.2 0 (by decide)
      have hs5 := lM.1; simp only [regs] at hs5
      have hTA5a : rd s5a.M crTA = xW + toWord (1 + 0) := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; omega)) only [rd_set_self, rd_set_ne]
        rw [hX5, h15]; rfl
      have h85a : rd s5a.M cr8 = toWord (8 * 0) := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; omega)) only [rd_set_self, rd_set_ne]
        rfl
      have hNw5a : rd s5a.M crNw = toWord occ := by
        simp only [s5a, semXIR, runPrims, List.foldl, Prim.run]
        exact rd_set_self (by simp only [size_set, crNw]; omega)
      have f5a : ∀ r, r = crWA ∨ r = crQe ∨ r = crP → rd s5a.M r = rd s5.M r := fun r hr =>
        frame I _ s5 hwfP lM r (by rcases hr with rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, crTA, cr8, crNw, crWA, crQe, crP])
      have hfr5a : ∀ y, regs ≤ y → rd s5a.M y = rd sp.M y := fun y hy =>
        (hframe I _ s5 (by simp +decide [Lo, Prim.dst, regs, crTA, cr8, crNw]) y hy).trans (hfr5 y hy)
      have hCw5e : rd (entryK crCw crNw (toWord occ) s5a.M) crCw = toWord occ :=
        entryK_count hM5a (by decide) (by decide) (by decide) hNw5a
      simp only [semXIR, hCw5e, toNat_toWord (by omega : occ < 2 ^ 64)]
      set s5e : St := ⟨entryK crCw crNw (toWord occ) s5a.M, s5a.o⟩
      have hE5 : ∀ r, r ≠ crCw → r ≠ cTmp → rd s5e.M r = rd s5a.M r := fun r h1 h2 =>
        entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      have hEndP : wB + occ * p + occ ≤ wB + occ * 2 ^ ht := by
        have : occ * p + occ = occ * (p + 1) := by ring
        have : p + 1 ≤ 2 ^ ht := by omega
        have := Nat.mul_le_mul_left occ this; omega
      obtain ⟨c1, c2, c3, c4, c5⟩ := cr_copyLoop I (x := xW) (ql := ql) (a := wB + occ * p) (nw := occ)
        hql (by omega) (by omega) hoccLt occ 0 s5e (by omega) (inv_entryK hM5a (by decide))
        (by rw [show s5e.M.size = s5a.M.size from size_entryK .., size_sem]; omega)
        (by rw [hE5 _ (by decide) (by decide), f5a _ (.inl rfl), hWA5, Nat.add_zero])
        (by rw [hE5 _ (by decide) (by decide), hTA5a])
        (by rw [hE5 _ (by decide) (by decide), h85a])
        (by rw [hE5 _ (by decide) (by decide), f5a _ (.inr (.inl rfl)), hQe5])
      have hO6 : (iterL (semXIR I crCopyBody) crCw occ s5e).o = s5.o := by
        have h : ∀ m (t : St), (iterL (semXIR I crCopyBody) crCw m t).o = t.o := fun m => by
          induction m with
          | zero => intro t; rfl
          | succ m ih =>
            intro t; simp only [iterL]; rw [ih]; exact sem_o I crCopyBody t (by simp [crCopyBody, hasOut])
        exact h occ s5e
      have hS6 : (iterL (semXIR I crCopyBody) crCw occ s5e).M.size = s5.M.size := by
        have h : ∀ m (t : St), (iterL (semXIR I crCopyBody) crCw m t).M.size = t.M.size := fun m => by
          induction m with
          | zero => intro t; rfl
          | succ m ih => intro t; simp only [iterL]; rw [ih, size_decS, size_sem]
        rw [h occ s5e, show s5e.M.size = s5a.M.size from size_entryK .., size_sem]
      refine ⟨fun t ht => c1 t (Nat.zero_le _) (by omega), c3, hO6, hS6,
        c5.trans ((hE5 _ (by decide) (by decide)).trans ((f5a _ (.inr (.inr rfl))).trans hP5)),
        by rw [c4, Nat.zero_add, show wB + occ * p + occ = wB + occ * (p + 1) by ring],
        fun y hy hyo => ?_⟩
      rw [c2 y hy (by rw [Nat.add_zero]; rcases hyo with h | h; exact Or.inl h; exact Or.inr (by rw [Nat.mul_add, Nat.mul_one] at h; omega)),
        hE5 y (by simp only [crCw, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr5a y hy]
    -- Combine copy + `p += 1`!
    have hfinish : (∀ t < occ, rdK (semXIR I (cr4Copy occ) s5).M (wB + occ * p + t) =
          (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
        Inv (semXIR I (cr4Copy occ) s5).M ∧ (semXIR I (cr4Copy occ) s5).o = s5.o ∧
        (semXIR I (cr4Copy occ) s5).M.size = s5.M.size ∧
        rd (semXIR I (cr4Copy occ) s5).M crP = toWord p ∧
        rd (semXIR I (cr4Copy occ) s5).M crWA = toWord (wB + occ * (p + 1)) ∧
        ∀ y, regs ≤ y → (y < wB + occ * p ∨ wB + occ * (p + 1) ≤ y) →
          rd (semXIR I (cr4Copy occ) s5).M y = rd sp.M y := by
      have hwEq : ∀ t < occ, (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0 =
          match v0.bind (findA4 L) with
          | some q => if q.size = lb then wK ((packBytes q.data.toList).getD t 0) else 0
          | none => 0 := fun t ht => word4Of_eq_wK hp hlb8 ht v0 rfl
      cases hvb : v0.bind (findA4 L) with
      | none =>
        rw [hvb] at lRes
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp 0 (rd s5.M crX) (by decide) lRes rfl
        refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
        rw [hwEq t ht, hvb, rdK, c1 t ht, crCpW_zero]; rfl
      | some q =>
        rw [hvb] at lRes; dsimp only at lRes
        by_cases hq : q.size = lb
        · rw [if_pos hq] at lRes
          obtain ⟨k, hkL, rfl, hQe5, hX5⟩ := lRes
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp lb (toWord (posE4 pL L k)) (by omega) hQe5 hX5
          refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
          rw [hwEq t ht, hvb]; dsimp only
          rw [if_pos hq, rdK, c1 t ht, ← hq, cr_cpW_entry hD hkL t]
          simp [crLeafW, xQb]
        · rw [if_neg hq] at lRes
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcp 0 (rd s5.M crX) (by decide) lRes rfl
          refine ⟨fun t ht => ?_, c2, c3, c4, c5, c6, c7⟩
          rw [hwEq t ht, hvb]; dsimp only
          rw [if_neg hq, rdK, c1 t ht, crCpW_zero]; rfl
    have f1 := hfinish.1
    have f2 := hfinish.2.1
    have f3 := hfinish.2.2.1
    have f4 := hfinish.2.2.2.1
    have f5 := hfinish.2.2.2.2.1
    have f6 := hfinish.2.2.2.2.2.1
    have f7 := hfinish.2.2.2.2.2.2
    generalize semXIR I (cr4Copy occ) s5 = s6 at f1 f2 f3 f4 f5 f6 f7 ⊢
    have hwfInc : WF (.blk [.op .add crP crP cOne]) := by simp +decide [WF, Prim.dst, crP]
    have hfrInc : ∀ y, regs ≤ y → rd (semXIR I (.blk [.op .add crP crP cOne]) s6).M y = rd s6.M y :=
      hframe I _ s6 (by simp +decide [Lo, Prim.dst, regs, crP])
    have hs6 := f2.1; simp only [regs] at hs6
    have h16 : rd s6.M cOne = 1 := f2.2 0 (by decide)
    refine ⟨fun t ht => by rw [rdK, hfrInc _ (by omega)]; exact f1 t ht,
      inv_sem I hwfInc f2,
      by rw [show (semXIR I (.blk [.op .add crP crP cOne]) s6).o = s6.o from rfl, f3, lO, nO, hO3e, hO3, hO2, hO1],
      by rw [size_sem, f4, lS, nS, hS3e, hS3, hS2, hS1],
      by simp only [semXIR, runPrims, List.foldl, Prim.run, f5, h16]; rw [rd_set_self (by simp only [crP]; omega)]; exact add_one_toWord p,
      (frame I _ s6 hwfInc f2 crWA (by decide) (by simp +decide [Writes, Prim.dst, crP, crWA])).trans f6,
      fun y hy hyo => (hfrInc y hy).trans (f7 y hy hyo)⟩
  -- Position loop `iterL` over `m` positions
  have hloop : ∀ (m j : ℕ) (sj : St), j + m ≤ 2 ^ ht → Inv sj.M → bX + L.length ≤ sj.M.size →
      (∀ a < L.length, rd sj.M (bX + a) = Xi a) →
      rd sj.M crP = toWord j → rd sj.M crWA = toWord (wB + occ * j) →
      let s' := iterL (semXIR I (cr4Pos bX pL capW rem lb occ)) crCp m sj
      (∀ p, j ≤ p → p < j + m → ∀ t < occ,
        rdK s'.M (wB + occ * p + t) = (word4Of L (π.extract co (co + 2048)) ht lb p).getD t 0) ∧
      Inv s'.M ∧ s'.o = sj.o ∧ s'.M.size = sj.M.size ∧
      ∀ y, regs ≤ y → (y < wB + occ * j ∨ wB + occ * (j + m) ≤ y) → rd s'.M y = rd sj.M y := by
    intro m; induction m with
    | zero =>
      intro j sj _ hMj _ _ _ _
      exact ⟨fun p h1 h2 => by omega, hMj, rfl, rfl, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro j sj hjm hMj hszj hXsj hPj hWAj
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpos1 j sj (by omega) hMj hszj hXsj hPj hWAj
      set sj1 := decS crCp (semXIR I (cr4Pos bX pL capW rem lb occ) sj)
      have hdk : ∀ r, r ≠ crCp → rd sj1.M r = rd (semXIR I (cr4Pos bX pL capW rem lb occ) sj).M r :=
        fun r hr => rd_decS (Ne.symm hr) _
      have hXsj1 : ∀ a < L.length, rd sj1.M (bX + a) = Xi a := fun a ha => by
        rw [hdk _ (by simp only [crCp, regs] at hbX ⊢; omega),
          p7 _ (by omega) (Or.inr (by
            have : occ * (j + 1) ≤ occ * 2 ^ ht := Nat.mul_le_mul_left occ (by omega)
            omega)), hXsj a ha]
      obtain ⟨d1, d2, d3, d4, d5⟩ := ih (j + 1) sj1 (by omega) (inv_decS p2 (by decide))
        (by rw [size_decS, p4]; exact hszj) hXsj1 (by rw [hdk _ (by decide), p5]) (by rw [hdk _ (by decide), p6])
      refine ⟨fun p h1 h2 t ht' => ?_, d2, d3.trans p3, d4.trans ((size_decS ..).trans p4), fun y hy hyo => ?_⟩
      · simp only [iterL]
        by_cases hpj : p = j
        · subst hpj
          have hltJ : wB + occ * p + t < wB + occ * (p + 1) := by
            have : occ * (p + 1) = occ * p + occ := by ring
            omega
          unfold rdK
          rw [d5 (wB + occ * p + t) (by omega) (Or.inl hltJ),
            hdk (wB + occ * p + t) (by simp only [crCp, regs] at hwB ⊢; omega)]
          exact p1 t ht'
        · exact d1 p (by omega) (by omega) t ht'
      · simp only [iterL]
        have hcond1 : y < wB + occ * (j + 1) ∨ wB + occ * (j + 1 + m) ≤ y := by
          rcases hyo with h | h
          · exact Or.inl (by have hmul : occ * (j + 1) = occ * j + occ := by ring
                             omega)
          · exact Or.inr (by rw [show j + 1 + m = j + (m + 1) by omega]; exact h)
        have hcond2 : y < wB + occ * j ∨ wB + occ * (j + 1) ≤ y := by
          rcases hyo with h | h
          · exact Or.inl h
          · exact Or.inr (by
              have : occ * (j + 1) ≤ occ * (j + (m + 1)) := Nat.mul_le_mul_left occ (by omega)
              omega)
        rw [d5 y hy hcond1, hdk y (by simp only [crCp, regs] at hy ⊢; omega), p7 y hy hcond2]
  -- Assemble `read4IR`
  rw [read4IR, semXIR_seq]
  have hwfP : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (2 ^ ht))]) := by
    simp +decide [WF, Prim.dst, crP, crWA, crNp]
  set s0 := semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (2 ^ ht))]) s
  have hM0 := inv_sem I hwfP hM
  have hs := hM.1; simp only [regs] at hs
  have hfr0 : ∀ y, regs ≤ y → rd s0.M y = rd s.M y :=
    hframe I _ s (by simp +decide [Lo, Prim.dst, regs, crP, crWA, crNp])
  have hP0 : rd s0.M crP = toWord 0 := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]; rfl
  have hWA0 : rd s0.M crWA = toWord (wB + occ * 0) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]
    simp
  have hNp0 : rd s0.M crNp = toWord (2 ^ ht) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [size_set, crNp]; omega)
  have h2ht : 2 ^ ht < 2 ^ 64 := by rcases hht with rfl | rfl <;> decide
  have hCp0e : rd (entryK crCp crNp (toWord (2 ^ ht)) s0.M) crCp = toWord (2 ^ ht) :=
    entryK_count hM0 (by decide) (by decide) (by decide) hNp0
  simp only [semXIR, hCp0e, toNat_toWord h2ht]
  set s0e : St := ⟨entryK crCp crNp (toWord (2 ^ ht)) s0.M, s0.o⟩
  have hE0 : ∀ r, r ≠ crCp → r ≠ cTmp → rd s0e.M r = rd s0.M r := fun r h1 h2 =>
    entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hloop (2 ^ ht) 0 s0e (by omega) (inv_entryK hM0 (by decide))
    (by rw [show s0e.M.size = s0.M.size from size_entryK .., size_sem]; exact hsz)
    (fun a ha => by rw [hE0 _ (by simp only [crCp, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
      hfr0 _ (by omega), hXs a ha])
    (by rw [hE0 _ (by decide) (by decide), hP0])
    (by rw [hE0 _ (by decide) (by decide), hWA0])
  refine ⟨fun p hp t ht' => r1 p (Nat.zero_le _) (by omega) t ht', r2, r3,
    r4.trans ((size_entryK ..).trans (size_sem ..)), fun y hy hyo => ?_⟩
  rw [r5 y hy (by simpa using hyo),
    hE0 y (by simp only [crCp, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr0 y hy]

/-! ## 3. Compact Tape-to-Heap Copy (`tcpMemIR`) -/

/-- Copy `n` contiguous tape words `I[src + j]` to heap `M[dst + j]` (`sizeIR = 20`!). -/
def tcpMemBody : XIR :=
  .seq (.input crV crTA)
    (.seq (.store crWA crV) (.blk [.op .add crTA crTA cOne, .op .add crWA crWA cOne]))

def tcpMemIR (src dst n : ℕ) : XIR :=
  .seq (.blk [.const crTA (toWord src), .const crWA (toWord dst), .const crNw (toWord n)])
    (.loopK crCw crNw (toWord n) tcpMemBody)

theorem wf_tcpMemIR (src dst n : ℕ) : WF (tcpMemIR src dst n) := by
  simp +decide only [tcpMemIR, tcpMemBody, WF, Writes, Prim.dst, crTA, crWA, crNw, crCw, crV, cTmp,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left,
    or_false, and_true, not_or, exists_false, not_false_eq_true, and_self]

theorem noLoopT_tcpMemIR (src dst n : ℕ) : NoLoopT (tcpMemIR src dst n) := by
  simp [tcpMemIR, tcpMemBody, NoLoopT]

theorem hasOut_tcpMemIR (src dst n : ℕ) : hasOut (tcpMemIR src dst n) = false := by
  simp [tcpMemIR, tcpMemBody, hasOut]

theorem outs_tcpMemIR (src dst n t : ℕ) : outs (tcpMemIR src dst n) t = 0 :=
  outs_of_hasOut_false _ t (hasOut_tcpMemIR src dst n)

theorem sizeIR_tcpMemIR (src dst n : ℕ) : sizeIR (tcpMemIR src dst n) ≤ 30 := by
  simp only [tcpMemIR, tcpMemBody, sizeIR, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_tcpMemIR (src dst n t : ℕ) (hn : n < 2 ^ 64) :
    cost (tcpMemIR src dst n) t ≤ 20 + n * 15 := by
  simp only [tcpMemIR, tcpMemBody, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hn]
  norm_num; omega

theorem tcpMemIR_sem (I : Array Word) (src dst n : ℕ) (s : St) (hM : Inv s.M)
    (hdst : regs ≤ dst) (hsrc : src + n < 2 ^ 64) (hdst64 : dst + n < 2 ^ 64)
    (hsz : dst + n ≤ s.M.size) :
    let s' := semXIR I (tcpMemIR src dst n) s
    (∀ j < n, rd s'.M (dst + j) = I.getD (src + j) 0) ∧
    (∀ y, regs ≤ y → (y < dst ∨ dst + n ≤ y) → rd s'.M y = rd s.M y) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size := by
  have hbody : ∀ (j : ℕ) (sj : St), j < n → Inv sj.M → dst + n ≤ sj.M.size →
      rd sj.M crTA = toWord (src + j) → rd sj.M crWA = toWord (dst + j) →
      let sj' := semXIR I tcpMemBody sj
      rd sj'.M (dst + j) = I.getD (src + j) 0 ∧
      (∀ y, regs ≤ y → y ≠ dst + j → rd sj'.M y = rd sj.M y) ∧
      Inv sj'.M ∧ sj'.o = sj.o ∧ sj'.M.size = sj.M.size ∧
      rd sj'.M crTA = toWord (src + (j + 1)) ∧ rd sj'.M crWA = toWord (dst + (j + 1)) := by
    intro j sj hj hMj hszj hTA hWA
    have hsj := hMj.1; have h1j : rd sj.M cOne = 1 := hMj.2 0 (by decide)
    simp only [regs] at hsj
    rw [tcpMemBody, semXIR_seq, semXIR_seq]
    set s1 := semXIR I (.input crV crTA) sj
    have hM1 : Inv s1.M := inv_sem I (by simp +decide [WF, crV]) hMj
    have hV1 : rd s1.M crV = I.getD (src + j) 0 := by
      change rd (sj.M.setIfInBounds crV (I.getD (rd sj.M crTA).toNat 0)) crV = I.getD (src + j) 0
      rw [rd_set_self (by simp only [crV]; omega), hTA, toNat_toWord (by omega)]
    have hWA1 : rd s1.M crWA = toWord (dst + j) := by
      change rd (sj.M.setIfInBounds crV _) crWA = toWord (dst + j)
      rw [rd_set_ne (by decide : crV ≠ crWA)]; exact hWA
    have hTA1 : rd s1.M crTA = toWord (src + j) := by
      change rd (sj.M.setIfInBounds crV _) crTA = toWord (src + j)
      rw [rd_set_ne (by decide : crV ≠ crTA)]; exact hTA
    have h11 : rd s1.M cOne = 1 := hM1.2 0 (by decide)
    have hfr1 : ∀ y, regs ≤ y → rd s1.M y = rd sj.M y := fun y hy => by
      change rd (sj.M.setIfInBounds crV _) y = rd sj.M y
      exact rd_set_ne (by simp only [crV, regs] at hy ⊢; omega)
    set s2 := semXIR I (.store crWA crV) s1
    have hM2 : Inv s2.M := inv_sem I (by simp +decide [WF, crWA, cTmp]) hM1
    have hsz1 : dst + j < s1.M.size := by rw [size_sem]; omega
    have hst : ∀ i, i ≠ cTmp → rd s2.M i = if i = dst + j then rd s1.M crV else rd s1.M i := fun i hi =>
      rd_storeM hM1 hWA1 (by omega) (by omega) hsz1 (by decide) (by decide) hi
    have hs2 := hM2.1; simp only [regs] at hs2
    have h12 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
    refine ⟨?_, fun y hy hne => ?_, inv_sem I (by simp +decide [WF, Prim.dst, crTA, crWA]) hM2,
      rfl, by rw [size_sem, size_sem, size_sem], ?_, ?_⟩
    · rw [hframe I _ s2 (by simp +decide [Lo, Prim.dst, regs, crTA, crWA]) _ (by omega),
        hst _ (by simp only [cTmp, regs] at hdst ⊢; omega), if_pos rfl, hV1]
    · rw [hframe I _ s2 (by simp +decide [Lo, Prim.dst, regs, crTA, crWA]) y hy,
        hst y (by simp only [cTmp, regs] at hy ⊢; omega), if_neg hne, hfr1 y hy]
    · simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, crTA, crWA]; omega)) only [rd_set_self, rd_set_ne]
      rw [hst crTA (by decide), if_neg (by simp only [crTA, regs] at hdst ⊢; omega), hTA1,
        hst cOne (by decide), if_neg (by simp only [cOne, regs] at hdst ⊢; omega), h11, add_one_toWord, Nat.add_assoc]
    · simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, crTA, crWA]; omega)) only [rd_set_self, rd_set_ne]
      rw [hst crWA (by decide), if_neg (by simp only [crWA, regs] at hdst ⊢; omega), hWA1,
        hst cOne (by decide), if_neg (by simp only [cOne, regs] at hdst ⊢; omega), h11, add_one_toWord, Nat.add_assoc]
  have hloop : ∀ (m j : ℕ) (sj : St), j + m ≤ n → Inv sj.M → dst + n ≤ sj.M.size →
      rd sj.M crTA = toWord (src + j) → rd sj.M crWA = toWord (dst + j) →
      let s' := iterL (semXIR I tcpMemBody) crCw m sj
      (∀ i, j ≤ i → i < j + m → rd s'.M (dst + i) = I.getD (src + i) 0) ∧
      (∀ y, regs ≤ y → (y < dst + j ∨ dst + j + m ≤ y) → rd s'.M y = rd sj.M y) ∧
      Inv s'.M ∧ s'.o = sj.o ∧ s'.M.size = sj.M.size := by
    intro m; induction m with
    | zero => intro j sj _ hMj _ _ _; exact ⟨fun _ h1 h2 => by omega, fun _ _ _ => rfl, hMj, rfl, rfl⟩
    | succ m ih =>
      intro j sj hjm hMj hszj hTA hWA
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbody j sj (by omega) hMj hszj hTA hWA
      set sj1 := decS crCw (semXIR I tcpMemBody sj)
      have hdk : ∀ r, r ≠ crCw → rd sj1.M r = rd (semXIR I tcpMemBody sj).M r := fun r hr => rd_decS (Ne.symm hr) _
      obtain ⟨d1, d2, d3, d4, d5⟩ := ih (j + 1) sj1 (by omega) (inv_decS b3 (by decide))
        (by rw [size_decS, b5]; exact hszj) (by rw [hdk _ (by decide), b6]) (by rw [hdk _ (by decide), b7])
      refine ⟨fun i h1 h2 => ?_, fun y hy hyo => ?_, d3, d4.trans b4, d5.trans ((size_decS ..).trans b5)⟩
      · simp only [iterL]
        by_cases hij : i = j
        · subst hij
          rw [d2 (dst + i) (by omega) (Or.inl (by omega)), hdk (dst + i) (by simp only [crCw, regs] at hdst ⊢; omega), b1]
        · exact d1 i (by omega) (by omega)
      · simp only [iterL]
        have hc : y < dst + (j + 1) ∨ dst + (j + 1) + m ≤ y := by
          rcases hyo with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        rw [d2 y hy hc, hdk y (by simp only [crCw, regs] at hy ⊢; omega), b2 y hy (by omega)]
  rw [tcpMemIR, semXIR_seq]
  have hwf0 : WF (.blk [.const crTA (toWord src), .const crWA (toWord dst), .const crNw (toWord n)]) := by
    simp +decide [WF, Prim.dst, crTA, crWA, crNw]
  set s0 := semXIR I (.blk [.const crTA (toWord src), .const crWA (toWord dst), .const crNw (toWord n)]) s
  have hM0 := inv_sem I hwf0 hM
  have hs := hM.1; simp only [regs] at hs
  have hfr0 : ∀ y, regs ≤ y → rd s0.M y = rd s.M y :=
    hframe I _ s (by simp +decide [Lo, Prim.dst, regs, crTA, crWA, crNw])
  have hTA0 : rd s0.M crTA = toWord (src + 0) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crTA, crWA, crNw]; omega)) only [rd_set_self, rd_set_ne]; simp
  have hWA0 : rd s0.M crWA = toWord (dst + 0) := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crTA, crWA, crNw]; omega)) only [rd_set_self, rd_set_ne]; simp
  have hNw0 : rd s0.M crNw = toWord n := by
    simp only [s0, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [size_set, crNw]; omega)
  have hCw0e : rd (entryK crCw crNw (toWord n) s0.M) crCw = toWord n :=
    entryK_count hM0 (by decide) (by decide) (by decide) hNw0
  simp only [semXIR, hCw0e, toNat_toWord (by omega : n < 2 ^ 64)]
  set s0e : St := ⟨entryK crCw crNw (toWord n) s0.M, s0.o⟩
  have hE0 : ∀ r, r ≠ crCw → r ≠ cTmp → rd s0e.M r = rd s0.M r := fun r h1 h2 =>
    entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hloop n 0 s0e (by omega) (inv_entryK hM0 (by decide))
    (by rw [show s0e.M.size = s0.M.size from size_entryK .., size_sem]; exact hsz)
    (by rw [hE0 _ (by decide) (by decide), hTA0]) (by rw [hE0 _ (by decide) (by decide), hWA0])
  refine ⟨fun j hj => r1 j (Nat.zero_le _) (by omega), fun y hy hyo => ?_, r3, r4,
    r5.trans ((size_entryK ..).trans (size_sem ..))⟩
  rw [r2 y hy (by simpa using hyo),
    hE0 y (by simp only [crCw, regs] at hy ⊢; omega) (by simp only [cTmp, regs] at hy ⊢; omega), hfr0 y hy]

/-! ## 4. Generic FS Chain Scan (`chainLeaf4`, `chainPure4`) & Challenge/Scalar Fill (`fillIRLeaf4`, `fillIRPure4`) -/

def tabEnt4 (msg : ℕ → ℕ × ℕ) (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msg p).2), toWord (5 + (msg p).1 / 8), 0, 0]

def tab4 (msg : ℕ → ℕ × ℕ) (nCh : ℕ) : List Word :=
  (List.range (nCh + 1)).flatMap (tabEnt4 msg)

def chainLeaf4 : XIR := chainIR pLLeaf4 nChLeaf4 (tab4 msgLeaf4 nChLeaf4) sd6
def chainPure4 : XIR := chainIR pLPure4 nChPure4 (tab4 msgPure4 nChPure4) sd6

private theorem tabEnt4_length (msg : ℕ → ℕ × ℕ) (p : ℕ) : (tabEnt4 msg p).length = 4 := by
  unfold tabEnt4; split <;> rfl

private theorem tab4_length (msg : ℕ → ℕ × ℕ) (nCh : ℕ) : (tab4 msg nCh).length = 4 * (nCh + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap (tabEnt4 msg)).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [tabEnt4_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; ring
  exact h _

private theorem tab4_getD (msg : ℕ → ℕ × ℕ) (nCh : ℕ) {p k : ℕ} (hp : p ≤ nCh) (hk : k < 4) :
    (tab4 msg nCh).getD (4 * p + k) 0 = (tabEnt4 msg p).getD k 0 :=
  getD_flatMap4 (tabEnt4 msg) (tabEnt4_length msg) _ p k (by omega) hk

theorem chain4_sem_gen {pz pL nCh : ℕ} {msgs : List (ℕ × ℕ)} {msg : ℕ → ℕ × ℕ}
    {fsQ : Proof → ℕ → Digest → ByteArray}
    (hpL : pL = posL pz) (hnCh : nCh = msgs.length + 1) (hnLe : nCh ≤ 1024) (hpz : pz < 2 ^ 32)
    (hmsg : ∀ p, msg p = msgs.getD (p - 1) (0, 0))
    (hfsQ : ∀ π p a, fsQ π p a = if p = 0 then Lvm.FS.toQ V.q06
      else Lvm.digestBytes a ++ π.extract (msg p).1 ((msg p).1 + (msg p).2))
    (hok : msgs.all (msgOk4 pz) = true)
    (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    let s' := semXIR (extractorInput c π L).toArray (chainIR pL nCh (tab4 msg nCh) sd6) s
    (∀ p < nCh, ∀ d, fmAns (fsQ π) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < chB ∨ chEnd ≤ x) → rd s'.M x = rd s.M x := by
  have hmsgOk : ∀ {p}, 0 < p → p < nCh →
      (msg p).1 % 8 = 0 ∧ (msg p).2 % 8 = 0 ∧ (msg p).1 + (msg p).2 ≤ pz ∧ 32 + (msg p).2 ≤ queryCap := by
    intro p hp0 hpN
    have hl : p - 1 < msgs.length := by omega
    have h := List.all_eq_true.mp hok _ (List.getElem_mem hl)
    rw [hmsg p, List.getD_eq_getElem _ _ hl]
    simp only [msgOk4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hmsgCap : ∀ p, 32 + (msg p).2 ≤ queryCap := fun p => by
    rw [hmsg p]
    by_cases h : p - 1 < msgs.length
    · rw [List.getD_eq_getElem _ _ h]
      have h' := List.all_eq_true.mp hok _ (List.getElem_mem h)
      simp only [msgOk4, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.2
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  have hT : ∀ p d, 0 < p → stateIn (fsQ π p d) = some d := fun p d hp0 => by
    have hc := hmsgCap p
    have hd : (fsQ π p d).data.toList = d.toList ++ (π.extract (msg p).1 ((msg p).1 + (msg p).2)).data.toList := by
      rw [hfsQ, if_neg (by omega), ByteArray.data_append, Array.toList_append]; rfl
    have hz : (fsQ π p d).size = 32 + (π.extract (msg p).1 ((msg p).1 + (msg p).2)).size := by
      rw [hfsQ, if_neg (by omega), ByteArray.size_append, digestBytes_size]
    generalize msg p = m at hc hd hz
    have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by rw [ByteArray.size_extract]; omega
    generalize fsQ π p d = q at hd hz ⊢
    have hl : q.data.toList.length = q.size := Array.length_toList
    rw [stateIn, if_pos ⟨by omega, by omega⟩]
    refine congrArg some (Vector.ext fun i hi => ?_)
    rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
      List.getElem_append_left (by simp; omega), Vector.getElem_toList]
  have htabW : TabW (extractorInput c π L).toArray (fsQ π) nCh (tab4 msg nCh) := by
    refine ⟨tab4_length msg nCh, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
    · rw [tab4_getD msg nCh hpN (by norm_num), tabEnt4, if_neg (by omega)]
      show (toWord (5 + (msg p).1 / 8)).toNat < 2 ^ 62
      have : (msg p).1 ≤ pz := by
        by_cases hp : p < nCh
        · have := (hmsgOk hp0 hp).2.2.1; omega
        · rw [hmsg p, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      rw [toNat_toWord (by omega)]; omega
    · obtain ⟨ho, hl, hol, _⟩ := hmsgOk hp0 hpN'
      have e0 := tab4_getD msg nCh hpN (k := 0) (by norm_num)
      have e1 := tab4_getD msg nCh hpN (k := 1) (by norm_num)
      rw [Nat.add_zero] at e0
      rw [e0, e1, tabEnt4, if_neg (by omega)]
      have hz : (fsQ π p d).size = 32 + (msg p).2 := by
        rw [hfsQ, if_neg (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
      refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
      rw [hz] at hj
      have hdata : (fsQ π p d).data.toList = d.toList ++ (π.extract (msg p).1 ((msg p).1 + (msg p).2)).data.toList := by
        rw [hfsQ, if_neg (by omega), ByteArray.data_append, Array.toList_append]; rfl
      rw [hdata, packBytes_appendK _ _ (k := 4) (by simp)]
      show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD ((toWord (5 + (msg p).1 / 8)).toNat + (j - 4)) 0
      split_ifs with h4
      · rfl
      · generalize msg p = m at ho hl hol hj ⊢
        obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
        obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
        rw [ha] at hol ⊢; rw [hn] at hol hj ⊢
        rw [toNat_toWord (by omega), getD_toArray,
          show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
          tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0,
          extract_words π (by omega) (by omega)]
  have hwf := wf_chainIR pL nCh (tab4 msg nCh) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := pL) c π L (by rw [hpL]; exact hs_posL hs) hq ht (N := nCh)
    (by omega) htabW (by rw [hfsQ, if_pos rfl]; exact seedOK_sd6 _) (st₀ := zeroDL) (by rw [hfsQ, if_pos rfl]; rfl) s hM hsz
  have hhasOut_st : ∀ (a : ℕ) (ws : List Word), hasOut (storesIR a ws) = false := by
    intro a ws; induction ws generalizing a with
    | nil => rfl
    | cons w ws ih => simp [storesIR, hasOut, ih]
  refine ⟨fun p hpN a ha m hm => ?_, inv_sem _ hwf hM,
    sem_o _ _ s (by
      simp only [chainIR, cntIR, cntBody, readAt, wordIR, lenIR, qryIR, ansIR, lastIR, recIR,
        recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, hasOut, hhasOut_st, sd6,
        Bool.or_self, Bool.or_false, Bool.false_or]),
    size_sem .., hheap⟩
  have hsc := scanC_answers (N := nCh) (st₀ := zeroDL) hT nh hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nCh) (st₀ := zeroDL) (L := L) (T := fsQ π) hT nh).1
  have hpl : p < (scanC (fsQ π) nCh zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQ π) nCh zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans p hpl m hm, hg]

/-- Challenge copy table for `VInner4` (`7` L0 rounds + `5` L1 rounds = `48` words from `ansB`). -/
def fillChTab4 (l0Smp l1Smp : ℕ) : List (Bool × ℕ × ℕ) :=
  ((List.range 7).flatMap fun k =>
    [(true, ansB + 4 * (l0Smp + 2 * k), FDep4.ch 0 k),
     (true, ansB + 4 * (l0Smp + 2 * k) + 1, FDep4.ch 0 k + 1),
     (true, ansB + 4 * (l0Smp + 2 * k + 1), FDep4.ch 0 k + 2),
     (true, ansB + 4 * (l0Smp + 2 * k + 1) + 1, FDep4.ch 0 k + 3)]) ++
  ((List.range 5).flatMap fun k =>
    [(true, ansB + 4 * (l1Smp + 2 * k), FDep4.ch 1 k),
     (true, ansB + 4 * (l1Smp + 2 * k) + 1, FDep4.ch 1 k + 1),
     (true, ansB + 4 * (l1Smp + 2 * k + 1), FDep4.ch 1 k + 2),
     (true, ansB + 4 * (l1Smp + 2 * k + 1) + 1, FDep4.ch 1 k + 3)])

def fillIR4 (l0Smp l1Smp hiSrc sSrc : ℕ) : XIR :=
  .seq (cpsIR (fillChTab4 l0Smp l1Smp))
    (.seq (tcpMemIR hiSrc (FDep4.hi 0) 14) (tcpMemIR sSrc FDep4.s 1034))

def fillIRLeaf4 : XIR := fillIR4 745 799 6641 12146
def fillIRPure4 : XIR := fillIR4 405 459 2381 7940

/-- Full front for `Leaf4` (`b = 0`): `idxIR4` -> `chainLeaf4` -> `read4IR 0` -> `read4IR 1` -> `fillIRLeaf4`. -/
def frontIRLeaf4 : XIR :=
  .seq (idxIR4 bX4 pLLeaf4)
    (.seq chainLeaf4
      (.seq (read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768)
        (.seq (read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512) fillIRLeaf4)))

/-- Full front for `Pure4` (`b ∈ {1, 2}`): `idxIR4` -> `chainPure4` -> `read4IR 0` -> `read4IR 1` -> `fillIRPure4`. -/
def frontIRPure4 : XIR :=
  .seq (idxIR4 bX4 pLPure4)
    (.seq chainPure4
      (.seq (read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784)
        (.seq (read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512) fillIRPure4)))

theorem fillChTab4_facts (l0Smp l1Smp : ℕ) (hl0 : l0Smp < 1000) (hl1 : l1Smp < 1000) :
    (fillChTab4 l0Smp l1Smp).length = 48 ∧
    (∀ e ∈ fillChTab4 l0Smp l1Smp, e.1 = true ∧ chB ≤ e.2.1 ∧ e.2.1 < chEnd ∧
      33554432 ≤ e.2.2 ∧ e.2.2 < 33554688) ∧
    ((fillChTab4 l0Smp l1Smp).map fun e => e.2.2).Nodup := by
  refine ⟨by simp [fillChTab4], ?_, ?_⟩
  · intro e he
    simp only [fillChTab4, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by simp only [ansB, chB]; omega, by simp only [ansB, chEnd]; omega,
      by simp only [FDep4]; omega, by simp only [FDep4]; omega⟩
  · have hdsts : (fillChTab4 l0Smp l1Smp).map (fun e => e.2.2) =
        ((List.range 7).flatMap fun k => [FDep4.ch 0 k, FDep4.ch 0 k + 1, FDep4.ch 0 k + 2, FDep4.ch 0 k + 3]) ++
        ((List.range 5).flatMap fun k => [FDep4.ch 1 k, FDep4.ch 1 k + 1, FDep4.ch 1 k + 2, FDep4.ch 1 k + 3]) := by
      simp [fillChTab4, List.map_flatMap]
    rw [hdsts]; decide +kernel

theorem wf_frontIRLeaf4 : WF frontIRLeaf4 :=
  ⟨wf_idxIR4 .., wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)),
   wf_read4IR .., wf_read4IR .., wf_cpsIR _, wf_tcpMemIR .., wf_tcpMemIR ..⟩

theorem wf_frontIRPure4 : WF frontIRPure4 :=
  ⟨wf_idxIR4 .., wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)),
   wf_read4IR .., wf_read4IR .., wf_cpsIR _, wf_tcpMemIR .., wf_tcpMemIR ..⟩

private theorem tape_pL_le_div5 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ((extractorInput c π L).toArray.getD pL 0).toNat ≤ (extractorInput c π L).length / 5 := by
  have hlog : 5 * L.length ≤ (extractorInput c π L).length := by
    have := length_logEntries L
    rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
  have hlen : (extractorInput c π L).toArray.getD pL 0 = toWord L.length := by
    rw [← hs, getD_toArray, tape_eq, logWords]
    have hpre : 5 + (π.size + 7) / 8 = ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList).length := by
      simp [packBytes_length, Array.length_toList, ByteArray.size_data]; omega
    rw [hpre]
    exact getD_append_length _ _ _
  rw [hlen, toNat_toWord (by omega)]; omega

theorem safe_frontIRLeaf4 (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzLeaf4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length frontIRLeaf4 :=
  .seq (safe_idxIR4 (bX := bX4) (pL := pLLeaf4) (by decide) (tape_pL_le_div5 c π L (hs_posL hs) ht))
    (.seq (safe_chainIR c π L (hs_posL hs) hq ht nChLeaf4 (tab4 msgLeaf4 nChLeaf4)
        (by simp [sd6, NoLoopT]) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
      (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
        (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
          (.seq (safe_of_noLoopT (noLoopT_cpsIR _))
            (.seq (safe_of_noLoopT (noLoopT_tcpMemIR ..)) (safe_of_noLoopT (noLoopT_tcpMemIR ..)))))))

theorem safe_frontIRPure4 (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzPure4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length frontIRPure4 :=
  .seq (safe_idxIR4 (bX := bX4) (pL := pLPure4) (by decide) (tape_pL_le_div5 c π L (hs_posL hs) ht))
    (.seq (safe_chainIR c π L (hs_posL hs) hq ht nChPure4 (tab4 msgPure4 nChPure4)
        (by simp [sd6, NoLoopT]) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
      (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
        (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
          (.seq (safe_of_noLoopT (noLoopT_cpsIR _))
            (.seq (safe_of_noLoopT (noLoopT_tcpMemIR ..)) (safe_of_noLoopT (noLoopT_tcpMemIR ..)))))))

theorem outs_frontIRLeaf4 (t : ℕ) : outs frontIRLeaf4 t = 0 := by
  have hch : outs chainLeaf4 t = 0 := outs_chainIR _ _ t _ (by simp [sd6, outs])
  have hcp : outs (cpsIR (fillChTab4 745 799)) t = 0 := outs_of_hasOut_false _ t (hasOut_cpsIR _)
  simp only [frontIRLeaf4, fillIRLeaf4, fillIR4, outs, outs_idxIR4, hch, outs_read4IR, hcp, outs_tcpMemIR, add_zero]

theorem outs_frontIRPure4 (t : ℕ) : outs frontIRPure4 t = 0 := by
  have hch : outs chainPure4 t = 0 := outs_chainIR _ _ t _ (by simp [sd6, outs])
  have hcp : outs (cpsIR (fillChTab4 405 459)) t = 0 := outs_of_hasOut_false _ t (hasOut_cpsIR _)
  simp only [frontIRPure4, fillIRPure4, fillIR4, outs, outs_idxIR4, hch, outs_read4IR, hcp, outs_tcpMemIR, add_zero]

private theorem sizeFrontBudget {a b c d e f g : XIR} {m n budget : Nat}
    (hi : sizeIR a ≤ m) (hc : sizeIR b ≤ n) (hr : sizeIR c ≤ 1000)
    (hs : sizeIR d ≤ 1000) (hp : sizeIR e ≤ 600)
    (ht : sizeIR f ≤ 30) (hu : sizeIR g ≤ 30) (ok : m+n+2666 ≤ budget) :
    sizeIR (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))) ≤ budget := by
  simp only [sizeIR]
  omega

theorem sizeIR_frontIRLeaf4_le : sizeIR frontIRLeaf4 ≤ 40000 := by
  have hidx : sizeIR (idxIR4 bX4 pLLeaf4) ≤ 2500 := by
    show sizeIR (idxIR4 bX4 pLLeaf4) ≤ 2500; decide +kernel
  have hch : sizeIR chainLeaf4 ≤ 34000 := by
    rw [chainLeaf4, sizeIR_chainIR, tab4_length, chainOKLeaf4.2.1]
    have hs : sizeIR sd6 ≤ 11 := by simp [sd6, sizeIR, blkSteps]
    omega
  have hr0 := sizeIR_read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768
  have hr1 := sizeIR_read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512
  have hcp : sizeIR (cpsIR (fillChTab4 745 799)) ≤ 600 := by decide +kernel
  have ht1 := sizeIR_tcpMemIR 6641 (FDep4.hi 0) 14
  have ht2 := sizeIR_tcpMemIR 12146 FDep4.s 1034
  exact sizeFrontBudget hidx hch hr0 hr1 hcp ht1 ht2 (by decide)

theorem sizeIR_frontIRPure4_le : sizeIR frontIRPure4 ≤ 25000 := by
  have hidx : sizeIR (idxIR4 bX4 pLPure4) ≤ 1000 := by
    show sizeIR (idxIR4 bX4 pLPure4) ≤ 1000; decide +kernel
  have hch : sizeIR chainPure4 ≤ 20000 := by
    rw [chainPure4, sizeIR_chainIR, tab4_length, chainOKPure4.2.1]
    have hs : sizeIR sd6 ≤ 11 := by simp [sd6, sizeIR, blkSteps]
    omega
  have hr0 := sizeIR_read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784
  have hr1 := sizeIR_read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512
  have hcp : sizeIR (cpsIR (fillChTab4 405 459)) ≤ 600 := by decide +kernel
  have ht1 := sizeIR_tcpMemIR 2381 (FDep4.hi 0) 14
  have ht2 := sizeIR_tcpMemIR 7940 FDep4.s 1034
  exact sizeFrontBudget hidx hch hr0 hr1 hcp ht1 ht2 (by decide)

theorem cost_frontIRLeaf4_le (t : ℕ) : cost frontIRLeaf4 t ≤ 2 ^ 40 + 4000 * t := by
  have hidx := cost_idxIR4 (bX := bX4) (pL := pLLeaf4) t
  have hch : cost chainLeaf4 t ≤ 100000 + 250 * t := by
    unfold chainLeaf4
    rw [cost_chainIR, tab4_length, chainOKLeaf4.2.1]
    have hsd : cost sd6 t ≤ 20 := by simp [sd6, cost, blkSteps]
    omega
  have hr0 : cost (read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768) t ≤ 2 ^ 39 := by
    have h1 := cost_read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768 t (by norm_num) (by norm_num)
    have h2 := cost_cr4Pos bX4 pLLeaf4 (capW4Leaf 0) ((22 - 6) / 2) 768 (768 / 8) t (by norm_num) (by norm_num)
    have h3 : 2 ^ 22 * (cost (cr4Pos bX4 pLLeaf4 (capW4Leaf 0) ((22 - 6) / 2) 768 (768 / 8)) t + 3) ≤
        2 ^ 22 * (20000 + ((22 - 6) / 2) * 7000 + (768 / 8) * 30 + 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 3)
    have h4 : 20 + 2 ^ 22 * (20000 + ((22 - 6) / 2) * 7000 + (768 / 8) * 30 + 3) ≤ 2 ^ 39 := by norm_num
    exact h1.trans ((Nat.add_le_add_left h3 20).trans h4)
  have hr1 : cost (read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512) t ≤ 2 ^ 38 := by
    have h1 := cost_read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512 t (by norm_num) (by norm_num)
    have h2 := cost_cr4Pos bX4 pLLeaf4 (capW4Leaf 1) ((20 - 6) / 2) 512 (512 / 8) t (by norm_num) (by norm_num)
    have h3 : 2 ^ 20 * (cost (cr4Pos bX4 pLLeaf4 (capW4Leaf 1) ((20 - 6) / 2) 512 (512 / 8)) t + 3) ≤
        2 ^ 20 * (20000 + ((20 - 6) / 2) * 7000 + (512 / 8) * 30 + 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 3)
    have h4 : 20 + 2 ^ 20 * (20000 + ((20 - 6) / 2) * 7000 + (512 / 8) * 30 + 3) ≤ 2 ^ 38 := by norm_num
    exact h1.trans ((Nat.add_le_add_left h3 20).trans h4)
  have hcp : cost (cpsIR (fillChTab4 745 799)) t ≤ 2000 :=
    (cost_cpsIR t _).trans (by rw [(fillChTab4_facts 745 799 (by decide) (by decide)).1]; decide)
  have ht1 : cost (tcpMemIR 6641 (FDep4.hi 0) 14) t ≤ 1000 :=
    (cost_tcpMemIR _ _ _ t (by norm_num)).trans (by norm_num)
  have ht2 : cost (tcpMemIR 12146 FDep4.s 1034) t ≤ 20000 :=
    (cost_tcpMemIR _ _ _ t (by norm_num)).trans (by norm_num)
  simp only [frontIRLeaf4, fillIRLeaf4, fillIR4, cost]
  omega

theorem cost_frontIRPure4_le (t : ℕ) : cost frontIRPure4 t ≤ 2 ^ 40 + 4000 * t := by
  have hidx := cost_idxIR4 (bX := bX4) (pL := pLPure4) t
  have hch : cost chainPure4 t ≤ 100000 + 250 * t := by
    unfold chainPure4
    rw [cost_chainIR, tab4_length, chainOKPure4.2.1]
    have hsd : cost sd6 t ≤ 20 := by simp [sd6, cost, blkSteps]
    omega
  have hr0 : cost (read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784) t ≤ 2 ^ 39 := by
    have h1 := cost_read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784 t (by norm_num) (by norm_num)
    have h2 := cost_cr4Pos bX4 pLPure4 (capW4Pure 0) ((22 - 6) / 2) 784 (784 / 8) t (by norm_num) (by norm_num)
    have h3 : 2 ^ 22 * (cost (cr4Pos bX4 pLPure4 (capW4Pure 0) ((22 - 6) / 2) 784 (784 / 8)) t + 3) ≤
        2 ^ 22 * (20000 + ((22 - 6) / 2) * 7000 + (784 / 8) * 30 + 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 3)
    have h4 : 20 + 2 ^ 22 * (20000 + ((22 - 6) / 2) * 7000 + (784 / 8) * 30 + 3) ≤ 2 ^ 39 := by norm_num
    exact h1.trans ((Nat.add_le_add_left h3 20).trans h4)
  have hr1 : cost (read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512) t ≤ 2 ^ 38 := by
    have h1 := cost_read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512 t (by norm_num) (by norm_num)
    have h2 := cost_cr4Pos bX4 pLPure4 (capW4Pure 1) ((20 - 6) / 2) 512 (512 / 8) t (by norm_num) (by norm_num)
    have h3 : 2 ^ 20 * (cost (cr4Pos bX4 pLPure4 (capW4Pure 1) ((20 - 6) / 2) 512 (512 / 8)) t + 3) ≤
        2 ^ 20 * (20000 + ((20 - 6) / 2) * 7000 + (512 / 8) * 30 + 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 3)
    have h4 : 20 + 2 ^ 20 * (20000 + ((20 - 6) / 2) * 7000 + (512 / 8) * 30 + 3) ≤ 2 ^ 38 := by norm_num
    exact h1.trans ((Nat.add_le_add_left h3 20).trans h4)
  have hcp : cost (cpsIR (fillChTab4 405 459)) t ≤ 2000 :=
    (cost_cpsIR t _).trans (by rw [(fillChTab4_facts 405 459 (by decide) (by decide)).1]; decide)
  have ht1 : cost (tcpMemIR 2381 (FDep4.hi 0) 14) t ≤ 1000 :=
    (cost_tcpMemIR _ _ _ t (by norm_num)).trans (by norm_num)
  have ht2 : cost (tcpMemIR 7940 FDep4.s 1034) t ≤ 20000 :=
    (cost_tcpMemIR _ _ _ t (by norm_num)).trans (by norm_num)
  simp only [frontIRPure4, fillIRPure4, fillIR4, cost]
  omega

/-! ## 5. Front Semantics Bridging `WalkHist4` + `open4_seg` to `FDep4` & `wB4` -/

private theorem eOfBytes_rdE2 {c : Digest} {π : Proof} {L : Log} {off : ℕ}
    (hoff8 : off % 8 = 0) (hoffEnd : off + 16 ≤ π.size) :
    e2OfE (eOfBytes (((Lvm.Replay.bl π).drop off).take 16)) =
      ⟨wK ((extractorInput c π L).toArray.getD (5 + off / 8) 0),
       wK ((extractorInput c π L).toArray.getD (5 + off / 8 + 1) 0)⟩ := by
  obtain ⟨a, ha⟩ : ∃ a, off = 8 * a := ⟨off / 8, by omega⟩
  have h0 := extract_words π (a := a) (n := 2) (by omega) (j := 0) (by decide)
  have h1 := extract_words π (a := a) (n := 2) (by omega) (j := 1) (by decide)
  have hdrop : ((Lvm.Replay.bl π).drop off).take 16 = (π.extract (8 * a) (8 * a + 8 * 2)).data.toList := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_drop_take, ha]
    simp [Lvm.Replay.bl]
  rw [hdrop, getD_toArray, getD_toArray, ha, show 8 * a / 8 = a by omega,
    tape_getD_proof c π L (by omega), show 5 + a + 1 = 5 + (a + 1) by omega,
    tape_getD_proof c π L (by omega)]
  have hsz : (π.extract (8 * a) (8 * a + 8 * 2)).data.toList.length = 16 := by
    rw [Array.length_toList, ByteArray.size_data, ByteArray.size_extract]; omega
  have hlen : (packBytes (π.extract (8 * a) (8 * a + 8 * 2)).data.toList).length = 2 := by
    rw [packBytes_length, hsz]
  have hlo : (packBytes π.data.toList)[a]'(by rw [packBytes_length, Array.length_toList, ByteArray.size_data]; omega) =
      (packBytes (π.extract (8 * a) (8 * a + 8 * 2)).data.toList).getD 0 0 := by
    rw [← List.getD_eq_getElem _ 0]
    exact (by simpa [Nat.add_zero] using h0.symm)
  have hhi : (packBytes π.data.toList)[a + 1]'(by rw [packBytes_length, Array.length_toList, ByteArray.size_data]; omega) =
      (packBytes (π.extract (8 * a) (8 * a + 8 * 2)).data.toList).getD 1 0 := by
    rw [← List.getD_eq_getElem _ 0]
    exact h1.symm
  rw [hlo, hhi, wK_packBytes_getD _ (by omega), wK_packBytes_getD _ (by omega)]
  unfold e2OfE eOfBytes
  simp only [Nat.mul_zero, Nat.mul_one, List.drop_zero]
  rfl

private theorem chalOf_rdE2 (d : Digest) :
    e2OfE (Lvm.FS.chalOf d) =
      ⟨wK ((packBytes d.toList).getD 0 0), wK ((packBytes d.toList).getD 1 0)⟩ := by
  have hlen : (packBytes d.toList).length = 4 := packBytes_digest_length d
  rw [wK_packBytes_getD _ (by omega), wK_packBytes_getD _ (by omega)]
  unfold e2OfE Lvm.FS.chalOf eOfBytes
  simp only [Nat.mul_zero, Nat.mul_one, List.drop_zero]
  rfl

private def checkSlice4 (f : ℕ → Src4 → Bool) : ℕ → List Src4 → Bool
  | _, [] => true
  | j, x :: r => f j x && checkSlice4 f (j + 1) r

private theorem checkSlice4_spec (f : ℕ → Src4 → Bool) :
    ∀ (base : ℕ) (xs : List Src4), checkSlice4 f base xs = true →
      ∀ k (hk : k < xs.length), f (base + k) xs[k] = true
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, _ :: _, h, 0, _ => by
      simp only [checkSlice4, Bool.and_eq_true] at h
      simpa using h.1
  | base, _ :: r, h, k + 1, hk => by
      simp only [checkSlice4, Bool.and_eq_true] at h
      have ih := checkSlice4_spec f (base + 1) r h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private def whirPred4 (l0Smp l1Smp hiOff sOff idx : ℕ) (s : Src4) : Bool :=
  if idx < 49 then
    if idx % 7 == 5 then s == .smp (l0Smp + 2 * (idx / 7))
    else if idx % 7 == 6 then s == .smp (l0Smp + 2 * (idx / 7) + 1)
    else true
  else if idx < 56 then
    s == .rd (hiOff + 16 * (idx - 49)) 16
  else if 98 ≤ idx && idx < 133 then
    if (idx - 98) % 7 == 5 then s == .smp (l1Smp + 2 * ((idx - 98) / 7))
    else if (idx - 98) % 7 == 6 then s == .smp (l1Smp + 2 * ((idx - 98) / 7) + 1)
    else true
  else if 133 ≤ idx && idx < 650 then
    s == .rd (sOff + 16 * (idx - 133)) 16
  else true

private theorem srcs_whir_of_check {xs : List Src4} {N0 l0Smp l1Smp hiOff sOff : ℕ}
    (hlen : 650 ≤ (xs.drop N0).length)
    (hchk : checkSlice4 (whirPred4 l0Smp l1Smp hiOff sOff) 0 (xs.drop N0) = true) :
    ((List.range 7).all fun k =>
      xs[N0 + 7 * k + 5]? == some (.smp (l0Smp + 2 * k)) &&
      xs[N0 + 7 * k + 6]? == some (.smp (l0Smp + 2 * k + 1))) &&
    ((List.range 7).all fun k =>
      xs[N0 + 49 + k]? == some (.rd (hiOff + 16 * k) 16)) &&
    ((List.range 5).all fun k =>
      xs[N0 + 98 + 7 * k + 5]? == some (.smp (l1Smp + 2 * k)) &&
      xs[N0 + 98 + 7 * k + 6]? == some (.smp (l1Smp + 2 * k + 1))) &&
    ((List.range 517).all fun k =>
      xs[N0 + 98 + 35 + k]? == some (.rd (sOff + 16 * k) 16)) = true := by
  have hat : ∀ j (hj : j < 650),
      ∃ s, xs[N0 + j]? = some s ∧ whirPred4 l0Smp l1Smp hiOff sOff j s = true := by
    intro j hj
    have hj' : j < (xs.drop N0).length := lt_of_lt_of_le hj hlen
    refine ⟨(xs.drop N0)[j]'hj', ?_, ?_⟩
    · rw [← List.getElem?_drop, List.getElem?_eq_getElem hj']
    · simpa using checkSlice4_spec (whirPred4 l0Smp l1Smp hiOff sOff) 0 (xs.drop N0) hchk j hj'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩, fun k hk => ?_⟩
  · constructor
    · obtain ⟨s, hs, hp⟩ := hat (7 * k + 5) (by omega)
      rw [show N0 + 7 * k + 5 = N0 + (7 * k + 5) by omega, hs]
      have hd : (7 * k + 5) / 7 = k := by omega
      have hm : (7 * k + 5) % 7 = 5 := by omega
      simp only [whirPred4, show 7 * k + 5 < 49 by omega, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (7 * k + 6) (by omega)
      rw [show N0 + 7 * k + 6 = N0 + (7 * k + 6) by omega, hs]
      have hd : (7 * k + 6) / 7 = k := by omega
      have hm : (7 * k + 6) % 7 = 6 := by omega
      simp only [whirPred4, show 7 * k + 6 < 49 by omega, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (49 + k) (by omega)
    rw [show N0 + 49 + k = N0 + (49 + k) by omega, hs]
    simp only [whirPred4, show ¬ (49 + k < 49) by omega, show 49 + k < 56 by omega,
      ↓reduceIte, show 49 + k - 49 = k by omega, beq_iff_eq] at hp
    rw [hp]
  · constructor
    · obtain ⟨s, hs, hp⟩ := hat (98 + 7 * k + 5) (by omega)
      rw [show N0 + 98 + 7 * k + 5 = N0 + (98 + 7 * k + 5) by omega, hs]
      have hd : (98 + 7 * k + 5 - 98) / 7 = k := by omega
      have hm : (98 + 7 * k + 5 - 98) % 7 = 5 := by omega
      simp only [whirPred4, show ¬ (98 + 7 * k + 5 < 49) by omega, show ¬ (98 + 7 * k + 5 < 56) by omega,
        show 98 ≤ 98 + 7 * k + 5 by omega, show 98 + 7 * k + 5 < 133 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (98 + 7 * k + 6) (by omega)
      rw [show N0 + 98 + 7 * k + 6 = N0 + (98 + 7 * k + 6) by omega, hs]
      have hd : (98 + 7 * k + 6 - 98) / 7 = k := by omega
      have hm : (98 + 7 * k + 6 - 98) % 7 = 6 := by omega
      simp only [whirPred4, show ¬ (98 + 7 * k + 6 < 49) by omega, show ¬ (98 + 7 * k + 6 < 56) by omega,
        show 98 ≤ 98 + 7 * k + 6 by omega, show 98 + 7 * k + 6 < 133 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (133 + k) (by omega)
    rw [show N0 + 98 + 35 + k = N0 + (133 + k) by omega, hs]
    simp only [whirPred4, show ¬ (133 + k < 49) by omega, show ¬ (133 + k < 56) by omega,
      show ¬ (133 + k < 133) by omega, show 133 ≤ 133 + k by omega, show 133 + k < 650 by omega,
      decide_true, decide_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      show 133 + k - 133 = k by omega, beq_iff_eq] at hp
    rw [hp]

private theorem srcsLeaf4_whir_ok :
    ((List.range 7).all fun k =>
      srcsLeaf4[N0Leaf4 + 7 * k + 5]? == some (.smp (745 + 2 * k)) &&
      srcsLeaf4[N0Leaf4 + 7 * k + 6]? == some (.smp (745 + 2 * k + 1))) &&
    ((List.range 7).all fun k =>
      srcsLeaf4[N0Leaf4 + 49 + k]? == some (.rd (53088 + 16 * k) 16)) &&
    ((List.range 5).all fun k =>
      srcsLeaf4[N0Leaf4 + 98 + 7 * k + 5]? == some (.smp (799 + 2 * k)) &&
      srcsLeaf4[N0Leaf4 + 98 + 7 * k + 6]? == some (.smp (799 + 2 * k + 1))) &&
    ((List.range 517).all fun k =>
      srcsLeaf4[N0Leaf4 + 98 + 35 + k]? == some (.rd (97128 + 16 * k) 16)) = true :=
  srcs_whir_of_check (by decide +kernel) (by decide +kernel)

private theorem srcsPure4_whir_ok :
    ((List.range 7).all fun k =>
      srcsPure4[N0Pure4 + 7 * k + 5]? == some (.smp (405 + 2 * k)) &&
      srcsPure4[N0Pure4 + 7 * k + 6]? == some (.smp (405 + 2 * k + 1))) &&
    ((List.range 7).all fun k =>
      srcsPure4[N0Pure4 + 49 + k]? == some (.rd (19008 + 16 * k) 16)) &&
    ((List.range 5).all fun k =>
      srcsPure4[N0Pure4 + 98 + 7 * k + 5]? == some (.smp (459 + 2 * k)) &&
      srcsPure4[N0Pure4 + 98 + 7 * k + 6]? == some (.smp (459 + 2 * k + 1))) &&
    ((List.range 517).all fun k =>
      srcsPure4[N0Pure4 + 98 + 35 + k]? == some (.rd (63480 + 16 * k) 16)) = true :=
  srcs_whir_of_check (by decide +kernel) (by decide +kernel)

private theorem chain4_sem_exists {pz pL nCh n' : ℕ} (same : nCh = n') {msgs : List (ℕ × ℕ)} {msg : ℕ → ℕ × ℕ}
    {fsQ : Proof → ℕ → Digest → ByteArray}
    (hpL : pL = posL pz) (hnCh : nCh = msgs.length + 1) (hnLe : nCh ≤ 1024) (hpz : pz < 2 ^ 32)
    (hmsg : ∀ p, msg p = msgs.getD (p - 1) (0, 0))
    (hfsQ : ∀ π p a, fsQ π p a = if p = 0 then Lvm.FS.toQ V.q06
      else Lvm.digestBytes a ++ π.extract (msg p).1 ((msg p).1 + (msg p).2))
    (hok : msgs.all (msgOk4 pz) = true)
    (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    ∃ s' : St, semXIR (extractorInput c π L).toArray (chainIR pL nCh (tab4 msg nCh) sd6) s = s' ∧
    (∀ p < n', ∀ d, fmAns (fsQ π) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < chB ∨ chEnd ≤ x) → rd s'.M x = rd s.M x := by
  subst n'
  exact ⟨_, rfl, chain4_sem_gen hpL hnCh hnLe hpz hmsg hfsQ hok c π L hs hq ht nh s hM hsz⟩


private theorem wrap_chain {I : Array Word} {a b c d e f g : XIR} {s₀ s2 : St}
    (eq : semXIR I b (semXIR I a s₀) = s2) :
    semXIR I (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))) s₀ =
      semXIR I g (semXIR I f (semXIR I e (semXIR I d (semXIR I c s2)))) := by
  simp only [semXIR_seq, eq]

/-- **Full front semantics for `Leaf4` (`b = 0`)**: populates `wB4 0` (`96` words/pos), `wB4 1`
(`64` words/pos), and all WHIR fold challenges, `hi`, and `s` in `FDep4`! -/
theorem frontIRLeaf4_sem {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = pzLeaf4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 fsQLeaf4 π L) srcsLeaf4 h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 57]? = some (.commit 20 64 w1))
    (hrs0 : ∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 5, ∃ c c' : E, h[N₀ + 98 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 98 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 517, ∃ x : E, h[N₀ + 98 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : bX4 + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray frontIRLeaf4 s₀
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 96, rdK sf.M (wB4 0 + 96 * p + t) = (word4Of L (π.extract 824 2872) 22 768 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 53200 55248) 20 512 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  have hN0 : N₀ = N0Leaf4 := n0_eq4_leaf hfor hcap1
  subst hN0
  set I := (extractorInput c π L).toArray
  have hDom : RdDom pLLeaf4 c π L := ⟨hs_posL hs, hq, ht⟩
  -- 1. `idxIR4`
  obtain ⟨hSrt, hCov, hAll⟩ := idxIR4_sorted (bX := bX4) (pL := pLLeaf4)
    (by decide) (by decide) (by decide) c π L (hs_posL hs) hq ht s₀ hM₀ hsz₀
  set s1 := semXIR I (idxIR4 bX4 pLLeaf4) s₀
  let Xi : ℕ → Word := fun a => rd s1.M (bX4 + a)
  have hSorted : Sorted4 pLLeaf4 I L Xi := ⟨hSrt, hCov, hAll⟩
  have hXs1 : ∀ a < L.length, rd s1.M (bX4 + a) = Xi a := fun _ _ => rfl
  have hM1 : Inv s1.M := inv_sem I (wf_idxIR4 ..) hM₀
  have hO1 : s1.o = #[] := (sem_o I _ s₀ (by
    simp [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, readAt, hasOut])).trans hO₀
  have hS1 : s1.M.size = s₀.M.size := size_sem ..
  -- 2. `chainLeaf4`
  obtain ⟨s2, hs2, hcAns, hM2, hO2, hS2, hfr2⟩ := chain4_sem_exists (msgs := msgsLeaf4) (fsQ := fsQLeaf4) (nCh := nChLeaf4) (msg := msgLeaf4) chainOKLeaf4.2.1 pLLeaf4_eq rfl
    (by rw [chainOKLeaf4.2.1]; decide)
    chainOKLeaf4.2.2 (fun _ => rfl) (fun _ _ _ => rfl) chainOKLeaf4.1 c π L hs hq ht nh s1 hM1
    (by rw [hS1]; simp only [chEnd, bX4] at hsz₀ ⊢; omega)
  have hXs2 : ∀ a < L.length, rd s2.M (bX4 + a) = Xi a := fun a ha =>
    (hfr2 _ (by simp only [bX4, regs]; omega) (Or.inr (by simp only [chEnd, bX4]; omega))).trans (hXs1 a ha)
  -- 3. `read4IR 0`
  obtain ⟨hr0, hM3, hO3, hS3, hfr3⟩ := read4IR_sem (bX := bX4) (pL := pLLeaf4) (capW := capW4Leaf 0)
    (wB := wB4 0) (co := 824) (ht := 22) (lb := 768)
    (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s2 hM2 (by rw [hS2, hS1]; omega) hXs2
  set s3 := semXIR I (read4IR bX4 pLLeaf4 (capW4Leaf 0) (wB4 0) 22 768) s2
  have hXs3 : ∀ a < L.length, rd s3.M (bX4 + a) = Xi a := fun a ha =>
    (hfr3 _ (by simp only [bX4, regs]; omega) (Or.inr (by simp only [wB4, bX4]; omega))).trans (hXs2 a ha)
  -- 4. `read4IR 1`
  obtain ⟨hr1, hM4, hO4, hS4, hfr4⟩ := read4IR_sem (bX := bX4) (pL := pLLeaf4) (capW := capW4Leaf 1)
    (wB := wB4 1) (co := 53200) (ht := 20) (lb := 512)
    (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s3 hM3 (by rw [hS3, hS2, hS1]; omega) hXs3
  set s4 := semXIR I (read4IR bX4 pLLeaf4 (capW4Leaf 1) (wB4 1) 20 512) s3
  -- 5. `fillIRLeaf4`: `cpsIR`, `tcpMemIR` hi, `tcpMemIR` s
  obtain ⟨_, hftRange, hftNodup⟩ := fillChTab4_facts 745 799 (by decide) (by decide)
  obtain ⟨fc1, fc2, hM5, hO5, hS5⟩ := cpsIR_sem I 33554432 67108864 (fillChTab4 745 799) s4 hM4
    (by rw [hS4, hS3, hS2, hS1]; simp only [bX4] at hsz₀ ⊢; omega)
    (by decide +kernel)
    hftNodup
  set s5 := semXIR I (cpsIR (fillChTab4 745 799)) s4
  obtain ⟨th1, th2, hM6, hO6, hS6⟩ := tcpMemIR_sem I 6641 (FDep4.hi 0) 14 s5 hM5
    (by decide) (by decide) (by decide) (by rw [hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, bX4] at hsz₀ ⊢; omega)
  set s6 := semXIR I (tcpMemIR 6641 (FDep4.hi 0) 14) s5
  obtain ⟨ts1, ts2, hM7, hO7, hS7⟩ := tcpMemIR_sem I 12146 FDep4.s 1034 s6 hM6
    (by decide) (by decide) (by decide) (by rw [hS6, hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, bX4] at hsz₀ ⊢; omega)
  set s7 := semXIR I (tcpMemIR 12146 FDep4.s 1034) s6
  have hsfEq : semXIR I frontIRLeaf4 s₀ = s7 := by
    exact wrap_chain (a := idxIR4 bX4 pLLeaf4) (s₀ := s₀) hs2
  rw [hsfEq]
  have hnotIn : ∀ y, (y < 33554432 ∨ 33554688 ≤ y) → y ∉ (fillChTab4 745 799).map fun e => e.2.2 := by
    intro y hy hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, _, h4, h5⟩ := hftRange e he; omega
  have hfrCh : ∀ y, regs ≤ y → y < chEnd → rd s4.M y = rd s2.M y := fun y hy hyc => by
    rw [hfr4 y hy (Or.inl (by simp only [chEnd, wB4] at hyc ⊢; omega)),
        hfr3 y hy (Or.inl (by simp only [chEnd, wB4] at hyc ⊢; omega))]
  have hwh := srcsLeaf4_whir_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hwh
  have hforAt : ∀ (j : ℕ) s e, srcsLeaf4[j]? = some s → h[j]? = some e → EvSrc4 fsQLeaf4 π L s e := by
    intro j s e hsj hej
    have hgen : ∀ {xs : List Src4} {ys : List Ev} (hf : List.Forall₂ (EvSrc4 fsQLeaf4 π L) xs ys)
        (k : ℕ) (a : Src4) (b : Ev), xs[k]? = some a → ys[k]? = some b → EvSrc4 fsQLeaf4 π L a b := by
      intro xs ys hf; induction hf with
      | nil => intro k _ _ ha; simp at ha
      | cons hr _ ih =>
        intro k a b ha hb
        cases k with
        | zero => simp at ha hb; rwa [← ha, ← hb]
        | succ k => exact ih k a b ha hb
    exact hgen hfor j s e hsj hej
  refine ⟨hM7, hO7.trans (hO6.trans (hO5.trans (hO4.trans (hO3.trans (hO2.trans hO1))))),
    hS7.trans (hS6.trans (hS5.trans (hS4.trans (hS3.trans (hS2.trans hS1))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp t ht'
    have haddr : wB4 0 + 96 * p + t ≥ 134217728 := by simp only [wB4]; omega
    have hlt5 : wB4 0 + 96 * p + t < wB4 1 := by simp only [wB4]; omega
    rw [rdK, ts2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      th2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      fc2 _ (by simp only [regs]; omega) (hnotIn _ (Or.inr (by omega))),
      hfr4 _ (by simp only [regs]; omega) (Or.inl hlt5)]
    exact hr0 p hp t ht'
  · intro p hp t ht'
    have haddr : wB4 1 + 64 * p + t ≥ 553648128 := by simp only [wB4]; omega
    rw [rdK, ts2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      th2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      fc2 _ (by simp only [regs]; omega) (hnotIn _ (Or.inr (by omega)))]
    exact hr1 p hp t ht'
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs0 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (745 + 2 * k), FDep4.ch 0 k),
        (true, ansB + 4 * (745 + 2 * k) + 1, FDep4.ch 0 k + 1),
        (true, ansB + 4 * (745 + 2 * k + 1), FDep4.ch 0 k + 2),
        (true, ansB + 4 * (745 + 2 * k + 1) + 1, FDep4.ch 0 k + 3)] → j ∈ fillChTab4 745 799 := by
      intro j hj; simp only [fillChTab4, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ fillChTab4 745 799 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (745 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (745 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (745 + 2 * k) = ansB + 4 * (745 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 by omega,
        hcell (ansB + 4 * (745 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (745 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (745 + 2 * k + 1) = ansB + 4 * (745 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hhi0 k hk
    have hrx := hforAt _ _ _ (hwh.1.1.2 k hk) hex
    rw [hxv, hrx, eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold pzLeaf4; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK,
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      th1 (2 * k) (by omega), show FDep4.hi 0 + 2 * k + 1 = FDep4.hi 0 + (2 * k + 1) by omega,
      th1 (2 * k + 1) (by omega)]
    have e0 : 6641 + 2 * k = 5 + (53088 + 16 * k) / 8 := by omega
    have e1 : 6641 + (2 * k + 1) = 5 + (53088 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs1 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.2 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.2 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (799 + 2 * k), FDep4.ch 1 k),
        (true, ansB + 4 * (799 + 2 * k) + 1, FDep4.ch 1 k + 1),
        (true, ansB + 4 * (799 + 2 * k + 1), FDep4.ch 1 k + 2),
        (true, ansB + 4 * (799 + 2 * k + 1) + 1, FDep4.ch 1 k + 3)] → j ∈ fillChTab4 745 799 := by
      intro j hj; simp only [fillChTab4, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ fillChTab4 745 799 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (799 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (799 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (799 + 2 * k) = ansB + 4 * (799 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 by omega,
        hcell (ansB + 4 * (799 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (799 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (799 + 2 * k + 1) = ansB + 4 * (799 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hsc1 k hk
    have hrx := hforAt _ _ _ (hwh.2 k hk) hex
    rw [hxv, hrx, eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold pzLeaf4; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK, ts1 (2 * k) (by omega),
      show FDep4.s + 2 * k + 1 = FDep4.s + (2 * k + 1) by omega, ts1 (2 * k + 1) (by omega)]
    have e0 : 12146 + 2 * k = 5 + (97128 + 16 * k) / 8 := by omega
    have e1 : 12146 + (2 * k + 1) = 5 + (97128 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]

/-- **Full front semantics for `Pure4` (`b ∈ {1, 2}`)**: populates `wB4 0` (`98` words/pos), `wB4 1`
(`64` words/pos), and all WHIR fold challenges, `hi`, and `s` in `FDep4`! -/
theorem frontIRPure4_sem {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = pzPure4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 fsQPure4 π L) srcsPure4 h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 57]? = some (.commit 20 64 w1))
    (hrs0 : ∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 5, ∃ c c' : E, h[N₀ + 98 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 98 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 517, ∃ x : E, h[N₀ + 98 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : bX4 + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray frontIRPure4 s₀
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 98, rdK sf.M (wB4 0 + 98 * p + t) = (word4Of L (π.extract 840 2888) 22 784 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 19120 21168) 20 512 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  have hN0 : N₀ = N0Pure4 := n0_eq4_pure hfor hcap1
  subst hN0
  set I := (extractorInput c π L).toArray
  have hDom : RdDom pLPure4 c π L := ⟨hs_posL hs, hq, ht⟩
  obtain ⟨hSrt, hCov, hAll⟩ := idxIR4_sorted (bX := bX4) (pL := pLPure4)
    (by decide) (by decide) (by decide) c π L (hs_posL hs) hq ht s₀ hM₀ hsz₀
  set s1 := semXIR I (idxIR4 bX4 pLPure4) s₀
  let Xi : ℕ → Word := fun a => rd s1.M (bX4 + a)
  have hSorted : Sorted4 pLPure4 I L Xi := ⟨hSrt, hCov, hAll⟩
  have hXs1 : ∀ a < L.length, rd s1.M (bX4 + a) = Xi a := fun _ _ => rfl
  have hM1 : Inv s1.M := inv_sem I (wf_idxIR4 ..) hM₀
  have hO1 : s1.o = #[] := (sem_o I _ s₀ (by
    simp [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, readAt, hasOut])).trans hO₀
  have hS1 : s1.M.size = s₀.M.size := size_sem ..
  obtain ⟨s2, hs2, hcAns, hM2, hO2, hS2, hfr2⟩ := chain4_sem_exists (msgs := msgsPure4) (fsQ := fsQPure4) (nCh := nChPure4) (msg := msgPure4) chainOKPure4.2.1 pLPure4_eq rfl
    (by rw [chainOKPure4.2.1]; decide)
    chainOKPure4.2.2 (fun _ => rfl) (fun _ _ _ => rfl) chainOKPure4.1 c π L hs hq ht nh s1 hM1
    (by rw [hS1]; simp only [chEnd, bX4] at hsz₀ ⊢; omega)
  have hXs2 : ∀ a < L.length, rd s2.M (bX4 + a) = Xi a := fun a ha =>
    (hfr2 _ (by simp only [bX4, regs]; omega) (Or.inr (by simp only [chEnd, bX4]; omega))).trans (hXs1 a ha)
  obtain ⟨hr0, hM3, hO3, hS3, hfr3⟩ := read4IR_sem (bX := bX4) (pL := pLPure4) (capW := capW4Pure 0)
    (wB := wB4 0) (co := 840) (ht := 22) (lb := 784)
    (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s2 hM2 (by rw [hS2, hS1]; omega) hXs2
  set s3 := semXIR I (read4IR bX4 pLPure4 (capW4Pure 0) (wB4 0) 22 784) s2
  have hXs3 : ∀ a < L.length, rd s3.M (bX4 + a) = Xi a := fun a ha =>
    (hfr3 _ (by simp only [bX4, regs]; omega) (Or.inr (by simp only [wB4, bX4]; omega))).trans (hXs2 a ha)
  obtain ⟨hr1, hM4, hO4, hS4, hfr4⟩ := read4IR_sem (bX := bX4) (pL := pLPure4) (capW := capW4Pure 1)
    (wB := wB4 1) (co := 19120) (ht := 20) (lb := 512)
    (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s3 hM3 (by rw [hS3, hS2, hS1]; omega) hXs3
  set s4 := semXIR I (read4IR bX4 pLPure4 (capW4Pure 1) (wB4 1) 20 512) s3
  obtain ⟨_, hftRange, hftNodup⟩ := fillChTab4_facts 405 459 (by decide) (by decide)
  obtain ⟨fc1, fc2, hM5, hO5, hS5⟩ := cpsIR_sem I 33554432 67108864 (fillChTab4 405 459) s4 hM4
    (by rw [hS4, hS3, hS2, hS1]; simp only [bX4] at hsz₀ ⊢; omega)
    (by decide +kernel)
    hftNodup
  set s5 := semXIR I (cpsIR (fillChTab4 405 459)) s4
  obtain ⟨th1, th2, hM6, hO6, hS6⟩ := tcpMemIR_sem I 2381 (FDep4.hi 0) 14 s5 hM5
    (by decide) (by decide) (by decide) (by rw [hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, bX4] at hsz₀ ⊢; omega)
  set s6 := semXIR I (tcpMemIR 2381 (FDep4.hi 0) 14) s5
  obtain ⟨ts1, ts2, hM7, hO7, hS7⟩ := tcpMemIR_sem I 7940 FDep4.s 1034 s6 hM6
    (by decide) (by decide) (by decide) (by rw [hS6, hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, bX4] at hsz₀ ⊢; omega)
  set s7 := semXIR I (tcpMemIR 7940 FDep4.s 1034) s6
  have hsfEq : semXIR I frontIRPure4 s₀ = s7 := by
    exact wrap_chain (a := idxIR4 bX4 pLPure4) (s₀ := s₀) hs2
  rw [hsfEq]
  have hnotIn : ∀ y, (y < 33554432 ∨ 33554688 ≤ y) → y ∉ (fillChTab4 405 459).map fun e => e.2.2 := by
    intro y hy hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, _, h4, h5⟩ := hftRange e he; omega
  have hfrCh : ∀ y, regs ≤ y → y < chEnd → rd s4.M y = rd s2.M y := fun y hy hyc => by
    rw [hfr4 y hy (Or.inl (by simp only [chEnd, wB4] at hyc ⊢; omega)),
        hfr3 y hy (Or.inl (by simp only [chEnd, wB4] at hyc ⊢; omega))]
  have hwh := srcsPure4_whir_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hwh
  have hforAt : ∀ (j : ℕ) s e, srcsPure4[j]? = some s → h[j]? = some e → EvSrc4 fsQPure4 π L s e := by
    intro j s e hsj hej
    have hgen : ∀ {xs : List Src4} {ys : List Ev} (hf : List.Forall₂ (EvSrc4 fsQPure4 π L) xs ys)
        (k : ℕ) (a : Src4) (b : Ev), xs[k]? = some a → ys[k]? = some b → EvSrc4 fsQPure4 π L a b := by
      intro xs ys hf; induction hf with
      | nil => intro k _ _ ha; simp at ha
      | cons hr _ ih =>
        intro k a b ha hb
        cases k with
        | zero => simp at ha hb; rwa [← ha, ← hb]
        | succ k => exact ih k a b ha hb
    exact hgen hfor j s e hsj hej
  refine ⟨hM7, hO7.trans (hO6.trans (hO5.trans (hO4.trans (hO3.trans (hO2.trans hO1))))),
    hS7.trans (hS6.trans (hS5.trans (hS4.trans (hS3.trans (hS2.trans hS1))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp t ht'
    have haddr : wB4 0 + 98 * p + t ≥ 134217728 := by simp only [wB4]; omega
    have hlt5 : wB4 0 + 98 * p + t < wB4 1 := by simp only [wB4]; omega
    rw [rdK, ts2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      th2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      fc2 _ (by simp only [regs]; omega) (hnotIn _ (Or.inr (by omega))),
      hfr4 _ (by simp only [regs]; omega) (Or.inl hlt5)]
    exact hr0 p hp t ht'
  · intro p hp t ht'
    have haddr : wB4 1 + 64 * p + t ≥ 553648128 := by simp only [wB4]; omega
    rw [rdK, ts2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      th2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      fc2 _ (by simp only [regs]; omega) (hnotIn _ (Or.inr (by omega)))]
    exact hr1 p hp t ht'
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs0 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (405 + 2 * k), FDep4.ch 0 k),
        (true, ansB + 4 * (405 + 2 * k) + 1, FDep4.ch 0 k + 1),
        (true, ansB + 4 * (405 + 2 * k + 1), FDep4.ch 0 k + 2),
        (true, ansB + 4 * (405 + 2 * k + 1) + 1, FDep4.ch 0 k + 3)] → j ∈ fillChTab4 405 459 := by
      intro j hj; simp only [fillChTab4, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ fillChTab4 405 459 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (405 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (405 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (405 + 2 * k) = ansB + 4 * (405 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 by omega,
        hcell (ansB + 4 * (405 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (405 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (405 + 2 * k + 1) = ansB + 4 * (405 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hhi0 k hk
    have hrx := hforAt _ _ _ (hwh.1.1.2 k hk) hex
    rw [hxv, hrx, eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold pzPure4; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK,
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      th1 (2 * k) (by omega), show FDep4.hi 0 + 2 * k + 1 = FDep4.hi 0 + (2 * k + 1) by omega,
      th1 (2 * k + 1) (by omega)]
    have e0 : 2381 + 2 * k = 5 + (19008 + 16 * k) / 8 := by omega
    have e1 : 2381 + (2 * k + 1) = 5 + (19008 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs1 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.2 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.2 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (459 + 2 * k), FDep4.ch 1 k),
        (true, ansB + 4 * (459 + 2 * k) + 1, FDep4.ch 1 k + 1),
        (true, ansB + 4 * (459 + 2 * k + 1), FDep4.ch 1 k + 2),
        (true, ansB + 4 * (459 + 2 * k + 1) + 1, FDep4.ch 1 k + 3)] → j ∈ fillChTab4 405 459 := by
      intro j hj; simp only [fillChTab4, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ fillChTab4 405 459 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (459 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (459 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (459 + 2 * k) = ansB + 4 * (459 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 by omega,
        hcell (ansB + 4 * (459 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (459 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (459 + 2 * k + 1) = ansB + 4 * (459 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hsc1 k hk
    have hrx := hforAt _ _ _ (hwh.2 k hk) hex
    rw [hxv, hrx, eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold pzPure4; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK, ts1 (2 * k) (by omega),
      show FDep4.s + 2 * k + 1 = FDep4.s + (2 * k + 1) by omega, ts1 (2 * k + 1) (by omega)]
    have e0 : 7940 + 2 * k = 5 + (63480 + 16 * k) / 8 := by omega
    have e1 : 7940 + (2 * k + 1) = 5 + (63480 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]

end Lvm6.Inner4Ary.XFront
