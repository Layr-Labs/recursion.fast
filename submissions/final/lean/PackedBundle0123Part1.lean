import PackedBundle0123
import PackedBundle0092Part1

section ScopeProjectedReadNoOut



namespace Multiproof.TruncatedMerkle

open Lvm.X

theorem hasOut_readLook (mode : Bool) (bX pL : Nat) : hasOut (readLook mode bX pL) = false := by
  cases mode <;> simp [readLook, lookIR4, lookProjectedIR, lookPre4, bsBody4, ansLtIR, cmpTWord,
    eqTWord, foundIR4, foundProjectedIR, eqProjectedWord, aposIR, readAt, hasOut]

theorem hasOut_walkPath (bX pL : Nat) (mode : Bool) (D : Nat) :
    hasOut (walkPath bX pL mode D) = false := by
  induction D generalizing mode with
  | zero => rfl
  | succ n ih => simp [walkPath, readNode, crLd4, crGet, trimRegister, hasOut, hasOut_readLook, ih]

theorem hasOut_projectedReadIR (bX pL capW wB nPos D z occ : Nat) :
    hasOut (projectedReadIR bX pL capW wB nPos D z occ) = false := by
  simp [projectedReadIR, projectedPos, crLd4, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, hasOut, hasOut_walkPath, hasOut_readLook]

end Multiproof.TruncatedMerkle

end ScopeProjectedReadNoOut

section ScopeProjectedReadMem
-- The projected column reads with each Merkle cap taken from RAM (`projectedReadMIR`).
-- The Hotwire ShortFront leaves the caps of levels 1 and 2 unaligned on the compact proof's tape (1 byte into a
-- tape word), but the extractor's RAM copy of the logical front (`recoverPrefixB`) holds them aligned. `projectedReadMIR` is
-- `projectedReadIR` with its four cap words loaded (`.load`) from memory at `capW + 4·(p >> D)` in place of tape
-- reads (`.input`); everything else is `projectedReadIR`'s, and so are its proofs.


/-!
# Projected column reads with the cap in RAM

* `crLd4M`, **`crM_ld4_sem`**: four memory words into `rQ0 … rQ3`; **`crG_capLdM_sem`**: the cap node from memory.
* `projectedPosM`, **`projectedReadMIR`**: `projectedPos`, `projectedReadIR` with `crLd4M` for `crLd4`.
* **`projectedPosM_sem`**, `projectedPosM_loop`, `projectedReadMIR_sem4`, **`projectedReadMIR_sem`**:
  `projectedReadIR_sem` with the cap hypothesis on the memory (`regs ≤ capW`, `capW + 4·|cap| ≤ wB`, so the rows
  never overwrite it).
* `wf_`, `noLoop_`, `outs_`, `hasOut_`, `size_`, **`cost_projectedReadMIR`**: as `projectedReadIR`'s (a load and a
  tape read cost one step each).
-/

set_option autoImplicit false
set_option maxRecDepth 1200

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-! ## The cap node from memory -/

/-- **Four memory words** `M[M[crTA]] …` into `rQ0 … rQ3` (`crLd4` with `.load` for `.input`). -/
def crLd4M : XIR :=
  .seq (.load rQ0 crTA) (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ1 crTA)
    (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.load rQ2 crTA)
      (.seq (.blk [.op .add crTA crTA cOne]) (.load rQ3 crTA))))))

theorem crM_wf_ld4 : WF crLd4M := by
  simp +decide only [crLd4M, WF, rQ0, rQ1, rQ2, rQ3, crTA, and_true]

theorem crM_lo_ld4 : Lo crLd4M := by
  simp +decide only [crLd4M, Lo, rQ0, rQ1, rQ2, rQ3, crTA, and_true]

/-- **Four memory words** into `rQ0 … rQ3`, from a heap address `a ≥ regs`. -/
theorem crM_ld4_sem (I : Array Word) (s : St) (hM : Inv s.M) {a : ℕ} (ha0 : regs ≤ a) (ha : a + 3 < 2 ^ 64)
    (hA : rd s.M crTA = toWord a) :
    [rd (semXIR I crLd4M s).M rQ0, rd (semXIR I crLd4M s).M rQ1, rd (semXIR I crLd4M s).M rQ2,
      rd (semXIR I crLd4M s).M rQ3] = [rd s.M a, rd s.M (a + 1), rd s.M (a + 2), rd s.M (a + 3)] := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs ha0
  have t0 : (toWord a).toNat = a := toNat_toWord (by omega)
  have t1 : (toWord (a + 1)).toNat = a + 1 := toNat_toWord (by omega)
  have t2 : (toWord (a + 2)).toNat = a + 2 := toNat_toWord (by omega)
  have t3 : (toWord (a + 3)).toNat = a + 3 := toNat_toWord (by omega)
  have e1 : XOp.add.eval (toWord a) 1 = toWord (a + 1) := add_one_toWord a
  have e2 : XOp.add.eval (toWord (a + 1)) 1 = toWord (a + 2) := add_one_toWord (a + 1)
  have e3 : XOp.add.eval (toWord (a + 2)) 1 = toWord (a + 3) := add_one_toWord (a + 2)
  simp only [crLd4M, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rQ0, rQ1, rQ2, rQ3, crTA]; omega)) only
    [rd_set_self, rd_set_ne, hA, h1, e1, e2, e3, t0, t1, t2, t3]

/-- **The cap node's words from memory**: after `crCapGPs capW D ; crLd4M`, `rQ0 … rQ3` hold `cap[p / 2^D]`. -/
theorem crG_capLdM_sem (I : Array Word) (s : St) (hM : Inv s.M) {capW D : ℕ} {cap : List Digest}
    (hD : D < 64) (hcw : capW + 4 * cap.length < 2 ^ 62) (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    {p : ℕ} (hp : p < 2 ^ 62) (he : p / 2 ^ D < cap.length) (hP : rd s.M crP = toWord p) :
    [rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M rQ0,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M rQ1,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M rQ2,
      rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M rQ3] =
      packBytes (cap[p / 2 ^ D]'he).toList := by
  have hs := hM.1
  simp only [regs] at hs
  have hw : WF (.blk (crCapGPs capW D)) := by simp +decide only [crCapGPs, WF, Prim.dst, crK, crB,
    crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]
  have hlo : Lo (.blk (crCapGPs capW D)) := by simp +decide only [crCapGPs, Lo, Prim.dst, regs, crK, crB,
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
    ring
  have hH := hframe I _ s hlo
  have hR : regs ≤ capW + 4 * (p / 2 ^ D) := by omega
  rw [semXIR_seq, crM_ld4_sem _ _ (inv_sem _ hw hM) hR (by (clear * - hcw he; omega)) hA, cr_pk_digest_eq4,
    hH _ hR, hH _ (by omega), hH _ (by omega), hH _ (by omega),
    ← hcap _ he 0 (by decide), ← hcap _ he 1 (by decide), ← hcap _ he 2 (by decide),
    ← hcap _ he 3 (by decide)]
  simp only [Nat.add_zero]

/-! ## The column reads -/

def projectedPosM (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4M) (.seq (.blk [.const crOk 1])
    (.seq (walkPath bX pL false D) (.seq (readLeaf (decide (0 < D)) bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

/-- **The column reads with the cap in RAM**: `projectedReadIR` with `projectedPosM`. -/
def projectedReadMIR (bX pL capW wB nPos D z occ : Nat) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPosM bX pL capW D z occ))

section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

/-- **One position**: the row of position `p` at `a … a + z + occ − 1`; `crP := p + 1`,
`crWA := a + (z + occ)`; every other heap cell kept. -/
theorem projectedPosM_sem (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : rd s.M crP = toWord p) (hA : rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < (z + occ), rd (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ) s).M (a + t) =
      crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      rd (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ) s).M ∧
    rd (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1
  simp only [regs] at hs
  -- the cap node
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4M) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4M) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_lo_ld4⟩
  have q1 := crG_capLdM_sem I s hM hD64 hcw hcR hcap (by (clear * - hn hp; omega)) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M r =
      rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4M, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4M) s
  rw [projectedPosM, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s = s1 at q1 hH1 f1 hM1 hsz1
  have wf2 : WF (.blk [.const crOk 1]) := by simp +decide [WF]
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
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF]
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
theorem projectedPosM_loop (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW) (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, rd s.M (bX + a) = Xi a) →
      (∀ e (he : e < cap.length), ∀ m' < 4, rd s.M (capW + 4 * e + m') = (packBytes cap[e].toList).getD m' 0) →
      rd s.M crP = toWord j →
      rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < (z + occ),
        rd (iterL (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (projectedRead D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        rd (iterL (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ)) crCp m s).M y = rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPosM bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _, _ => ⟨fun q h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hcap, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega))
    obtain ⟨b1, b2, b3, b4, b5⟩ := projectedPosM_sem (z := z) (occ := occ) hbX hbX2 hpL hlabels hD hX s hM hXs hcl hcw hn hD64 ho hcR hcap (p := j)
      (a := wB + (z + occ) * j) (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega)) hP hA (by (clear * - wB z occ j nPos D bX pL capW cap hwB m s; omega)) (by (clear * - wB z occ j nPos D bX pL hbX2 capW cap hwB2 m s e1 hmj; omega)) (by (clear * - wB z occ j s nPos D bX pL capW cap hwB2 m hsz e1 hmj; omega))
    have hM' : Inv (decS crCp (semXIR I (projectedPosM bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → rd (decS crCp (semXIR I (projectedPosM bX pL capW D z occ) s)).M r =
        rd (semXIR I (projectedPosM bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; (clear * - y nPos D z occ bX pL capW wB cap m j s hy; omega)
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPosM bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPosM_loop hlabels hD hX hcl hcw hn hD64 ho hcR hcwB hwB hwB2 m (j + 1) _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s hjm; omega)) hM'
      hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega))),
          b2 _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega)) (.inr (by (clear * - wB z occ j bX a nPos D c π L pL capW cap hwB2 m s e1 hmj; omega))), hXs a ha])
      (fun e he m' hm' => by
        have hlt : capW + 4 * e + m' < wB + (z + occ) * j := by
          have := Nat.zero_le ((z + occ) * j); (clear * - he hm' hcwB this; omega)
        rw [dk _ (hy _ (by (clear * - hcR; omega))), b2 _ (by (clear * - hcR; omega)) (.inl hlt), hcap e he m' hm'])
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

/-- **The column reads on a sorted index, cap in RAM**: `projectedReadMIR bX pL capW wB nPos D z occ` stores at `wB + (z + occ) p + t`
row word `t` of the reading at position `p < nPos` and keeps every heap cell outside `[wB, wB + (z + occ) nPos)`. -/
theorem projectedReadMIR_sem4 (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < (z + occ),
      rd (semXIR (crTape c π L) (projectedReadMIR bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      rd (semXIR (crTape c π L) (projectedReadMIR bX pL capW wB nPos D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadMIR bX pL capW wB nPos D z occ) s).M := by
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
  rw [projectedReadMIR, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp →
      rd (entryK crCp crNp (toWord (nPos)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCp crNp (toWord (nPos)) s0.M) crCp = toWord (nPos) :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord (nPos)) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord (nPos)) (projectedPosM bX pL capW D z occ)) s0 =
      iterL (semXIR I (projectedPosM bX pL capW D z occ)) crCp (nPos)
        ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by (clear * - hn; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by
    simp only [crCp, cTmp, regs] at *; (clear * - hy; omega)
  have hHE : ∀ y, regs ≤ y → rd (entryK crCp crNp (toWord (nPos)) s0.M) y = rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPosM_loop hbX hbX2 hpL hlabels hD hX hcl hcw hn hD64 ho hcR hcwB hwB hwB2 (nPos) 0
    ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩
    (by omega) hME (by simp only [size_entryK]; (clear * - hsz hsz0; omega))
    (fun a ha => by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) (bX + a) = _
      rw [hHE _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha])
    (fun e he m' hm' => by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) _ = _
      rw [hHE _ (by (clear * - hcR; omega)), hcap e he m' hm'])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crP = _
      rw [hE _ (by decide) (by decide), p0])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crWA = _
      rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by omega) (by (clear * - hq; omega)) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by (clear * - hy2; omega))]
  show rd (entryK crCp crNp (toWord (nPos)) s0.M) y = _
  rw [hHE y hy1]

end PosG

/-- **The column reads** of a tree of height `ht` with its cap at level `lv` (`2^ht` positions, `ht − lv` steps):
row word `t` of position `p` is `projectedRow ht lv z occ L cap p`'s word `t`; the index and the heap outside the rows
are kept. -/
theorem projectedReadMIR_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswer).Nodup) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {ht' lv z occ capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < 2 ^ ht', q / 2 ^ (ht' - lv) < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : 2 ^ ht' < 2 ^ 62) (hD64 : ht' - lv < 64)
    (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      rd s₂.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ ht' ≤ bX) :
    (∀ p < 2 ^ ht', ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (projectedReadMIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (wB + (z + occ) * p + t) = (projectedRow ht' lv z occ L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ ht' ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (projectedReadMIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M y =
        rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (projectedReadMIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (projectedReadMIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M := by
  obtain ⟨r1, r2, r3⟩ := idxIR4_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  have hSX : Sorted4 pL (crTape c π L) L
      (fun a => rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a)) :=
    ⟨r1, r2, r3⟩
  obtain ⟨w1, w2, w3⟩ := projectedReadMIR_sem4 hbX hbX2 hpL hlabels ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂ hcl hcw hn hD64 ho hcR hcap hcwB hwB
    hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))
    (.inr (by (clear * - hwB2; omega))), w3⟩
  rw [rdK, w1 p hp t ht'', projectedRow_word L cap hp ht'']



/-! ## Resources (as `projectedReadIR`'s) -/

theorem wf_projectedReadMIR (bX pL capW wB nPos D z occ : Nat) :
    WF (projectedReadMIR bX pL capW wB nPos D z occ) := by
  have hl := nw_readLook (decide (0 < D)) bX pL (show 117 ≤ crCp by decide)
  simp +decide [projectedReadMIR, projectedPosM, crLd4M, crCapGPs, readLeaf, crGet,
    crCopyBody, crCopyG, crZeroG, crZeroBody, WF, Writes, Prim.dst, crP, crOk, crX, crQn,
    crB, crTA, crWA, cr8, crMk, crCw, crNw, crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3,
    wf_readLook, wf_walkPath]
  exact ⟨nw_walkPath_counter bX pL false D, hl⟩

theorem noLoop_projectedReadMIR (bX pL capW wB nPos D z occ : Nat) :
    NoLoopT (projectedReadMIR bX pL capW wB nPos D z occ) := by
  simp [projectedReadMIR, projectedPosM, crLd4M, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, NoLoopT, noLoop_walkPath, noLoop_readLook]

theorem outs_projectedReadMIR (bX pL capW wB nPos D z occ t : Nat) :
    outs (projectedReadMIR bX pL capW wB nPos D z occ) t = 0 := by
  simp [projectedReadMIR, projectedPosM, crLd4M, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, outs, outs_walkPath, outs_readLook]

theorem hasOut_projectedReadMIR (bX pL capW wB nPos D z occ : Nat) :
    hasOut (projectedReadMIR bX pL capW wB nPos D z occ) = false := by
  simp [projectedReadMIR, projectedPosM, crLd4M, crGet, readLeaf, crCopyBody, crCopyG, crZeroG,
    crZeroBody, hasOut, hasOut_walkPath, hasOut_readLook]

theorem size_projectedReadMIR (bX pL capW wB nPos D z occ : Nat) :
    sizeIR (projectedReadMIR bX pL capW wB nPos D z occ) = 317 + 249 * D := by
  simp only [projectedReadMIR, projectedPosM, sizeIR, size_walkPath, sizes_readLeaf, crCapGPs,
    crLd4M, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil]
  cases D <;> simp <;> omega

theorem cost_projectedReadMIR (bX pL capW wB nPos D z occ t : Nat)
    (hn : nPos < 2^64) (hz : z < 2^64) (ho : occ < 2^64) :
    cost (projectedReadMIR bX pL capW wB nPos D z occ) t =
      14 + nPos * (6563 + 6544 * D + 9 * z + 25 * occ) := by
  simp only [projectedReadMIR, projectedPosM, cost, cost_walkPath, costs_readLeaf, crCapGPs,
    crLd4M, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn, toNat_toWord hz, toNat_toWord ho]
  cases D with
  | zero => simp; ring
  | succ n =>
    simp
    ring_nf
    rw [show 6545 + n * 6544 - 6 = 6539 + n * 6544 by omega]
    ring

end Multiproof.TruncatedMerkle

end ScopeProjectedReadMem
