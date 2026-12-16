-- Fast M2 twins of the shape-B phases (`M = 22`, `κ_s = 13`, zero Hotwire, zero mini-bus, 1 ring-switch map).
import Lvm6VTwBReg
import Lvm6Cert

/-!
# Fast M2 twins for Shape B (`M = 22`, `κ_s = 13`)

* Sponge: `contShiftIvB`/`ivRows_contIvsB`, `cMBFB`, Y1's `yVirtIvs`, `yStoreIvs`, `lwFB`, `laneXYFB`, `halfSelFB`,
  `d2`'s `cOutPFB`, `cOutMFB`, `cOutDFB`, `cLinkPFB`, `cLinkMFB`, `cLinkDFB`, `spSDFB`, `fSpongeBodyDB`.
* Commitment: `fCommitBB`.
* Typed phase (zero Hotwire, zero mini-bus): `fZeroQ2B`, `fWireSumQ2B`, `fAccProgBB`, `PwFn`, `pubDotB`,
  `virtBFSB`, `fTypedProgBB`, `fTypedProgBBS`, `claimsBFFB`.
* Ring switch (1 map, 17 draws): `ringOfDFB`, `claimOfBHFB`, `fRingPhaseBB`.
* Opening helpers: `novFoldB`, `novFoldN`, `fpolyEvalB`, `mleFoldB`.
* Instance & flags: `iBfast`, `pwSdep`, `tyFfastB`, `flagB`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

/-! ## Sponge link shift sum over 64-row blocks -/

theorem foldl_add_sumF {α : Type} (F : α → FE2) : ∀ (rows : List α) (acc : FE2),
    rows.foldl (fun acc i => acc + F i) acc = acc + (rows.map F).sum
  | [], acc => by simp
  | i :: rows, acc => by rw [List.foldl_cons, foldl_add_sumF F rows, List.map_cons, List.sum_cons, add_assoc]

/-- The interval walk: whole 64-row blocks by `blk` where `fast` allows, single rows by `F` elsewhere. -/
def ivGo (F : ℕ → FE2) (blk : ℕ → FE2) (fast : ℕ → Bool) : ℕ → ℕ → ℕ → FE2
  | 0, _, _ => 0
  | fuel + 1, s, n =>
    if n = 0 then 0
    else if s % 64 = 0 ∧ 64 ≤ n ∧ fast s = true then blk (s / 64) + ivGo F blk fast fuel (s + 64) (n - 64)
    else F s + ivGo F blk fast fuel (s + 1) (n - 1)

theorem ivGo_eq (F : ℕ → FE2) (blk : ℕ → FE2) (fast : ℕ → Bool)
    (hblk : ∀ s, s % 64 = 0 → fast s = true → blk (s / 64) = ((List.range' s 64).map F).sum) :
    ∀ fuel s n, n ≤ fuel → ivGo F blk fast fuel s n = ((List.range' s n).map F).sum
  | 0, s, n, h => by
    rw [Nat.le_zero.mp h]; rfl
  | fuel + 1, s, n, h => by
    rw [ivGo]
    by_cases hn : n = 0
    · rw [if_pos hn, hn]; rfl
    rw [if_neg hn]
    by_cases hb : s % 64 = 0 ∧ 64 ≤ n ∧ fast s = true
    · rw [if_pos hb, ivGo_eq F blk fast hblk fuel (s + 64) (n - 64) (by omega), hblk s hb.1 hb.2.2]
      have : n = 64 + (n - 64) := by omega
      conv => rhs; rw [this, ← List.range'_append_1, List.map_append, List.sum_append]
    · rw [if_neg hb, ivGo_eq F blk fast hblk fuel (s + 1) (n - 1) (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.range'_succ, List.map_cons, List.sum_cons, Nat.add_sub_cancel]

/-- `contShiftHB` over intervals `(start, length)`. -/
def contShiftIvB (ivs : List (ℕ × ℕ)) (ρ ρ' : List FE2) : FE2 :=
  let lo := eqKernelAFB (ρ.take 6)
  let hi := eqKernelAFB (ρ.drop 6)
  let lo' := eqKernelAFB (ρ'.take 6)
  let hi' := eqKernelAFB (ρ'.drop 6)
  let ok := decide (6 ≤ ρ.length)
  let ok' := decide (6 ≤ ρ'.length)
  let N := 2 ^ ρ.length
  let N' := 2 ^ ρ'.length
  let F : ℕ → FE2 := fun i => m2B (eqSpHB ρ ok N lo hi i) (eqSpHB ρ' ok' N' lo' hi' (i - 1))
  let A : FE2 := ((List.range' 1 63).map fun r => m2B (lo.getD r 0) (lo'.getD (r - 1) 0)).sum
  let B : FE2 := m2B (lo.getD 0 0) (lo'.getD 63 0)
  let blk : ℕ → FE2 := fun q =>
    m2B (hi.getD q 0) (m2B (hi'.getD q 0) A + m2B (hi'.getD (q - 1) 0) B)
  let fast : ℕ → Bool := fun s => ok && ok' && decide (0 < s ∧ s + 64 ≤ N ∧ s + 64 ≤ N' + 1)
  ivs.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0

/-- The rows of a list of intervals. -/
def ivRows (ivs : List (ℕ × ℕ)) : List ℕ := ivs.flatMap fun p => List.range' p.1 p.2

theorem eqSpHB_tab (ρ : List FE2) (ok : Bool) (N : ℕ) (lo hi : Array FE2) (i : ℕ) (hok : ok = true) (hi' : i < N) :
    eqSpHB ρ ok N lo hi i = lo.getD (i % 64) 0 * hi.getD (i / 64) 0 := by
  rw [eqSpHB, if_pos (by simp [hok, hi']), m2B_mul]

theorem contShiftIvB_eq (ivs : List (ℕ × ℕ)) (ρ ρ' : List FE2) :
    contShiftIvB ivs ρ ρ' = contShiftHB (ivRows ivs) ρ ρ' := by
  simp only [contShiftIvB, contShiftHB]
  generalize eqKernelAFB (ρ.take 6) = lo
  generalize eqKernelAFB (ρ.drop 6) = hi
  generalize eqKernelAFB (ρ'.take 6) = lo'
  generalize eqKernelAFB (ρ'.drop 6) = hi'
  generalize hok : decide (6 ≤ ρ.length) = ok
  generalize hok' : decide (6 ≤ ρ'.length) = ok'
  generalize 2 ^ ρ.length = N
  generalize 2 ^ ρ'.length = N'
  set F : ℕ → FE2 := fun i => m2B (eqSpHB ρ ok N lo hi i) (eqSpHB ρ' ok' N' lo' hi' (i - 1)) with hF
  rw [foldl_add_sumF F, ivRows, foldl_add_sumF (fun p : ℕ × ℕ => ivGo F _ _ p.2 p.1 p.2)]
  congr 1
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  refine ivGo_eq F _ _ (fun s hs hf => ?_) p.2 p.1 p.2 le_rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hk, hk'⟩, hs0, hN, hN'⟩ := hf
  obtain ⟨q, rfl⟩ : ∃ q, s = 64 * q := ⟨s / 64, by omega⟩
  have hq : 1 ≤ q := by omega
  rw [Nat.mul_div_cancel_left q (by norm_num),
    show List.range' (64 * q) 64 = [64 * q] ++ List.range' (64 * q + 1) 63 by
      rw [List.range'_succ]; rfl,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have e0 : F (64 * q) = lo.getD 0 0 * hi.getD q 0 * (lo'.getD 63 0 * hi'.getD (q - 1) 0) := by
    simp only [hF, m2B_mul]
    rw [eqSpHB_tab ρ ok N lo hi _ hk (by omega), eqSpHB_tab ρ' ok' N' lo' hi' _ hk' (by omega)]
    congr 3 <;> omega
  have e1 : ((List.range' (64 * q + 1) 63).map F) =
      (List.range' 1 63).map fun r => hi.getD q 0 * hi'.getD q 0 * (lo.getD r 0 * lo'.getD (r - 1) 0) := by
    rw [show List.range' (64 * q + 1) 63 = (List.range' 1 63).map (64 * q + ·) by rw [List.map_add_range'],
      List.map_map]
    refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range'_1] at hr
    simp only [Function.comp, hF, m2B_mul]
    rw [eqSpHB_tab ρ ok N lo hi _ hk (by omega), eqSpHB_tab ρ' ok' N' lo' hi' _ hk' (by omega)]
    have h1 : (64 * q + r) % 64 = r := by omega
    have h2 : (64 * q + r) / 64 = q := by omega
    have h3 : (64 * q + r - 1) % 64 = r - 1 := by omega
    have h4 : (64 * q + r - 1) / 64 = q := by omega
    rw [h1, h2, h3, h4]
    ring
  rw [e0, e1, List.sum_map_mul_left]
  simp only [m2B_mul]
  ring

/-- Continuation rows of `SPB.contRowsB = rowsH 12 SP.contRows6` (`B = 3043`, `K1 = 3471`, `K2 = 3936`, `2^12 = 4096`). -/
def contIvsB : List (ℕ × ℕ) := [(1, 3042), (3472, 31), (3937, 31), (4097, 3042), (7568, 31), (8033, 31)]

theorem range_map_add' (s n : ℕ) : (List.range n).map (s + ·) = List.range' s n := by
  rw [List.range'_eq_map_range]

theorem range'_map_add (s n k : ℕ) : (List.range' s n).map (· + k) = List.range' (s + k) n := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; omega

theorem ivRows_contIvsB : ivRows contIvsB = SPB.contRowsB := by
  have h1 : (List.range (3043 - 1)).map (· + 1) = List.range' 1 3042 := by
    rw [List.range'_eq_map_range]; exact List.map_congr_left fun i _ => by omega
  have h2 : (List.range 31).map (3471 + 1 + ·) = List.range' 3472 31 := range_map_add' _ _
  have h3 : (List.range 31).map (3936 + 1 + ·) = List.range' 3937 31 := range_map_add' _ _
  rw [SPB.contRowsB, KsH.rowsH, SP.contRows6, h1, h2, h3, List.map_append, List.map_append,
    range'_map_add, range'_map_add, range'_map_add]
  simp only [ivRows, contIvsB, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-! ## Sponge body on M2 twins (`M = 22`, `h = 13`, `hh = 12`) -/

def cMBFB (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    let xhi := (x.take 22).drop 16
    let r12 := [ρ'.getD 12 0]
    m2B (m2B (eqAtFB r12 0) (eqAtFB xhi (SPB.streamSlotB 0)) +
         m2B (eqAtFB r12 1) (eqAtFB xhi (SPB.streamSlotB 1)))
      ((cmTabFB (ρ'.take 12) lam ((x.take 22).take 16) 3072 17).getD 0 0), v⟩

theorem cMBFB_eq : cMBFB = cMBF := by
  funext ρ' lam v
  simp only [cMBFB, cMBF, eqAtFB_eq, cmTabFB_eq, m2B_mul,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-! ### Y1 (virtual `Y` rows): the mirrors of `Lvm6VTwBSp`'s closed forms on `m2B` -/

/-- `yVirtRows` as intervals `(start, length)`. -/
def yVirtIvs : List (ℕ × ℕ) := [(1, 3008), (4097, 3008)]

/-- `yStoreRows` as intervals `(start, length)`. -/
def yStoreIvs : List (ℕ × ℕ) := [(3009, 34), (3472, 31), (3937, 31), (7105, 34), (7568, 31), (8033, 31)]

theorem ivRows_yVirtIvs : ivRows yVirtIvs = yVirtRows := by
  simp only [ivRows, yVirtIvs, yVirtRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem ivRows_yStoreIvs : ivRows yStoreIvs = yStoreRows := by
  simp only [ivRows, yStoreIvs, yStoreRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- `lwF` on `m2B`. -/
def lwFB (rxy : List FE2) (l : ℕ) : FE2 := m2B (eqAtFB (rxy.take 3) (l % 5)) (eqAtFB (rxy.drop 3) (l / 5))

theorem lwFB_eq : lwFB = lwF := by
  funext rxy l
  simp only [lwFB, lwF, eqAtFB_eq, m2B_mul]

/-- `laneXYF` on `m2B`, `eqPtFB`. -/
def laneXYFB (rxy p : List FE2) (base n w : ℕ) (x : List FE2) : FE2 :=
  sumRangeFE2 n fun l => m2B (lwFB rxy l) (eqPtFB (p ++ bitsF (base + l) w) x)

theorem laneXYFB_eq : laneXYFB = laneXYF := by
  funext rxy p base n w x
  simp only [laneXYFB, laneXYF, sumRangeFE2_eq, lwFB_eq, eqPtFB_eq, m2B_mul]

/-- `halfSelF` on `m2B` (the two halves written out). -/
def halfSelFB (a x : List FE2) : FE2 :=
  let xhi := (x.take 22).drop 16
  let r12 := [a.getD 12 0]
  m2B (eqAtFB r12 0) (eqAtFB xhi (SPB.streamSlotB 0)) + m2B (eqAtFB r12 1) (eqAtFB xhi (SPB.streamSlotB 1))

theorem halfSelFB_eq : halfSelFB = halfSelF := by
  funext a x
  simp only [halfSelFB, halfSelF, eqAtFB_eq, m2B_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- `cOutPF` on `m2B` (Y1, `d2`): T1 the old weight on the prebuilt slot table (`VBMulti.midWt9FB`), T2 the stored
rows of `Y` (blocks `[3008, 3072)` and `[3072, 4096)` of each half) against all its rows, T3 `S0` of the next row
(`contShiftIvB yVirtIvs`, the stack point first). -/
def cOutPFB (r sl : List FE2) : List FE2 → FE2 := fun x =>
  m2B (eqPtFB r (x.take r.length)) (VBMulti.midWt9FB (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9)) +
  m2B (eqAtFB (sl.take 3) 7) (laneXYFB (sl.drop 3) r 200 25 9 x +
    (m2B (eqAtFB (r.drop 6) 47) (laneXYFB (sl.drop 3) (blkPtF r 47 6) 200 25 9 x) +
      m2B (eqAtFB (r.drop 10) 3) (laneXYFB (sl.drop 3) (blkPtF r 3 10) 200 25 9 x) +
     (m2B (eqAtFB (r.drop 6) 111) (laneXYFB (sl.drop 3) (blkPtF r 111 6) 200 25 9 x) +
      m2B (eqAtFB (r.drop 10) 7) (laneXYFB (sl.drop 3) (blkPtF r 7 10) 200 25 9 x)))) +
  m2B (eqAtFB (sl.take 3) 7)
    (m2B (contShiftIvB yVirtIvs (x.take 13) r) (laneXYFB (sl.drop 3) [] 0 25 9 (x.drop 13)))

theorem cOutPFB_eq : cOutPFB = cOutPF := by
  funext r sl x
  simp only [cOutPFB, cOutPF, eqPtFB_eq, VBMulti.midWt9FB_eq, m2B_mul, eqAtFB_eq, laneXYFB_eq, lwFB_eq,
    contShiftIvB_eq, contShiftHB_eq, contShiftH_eq, ivRows_yVirtIvs,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    Nat.reduceAdd]

/-- `cOutMF` on `m2B`: T4, the next row's message words. -/
def cOutMFB (r sl : List FE2) : List FE2 → FE2 := fun x =>
  m2B (eqAtFB (sl.take 3) 7) (m2B (halfSelFB r x) (sumRangeFE2 17 fun l => m2B (lwFB (sl.drop 3) l)
    ((cmTabFB (r.take 12) (bitsF (17 + l) 6) ((x.take 22).take 16) 3008 64).getD 0 0)))

theorem cOutMFB_eq : cOutMFB = cOutMF := by
  funext r sl x
  simp only [cOutMFB, cOutMF, m2B_mul, eqAtFB_eq, lwFB_eq, halfSelFB_eq, cmTabFB_eq, sumRangeFE2_eq]

/-- Claim 2 on the committed stack (`d2`) on `m2B`: the `SP`/`Y` part pushed, the message part as it is. -/
def cOutDFB (r sl : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => pushF (cOutPFB r sl) x + cOutMFB r sl x, v⟩

theorem cOutDFB_eq : cOutDFB = cOutDF := by
  funext r sl v
  simp only [cOutDFB, cOutDF, cOutPFB_eq, cOutMFB_eq]

/-- `cLinkPF` on `m2B` (Y1, `d2`): A' the stored `Y` shifted (`contShiftIvB yStoreIvs`), B' `S0` on the tested rows
(`linkBlocks`). -/
def cLinkPFB (kc : List FE2) : List FE2 → FE2 := fun x =>
  m2B (contShiftIvB yStoreIvs (kc.take 13) (x.take 13)) ((laneSFB (kc.drop 13) [] 200 25 9 0).f (x.drop 13)) +
  (linkBlocks.map fun b => m2B (eqAtFB ((kc.take 13).drop b.2) b.1)
    ((laneSFB (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 0).f x)).sum

theorem cLinkPFB_eq : cLinkPFB = cLinkPF := by
  funext kc x
  simp only [cLinkPFB, cLinkPF, laneSFB_eq, eqAtFB_eq, m2B_mul, contShiftIvB_eq,
    contShiftHB_eq, contShiftH_eq, ivRows_yStoreIvs]

/-- `cLinkMF` on `m2B`: C' the message on the rows `{0} ∪ [3009, 3072)`, D `X`. -/
def cLinkMFB (kc : List FE2) : List FE2 → FE2 := fun x =>
  m2B (halfSelFB (kc.take 13) x)
    ((cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3072 17).getD 0 0 +
      (cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3009 17).getD 0 0 +
      (cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 1 17).getD 0 0) +
  m2B (selXF 10 ((kc.take 13).take 12))
    ((laneSFB (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 0).f x)

theorem cLinkMFB_eq : cLinkMFB = cLinkMF := by
  funext kc x
  simp only [cLinkMFB, cLinkMF, laneSFB_eq, halfSelFB_eq, cmTabFB_eq, m2B_mul]

/-- Claim 4 on the committed stack (`d2`) on `m2B`. -/
def cLinkDFB (kc : List FE2) : FClaim :=
  ⟨fun x => pushF (cLinkPFB kc) x + cLinkMFB kc x, 0⟩

theorem cLinkDFB_eq : cLinkDFB = cLinkDF := by
  funext kc
  simp only [cLinkDFB, cLinkDF, cLinkPFB_eq, cLinkMFB_eq]

def spSDFB (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    cOutDFB o.1 o.2.2.1.sl o.2.2.1.cout :: [cLinkDFB kc])

theorem spSDFB_eq : spSDFB = spSDF := by
  funext o kc
  simp only [spSDFB, spSDF, cLinkDFB_eq, cOutDFB_eq]

def fSpongeBodyDB : VF PhF :=
  VF.bind (VBMulti.fSpCaller6MultiB 13) fun o => VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc => VF.pure (spSDFB o kc)

theorem fSpongeBodyDB_eq : fSpongeBodyDB = fSpongeBodyD := by
  simp only [fSpongeBodyDB, fSpongeBodyD, VBMulti.fSpCaller6MultiB_eq, spSDFB_eq]

/-! ## Commitment -/

def fCommitBB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcFB (z.take P17B.M, y), pcFB (z.drop P17B.M, y'))

theorem fCommitBB_eq : fCommitBB = fCommitB := by
  simp only [fCommitBB, fCommitB, pcFB_eq]

/-! ## Typed phase (zero Hotwire, zero mini-bus) -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroQ2B_eq : fZeroQ2B = fZeroQ2 := by
  simp only [fZeroQ2B, fZeroQ2, fSumcheckB_eq]

/-- `fWireSumQ2` on `fSumcheckB` (21 rounds, analytical `t_y := t_x`, no `vs`). -/
def fWireSumQ2B (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheckB gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind (fE2Reads 16) fun ws =>
  VF.pure (γ, rf, ws)

theorem fWireSumQ2B_eq : fWireSumQ2B = fWireSumQ2 := by
  funext v
  simp only [fWireSumQ2B, fWireSumQ2, fSumcheckB_eq]

/-- `fAccProgB` (one-fold). -/
abbrev fAccProgBB := fAccProgB

theorem fAccProgBB_eq : fAccProgBB = fAccProgB := rfl

/-- A word function held in a structure: a value built once. -/
structure PwFn where
  /-- The public words. -/
  f : ℕ → FK

section VirtB
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

/-- `c·x` for `c ∈ K`, unreduced: `m2U ⟨c, 0⟩ x` without its two products by zero. -/
@[inline] def mKU (c : UInt64) (x : FE2) : U6 :=
  let xr := x.re.val; let xi := x.im.val; let rc := rev64 c; let rxr := rev64 xr; let rxi := rev64 xi
  ⟨bmul64 c xr, 0, bmul64 c (xr ^^^ xi), bmul64 rc rxr, 0, bmul64 rc (rxr ^^^ rxi)⟩

private theorem bmul64_zero_left (y : UInt64) : bmul64 0 y = 0 := by
  simp [bmul64]

private theorem mKU_eq (c : UInt64) (x : FE2) : mKU c x = m2U ⟨⟨c⟩, ⟨0⟩⟩ x := by
  simp only [mKU, m2U, rev64_zero, bmul64_zero_left, UInt64.xor_zero]

private theorem fin_mKU (c : UInt64) (x : FE2) : (mKU c x).fin = ⟨⟨c⟩, ⟨0⟩⟩ * x := by
  rw [mKU_eq, fin_m2U_eq]

/-- Sum a public-word column without allocating the 1024 products. -/
@[inline] def pubDotB (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) : FE2 :=
  sumU (fun j => mKU (pw (pb + j)).val (t.getD j 0)) 0 1024

theorem pubDotB_eq (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) :
    pubDotB t pw pb = sumF ((List.range (2 ^ 10)).map fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) := by
  have hm : ∀ (a : FE2) (k : FK), (mKU k.val a).fin = FE2.mulK a k := by
    intro a k
    rw [fin_mKU, fe2MulK_eq, mul_comm]
    rfl
  simp only [pubDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', hm, sumF_eq_sum]
  rfl

/-- `virtBF` with the shared parts built once for both copies, on `m2B`. -/
def virtBFSB (Ti : TInst6) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (ry : List FE2) (ty y : FE2) : FE2 :=
  let pb := pubBase Ti
  let t := kerF (ry.take 10)
  let E := eqAtFB (ry.drop 10) (pb / 2 ^ 10)
  let O := sumF ((onesOf Ti).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))
  let SA := pubDotB t pwA pb
  let pwB := (pwBS y).f
  let SB := pubDotB t pwB pb
  m2B (eqAtF [ty] 0) (m2B E SA + O) + m2B (eqAtF [ty] 1) (m2B E SB + O)

theorem virtBFSB_eq (Ti : TInst6) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (ry : List FE2) (ty y : FE2) :
    virtBFSB Ti pwA pwBS ry ty y = virtBF Ti pwA (fun y => (pwBS y).f) ry ty y := by
  simp only [virtBFSB, virtBF, virtF, pubDotB_eq, kerF_eq, eqAtFB_eq, m2B_mul]

end VirtB

/-- `fTypedProgB` on the M2 sumchecks. -/
def fTypedProgBB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBB ev acc.2 acc.1 pB) fun yB =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let d := phiG4F ev w.1 (rx ++ ry)
  let virt := virtBF Ti pwA pwBF ry tx yB
  let wEval := wBitEvalF ry tx w.2.2
  let rv0 := w.2.1.2 * d⁻¹ + virt + wEval
  VF.guard (decide (w.2.1.2 = d * (rv0 + wEval + virt)))
    (VF.pure ⟨ry ++ [tx], [rv0], w.2.2⟩)

theorem fTypedProgBB_eq : fTypedProgBB = fTypedProgB := by
  funext Ti ev pwA pwBF acc pB
  simp only [fTypedProgBB, fTypedProgB, fZeroQ2B_eq, fWireSumQ2B_eq, fAccProgBB_eq]

/-- `fTypedProgBB` with copy B's words as `PwFn` values. -/
def fTypedProgBBS (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBB ev acc.2 acc.1 pB) fun yB =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let d := phiG4F ev w.1 (rx ++ ry)
  let virt := virtBFSB Ti pwA pwBS ry tx yB
  let wEval := wBitEvalF ry tx w.2.2
  let rv0 := w.2.1.2 * d⁻¹ + virt + wEval
  VF.guard (decide (w.2.1.2 = d * (rv0 + wEval + virt)))
    (VF.pure ⟨ry ++ [tx], [rv0], w.2.2⟩)

theorem fTypedProgBBS_eq (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn)
    (acc : List FE2 × FE2) (pB : List FE2) :
    fTypedProgBBS Ti ev pwA pwBS acc pB = fTypedProgBB Ti ev pwA (fun y => (pwBS y).f) acc pB := by
  unfold fTypedProgBBS fTypedProgBB
  simp only [virtBFSB_eq]

/-- Deployed `fTypedProgBBS` with single-pass `γ`-weighted `Φ_Q` evaluator `evG` (`phiFast6G`). -/
def fTypedProgBBD (Ti : TInst6) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBB ev acc.2 acc.1 pB) fun yB =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let d := evG w.1 (rx ++ ry)
  let virt := virtBFSB Ti pwA pwBS ry tx yB
  let wEval := wBitEvalF ry tx w.2.2
  let rv0 := w.2.1.2 * d⁻¹ + virt + wEval
  VF.guard (decide (w.2.1.2 = d * (rv0 + wEval + virt)))
    (VF.pure ⟨ry ++ [tx], [rv0], w.2.2⟩)

theorem fTypedProgBBD_eq (Ti : TInst6) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (hG : ∀ γ rxy, evG γ rxy = phiG4F ev γ rxy)
    (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (acc : List FE2 × FE2) (pB : List FE2) :
    fTypedProgBBD Ti ev evG pwA pwBS acc pB = fTypedProgBBS Ti ev pwA pwBS acc pB := by
  unfold fTypedProgBBD fTypedProgBBS
  simp only [hG]

def claimsBFFB (Ti : TInst6) (o : OutBF) : List FClaim := claimsBFF Ti o

theorem claimsBFFB_eq : claimsBFFB = claimsBFF := rfl

/-! ## Ring switch (2 shared-`(f, g)` slice claims, 17 draws) -/

/-- `ringOfDF` on `ringOfFB` (`d2`: the sponge ring claim's weight on the committed stack). -/
def ringOfDFB (c : SliceF) (f g : List FE2) : FClaim :=
  ⟨pushRF (ringOfFB c f g).f, (ringOfFB c f g).v⟩

theorem ringOfDFB_eq : ringOfDFB = ringOfDF := by
  funext c f g
  simp only [ringOfDFB, ringOfDF, ringOfFB_eq]

/-- `claimOfBHF` on `ringOfDFB`, `ringOfFB`. -/
def claimOfBHFB (s1 s2 : SliceF) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ ringOfDFB s1 o.1.1 o.1.2 :: ringOfFB s2 o.1.1 o.1.2 :: st.drop 2)

/-- `fRingPhaseB` on `claimOfBHFB`. -/
def fRingPhaseBB (sh : Lvm6.Shape) (s1 s2 : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64 ∧ s1.pt.length = sh.M ∧ s2.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 17) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHFB s1 s2 st (ringOutB1F as)))

theorem fRingPhaseBB_eq : fRingPhaseBB = fRingPhaseB := by
  funext sh s1 s2 st
  simp only [fRingPhaseBB, fRingPhaseB, claimOfBHFB, claimOfBHF, ringOfFB_eq, ringOfDFB_eq]

/-! ## Halving folds for the final polynomial and its multilinear extension -/

theorem sumR_add' (f : ℕ → FE2) (m : ℕ) : ∀ n, sumR f (m + n) = sumR f m + sumR (fun j => f (m + j)) n
  | 0 => by simp [sumR]
  | n + 1 => by rw [← Nat.add_assoc, sumR, sumR, sumR_add' f m n, add_assoc]

theorem sumR_congr' (f g : ℕ → FE2) : ∀ n, (∀ j, j < n → f j = g j) → sumR f n = sumR g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumR, sumR, sumR_congr' f g n (fun j hj => h j (by omega)), h n (by omega)]

theorem sumR_mul' (f : ℕ → FE2) (c : FE2) : ∀ n, sumR f n * c = sumR (fun j => f j * c) n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, add_mul, sumR_mul' f c n]

/-- `Σ_{j<2^k} s_j ∏_{bit i of j} W_i` by halving on the top bit. -/
def novFoldB (W : List FK) : ℕ → List FE2 → FE2
  | 0, s => s.headD 0
  | k + 1, s => novFoldB W k s + FE2.mulK (novFoldB W k (s.drop (1 <<< k))) (W.getD k 0)

theorem novN_two_pow_add (W : List FK) (k j : ℕ) : ∀ m, m ≤ k → novN W (2 ^ k + j) m = novN W j m
  | 0, _ => rfl
  | m + 1, h => by
    rw [novN, novN, novN_two_pow_add W k j m (by omega), Nat.testBit_two_pow_add_gt (by omega)]

theorem novN_succ_lt (W : List FK) (k j : ℕ) (hj : j < 2 ^ k) : novN W j (k + 1) = novN W j k := by
  rw [novN, Nat.testBit_lt_two_pow hj]; simp

theorem novN_succ_hi (W : List FK) (k j : ℕ) (hj : j < 2 ^ k) :
    novN W (2 ^ k + j) (k + 1) = novN W j k * W.getD k 0 := by
  rw [novN, novN_two_pow_add W k j k le_rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl

theorem novFoldB_eq (W : List FK) : ∀ (k : ℕ) (s : List FE2),
    novFoldB W k s = sumR (fun j => s.getD j 0 * FE2.ofK (novN W j k)) (2 ^ k)
  | 0, s => by
    cases s with
    | nil => show (0 : FE2) = 0 + 0 * _; rw [zero_mul, zero_add]
    | cons a t => show a = 0 + a * 1; rw [zero_add, mul_one]
  | k + 1, s => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have e1 : sumR (fun j => s.getD j 0 * FE2.ofK (novN W j (k + 1))) (2 ^ k) =
        sumR (fun j => s.getD j 0 * FE2.ofK (novN W j k)) (2 ^ k) :=
      sumR_congr' _ _ _ fun j hj => by rw [novN_succ_lt W k j hj]
    have e2 : sumR (fun j => s.getD (2 ^ k + j) 0 * FE2.ofK (novN W (2 ^ k + j) (k + 1))) (2 ^ k) =
        sumR (fun j => (s.drop (2 ^ k)).getD j 0 * FE2.ofK (novN W j k) * FE2.ofK (W.getD k 0)) (2 ^ k) := by
      refine sumR_congr' _ _ _ fun j hj => ?_
      rw [novN_succ_hi W k j hj, ← FE2.algebraMap_eq_ofK, ← FE2.algebraMap_eq_ofK, ← FE2.algebraMap_eq_ofK,
        map_mul, mul_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [novFoldB, Nat.one_shiftLeft, novFoldB_eq W k s, novFoldB_eq W k (s.drop (2 ^ k)), h2, sumR_add', e1, e2,
      fe2MulK_eq, sumR_mul']

/-- `novFoldB` with the size `n = 2^k` carried along (halved per level, no power or shift per call). -/
def novFoldN (W : List FK) : ℕ → ℕ → List FE2 → FE2
  | 0, _, s => s.headD 0
  | k + 1, n, s =>
    let h := n / 2
    novFoldN W k h s + FE2.mulK (novFoldN W k h (s.drop h)) (W.getD k 0)

theorem novFoldN_eq (W : List FK) : ∀ (k : ℕ) (s : List FE2), novFoldN W k (2 ^ k) s = novFoldB W k s
  | 0, _ => rfl
  | k + 1, s => by
    have h : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [novFoldN, novFoldB, h, novFoldN_eq W k s, novFoldN_eq W k, Nat.one_shiftLeft]

/-- `fpolyEvalF` on `novFoldB`. -/
def fpolyEvalB (τ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  let n := 2 ^ τ
  novFoldN W τ n s + highEvalF τ ℓ (s.drop n) W

theorem fpolyEvalB_eq : fpolyEvalB = fpolyEvalF := by
  funext τ ℓ s W
  rw [fpolyEvalB, fpolyEvalF, novFoldN_eq, novFoldB_eq]

theorem sumR_eq_sum' (f : ℕ → FE2) : ∀ n, sumR f n = ∑ j ∈ Finset.range n, f j
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq_sum' f n, Finset.sum_range_succ]

theorem prodLF_congr' : ∀ (n : ℕ) (a b : ℕ → FE2 → FE2), (∀ i, i < n → ∀ X, a i X = b i X) →
    ∀ y, prodLF a n y = prodLF b n y
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, h, y => by
    rw [prodLF, prodLF, h 0 (by omega), prodLF_congr' n (fun i => a (i + 1)) (fun i => b (i + 1))
      (fun i hi X => h (i + 1) (by omega) X) y.tail]

theorem prodLF_snoc' : ∀ (n : ℕ) (a : ℕ → FE2 → FE2) (y : List FE2),
    prodLF a (n + 1) y = prodLF a n y * a n (y.getD n 0)
  | 0, a, y => by
    show a 0 (y.headD 0) * 1 = 1 * a 0 (y.getD 0 0)
    cases y <;> simp
  | n + 1, a, y => by
    rw [prodLF, prodLF_snoc' n (fun i => a (i + 1)) y.tail, prodLF, mul_assoc]
    cases y <;> rfl

/-- The cube weight of index `j`: `∏_{i<κ} (bit i of j ? y_i : 1 - y_i)`. -/
def eqBitsF (κ j : ℕ) (y : List FE2) : FE2 := prodLF (fun i X => if j.testBit i then X else 1 - X) κ y

theorem mleLF_sumR (κ : ℕ) (s y : List FE2) :
    mleLF κ s y = sumR (fun j => s.getD j 0 * eqBitsF κ j y) (2 ^ κ) := by
  rw [sumR_eq_sum', ← Fin.sum_univ_eq_sum_range, mleLF]
  refine Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv κ) _ _ fun c => ?_
  rw [LeanVM.Protocol.Whir.bitsEquiv_val, eqBitsF]
  congr 1
  refine prodLF_congr' κ _ _ (fun i hi X => ?_) y
  rw [dif_pos hi, LeanVM.Protocol.Whir.testBit_bitsToNat c ⟨i, hi⟩]

/-- `mleLF` by halving on the top variable: `a + y_k (b - a)` for the halves' values `a`, `b`. -/
def mleFoldB (y : List FE2) : ℕ → List FE2 → FE2
  | 0, s => s.headD 0
  | k + 1, s =>
    let a := mleFoldB y k s
    let b := mleFoldB y k (s.drop (1 <<< k))
    a + m2B (y.getD k 0) (b - a)

theorem eqBitsF_two_pow_add (k j : ℕ) (y : List FE2) : eqBitsF k (2 ^ k + j) y = eqBitsF k j y :=
  prodLF_congr' k _ _ (fun i hi X => by rw [Nat.testBit_two_pow_add_gt hi]) y

theorem mleFoldB_eq (y : List FE2) : ∀ (k : ℕ) (s : List FE2),
    mleFoldB y k s = sumR (fun j => s.getD j 0 * eqBitsF k j y) (2 ^ k)
  | 0, s => by
    cases s with
    | nil => show (0 : FE2) = 0 + 0 * _; rw [zero_mul, zero_add]
    | cons a t => show a = 0 + a * 1; rw [zero_add, mul_one]
  | k + 1, s => by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have e1 : sumR (fun j => s.getD j 0 * eqBitsF (k + 1) j y) (2 ^ k) =
        sumR (fun j => s.getD j 0 * eqBitsF k j y * (1 - y.getD k 0)) (2 ^ k) :=
      sumR_congr' _ _ _ fun j hj => by
        rw [eqBitsF, prodLF_snoc', ← eqBitsF, Nat.testBit_lt_two_pow hj, mul_assoc]; rfl
    have e2 : sumR (fun j => s.getD (2 ^ k + j) 0 * eqBitsF (k + 1) (2 ^ k + j) y) (2 ^ k) =
        sumR (fun j => (s.drop (2 ^ k)).getD j 0 * eqBitsF k j y * y.getD k 0) (2 ^ k) := by
      refine sumR_congr' _ _ _ fun j hj => ?_
      rw [eqBitsF, prodLF_snoc', ← eqBitsF, eqBitsF_two_pow_add, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hj, mul_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rfl
    rw [mleFoldB, Nat.one_shiftLeft, mleFoldB_eq y k s, mleFoldB_eq y k (s.drop (2 ^ k)), h2, sumR_add', e1, e2,
      ← sumR_mul', ← sumR_mul', m2B_mul]
    ring

theorem mleFoldB_mleLF (κ : ℕ) (s y : List FE2) : mleFoldB y κ s = mleLF κ s y := by
  rw [mleFoldB_eq, mleLF_sumR]

theorem mleFoldB_fun (κ : ℕ) (s : List FE2) : (fun y => mleFoldB y κ s) = mleLF κ s :=
  funext fun y => mleFoldB_mleLF κ s y

/-! ## The instance with array-backed public words -/

/-- `iBdep` with the public words read off the header's byte arrays (`Cert.pwOfW`, as `inst6F`). -/
def iBfast (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, Cert.pwOfW (QD.pubBase base6.Ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase base6.Ti) a,
    accFix x⟩

theorem iBfast_eq : iBfast = iBdep := by
  funext x
  simp only [iBfast, iBdep, PhB.pwAOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]
  rfl

/-- **Copy B's public words at the deployed base**, built once per `(p_B, y_B)`. -/
def pwSdep (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase base6.Ti) a⟩

theorem pwSdep_f (x : Hdr) (pB : List FE2) (y : FE2) :
    (pwSdep x pB y).f = (iBdep x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := by
  simp only [pwSdep, iBdep, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

/-- The fast typed claims on the M2 twins. -/
def tyFfastB (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF base6.Ti o

theorem tyFfastB_eq : tyFfastB = tyFfast := rfl

/-- The run-time flag as one constant (evaluated once per process, as `guard6`). -/
def flagB : Bool := guard6 && regChkB base6.Ti

end Lvm6.V
