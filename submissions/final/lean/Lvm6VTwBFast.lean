-- New for H6 (shape B, helper L3); C12 (H+): the shape-B fast program on the deployed S1/M2 twins (as P17's `FB`,
-- `Lvm6VM2F`): the sumchecks on `fSumcheckB`, the caller and core on `fSpCaller6B`, the link's shift sum on
-- `contShiftHB`, the claims on `pcFB`/`laneSFB`/`cmTabFB`/`eqAboveFB`, the ring claims on `ringOfFB`, the opening's
-- levels on `fMidBWS`/`fFinBBWS` (L14: the slack ladder), and the public words off arrays (`Cert.pwOfW`, as `inst6F`). Every piece is proved
-- equal to its F-level twin, so `VSBfastB = VSBfast` and `VSBfast_eq` carries over.
import Lvm6VTwBReg
import Lvm6Cert

/-!
# The shape-B fast program on the M2 twins

* `cMBFB`, `cLinkBFB` (`b1-link`), `spSBFB`, `fSpongeBodyBB`, `fCommitBB`, `fZeroQ2B`, `fWireSumQ2HB`,
  `fHotRowsBB`, `fTypedProgBB`, `claimOfBHFB`, `fRingPhaseBB`, `fWhirPBB`, `claimsBFFB`, each with `_eq` to the
  F-level twin.
* `iBfast` (public words off arrays), `iBfast_eq : iBfast = iBdep`.
* **`fProgBB`**, `fProgBB_eq`, **`FBcB`**, `FBcB_eq`, **`VSBfastB`**, **`VSBfastB_eq : VSBfastB = VSBfast`**,
  **`VSBfastB_spec : VSBfastB = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

/-! ## Sponge -/

/-! ## The link's shift sum over row intervals, 64-row blocks at a time -/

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
  -- the block's first row and the rest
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

def contIvsB : List (ℕ × ℕ) := [(1, 4031), (7568, 31), (8033, 31), (8193, 4031), (15760, 31), (16225, 31)]

theorem range_map_add' (s n : ℕ) : (List.range n).map (s + ·) = List.range' s n := by
  rw [List.range'_eq_map_range]

theorem range'_map_add (s n k : ℕ) : (List.range' s n).map (· + k) = List.range' (s + k) n := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; omega

theorem ivRows_contIvsB : ivRows contIvsB = SPB.contRowsB := by
  have h1 : (List.range (4032 - 1)).map (· + 1) = List.range' 1 4031 := by
    rw [List.range'_eq_map_range]; exact List.map_congr_left fun i _ => by omega
  have h2 : (List.range 31).map (7567 + 1 + ·) = List.range' 7568 31 := range_map_add' _ _
  have h3 : (List.range 31).map (8032 + 1 + ·) = List.range' 8033 31 := range_map_add' _ _
  rw [SPB.contRowsB, KsH.rowsH, SP.contRows6, h1, h2, h3, List.map_append, List.map_append,
    range'_map_add, range'_map_add, range'_map_add]
  simp only [ivRows, contIvsB, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- `eq(X, a)` vanishes when a coordinate of `X` is `0` at a one bit of `a` (a missing coordinate reads `1`). -/
theorem eqAtF_eq_zero_of_getD {F : Type} [Field F] (X : List F) (a k : ℕ) (hz : X.getD k 1 = 0)
    (hb : a / 2 ^ k % 2 = 1) : E2V.eqAtF X a = 0 := by
  by_cases hk : k < X.length
  · exact eqAtF_eq_zero_of_bit X a k hk (by rwa [List.getD_eq_getElem _ _ hk] at hz) hb
  · rw [List.getD_eq_default _ _ (by omega)] at hz
    exact absurd hz one_ne_zero

/-- C34: claim 30's weight selects the stream slots 15 and 16 (lanes 30 to 33), so it is `0` at a point that
selects no lane from 28 on. -/
theorem cMBF_lowPat (ρ' lam : List FE2) (v : FE2) {x : List FE2} (hx : lowPatB x = true) :
    (cMBF ρ' lam v).f x = 0 := by
  simp only [lowPatB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
  obtain ⟨h22, h⟩ := hx
  have get (k : ℕ) (hk : k < 5) : ((x.take 23).drop 18).getD k 1 = x.getD (18 + k) 1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take]
    rw [if_pos (by omega)]
  have z0 : E2V.eqAtF ((x.take 23).drop 18) (SPB.streamSlotB 0) = 0 := by
    rcases h with (h | h) | h
    · exact eqAtF_eq_zero_of_getD _ _ 3 (by rw [get 3 (by norm_num)]; exact h) (by decide)
    · exact eqAtF_eq_zero_of_getD _ _ 2 (by rw [get 2 (by norm_num)]; exact h) (by decide)
    · exact eqAtF_eq_zero_of_getD _ _ 1 (by rw [get 1 (by norm_num)]; exact h) (by decide)
  have z1 : E2V.eqAtF ((x.take 23).drop 18) (SPB.streamSlotB 1) = 0 :=
    eqAtF_eq_zero_of_getD _ _ 4 (by rw [get 4 (by norm_num)]; exact h22) (by decide)
  simp only [cMBF, Finset.sum_range_succ, Finset.sum_range_zero, z0, z1, mul_zero, add_zero, zero_mul]


/-- Carry entries with an empty interval vanish, including those reached after a split. -/
theorem cmEmptyB (ρ lam Y : List FE2) (X L : ℕ) (i : Fin 72)
    (h : X + i.val / 2 % 2 = 0 ∨ L + i.val % 2 = 0) :
    (cmTabFB ρ lam Y X L).getD i.val 0 = 0 := by
  apply FE2.toE2_injective
  rw [cmTabFB_eq, cmTabF_spec Y ρ lam X L i.val i.isLt, toE2_zero']
  rcases h with h | h <;> simp [C44.cmTab, C44.cmF, h]

def cmSparseB (ρ lam : List FE2) : List FE2 → ℕ → ℕ → Array FE2
  | [], X, L => cmTabFB ρ lam [] X L
  | y :: Y, X, L =>
    let nxt := cmSparseB ρ.tail lam.tail Y (X / 2) (L / 2)
    let ws : Array FE2 := Array.ofFn (n := 8) fun k => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)
    Array.ofFn (n := 72) fun i =>
      let p := i.1 / 4 % 2
      let X' := X + i.1 / 2 % 2
      let L' := L + i.1 % 2
      if X' = 0 ∨ L' = 0 then 0 else
      m2B (ws.getD (4 * p + 0) 0) (nxt.getD (C44.cmIdx 0 0 (i.1 / 4) X' L' X L) 0) +
        m2B (ws.getD (4 * p + 1) 0) (nxt.getD (C44.cmIdx 0 1 (i.1 / 4) X' L' X L) 0) +
        (m2B (ws.getD (4 * p + 2) 0) (nxt.getD (C44.cmIdx 1 0 (i.1 / 4) X' L' X L) 0) +
        m2B (ws.getD (4 * p + 3) 0) (nxt.getD (C44.cmIdx 1 1 (i.1 / 4) X' L' X L) 0))

theorem cmSparseB_eq : ∀ (ρ lam Y : List FE2) (X L : ℕ),
    cmSparseB ρ lam Y X L = cmTabFB ρ lam Y X L
  | _, _, [], _, _ => rfl
  | ρ, lam, y :: Y, X, L => by
    rw [cmSparseB, cmSparseB_eq ρ.tail lam.tail Y, cmTabFB]
    congr 1
    funext i
    dsimp only
    split
    · rename_i h
      have hz := cmEmptyB ρ lam (y :: Y) X L i h
      rw [cmTabFB, ofFn_getD _ i.isLt] at hz
      exact hz.symm
    · rfl

def cMBFB (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    if lowPatB x then 0 else
    let xhi := (x.take 23).drop 18
    let r13 := [ρ'.getD 13 0]
    m2B (m2B (eqAtFB r13 0) (eqAtFB xhi (SPB.streamSlotB 0)) +
         m2B (eqAtFB r13 1) (eqAtFB xhi (SPB.streamSlotB 1)))
      ((cmSparseB (ρ'.take 13) lam ((x.take 23).take 18) 7168 17).getD 0 0), v⟩

theorem cMBFB_eq : cMBFB = cMBF := by
  funext ρ' lam v
  have body (x : List FE2) : (cMBFB ρ' lam v).f x = (cMBF ρ' lam v).f x := by
    by_cases hx : lowPatB x = true
    · rw [cMBF_lowPat ρ' lam v hx]
      simp only [cMBFB, hx, ↓reduceIte]
    · simp only [cMBFB, cMBF, hx, Bool.false_eq_true, ↓reduceIte, eqAtFB_eq, cmSparseB_eq, cmTabFB_eq, m2B_mul,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  show (⟨(cMBFB ρ' lam v).f, v⟩ : FClaim) = ⟨(cMBF ρ' lam v).f, v⟩
  rw [funext body]

/-- `b1-mid`: claim 2 on `eqPtFB`, `m2B` and the prebuilt slot table (`midWt9FB`). -/
def cOutBFB (r sl : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => m2B (eqPtFB r (x.take r.length)) (midWt9FB (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9)), v⟩

theorem cOutBFB_eq : cOutBFB = cOutBF := by
  funext r sl v
  simp only [cOutBFB, cOutBF, eqPtFB_eq, midWt9FB_eq, m2B_mul]

/-- `b1-link`: claim 4 on `m2B`, the rows' intervals (`contShiftIvB`), `laneSFB`, `cMBFB`. -/
def cLinkBFB (kc : List FE2) : FClaim :=
  ⟨fun x => m2B (contShiftIvB contIvsB (kc.take 14) (x.take 14))
        ((laneSFB (kc.drop 14) [] 200 25 9 0).f (x.drop 14)) +
      (laneSFB (kc.drop 14) (kc.take 14) 0 25 9 0).f x + (cMBFB (kc.take 14) (kc.drop 14) 0).f x +
      m2B (selXF 10 ((kc.take 14).take 13))
        ((laneSFB (kc.drop 14) ((kc.take 14).take 10 ++ [(kc.take 14).getD 13 0]) 1824 17 12 0).f x), 0⟩

theorem cLinkBFB_eq : cLinkBFB = cLinkBF := by
  funext kc
  simp only [cLinkBFB, cLinkBF, laneSFB_eq, cMBFB_eq, m2B_mul, contShiftIvB_eq, contShiftHB_eq, contShiftH_eq,
    ivRows_contIvsB]

def spSBFB (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    cOutBFB o.1 o.2.2.1.sl o.2.2.1.cout ::
      (laneSFB (o.2.1.drop 1) o.1 200 25 9 (o.2.1.getD 0 0) :: [cLinkBFB kc]))

theorem spSBFB_eq : spSBFB = spSBF := by
  funext o kc
  simp only [spSBFB, spSBF, laneSFB_eq, cLinkBFB_eq, cOutBFB_eq]

def fSpongeBodyBB : VF PhF :=
  VF.bind (fSpCaller6MultiB 14) fun o => VF.bind (fE2Samples gC1 (13 + 1 + 5)) fun kc => VF.pure (spSBFB o kc)

theorem fSpongeBodyBB_eq : fSpongeBodyBB = fSpongeBodyB := by
  simp only [fSpongeBodyBB, fSpongeBodyB, fSpCaller6MultiB_eq, spSBFB_eq]

/-! ## Commitment -/

def fCommitBB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcFB (z.take P17B.M, y), pcFB (z.drop P17B.M, y'))

theorem fCommitBB_eq : fCommitBB = fCommitB := by
  simp only [fCommitBB, fCommitB, pcFB_eq]

/-! ## Typed phase -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroQ2B_eq : fZeroQ2B = fZeroQ2 := by
  simp only [fZeroQ2B, fZeroQ2, fSumcheckB_eq]

/-- `fWireSumQ2H` on `fSumcheckB`. -/
def fWireSumQ2HB (v : List FE2) (S : FE2) : VF WireOutHF :=
  VF.bind (fE2SampleN gGamma 2) fun gr =>
  VF.bind (fSumcheckB gWire (wBatchF (gr.getD 0 0) v + gr.getD 1 0 * S) 3 (List.replicate (yVars + 1) none))
    fun rf => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 1) fun rv => VF.bind (fE2Reads 1) fun m =>
      VF.pure ((gr.getD 0 0, gr.getD 1 0), rf, vs, rv, m.getD 0 0)

theorem fWireSumQ2HB_eq : fWireSumQ2HB = fWireSumQ2H := by
  funext v S
  simp only [fWireSumQ2HB, fWireSumQ2H, fSumcheckB_eq]

/-- `fHotRowsB` on `fSumcheckB`. -/
def fHotRowsBB (τ rj : List FE2) (access : FE2) : VF SliceF :=
  VF.bind (fE2SampleN PhBTab.gHotA PhBTab.hotD) fun α =>
  VF.bind (fSumcheckB PhBTab.gHotR (rowsStartF access α rj) (PhBTab.hotD + 1) (τ.map some)) fun lv =>
  VF.bind (fE2Reads 28) fun sent =>
  let sl := PhBTab.expandHot sent
  VF.guard (decide (lv.2 = rowsFinF sl α rj)) (VF.pure ⟨lv.1 ++ selPtF PhBTab.ptrBlk 11, sl⟩)

theorem fHotRowsBB_eq : fHotRowsBB = fHotRowsB := by
  funext τ rj access
  simp only [fHotRowsBB, fHotRowsB, fSumcheckB_eq]

/-- `fTypedProgB` on the M2 sumchecks. -/
def fTypedProgBB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (_tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z => VF.bind fHotLinkB fun lk =>
  VF.bind (fWireSumQ2HB z.2 (lk.2 + lk.1.getD (PhBTab.hotM + 1) 0 * readPubF (lk.1.take PhBTab.hotM))) fun w =>
  VF.bind (fAccProgB ev (Lvm6.Q2.facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.bind (fHotAccessB lk.1 w.1.2 w.2.1.2 (wGF w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
      virtBF Ti pwA pwBF (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1) fun access =>
  VF.bind (fHotRowsBB (lk.1.take PhBTab.hotM) (w.2.1.1.take PhBTab.hotW) access) fun ptr =>
  VF.pure ⟨w.2.1.1, w.2.2.2.1, [readClaimBF (lk.1.take PhBTab.hotM) (lk.1.getD PhBTab.hotM 0) lk.2,
    seedClaimBF (w.2.1.1.take PhBTab.hotW) w.2.2.2.2], ptr⟩

theorem fTypedProgBB_eq : fTypedProgBB = fTypedProgB := by
  funext Ti ev pwA pwBF tabs acc pB
  simp only [fTypedProgBB, fTypedProgB, fZeroQ2B_eq, fWireSumQ2HB_eq, fHotRowsBB_eq]

def claimsBFFB (Ti : TInst6) (o : OutBF) : List FClaim := claimsBFF Ti o

theorem claimsBFFB_eq : claimsBFFB = claimsBFF := rfl

/-! ## Ring and opening -/

/-! ### C34: a ring claim on a slice whose coordinates 19, 20 and 21 are set -/

theorem prodFold_zero {F : Type} [Field F] : ∀ l : List (F × F),
    l.foldl (fun product (p : F × F) => product * (1 + p.1 + p.2)) 0 = 0
  | [] => rfl
  | _ :: l => by rw [List.foldl_cons, zero_mul]; exact prodFold_zero l

theorem prodFold_eq_zero {F : Type} [Field F] : ∀ (l : List (F × F)) (c : F) (p : F × F), p ∈ l →
    1 + p.1 + p.2 = 0 → l.foldl (fun product (p : F × F) => product * (1 + p.1 + p.2)) c = 0
  | [], _, _, hp, _ => absurd hp List.not_mem_nil
  | q :: l, c, p, hp, hz => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hl
    · rw [hz, mul_zero]
      exact prodFold_zero l
    · exact prodFold_eq_zero l _ p hl hz

theorem ringFold_fst {F : Type} [Field F] [CharP F 2] (rp : List F) (n : ℕ) (hn' : n < rp.length)
    (h0 : rp[n] = 0) : ∀ (cs : List F) (acc : F) (r : List F) (hn : n < r.length), r[n] = 1 →
      (cs.foldl (fun (acc : F × List F) c =>
        let product := (List.zip acc.2 rp).foldl (fun product (p : F × F) => product * (1 + p.1 + p.2)) c
        (acc.1 + product, acc.2.map fun value => value * value)) (acc, r)).1 = acc
  | [], _, _, _, _ => rfl
  | c :: cs, acc, r, hn, h1 => by
    rw [List.foldl_cons]
    have mem : (r[n], rp[n]) ∈ List.zip r rp :=
      List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
    have z : (List.zip r rp).foldl (fun product (p : F × F) => product * (1 + p.1 + p.2)) c = 0 :=
      prodFold_eq_zero _ c _ mem (by
        show 1 + r[n] + rp[n] = 0
        rw [h1, h0, add_zero]
        exact CharTwo.add_self_eq_zero 1)
    dsimp only
    rw [z, add_zero]
    exact ringFold_fst rp n hn' h0 cs acc (r.map fun value => value * value) (by rw [List.length_map]; exact hn)
      (by rw [List.getElem_map, h1, mul_one])

/-- `ring_weight(r, r', c)` is `0` when a coordinate of `r` is `1` where `r'` is `0`: every product has the factor
`1 + 1 + 0`. -/
theorem ringWeight_eq_zero {F : Type} [Field F] [CharP F 2] (r rp cs : List F) (n : ℕ) (hn : n < r.length)
    (hn' : n < rp.length) (h1 : r[n] = 1) (h0 : rp[n] = 0) : Lvm6.Ring.ringWeight r rp cs = 0 := by
  unfold Lvm6.Ring.ringWeight
  exact ringFold_fst rp n hn' h0 cs 0 r hn h1

/-- The slice's coordinates 19, 20 and 21 are `1` (the lookup's pointer slice, in lane 28, has them so and its
coordinate 22 equal to `0`; the vanishing below needs the three alone). -/
def ptrHighB (pt : List FE2) : Bool :=
  decide (pt.getD 19 0 = 1) && decide (pt.getD 20 0 = 1) && decide (pt.getD 21 0 = 1)

theorem ringOfF_lowPat (c : SliceF) (f g : List FE2) {x : List FE2} (hp : ptrHighB c.pt = true)
    (hx : lowPatB x = true) : (ringOfF c f g).f x = 0 := by
  simp only [ptrHighB, Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [lowPatB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨p19, p20⟩, p21⟩ := hp
  obtain ⟨-, hx⟩ := hx
  have key (j : ℕ) (hp : c.pt.getD j 0 = 1) (hz : x.getD j 1 = 0) :
      Lvm6.Ring.ringWeight c.pt (x.take c.pt.length) (Lvm6.Ring.ringCoefficients f g) = 0 := by
    have hj : j < c.pt.length := by
      by_contra hn
      rw [List.getD_eq_default _ _ (by omega)] at hp
      exact zero_ne_one hp
    have hjx : j < x.length := by
      by_contra hn
      rw [List.getD_eq_default _ _ (by omega)] at hz
      exact one_ne_zero hz
    rw [List.getD_eq_getElem _ _ hj] at hp
    rw [List.getD_eq_getElem _ _ hjx] at hz
    exact ringWeight_eq_zero _ _ _ j hj (by rw [List.length_take]; omega) hp (by rw [List.getElem_take]; exact hz)
  have z : Lvm6.Ring.ringWeight c.pt (x.take c.pt.length) (Lvm6.Ring.ringCoefficients f g) = 0 := by
    rcases hx with (h | h) | h
    · exact key 21 p21 h
    · exact key 20 p20 h
    · exact key 19 p19 h
  simp only [ringOfF, z, mul_zero]

/-- C34: `ringOfFB`, `0` without work at a point that selects no lane from 28 on when the slice's coordinates 19,
20 and 21 are `1` (`ptrHighB`: the lookup's pointer slice). -/
def ringOfFG (c : SliceF) (f g : List FE2) : FClaim :=
  let base := ringOfFB c f g
  let high := ptrHighB c.pt
  ⟨fun x => if high && lowPatB x then 0 else base.f x, base.v⟩

theorem ringOfFG_eq : ringOfFG = ringOfF := by
  funext c f g
  have body (x : List FE2) : (ringOfFG c f g).f x = (ringOfF c f g).f x := by
    by_cases guard : (ptrHighB c.pt && lowPatB x) = true
    · have parts := guard
      rw [Bool.and_eq_true] at parts
      rw [ringOfF_lowPat c f g parts.1 parts.2]
      simp only [ringOfFG, guard, ↓reduceIte]
    · simp only [ringOfFG, guard, Bool.false_eq_true, ↓reduceIte, ringOfFB_eq]
  show (⟨(ringOfFG c f g).f, (ringOfFB c f g).v⟩ : FClaim) = ringOfF c f g
  rw [funext body, ringOfFB_eq]

/-- `claimOfBHF` on `ringOfFB` (the pointer slice through `ringOfFG`). -/
def claimOfBHFB (s p : SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ ringOfFB s o.1.2.1 o.1.2.2 :: st.drop 2 ++ [ringOfFG p o.1.1.1 o.1.1.2])

/-- `fRingPhaseB` on `claimOfBHFB`. -/
def fRingPhaseBB (sh : Lvm6.Shape) (s p : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 3) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64 ∧ s.pt.length = sh.M ∧ p.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHFB s p st (ringOut6F as)))

theorem fRingPhaseBB_eq : fRingPhaseBB = fRingPhaseB := by
  funext sh s p st
  simp only [fRingPhaseBB, fRingPhaseB, claimOfBHFB, claimOfBHF, ringOfFB_eq, ringOfFG_eq]

/-- `glueF2` over `colGoB` and `nwFH`. -/
def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFB2_eq : glueFB2 = glueF2 := by
  funext ko t φ zv lam pk y
  simp only [glueFB2, glueF2, colGoB_eq, colGo_eq, nwFH_eq]

def fMidBWS (TF TO TQ wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidBWS_eq : fMidBWS = fMidWS := by
  funext TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ
  simp only [fMidBWS, fMidWS, valsMidFB_eq, valsMidFH_eq, glueFB2_eq]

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

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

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

/-- `fpolyEvalG` on `novFoldB`. -/
def fpolyEvalB (τ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  let n := 2 ^ τ
  novFoldN W τ n s + highEvalF τ ℓ (s.drop n) W

theorem fpolyEvalB_eq : fpolyEvalB = fpolyEvalG := by
  funext τ ℓ s W
  rw [fpolyEvalB, fpolyEvalG_def, novFoldN_eq, novFoldB_eq]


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

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalB τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

theorem finRowsOKBW_eq : finRowsOKBW = finRowsOKW := by
  funext ℓ h c t τ π rs s qv r
  simp only [finRowsOKBW, finRowsOKW, foldRowFB_eq, nwFH_eq, fpolyEvalB_eq]

def fFinBBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF ℓ rs ++ y)) (fun y => mleFoldB y τ s) τ [] (foldsCF ℓ rs σ) π tr
    else none

theorem fFinBBWS_eq : fFinBBWS = fFinBWS := by
  funext TF TQ i ℓ h c t kq τ φ σ
  simp only [fFinBBWS, fFinBWS, finRowsOKBW_eq, mleFoldB_fun]

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBWS 4549295677704582 (2 ^ 64) 375786886298097 32 0 16 6 21 19 9 57 6 true
    (fMidBWS 6270746334302975 (2 ^ 64) 556733635329006 64 1 12 4 19 16 6 38 6 false
      (fFinBBWS 35319258346818069 726108572626799 2 5 16 8 29 3 8))
    (fun y => Whir.transposeWeight f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

/-! ## The instance with array-backed public words -/

/-- `iBdep` with the public words read off the header's byte arrays (`Cert.pwOfW`, as `inst6F`). -/
def iBfast (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, Cert.pwOfW (QD.pubBase base6.Ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase base6.Ti) a,
    tabsB, accFix x⟩

theorem iBfast_eq : iBfast = iBdep := by
  funext x
  simp only [iBfast, iBdep, PhB.pwAOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]
  rfl

/-! ## Copy B's public words as a value -/

/-- A word function held in a structure: a value built once (the compiler raises the arity of a function-valued
lambda, which would rebuild copy B's header bytes at every word read). -/
structure PwFn where
  /-- The public words. -/
  f : ℕ → FK

/-- `virtBF` with copy B's words given as a `PwFn` value per `y`. -/
def virtBFS (Ti : TInst6) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (ry : List FE2) (ty y : FE2) : FE2 :=
  eqAtF [ty] 0 * virtF Ti pwA ry + eqAtF [ty] 1 * virtF Ti (pwBS y).f ry

end Lvm6.V


namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

/-- `fAccProgB` (no-fold: no `top3`). -/
abbrev fAccProgBB := fAccProgB

theorem fAccProgBB_eq : fAccProgBB = fAccProgB := rfl

section VirtB
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)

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

/-- `virtBF` with the shared parts (the `eq` kernel of `r_y^{<10}`, the high factor, the `1` regions) built once
for both copies, on `m2B`. -/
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

section SeedRead
open Lvm.E2V
open Lvm6.Node.Mb (seedBlocks6)

/-- The seed blocks as an array (a closed term, built once). -/
def seedBlocksArr : Array ℕ := seedBlocks6.toArray

/-- Split the 19-coordinate seed address into three short equality tables. -/
def seedTablesB (x : List FE2) : Array FE2 × Array FE2 × Array FE2 :=
  (kerF (x.take 7), kerF ((x.drop 7).take 6), kerF (x.drop 13))

@[inline] def seedAtB (x : List FE2) (tab : Array FE2 × Array FE2 × Array FE2) (i : ℕ) : FE2 :=
  if x.length = 19 then
    m2B (tab.1.getD (i % 128) 0) (m2B (tab.2.1.getD (i / 128 % 64) 0) (tab.2.2.getD (i / 128 / 64 % 64) 0))
  else eqAtFB x i

theorem seedAtB_eq (x : List FE2) (i : ℕ) : seedAtB x (seedTablesB x) i = eqAtF x i := by
  unfold seedAtB
  split
  · rename_i hx
    have hl : (x.take 7).length = 7 := by simp [hx]
    have hm : ((x.drop 7).take 6).length = 6 := by simp [hx]
    have hh : (x.drop 13).length = 6 := by simp [hx]
    simp only [seedTablesB, m2B_mul]
    rw [kerF_getD _ _ (by rw [hl]; exact Nat.mod_lt _ (by decide)),
        kerF_getD _ _ (by rw [hm]; exact Nat.mod_lt _ (by decide)),
        kerF_getD _ _ (by rw [hh]; exact Nat.mod_lt _ (by decide))]
    conv_rhs => rw [← List.take_append_drop 7 x, eqAtF_append, hl,
      ← List.take_append_drop 6 (x.drop 7), eqAtF_append, hm, List.drop_drop]
    rw [eqAtF_mod (x.take 7) i, hl, eqAtF_mod ((x.drop 7).take 6) (i / 2 ^ 7), hm,
      eqAtF_mod (x.drop 13) (i / 2 ^ 7 / 2 ^ 6), hh]
    rfl
  · exact eqAtFB_eq _ _

/-- C34: the index `a` of a block of `2^w` words lies in lanes 28 and above: bit 22 of its first word is set, or
bits 19, 20 and 21 are. -/
def highIdxB (w a : ℕ) : Bool :=
  decide (a / 2 ^ (22 - w) % 2 = 1) ||
    (decide (a / 2 ^ (21 - w) % 2 = 1) && decide (a / 2 ^ (20 - w) % 2 = 1) && decide (a / 2 ^ (19 - w) % 2 = 1))

/-- At a point that selects no lane from 28 on, `eq(X[w..], a)` is `0` for a block index `a` of those lanes. -/
theorem eqAtF_drop_lowPat {X : List FE2} (hX : lowPatB X = true) {w a : ℕ} (hw : w ≤ 19)
    (ha : highIdxB w a = true) : E2V.eqAtF (X.drop w) a = 0 := by
  simp only [lowPatB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hX
  simp only [highIdxB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  obtain ⟨h22, h⟩ := hX
  have get (j : ℕ) (hj : w ≤ j) : (X.drop w).getD (j - w) 1 = X.getD j 1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show w + (j - w) = j by omega]
  rcases ha with top | ⟨⟨b21, b20⟩, b19⟩
  · exact eqAtF_eq_zero_of_getD _ _ (22 - w) (by rw [get 22 (by omega)]; exact h22) top
  · rcases h with (h | h) | h
    · exact eqAtF_eq_zero_of_getD _ _ (21 - w) (by rw [get 21 (by omega)]; exact h) b21
    · exact eqAtF_eq_zero_of_getD _ _ (20 - w) (by rw [get 20 (by omega)]; exact h) b20
    · exact eqAtF_eq_zero_of_getD _ _ (19 - w) (by rw [get 19 (by omega)]; exact h) b19

/-- C34 (a closed term): every seed block of both copies lies in lanes 28 and above. -/
def seedHighB : Bool :=
  (List.range 2).all fun t => (List.range seedBlocks6.length).all fun b =>
    highIdxB 4 (NodeB.stB t (16 * seedBlocksArr.getD b 0) / 16)

/-- `seedWG` on `m2B`: the low factor `eqSumF 4` hoisted, the `rj` factor off its `eq` kernel; C34: `0` at a point
that selects no lane from 28 on (`seedHighB`). -/
def seedWGB (rj X : List FE2) : FE2 :=
  if lowPatB X && seedHighB then 0 else
  let r := rj.drop 4
  let K := kerF r
  let bnd := 1 <<< r.length
  let x := X.drop 4
  let tab := seedTablesB x
  m2B (eqSumF 4 (rj.take 4) (X.take 4))
    (sumR (fun t => sumR (fun b => m2B (klF K bnd r (b + 128 * t))
      (seedAtB x tab (NodeB.stB t (16 * seedBlocksArr.getD b 0) / 16))) seedBlocks6.length) 2)

theorem seedWGB_eq (rj X : List FE2) : seedWGB rj X = seedWG rj X := by
  have hK : ∀ i, klF (kerF (rj.drop 4)) (2 ^ (rj.drop 4).length) (rj.drop 4) i = eqAtF (rj.drop 4) i :=
    klF_eq _ _ _ (Or.inl ⟨kerF_eq _, rfl⟩)
  have hA : ∀ b, seedBlocksArr.getD b 0 = seedBlocks6.getD b 0 := fun b => by
    simp [seedBlocksArr, List.getD_eq_getElem?_getD]
  by_cases guard : (lowPatB X && seedHighB) = true
  · rw [seedWGB, if_pos guard]
    rw [Bool.and_eq_true] at guard
    obtain ⟨hX, hH⟩ := guard
    simp only [seedHighB, List.all_eq_true, List.mem_range] at hH
    symm
    unfold seedWG
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun b hb => ?_
    have high := hH t (Finset.mem_range.mp ht) b (Finset.mem_range.mp hb)
    rw [hA b] at high
    rw [eqAtF_drop_lowPat hX (by norm_num) high, mul_zero]
  rw [seedWGB, if_neg guard]
  simp only [seedWG, Nat.one_shiftLeft, hK, hA, seedAtB_eq, m2B_mul, sumR_eq_sum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  ring


/-- `hotReadsVA` with its indices pre-divided (a closed term): `(τ, u0 / 2^τ, val / 2^τ, addr / 2^τ)`. -/
def hotReadsPre : List (ℕ × ℕ × ℕ × ℕ) :=
  hotReadsVA.map fun p => (p.1.τ, p.1.u0 / 2 ^ p.1.τ, p.2.1 / 2 ^ p.1.τ, p.2.2 / 2 ^ p.1.τ)

/-- C34 (a closed term): every lookup table's value and address blocks lie in lanes 28 and above. -/
def hotHighB : Bool :=
  hotReadsPre.all fun q => decide (q.1 ≤ 19) && highIdxB q.1 q.2.2.1 && highIdxB q.1 q.2.2.2

/-- `readWGc` on `m2B`, `eqAtFB`; C34: `0` at a point that selects no lane from 28 on (`hotHighB`). -/
def readWGB (τ : List FE2) (γh : FE2) (X : List FE2) : FE2 :=
  if lowPatB X && hotHighB then 0 else
  (hotReadsPre.map fun q =>
    let xd := X.drop q.1
    m2B (m2B (eqAtFB (τ.drop q.1) q.2.1) (eqSumF q.1 (τ.take q.1) (X.take q.1)))
      (eqAtFB xd q.2.2.1 + m2B γh (eqAtFB xd q.2.2.2))).sum

theorem readWGB_eq (τ : List FE2) (γh : FE2) (X : List FE2) : readWGB τ γh X = readWGc τ γh X := by
  by_cases guard : (lowPatB X && hotHighB) = true
  · rw [readWGB, if_pos guard]
    rw [Bool.and_eq_true] at guard
    obtain ⟨hX, hH⟩ := guard
    simp only [hotHighB, hotReadsPre, List.all_map, List.all_eq_true, Function.comp_apply, Bool.and_eq_true,
      decide_eq_true_eq] at hH
    symm
    unfold readWGc
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨hw, hv⟩, ha⟩ := hH p hp
    rw [eqAtF_drop_lowPat hX hw hv, eqAtF_drop_lowPat hX hw ha, mul_zero, add_zero, mul_zero]
  · rw [readWGB, if_neg guard]
    simp only [readWGc, hotReadsPre, List.map_map, Function.comp_def, eqAtFB_eq, m2B_mul]

def readClaimBFB (τ : List FE2) (γh v : FE2) : FClaim := ⟨readWGB τ γh, v⟩
def seedClaimBFB (rj : List FE2) (v : FE2) : FClaim := ⟨seedWGB rj, v⟩

theorem readClaimBFB_eq : readClaimBFB = readClaimBF := by
  funext τ γh v
  simp only [readClaimBFB, readClaimBF, funext (readWGB_eq τ γh)]

theorem seedClaimBFB_eq : seedClaimBFB = seedClaimBF := by
  funext rj v
  simp only [seedClaimBFB, seedClaimBF, funext (seedWGB_eq rj)]

end SeedRead

/-- `fTypedProgBB` with copy B's words as `PwFn` values. -/
def fTypedProgBBS (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (_tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z => VF.bind fHotLinkB fun lk =>
  VF.bind (fWireSumQ2HB z.2 (lk.2 + lk.1.getD (PhBTab.hotM + 1) 0 * readPubF (lk.1.take PhBTab.hotM))) fun w =>
  VF.bind (fAccProgBB ev (Lvm6.Q2.facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.bind (fHotAccessB lk.1 w.1.2 w.2.1.2 (wGF w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
      virtBFSB Ti pwA pwBS (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1) fun access =>
  VF.bind (fHotRowsBB (lk.1.take PhBTab.hotM) (w.2.1.1.take PhBTab.hotW) access) fun ptr =>
  VF.pure ⟨w.2.1.1, w.2.2.2.1, [readClaimBFB (lk.1.take PhBTab.hotM) (lk.1.getD PhBTab.hotM 0) lk.2,
    seedClaimBFB (w.2.1.1.take PhBTab.hotW) w.2.2.2.2], ptr⟩

theorem fTypedProgBBS_eq (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBS : FE2 → PwFn) (tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) :
    fTypedProgBBS Ti ev pwA pwBS tabs acc pB = fTypedProgBB Ti ev pwA (fun y => (pwBS y).f) tabs acc pB := by
  unfold fTypedProgBBS fTypedProgBB
  rw [readClaimBFB_eq, seedClaimBFB_eq]
  simp only [virtBFSB_eq, fAccProgBB_eq]

/-- **Copy B's public words at the deployed base**, built once per `(p_B, y_B)`. -/
def pwSdep (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase base6.Ti) a⟩

theorem pwSdep_f (x : Hdr) (pB : List FE2) (y : FE2) :
    (pwSdep x pB y).f = (iBdep x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := by
  simp only [pwSdep, iBdep, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

/-! ## The program, the decision, the runner -/

def fRestBB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBBS i.Ti ev i.pwA pwBS i.tabs (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB) fun o =>
  VF.guard (decide (2 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B s.1 o.ptr (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c => fRestBB (iB x) ev (tyF x) (pwS x pB) pB c.1 c.2

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    fProgBB iB ev tyF pwS = fProgB iB ev tyF := by
  funext x
  unfold fProgBB fProgB fRestBB fRestB
  have e : ∀ pB, (fun y => (pwS x pB y).f) = (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :=
    fun pB => funext fun y => h x pB y
  simp only [fTypedProgBBS_eq, e, fCommitBB_eq, fSpongeBodyBB_eq, fTypedProgBB_eq, fRingPhaseBB_eq, fWhirPBB_eq]

def FBcB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcB iB ev tyF pwS = FBc iB ev tyF := by
  funext π acc
  simp only [FBcB, FBc, fProgBB_eq iB ev tyF pwS h]
  rfl

/-- The fast typed claims on the M2 twins. -/
def tyFfastB (_x : Hdr) (o : OutBF) : List FClaim := claimsBFFB base6.Ti o

/-- The run-time flag as one constant (evaluated once per process, as `guard6`). -/
def flagB : Bool := guard6 && PhBTab.capInB && regChkB base6.Ti

/-- **The deployed shape-B runner on the M2 twins.** -/
def VSBfastB : Lvm.T.SProg :=
  fun vk c π => if flagB = true then
    VS6M Cert.magicB (toVB P17B) (FBcB iBfast base6.P.eval8 tyFfastB pwSdep) vk c π else OProg.ret false

theorem tyFfastB_eq : tyFfastB = tyFfast := by
  funext x o
  simp only [tyFfastB, tyFfast, claimsBFFB_eq]

theorem VSBfastB_eq : VSBfastB = VSBfast := by
  funext vk c π
  have e : FBcB iBfast base6.P.eval8 tyFfastB pwSdep = FBc iBdep base6.P.eval8 tyFfast := by
    rw [FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f), iBfast_eq, tyFfastB_eq]
  simp only [VSBfastB, VSBfast, VSBc, flagB, e]

theorem VSBfastB_spec : VSBfastB = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep := by
  rw [VSBfastB_eq, VSBfast_eq]

end Lvm6.V
