-- Fast M2 twins of the shape-B phases (`A3b`: `M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words,
-- `7,168`-row `D = 4, S = 6` `080` sponge, asymmetric two-half link, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`,
-- `4×8` `Ring32` 13 draws, `liftTowerF`).
import Lvm6VTwBReg
import Lvm6Cert

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF)
open Finset

/-! ## Sponge link shift sum over 64-row blocks -/

theorem foldl_add_sumF {α : Type} (F : α → FE2) : ∀ (rows : List α) (acc : FE2),
    rows.foldl (fun acc i => acc + F i) acc = acc + (rows.map F).sum
  | [], acc => by simp
  | i :: rows, acc => by rw [List.foldl_cons, foldl_add_sumF F rows, List.map_cons, List.sum_cons, add_assoc]

def ivGo (F : ℕ → FE2) (blk : ℕ → FE2) (fast : ℕ → Bool) : ℕ → ℕ → ℕ → FE2
  | 0, _, _ => 0
  | fuel + 1, s, n =>
    if n = 0 then 0
    else if s % 64 = 0 ∧ 64 ≤ n ∧ fast s = true then blk (s / 64) + ivGo F blk fast fuel (s + 64) (n - 64)
    else F s + ivGo F blk fast fuel (s + 1) (n - 1)

theorem ivGo_eq (F : ℕ → FE2) (blk : ℕ → FE2) (fast : ℕ → Bool)
    (hblk : ∀ s, s % 64 = 0 → fast s = true → blk (s / 64) = ((List.range' s 64).map F).sum) :
    ∀ fuel s n, n ≤ fuel → ivGo F blk fast fuel s n = ((List.range' s n).map F).sum
  | 0, s, n, h => by rw [Nat.le_zero.mp h]; rfl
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

/-- Continuation intervals of `SPB.contRowsB = contRows6 ++ contRowsLeaf.map (+ 4096)`:
Copy 0 (`B = 2954`, `K1 = 3471`, `K2 = 3936`) + Copy 1 (`B = 2066`, `K1 = 2959`, shifted by `+ 4096`). -/
def contIvsB : List (ℕ × ℕ) := [(1, 2953), (3472, 31), (3937, 31), (4097, 2065), (7056, 31)]

theorem range_map_add' (s n : ℕ) : (List.range n).map (s + ·) = List.range' s n := by
  rw [List.range'_eq_map_range]

theorem range'_map_add (s n k : ℕ) : (List.range' s n).map (· + k) = List.range' (s + k) n := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp]; omega

theorem ivRows_contIvsB : ivRows contIvsB = SPB.contRowsB := by
  have h1 : (List.range (2954 - 1)).map (· + 1) = List.range' 1 2953 := by
    rw [List.range'_eq_map_range]; exact List.map_congr_left fun i _ => by omega
  have h2 : (List.range 31).map (3471 + 1 + ·) = List.range' 3472 31 := range_map_add' _ _
  have h3 : (List.range 31).map (3936 + 1 + ·) = List.range' 3937 31 := range_map_add' _ _
  rw [SPB.contRowsB, SP.contRows6, Lvm6.Leaf.Asm.contRowsLeaf, h1, h2, h3, List.map_append,
    range'_map_add, range'_map_add]
  simp only [ivRows, contIvsB, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-! ## Sponge body on M2 twins (`M_32 = 22`, `7,168`-row `D = 4, S = 6`, `liftTowerF`) -/

def eqMask7B (r3 x3 : List FE2) : FE2 :=
  ∑ u ∈ range 7, m2B (eqAtFB r3 u) (eqAtFB x3 u)

theorem eqMask7B_eq : eqMask7B = eqMask7 := by
  funext r3 x3
  simp only [eqMask7B, eqMask7, eqAtFB_eq, m2B_mul]

def cMBFB (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    let xlo := (x.take 21).take 16
    let xhi := (x.take 21).drop 16
    let r12 := [ρ'.getD 12 0]
    let rlo := ρ'.take 12
    m2B (m2B (eqAtFB r12 0) (eqAtFB xhi (SPB.streamSlotB 0)))
        ((cmTabFB rlo lam xlo 3072 17).getD 0 0) +
    m2B (m2B (eqAtFB r12 1) (eqAtFB xhi (SPB.streamSlotB 1)))
        ((cmTabFB rlo lam xlo 2560 17).getD 0 0), v⟩

theorem cMBFB_eq : cMBFB = cMBF := by
  funext ρ' lam v
  simp only [cMBFB, cMBF, eqAtFB_eq, cmTabFB_eq, m2B_mul]

def cInBFB (kc : List FE2) : FClaim :=
  ⟨fun x =>
    let rLo := kc.take 10
    let xHi := x.drop rLo.length
    m2B (m2B (eqPtFB rLo (x.take rLo.length)) (eqMask7B ((kc.take 13).drop 10) (xHi.take 3)))
      ((laneSFB (kc.drop 13) [] 0 25 8 0).f (xHi.drop 3)), 0⟩

theorem cInBFB_eq : cInBFB = cInBF := by
  funext kc
  simp only [cInBFB, cInBF, eqPtFB_eq, eqMask7B_eq, laneSFB_eq, m2B_mul]

def cLinkBFB (kc : List FE2) : FClaim :=
  let ρ := kc.take 13
  let lam := kc.drop 13
  ⟨fun x =>
    m2B (contShiftIvB contIvsB ρ (x.take 13)) ((laneSFB lam [] 150 25 8 0).f (x.drop 13)) +
    (cInBFB kc).f x + (cMBFB ρ lam 0).f x +
    m2B (SPB.selX0B ρ) ((laneSFB lam (ρ.take 10 ++ [0]) 704 17 10 0).f x) +
    m2B (SPB.selX1B ρ) ((laneSFB lam (ρ.take 9 ++ [0, 1]) 704 17 10 0).f x), 0⟩

theorem cLinkBFB_eq : cLinkBFB = cLinkBF := by
  funext kc
  simp only [cLinkBFB, cLinkBF, laneSFB_eq, cInBFB_eq, cMBFB_eq, m2B_mul, contShiftIvB_eq, contShiftHB_eq,
    contShiftH_eq, ivRows_contIvsB]

def spSBFB (o : KClaimF × KClaimF) (kc : List FE2) : PhF32 :=
  (o, [liftTowerF (cLinkBFB kc)])

theorem spSBFB_eq : spSBFB = spSBF := by
  funext o kc
  simp only [spSBFB, spSBF, cLinkBFB_eq]

def fSpongeBodyBB : VF PhF32 :=
  VF.bind (VBMulti.fSpCaller6MultiB 13) fun o =>
  VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc =>
  VF.pure (spSBFB o kc)

theorem fSpongeBodyBB_eq : fSpongeBodyBB = fSpongeBodyB := by
  simp only [fSpongeBodyBB, fSpongeBodyB, VBMulti.fSpCaller6MultiB_eq, spSBFB_eq]

/-! ## Commitment (no `.B` separator) -/

def fCommitBB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcFB (z.take P17B.M, y), pcFB (z.drop P17B.M, y'))

theorem fCommitBB_eq : fCommitBB = fCommitB := by
  simp only [fCommitBB, fCommitB, pcFB_eq]

/-! ## Typed phase (`Phi_two`, zero `p_B`, zero `y_B`, `W = h31` `E(13)`) -/

def fZeroQ2B : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheckB gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem fZeroQ2B_eq : fZeroQ2B = fZeroQ2 := by
  simp only [fZeroQ2B, fZeroQ2, fSumcheckB_eq]

def fWireSumQ2B (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheckB gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)

theorem fWireSumQ2B_eq : fWireSumQ2B = fWireSumQ2 := by
  funext v
  simp only [fWireSumQ2B, fWireSumQ2, fSumcheckB_eq]

abbrev fAccProgBB := fAccProgB

theorem fAccProgBB_eq : fAccProgBB = fAccProgB := rfl

section VirtB
open Lvm.E2V
open Lvm6.QD (pubBase onesOf)

theorem fe2MulK_eq (a : FE2) (k : FK) : FE2.mulK a k = a * FE2.ofK k :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK])

@[inline] def mKU (c : UInt64) (x : FE2) : U6 :=
  let xr := x.re.val; let xi := x.im.val; let rc := rev64 c; let rxr := rev64 xr; let rxi := rev64 xi
  ⟨bmul64 c xr, 0, bmul64 c (xr ^^^ xi), bmul64 rc rxr, 0, bmul64 rc (rxr ^^^ rxi)⟩

private theorem bmul64_zero_left (y : UInt64) : bmul64 0 y = 0 := by simp [bmul64]

private theorem mKU_eq (c : UInt64) (x : FE2) : mKU c x = m2U ⟨⟨c⟩, ⟨0⟩⟩ x := by
  simp only [mKU, m2U, rev64_zero, bmul64_zero_left, UInt64.xor_zero]

private theorem fin_mKU (c : UInt64) (x : FE2) : (mKU c x).fin = ⟨⟨c⟩, ⟨0⟩⟩ * x := by
  rw [mKU_eq, fin_m2U_eq]

@[inline] def pubDotB (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) : FE2 :=
  sumU (fun j => mKU (pw (pb + j)).val (t.getD j 0)) 0 1024

theorem pubDotB_eq (t : Array FE2) (pw : ℕ → FK) (pb : ℕ) :
    pubDotB t pw pb = sumF ((List.range (2 ^ 10)).map fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) := by
  have hm : ∀ (a : FE2) (k : FK), (mKU k.val a).fin = FE2.mulK a k := by
    intro a k; rw [fin_mKU, fe2MulK_eq, mul_comm]; rfl
  simp only [pubDotB, sumU_eq, Nat.sub_zero, ← List.range_eq_range', hm, sumF_eq_sum]
  rfl

/-- `virtBF` for two circuits (`Ti0`, `Ti1`) sharing `kerF (ry.take 10)`, on `m2B`. -/
def virtBFSB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  let t := kerF (ry.take 10)
  let pb0 := pubBase Ti0
  let pb1 := pubBase Ti1
  let E0 := eqAtFB (ry.drop 10) (pb0 / 2 ^ 10)
  let E1 := eqAtFB (ry.drop 10) (pb1 / 2 ^ 10)
  let O0 := sumF ((onesOf Ti0).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))
  let O1 := sumF ((onesOf Ti1).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))
  m2B c0 (m2B E0 (pubDotB t pwA pb0) + O0) +
  m2B c1 (m2B E1 (pubDotB t pwB pb1) + O1)

theorem virtBFSB_eq (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) :
    virtBFSB Ti0 Ti1 pwA pwB ry c0 c1 = virtBF Ti0 Ti1 pwA pwB ry c0 c1 := by
  simp only [virtBFSB, virtBF, virtF, pubDotB_eq, kerF_eq, eqAtFB_eq, m2B_mul]

end VirtB

def fTypedProgBB (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBB ev0 acc.2 acc.1) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let c0 := eqAtF [tx] 0 * phiG4F ev0 w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4F ev1 w.1 (rx ++ ry)
  let virt := virtBFSB Ti0 Ti1 pwA pwB ry c0 c1
  let rv0 := w.2.1.2 + virt + w.2.2
  VF.pure ⟨ry, c0, c1, [rv0], w.2.2⟩

theorem fTypedProgBB_eq : fTypedProgBB = fTypedProgB := by
  funext Ti0 Ti1 ev0 ev1 pwA pwB acc
  simp only [fTypedProgBB, fTypedProgB, fZeroQ2B_eq, fWireSumQ2B_eq, fAccProgBB_eq, virtBFSB_eq]

/-- Deployed `fTypedProgBB` with shared-context single-pass `γ`-weighted `(Φ_{Q0}, Φ_{Q1})` evaluator (`phiFastPairG`). -/
def fTypedProgBBD (Ti0 Ti1 : TInst6) (ev0 : List FE2 → FE2)
    (evPairG : FE2 → List FE2 → FE2 × FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2B fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBB ev0 acc.2 acc.1) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let p := evPairG w.1 (rx ++ ry)
  let c0 := eqAtF [tx] 0 * p.1
  let c1 := eqAtF [tx] 1 * p.2
  let virt := virtBFSB Ti0 Ti1 pwA pwB ry c0 c1
  let rv0 := w.2.1.2 + virt + w.2.2
  VF.pure ⟨ry, c0, c1, [rv0], w.2.2⟩

theorem fTypedProgBBD_eq (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2)
    (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hPair : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy))
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) :
    fTypedProgBBD Ti0 Ti1 ev0 evPairG pwA pwB acc =
      fTypedProgBB Ti0 Ti1 ev0 ev1 pwA pwB acc := by
  unfold fTypedProgBBD fTypedProgBB
  simp only [hPair]

def claimsBFFB (Ti0 Ti1 : TInst6) (o : OutBF) : List FClaim := claimsBFF Ti0 Ti1 o

theorem claimsBFFB_eq : claimsBFFB = claimsBFF := rfl

/-! ## Ring switch (`4×8` `frobCombine`, single merged 32-conjugate bundle, 13 draws) -/

def claimOfBHFB (fb : FrobBundleF32) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ frobCombineF fb o.1.1 o.1.2 :: st.drop 2)

def fRingPhaseBB (sh : Lvm6.Shape) (fb : FrobBundleF32) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHFB fb st (ringOutB1F as)))

theorem fRingPhaseBB_eq : fRingPhaseBB = fRingPhaseB := by
  funext sh fb st
  simp only [fRingPhaseBB, fRingPhaseB, claimOfBHFB, claimOfBHF]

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

def eqBitsF (κ j : ℕ) (y : List FE2) : FE2 := prodLF (fun i X => if j.testBit i then X else 1 - X) κ y

theorem mleLF_sumR (κ : ℕ) (s y : List FE2) :
    mleLF κ s y = sumR (fun j => s.getD j 0 * eqBitsF κ j y) (2 ^ κ) := by
  rw [sumR_eq_sum', ← Fin.sum_univ_eq_sum_range, mleLF]
  refine Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv κ) _ _ fun c => ?_
  rw [LeanVM.Protocol.Whir.bitsEquiv_val, eqBitsF]
  congr 1
  refine prodLF_congr' κ _ _ (fun i hi X => ?_) y
  rw [dif_pos hi, LeanVM.Protocol.Whir.testBit_bitsToNat c ⟨i, hi⟩]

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

/-! ## The deployed two-circuit instance with array-backed public words -/

/-- `iBdep` with public words read off byte arrays (`Cert.pwOfW`). -/
def iBfast (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, Lvm6.Leaf.Asm.tiLeaf,
    Cert.pwOfW (QD.pubBase base6.Ti) (Lvm6.hdrBytes x).toArray,
    Cert.pwOfW (QD.pubBase Lvm6.Leaf.Asm.tiLeaf) (Lvm6.hdrBytes (Lvm6.Leaf.Asm.hdrLeafOf x)).toArray,
    accFix x⟩

theorem iBfast_eq : iBfast = iBdep := by
  funext x
  simp only [iBfast, iBdep, PhB.pwAOf, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

/-- The fast typed claims on the M2 twins. -/
def tyFfastB (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF base6.Ti Lvm6.Leaf.Asm.tiLeaf o

theorem tyFfastB_eq : tyFfastB = tyFfast := rfl

/-- The run-time flag as one constant (evaluated once per process): `guard6 && guardLeaf && regChkB`. -/
def flagB : Bool := guard6 && Lvm6.Leaf.Asm.guardLeaf && regChkB base6.Ti Lvm6.Leaf.Asm.tiLeaf

end Lvm6.V
