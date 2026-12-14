-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Links
import R15Lookup
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
namespace Lvm6.H19.Terminal
open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (RegionValid inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH
open Lvm6.NodeB (inState_congr inState_halfM)
open Lvm6.Node.R14 (placement24)
theorem spOf_view_in (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 25 * 2 ^ 13) :
    spOf24 (view page t q) w = ksHalf 13 t (spOfB q) w := by
  unfold spOf24 view addr ksHalf spOfB
  have e : w + 6 * 2 ^ 19 - 12 * 262144 = w := by omega
  have hs : w / 8192 < 25 := by omega
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [e, ite_eq_left hs]
  rfl

theorem yOf_view (t : ℕ) (q : Stack) (l : ℕ) (hl : l < 25) {x : ℕ} (hx : x < 2 ^ 13) :
    yOf24 (view page t q) l x = yOfB q l (x + 2 ^ 13 * t) := by
  unfold yOf24 view addr yOfB
  have e : x + 2 ^ 13 * (15 * 32 + l) - 15 * 262144 = x + 8192 * l := by omega
  change x < 8192 at hx
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hx, zero_add]
  rfl

theorem mOf_view (t : ℕ) (ht : t < 2) (q : Stack) {x l : ℕ} (hx : x < 7168) (hl : l < 17) :
    mOf24 (view page t q) x l = mOfB q t x l := by
  unfold mOf24 view addr mOfB
  have e : 17 * x + l + 14 * 2 ^ 18 - 14 * 262144 = 17 * x + l := by omega
  rw [ite_eq_left (by omega)]
  dsimp only
  rw [e]
  by_cases h : x < 4096
  · rw [ite_eq_left (by omega),ite_eq_left h]
    change q (stream t + _) = q _
    apply congrArg q
    unfold stream streamSlotB
    split <;> omega
  · rw [ite_eq_right (by omega),ite_eq_right (by omega), ite_eq_right h]
    rfl

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf24 (view page t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf24 view addr xOfB
  have e : i + 2 ^ 10 * (17 * 2 ^ 8 + l) - 17 * 262144 = i + 1024 * l := by omega
  change i < 1024 at hi
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hi, zero_add]
  rfl

theorem view_sp_eq0 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf24 (view page t q)) 0 x = inState 13 (ksHalf 13 t (spOfB q)) 0 x :=
  inState_congr 0 x fun l hl ↦ spOf_view_in t q (w := x + 2 ^ 13 * (25 * 0 + l)) (by omega)

theorem view_sp_eq1 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf24 (view page t q)) 1 x = inState 14 (spOfB q) 4 (x + 2 ^ 13 * t) := by
  unfold inState
  refine congrArg Vector.ofFn (funext fun l ↦ ?_)
  have hl : l.1 < 25 := l.2
  unfold spOf24 view addr spOfB
  have e : x + 2 ^ 13 * (25 * 1 + l.1) + 6 * 2 ^ 19 - 12 * 262144 = x + 8192 * (25 + l.1) := by omega
  change x < 8192 at hx
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 8192), Nat.div_eq_of_lt hx, zero_add,
    ite_eq_right (by omega), show 75 + (25 + l.1) = 25 * 4 + l.1 by omega]
  rfl

/-- **The sponge relation of each copy's view.** -/
theorem sGood24_view {q : Stack} (H : SGoodB q) {t : ℕ} (ht : t < 2) : SGood24 (view page t q) := by
  obtain ⟨hrv, hout, hlink⟩ := H
  have hout' := outRel_half 13 25 (spOfB q) (yOfB q) hout t ht
  have hlink' := spongeLink_half 13 10 (by norm_num) (contRowsP placement24) contRows24_bounds (spOfB q)
    (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hlink t ht
  refine ⟨fun x hx ↦ ?_, fun l hl x hx ↦ ?_, fun i hi l hl ↦ ?_⟩
  · rw [view_sp_eq1 t q x hx, view_sp_eq0 t q x hx, inState_halfM 13 t (spOfB q) 0 hx]
    exact KB.RegionValidB_half hrv (by rw [pow_succ]; interval_cases t <;> omega)
  · rw [yOf_view t q l hl hx, view_sp_eq0 t q x hx]
    exact hout' l hl x hx
  · have e := hlink' i hi l hl
    have hks : spOf24 (view page t q) (i + 2 ^ 13 * l) = ksHalf 13 t (spOfB q) (i + 2 ^ 13 * l) :=
      spOf_view_in t q (by omega)
    rw [hks, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hm : i ∈ (contRowsP placement24)
      · have h1 := (contRows24_bounds i hm).1
        rw [if_pos hm, if_pos hm, yHalf]
        show yOfB q l (i - 1 + 2 ^ 13 * t) = yOf24 (view page t q) l (i - 1)
        rw [yOf_view t q l hl (by omega)]
      · rw [if_neg hm, if_neg hm]
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hi'
        · rw [mOf_view t ht q hi' h17]
        · rw [xHalf, xOf_view t q (by omega) h17]
      · rfl

#print axioms sGood24_view
end Lvm6.H19.Terminal
namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QSig Lvm.QLink Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QD Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Mb Lvm6.Ty
attribute [local irreducible] P6T24 progMbT24 opens24
variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
/-- The external lanes of G3R24NodeInputs depend only on wiring and the node flag. -/
theorem copyInputs24 (pw : ℕ → FK) (q : Stack)
    (h : StaticFacts24 Circuit P)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hflag : (memTi Circuit L6 pw (toPair24 q)).k lay6.fg = 1) :
    let Ti := Circuit
    let M := memTi Ti L6 pw (toPair24 q)
    let so := soOf24 lay
    QIn6 P6T24 opens24 lay6 (wsOf M) M ∧
      SigBits sigI so.1 M.k ∧ SigBitsC sigIl so.2.pa M.k ∧
      PowLanes6 P6T24 (wsOf M) := by
  let Ti := Circuit
  let M := memTi Ti L6 pw (toPair24 q)
  let z := Ti.zOf L6 pw (toPair24 q).1 (toPair24 q).2
  have hGrd := grdB_sound h.layout h.grounded
  have hok : Ti.Ok := ⟨h.layout, h.one⟩
  have hrows : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (noMb Ti) L6 (noMb_τ _ _) pw (toPair24 q) hok hGrd.noE3
      (tgoodE_noMb Ti pw (toPair24 q) hW) hblk
  have hl := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, -⟩, -⟩, hb⟩, -⟩ := hl
  have hb' := bitsAux24_sound hb
  have hc : lay.cst = [(zC, [0]), (qtC, qltData6 P6T24 lay6)] := by
    have ht := of_decide_eq_true hq
    simpa only [tiOfLM24, cstOf6T24, qltData6F_eq] using ht
  have hs : ∀ j < 2 ^ 18, M.k (sbC + j) = laneK (wsOf M) j :=
    fun j hj ↦ (laneK_wsOf M hj).symm
  have hp' : PowRowsHold24 lay z := by
    intro a ha
    obtain ⟨bw, hmem⟩ := powAuxInB24_sound hp a ha
    exact ⟨bw, hrows _ hmem⟩
  have hw : hashedLen6 P6T24 ≤ 8 * (wsOf M).length := by
    rw [plan24_eq, R15.Schedule.blocks_P17T24.1, wsOf_length]
    decide
  exact ⟨⟨hflag, hs, fun _ hx ↦ qlt_of_cst_aux hc z hx, posBits24_of hb' hrows⟩,
    sigBits24P hb' hrows, sigBitsC24P hb' hrows,
    powLanes24_of_rows hp' hs hw (wsOf_length M).le⟩

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters

open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty
attribute [local irreducible] P6T24 progMbT24 opens24

variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
local notation "viewMem" x:max q:max =>
  (memTi Circuit L6 (pwOf Circuit (Lvm6.hdrBytes x)) (toPair24 q))

/-- The sponge and both signature gadgets run on this view. Keep the signed
child facts together with the lane facts needed for the arithmetic replay. -/
theorem copyLinked24 (hg : StaticFacts24 Circuit P) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hs : SP.SGood24 q)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 (pwOf Circuit (Lvm6.hdrBytes x))
      (toPair24 q).1 (toPair24 q).2))
    (hOk : OkAt (ctxOf (Circuit).Q) (viewMem x q) (famQ24 lay (Circuit).mbT) ⟨nK, 0⟩) :
    QIn6 P6T24 opens24 lay6 (wsOf (viewMem x q)) (viewMem x q) ∧
      PowLanes6 P6T24 (wsOf (viewMem x q)) ∧
      LinkOk6 P6T24 x.c' (Cert.trace24 q) ∧ ChildHdr6 x.vk x.c' (Cert.trace24 q) ∧
      SigOk x.vk (traceDigest (Cert.trace24 q)) (Cert.childSig24 q) = true ∧
      PowOK6 P6T24 (Cert.trace24 q) := by
  set pw := pwOf Circuit (Lvm6.hdrBytes x)
  set M := memTi Circuit L6 pw (toPair24 q)
  have hp := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hp L6 x (toPair24 q) hb
  obtain ⟨hin, hbits, hbitsL, hpow⟩ := copyInputs24 lay P pw q hg hW hfl
  have hptr : soOf24 lay = (qsig6 sigI sigIl sbC (pS24 lay ⟨nK, 0⟩)).1 := by
    rw [soOf24, pSF24_parts]
  rw [hptr] at hbits hbitsL
  have hA := ksAlias_of_static24 hg pw q
  have hks := sigKS_of_alias24 hs.2.1 (spongeLink24 hs) hA
  have hInj : GInj (max ((ctxOf (Circuit).Q).cells .K) (sbC + 2 ^ 18)) := ginj14 hg.asm
  have hLink := famQ24_link (c := ctxOf (Circuit).Q) (M := M) (lay := lay) (T := (Circuit).mbT)
    (p := ⟨nK, 0⟩) (ws := wsOf M) hOk hin (wsOf_length M).ge hInj
    (le_max_left _ _) (le_max_right _ _) pow_inj1024 hfl hks.1 hbits hfl hks.2 hbitsL
  have hS := linkHdrSig24 (M := M) (I := sigI) ⟨hLink.1, hLink.2.1, hLink.2.2.1, hLink.2.2.2.1⟩
    hs.2.1 (spongeLink24 hs) (msgLanes24 lay P hg pw q) hA.md
  have hpw := powOK6_of_lanes streamOk24 hLink.2.1.size hpow
  have hw : decode6 P6T24 (wsOf M) = Cert.trace24 q := by
    rw [wsOf_eq24 lay P hg pw q, Cert.trace24]
  have hkey : digAt M.k sigI.vk = x.vk := key_cells hp L6 x (toPair24 q)
  have hcp : digAt M.k sigI.cL = x.c' := cp_cells hp L6 x (toPair24 q)
  have hsg := (stored_signatures24 lay P hg pw q).1
  rw [hkey, hcp, hw, show sigI.sg = sgC from rfl, hsg] at hS
  exact ⟨hin, hpow, hS.1, hS.2.1, hS.2.2, hw ▸ hpw⟩

#print axioms copyLinked24
end Lvm6.Node.R14
