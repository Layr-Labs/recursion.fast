import G3RGuard
import G3RNative

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V R9T24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

theorem cMF24_dec (lk : LkF) :
    (cMF24 lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0)).dec =
      SP.cMP Node.T24.placement24 (lkD lk) := by
  simp only [FClaim.dec, cMF24]
  refine Prod.ext (funext fun x ↦ ?_) (toE2_getD _ _)
  dsimp only
  have hw (pt : List E2) : (SP.cMP Node.T24.placement24 (lkD lk)).1 pt =
      eqAtF ((pt.take 24).drop 18) 14 *
        C44.cmTab (lkD lk).2.1.1 ((lkD lk).1.drop 13) ((pt.take 24).take 18) 7168 17 0 := by
    have ha : Node.T24.placement24.recOff = 2 ^ 18 * 14 := by
      change 14 * 2 ^ 18 = 2 ^ 18 * 14
      exact Nat.mul_comm _ _
    have hm : Node.T24.placement24.M = 24 := rfl
    have hsplit : Node.T24.placement24.split = 7168 := rfl
    simp only [SP.cMP, ha, hm, hsplit]
    exact C44.cMW_eqW 24 18 14 7168 (by decide) _ _ _
  rw [hw, toE2_mul', toE2_eqAtF, cmTabF_spec _ _ _ _ _ _ (by norm_num)]
  simp only [recSlot24, List.map_drop, List.map_take, map_toE2_ofE2, lkD, scD]

theorem spSF24_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) :
    PhF.dec (spSF24 o lk) = SP.spSP Node.T24.placement24 (spD o) (lkD lk) := by
  have hSel : Node.T24.placement24.spSel = 6 := by decide
  have hSelBits : Node.T24.placement24.spSelBits = 5 := rfl
  have hY : Node.T24.placement24.yIdx = 15 * 32 := by decide
  have hSp : Node.T24.placement24.spIdx = 6 * 64 := by decide
  have hx : Node.T24.placement24.xIdx = 17 * 2 ^ 8 := by decide
  have hyBits : Node.T24.placement24.M - Node.T24.placement24.yLog = 11 := rfl
  have hxBits : Node.T24.placement24.M - Node.T24.placement24.xLog = 14 := rfl
  have hxLog : Node.T24.placement24.xLog = 10 := rfl
  have hM : Node.T24.placement24.M = 24 := rfl
  have hTied (l : ℕ) : SP.cTiedP Node.T24.placement24 (spD o) l =
      (fun q ↦ eqPt (o.1.map FE2.toE2 ++ bitsF (15 * 32 + l) 11) q,
        (o.2.1.map FE2.toE2).getD l 0) := by
    simp only [SP.cTiedP, spD, hY, hyBits]
  simp only [PhF.dec, spSF24, SP.spSP, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, pcF_dec, pcDec, laneSF_dec, cMF24_dec,
    SP.cOutP, SP.cYP, SP.cInP, SP.cXP, hTied, spD, coreD, lkD, scD,
    HeadOutF.dec, EndOutF.dec, List.map_drop, List.map_take, ← coe_tE, map_bitsF tE, map_getD, hSel, hSelBits, hY, hSp, hx, hyBits, hxLog, hM]
  rfl

end Lvm6.V.T24

namespace Lvm6.V.T24N
open LeanVM.Protocol.Compile Lvm.Replay T24

/-- The executable sponge phase uses the same continuation rows and stack claims as the logical phase. -/
def spongePhase24 (sh : Lvm6.Shape) : VerifierProgram Lvm6.TreeOut :=
  if SP.SpShapeOK sh then SP.spongeBodyP Node.T24.placement24 else VerifierProgram.fail

theorem tw_spongePhase24N (sh : Lvm6.Shape) : TwinF PhF.dec (spongePhase24 sh) (fSpongePhase24N sh) := by
  unfold spongePhase24 fSpongePhase24N SP.spongeBodyP
  rw [Node.T24.contRowsP24_eq]
  by_cases h : SP.SpShapeOK sh
  · simp only [h, ite_true, decide_true]
    exact tw_bind (tw_spCaller6 13) fun o ↦ tw_bind (tw_ksLink 13 10 (contRowsOf bT24)) fun lk ↦
      tw_pure (spSF24_dec o lk)
  · simp only [h, ite_false, decide_false]
    intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V.T24N
