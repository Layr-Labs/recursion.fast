import EVOpenSlots
import EVLevelOne

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters
open Multiproof.SmallCaps
set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)
open Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Node2.EV.OpenSlots
open Lvm6.QC.PQ2 Lvm6.QC.L1PQ2

-- Reuse the original generic bind and L0 lemmas from Lvm6NodeTailO.
theorem bind_pair {α β γ : Type} (p : VerifierProgram α) (q : α → VerifierProgram β)
    (k : α × β → VerifierProgram γ) :
    (p >>= fun a ↦ q a >>= fun b ↦ pure (a, b)) >>= k = p >>= fun a ↦ q a >>= fun b ↦ k (a, b) := by
  show (p.bind _).bind k = p.bind _
  rw [VerifierProgram.bind_assoc]
  congr 1
  funext a
  show ((q a).bind _).bind k = (q a).bind _
  rw [VerifierProgram.bind_assoc]
  rfl
theorem lev_hsA {c : Ctx} {M : Mem} {n ℓ n' ℓ' : ℕ} (Mv : Whir.MidLv E2 Whir.WtE n ℓ n' ℓ')
    (posG : (Fin (Mv.L.kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List QC.RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (nw : ℕ) (hpos : QC.PosOK Mv.L.pos posG)
    (hvals : ∀ c M rc rs, QC.RndsRep M rc rs → QC.ValsWAt c M (Mv.vals rs) nw (valsGW rc))
    (hg10 : Mv.g ≤ 64) (hgO : Mv.gO ≤ 64) (hgQ : Mv.gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ) (gate : Cell)
    (hg : gate.val M = 1) :
    HsA c M (QC.levelGenW Mv.L.nh Mv.L.ko Mv.L.t posG valsGW Mv.g ℓ lev wdI lvN a gate) fun o ↦
      QC.RunsO M (QC.layRounds Mv.g ℓ a ++ QC.layTail Mv.L.nh Mv.L.ko Mv.L.kq Mv.L.t lev wdI Mv.ht Mv.wd lvN
          Mv.gO Mv.gQ (a + 27 * ℓ))
        (Whir.levelP Whir.chalE2 Mv.L Mv.g Mv.gO Mv.gQ Mv.ht Mv.wd Mv.i ℓ Mv.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 nw :=
  QC.levelHarW Mv.L nw Mv.vals posG valsGW hpos hvals Mv.g Mv.ht Mv.wd Mv.i Mv.gO Mv.gQ ℓ hg10 hgO hgQ lev wdI
    lvN a gate c M hg

/-- Level 0 of the deployed circuit (`levCall … 0`) runs `mid0`'s `levelP`. -/
theorem lev0_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (Dep.levCall I B 0 gate) fun o ↦
      QC.RunsO M (QC.layRounds (P17.lvl 0).gFold 5 (I.aL 0) ++ QC.layTail 5 16 12 75 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht
          Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 5))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd
          Whir.mid0.i 5 Whir.mid0.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 18 :=
  lev_hsA Whir.mid0 _ _ 18 (QC.posE2Har (Dep.bOf B 0) 20 6 12 75 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok true 20 5 17 (by norm_num) 75 c M rc rs h)
    (by decide) (by decide) (by decide) _ _ _ _ gate hg

abbrev U0 := List (Whir.Rnd E2) × Whir.TailOut E2 16 75 (2 ^ 20)
abbrev U1 := List (Whir.Rnd E2) × TailOutPQ E2 159 46 (2 ^ 18)

noncomputable def progZero :=
  Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ
    Whir.mid0.ht Whir.mid0.wd Whir.mid0.i 5 Whir.mid0.vals

noncomputable def lastProgram (cl : (List E2 → E2) × E2) (u : U0) (v : U1) :=
  finPQP Whir.chalE2 (V2 bFmt)
    (mid1PQ_17.wGlue (Whir.wFolds Whir.WtE 4 v.1
      (Whir.mid0.wGlue (Whir.wFolds Whir.WtE 5 u.1 (Whir.w₀ cl)) u.2)) v.2)
    (gluedC0 (Whir.foldsC 4 v.1
      (Whir.gluedC (Whir.foldsC 5 u.1 cl.2) u.2.y u.2.lam u.2.c)) v.2.lam v.2.c) v.2.s v.2.v

theorem openingDecomp (cl : (List E2 → E2) × E2) :
    whirPPQ2 cl = (progZero >>= fun u => l1Program >>= fun v => lastProgram cl u v) := by
  unfold progZero Whir.levelP l1Program
  rw [bind_pair]
  simp only [bind_pair]
  unfold whirPPQ2 ladPQ2_17
  rw [ladPQP]
  simp only [ladPQP]
  rfl

theorem inputStarts :
    inpD.aL 0 = a0EV ∧ inpD.aL 1 = a1EV ∧ inpD.aL 2 = a2EV := by
  exact ⟨allPositionsEV.2.2.2.2.2.1,
    allPositionsEV.2.2.2.2.2.2.1, allPositionsEV.2.2.2.2.2.2.2⟩
end Lvm6.Node2.EV.Row
