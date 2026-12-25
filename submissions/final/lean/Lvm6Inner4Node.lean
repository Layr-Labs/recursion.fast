-- Milestone B3-4b (Module 6): Full `VInner4 -> RecursionFast.Rel` Soundness & Concrete `KS` Exports.
--
-- Assembles:
--   * `Lvm6Inner4Phases` (`VInner4Fast_refines`, `FInner4`, `guardGate4`),
--   * `Lvm6Inner4Whir4Ext` (`μI_inner4`, `μI_inner4_extract`, `fLeaf4Concrete`, `fPure4Concrete`,
--     `twin4_leaf4`, `twin4_pure4_step2`, `twin4_pure4_rec`),
--   * `Lvm6Inner4SpD8Sound` (`SGoodInner4`, `SGoodInner4_half_digest`, `SGoodInner4_wots_row`),
--   * `Lvm6Inner4Ty2Sound` (`TGood2At`, `zViewOf4`, `viewInner4At`, `ty2_mode_dispatch`),
--   * `Lvm6Inner4Link4Sound` (`linkProgram4_sound`, `LaneLink4`, `reassemble4`, `ChildOk4`, `accWith_VInner4Fast_of_childOk4`),
--   * `Lvm6Inner4Asm` (`StaticOkLeaf4`, `StaticOkPure4`, `guardInner4All_ok`)
-- into concrete `Inner4B34Obligations` and zero-hypothesis, zero-`sorry` `RecursionFast.KS` exports
-- (`FInner4Concrete`, `VInner4_ks_rel_96`, `VInner4_ks_rel_120`, `VInner4_ks_rel`,
--  `Lvm6.Inner4Ary.b3_4b_vinner4_rel_verified`).
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import InnerNodeCircuit
import InnerNodeWalk
import InnerNodeOpening
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Node

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal

open private kOf_lane4 plan4OkB_full from InnerNodePlan
open private Link2Rep decode6_eq_wsOfQ4 linkItems2 sigAt'_eq_sigOfQ4 typedItems2 from InnerNodeCircuit
open private afterV_of_runsO_bl cM2G_okN comRegAff4 hsA_of_ok reg2ClaimG_okN sflat2ClaimG_okN sig2ClaimG_okN from InnerNodeOpening

/-! ### 4.6. Common `ansAt` and `openPart2Inner4` Walk Bridge -/

/-- On a `.pos` draw block (`len = 40 + 8 * b0` followed by `d - 1` entries of `len = 32`), `ansAt aPos j` holds
exact challenge `aOf (decode6 P ws) (pd0 + j)` for every `j < d`! -/
theorem ev2_ansAt_of_pos {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {pd0 aPos d b0 : ℕ} (hpd : pd0 + d ≤ P.length) (h1 : 1 ≤ pd0)
    (h0len : (P.getD pd0 default).len = 40 + 8 * b0)
    (hrestLen : ∀ j, 1 ≤ j → j < d → (P.getD (pd0 + j) default).len = 32)
    (ha : aPos = eLane6 P pd0 + 5 + b0) :
    ∀ j < d, ev2 M (ansAt aPos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + j))) := by
  intro j hj
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have h0' : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i hi1 hi2 => (htail i hi1 hi2).1
  have hsucc0 : eLane6 P (pd0 + 1) = eLane6 P pd0 + 10 + b0 := by
    have := eLane6_step4 h0' h2 hmod h1 (by omega)
    rw [h0len] at this; omega
  have helRest : ∀ k ≤ d - 1, eLane6 P (pd0 + 1 + k) = eLane6 P pd0 + 10 + b0 + 9 * k := by
    intro k hk
    induction k with
    | zero => simpa using hsucc0
    | succ k ih =>
      have hlt : pd0 + 1 + k < P.length := by omega
      have hst := eLane6_step4 h0' h2 hmod (by omega) hlt
      have hl := hrestLen (k + 1) (by omega) (by omega)
      rw [show pd0 + (k + 1) = pd0 + 1 + k by omega] at hl
      rw [← Nat.add_assoc, hst, ih (by omega), hl]; omega
  cases j with
  | zero =>
    have hab := ansLane6_bound4 h0' h2 hmod hsz (by omega : pd0 < P.length)
    have hans : ansLane6 P pd0 = aPos + 1 := by
      simp only [ansLane6, show pd0 ≠ 0 by omega, ↓reduceIte, h0len, ha]; omega
    have hev : EvM M (.d (aPos + 1) 0) (.sample (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) pd0))) :=
      evm_d4 hM (by omega) fun b hb => by rw [aOf_getD4 hplan hsz (by omega) (by omega : b < 32), hans]
    show (⟨lk M (aPos + 1), lk M (aPos + 1 + 1)⟩ : E2) =
      ⟨(Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + 0))).limb 0,
       (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + 0))).limb 1⟩
    simp only [Nat.add_zero]
    rw [hev.1, hev.2.1]
  | succ j =>
    have hlt : pd0 + (j + 1) < P.length := by omega
    have hab := ansLane6_bound4 h0' h2 hmod hsz hlt
    have hl := hrestLen (j + 1) (by omega) hj
    have hans : ansLane6 P (pd0 + (j + 1)) = aPos + 10 + 9 * j := by
      simp only [ansLane6, show pd0 + (j + 1) ≠ 0 by omega, ↓reduceIte, hl, ha]
      have h1' := helRest j (by omega)
      rw [show pd0 + (j + 1) = pd0 + 1 + j by omega, h1']; omega
    have hev : EvM M (.d (aPos + 10 + 9 * j) 0) (.sample (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1))))) :=
      evm_d4 hM (by omega) fun b hb => by rw [aOf_getD4 hplan hsz hlt (by omega : b < 32), hans]
    show (⟨lk M (aPos + 10 + 9 * j), lk M (aPos + 10 + 9 * j + 1)⟩ : E2) =
      ⟨(Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1)))).limb 0,
       (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1)))).limb 1⟩
    rw [hev.1, hev.2.1]

/-- Common 2-level 4-ary WHIR opening schedule (`openPart2` for BOTH `Leaf4` and `Pure4`!). -/
def openPart2Inner4 : List Item4 :=
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 7 [.E 4, .G 16, .D 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 7, .B])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.cap4 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.D 28, .E 2])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.pos 0 21])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.G 16])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.open4 0])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 5 [.E 4, .G 16, .D 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 517, .B])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.pos 1 20])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.open4 1])
    (rep4 9 (rnd4 2 2)))))))))))))

set_option maxHeartbeats 800000 in
/-- **Common `walk4` replay over `openPart2Inner4`** (reused verbatim by BOTH `Leaf4` and `Pure4`!):
advances `walk4` from `nsO` across all 12 sub-segments of `openPart2Inner4` to `nsFin`, proving
`afterV (lad4PStd mid fin (w₀4 cl) cl.2) vOpen = some (.ret true)` AND `π.size ≤ nsFin.off`! -/
theorem walk4_openPart2_afterV {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q} {L : List Lev4}
    {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
    (isPure : Bool) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    {wO : WS4Sim} {nsO : NS4}
    (hInvO : Inv4 P os L ws wO 1 0 none nsO openPart2Inner4)
    (a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (ho0Eq : os.getD 0 default = o0) (ho1Eq : os.getD 1 default = o1)
    (ho0t : o0.t = 27) (ho0h : o0.h = 22) (ho0per : o0.per = 5) (ho0row : o0.row = if isPure then 784 else 768)
    (ho0pd : o0.pd0 + 6 ≤ P.length) (ho0pd1 : 1 ≤ o0.pd0)
    (ho0l0 : (P.getD o0.pd0 default).len = 72)
    (ho0lR : ∀ j, 1 ≤ j → j < 6 → (P.getD (o0.pd0 + j) default).len = 32)
    (ho1t : o1.t = 20) (ho1h : o1.h = 20) (ho1per : o1.per = 6) (ho1row : o1.row = 512)
    (ho1pd : o1.pd0 + 4 ≤ P.length) (ho1pd1 : 1 ≤ o1.pd0)
    (ho1l0 : (P.getD o1.pd0 default).len = 40)
    (ho1lR : ∀ j, 1 ≤ j → j < 4 → (P.getD (o1.pd0 + j) default).len = 32)
    -- Static lane/level alignment facts (incremental `w5..w11` so `decide +kernel` runs once in < 5s!):
    (hL0d : (L.getD 0 default).draws = 6)
    (hL1d : (L.getD 1 default).draws = 4)
    (hL1ht : (L.getD 1 default).ht = 20) (hL1lb : (L.getD 1 default).leafB / 8 = 64)
    (ha0Rnd : laneW4 P wO = a0Rnd)
    (ha0Hi : a0Rnd + 7 * 27 = a0Hi)
    (ha0B : a0B = a0Hi + 14)
    (ha0Ood : laneW4 P (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 = a0Ood)
    (ha0Y : a0Y = a0Ood + 9 * 28)
    (ha0Pos : laneW4 P (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 = a0Pos)
    (ha0PosE : a0Pos = eLane6 P o0.pd0 + 9)
    (ha0Lam : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 = a0Lam)
    (ha1Rnd : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 = a1Rnd)
    (ha1Sc : a1Rnd + 5 * 27 = a1Sc)
    (ha1B : a1B = a1Sc + 2 * 517)
    (ha1Pos : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 = a1Pos)
    (ha1PosE : a1Pos = eLane6 P o1.pd0 + 5)
    (ha1Sum : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 [.pos 1 20, .open4 1]).2 = a1Sum)
    (hwEnd : (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 [.pos 1 20, .open4 1]).2 (rep4 9 (rnd4 2 2))).2.i = P.length)
    (cl : StackClaim6) (hclMA : cl.Multiaffine 21) (σc : C2) (hσ : ev2 M σc = cl.2)
    (w0 : List RndC → List C2 → Cell → BM C2) (Pre : Mem → Prop) (hPre : Pre M)
    (hw0 : WAt (ℓ := 7) Pre (w₀4 cl) w0)
    (pL0 : Ptr)
    (hOk : Ok c M (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
      o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0)) pL0) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    ∃ segOpen : List NV4, ∃ nsFin : NS4,
      nsFin.acc = segOpen ++ nsO.acc ∧
      π.size ≤ nsFin.off ∧
      (∀ k : NS4 → OProg Bool,
        (walk4 π L openPart2Inner4 nsO k).runSeq (tr.drop wO.i) = (k nsFin).runSeq []) ∧
      afterV (lad4PStd (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl) cl.2)
        (valsOfNV4 π segOpen) = some (.ret true) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hInv := hInvO
  unfold openPart2Inner4 at hInv
  -- Step 1: L0 rounds (plain)
  obtain ⟨s1, ns1, ha1, hI1, hr1, he1, hn1, hp1, hl1⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 7 [.E 4, .G 16, .D 1]) (List.all_eq_true.mp (by decide)) hInv
  -- Step 2: L0 hi + B (plain)
  obtain ⟨s2, ns2, ha2, hI2, hr2, he2, hn2, hp2, hl2⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.E 7, .B] (List.all_eq_true.mp (by decide)) hI1
  -- Step 3: cap4 1
  obtain ⟨s3, ns3, ha3, hI3, hr3, hv3⟩ := sim_stepItem4 hplan hlink hM hpow (.cap4 1) hI2
  dsimp only [stepMeta4] at hI3
  -- Step 4: L0 OOD + E 2 (plain)
  obtain ⟨s4, ns4, ha4, hI4, hr4, he4, hn4, hp4, hl4⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.D 28, .E 2] (List.all_eq_true.mp (by decide)) hI3
  -- Step 5: pos 0 21
  obtain ⟨s5, ns5, ha5, hI5, hr5, he5, hn5, hp5⟩ := sim_stepItem4 hplan hlink hM hpow (.pos 0 21) hI4
  dsimp only [stepMeta4] at hI5
  -- Step 6: G 16 (plain)
  obtain ⟨s6, ns6, ha6, hI6, hr6, he6, hn6, hp6, hl6⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.G 16] (List.all_eq_true.mp (by decide)) hI5
  -- Step 7: open4 0
  obtain ⟨s7, ns7, ha7, hI7, hr7, hv7⟩ := sim_stepItem4 hplan hlink hM hpow (.open4 0) hI6
  dsimp only [stepMeta4] at hI7
  -- Step 8: L1 rounds (plain)
  obtain ⟨s8, ns8, ha8, hI8, hr8, he8, hn8, hp8, hl8⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 5 [.E 4, .G 16, .D 1]) (List.all_eq_true.mp (by decide)) hI7
  -- Step 9: L1 sc + B (plain)
  obtain ⟨s9, ns9, ha9, hI9, hr9, he9, hn9, hp9, hl9⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.E 517, .B] (List.all_eq_true.mp (by decide)) hI8
  -- Step 10: pos 1 20
  obtain ⟨s10, ns10, ha10, hI10, hr10, he10, hn10, hp10⟩ := sim_stepItem4 hplan hlink hM hpow (.pos 1 20) hI9
  dsimp only [stepMeta4] at hI10
  -- Step 11: open4 1
  obtain ⟨s11, ns11, ha11, hI11, hr11, hv11⟩ := sim_stepItem4 hplan hlink hM hpow (.open4 1) hI10
  dsimp only [stepMeta4] at hI11
  -- Step 12: L1 tail sumcheck (plain)
  obtain ⟨s12, ns12, ha12, hI12, hr12, he12, hn12, hp12, hl12⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 9 (rnd4 2 2)) (List.all_eq_true.mp (by decide)) hI11
  -- Lane alignments along the 12 steps
  have hf1 : (rep4 7 [.E 4, .G 16, .D 1]).filterMap toItem6 = Lvm6.rep 7 [.E 4, .G 16, .D 1] := by decide
  have hf2 : ([.E 7, .B] : List Item4).filterMap toItem6 = [.E 7, .B] := rfl
  have hf4 : ([.D 28, .E 2] : List Item4).filterMap toItem6 = [.D 28, .E 2] := rfl
  have hf6 : ([.G 16] : List Item4).filterMap toItem6 = [.G 16] := rfl
  have hf8 : (rep4 5 [.E 4, .G 16, .D 1]).filterMap toItem6 = Lvm6.rep 5 [.E 4, .G 16, .D 1] := by decide
  have hf9 : ([.E 517, .B] : List Item4).filterMap toItem6 = [.E 517, .B] := rfl
  have hf12 : (rep4 9 (rnd4 2 2)).filterMap toItem6 = Lvm6.rep 9 (Lvm6.rnd 2 2) := by decide
  have hle1 : layEnd (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd = a0Hi := by
    rw [← ha0Hi]; simp [Lvm6.rep, layEnd]
  have hle8 : layEnd (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd = a1Sc := by
    rw [← ha1Sc]; simp [Lvm6.rep, layEnd]
  have hwa : ∀ (a b : List Item4) (w : WS4Sim),
      (walkPlan4Sim L w (a ++ b)).2 = (walkPlan4Sim L (walkPlan4Sim L w a).2 b).2 :=
    fun a b w => by rw [walkPlan4Sim_append]
  have hws1 : ∀ (x : Item4) (w : WS4Sim), (walkPlan4Sim L w [x]).2 = (stepPlan4 L w x).2 :=
    fun _ _ => rfl
  have hws2 : ∀ (x y : Item4) (w : WS4Sim), (walkPlan4Sim L w [x, y]).2 = (stepPlan4 L (stepPlan4 L w x).2 y).2 :=
    fun _ _ _ => rfl
  have hwOodEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 = a0Ood := by
    simpa only [hwa, hws1] using ha0Ood
  have hwPos0Eq : laneW4 P (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 = a0Pos := by
    simpa only [hwa, hws1] using ha0Pos
  have hwLamEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 = a0Lam := by
    simpa only [hwa, hws1] using ha0Lam
  have hw1RndEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 = a1Rnd := by
    have hsplit : (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16, .open4 0]).2 =
        (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 := rfl
    simpa only [hwa, hws1, hsplit] using ha1Rnd
  have hw1PosEq : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 = a1Pos := by
    simpa only [hwa, hws1, hws2] using ha1Pos
  have hw1SumEq : laneW4 P (stepPlan4 L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 (.pos 1 20)).2 (.open4 1)).2 = a1Sum := by
    simpa only [hwa, hws1, hws2] using ha1Sum
  rw [hf1, ha0Rnd] at he1 hp1 hl1
  rw [hle1] at hl1
  rw [hf2, ← hl1] at he2 hp2
  simp only [stepMeta4, hL1ht, hL1lb] at hv3
  rw [hf4, hwOodEq] at he4 hp4
  rw [hL0d, hwPos0Eq] at he5 hp5
  rw [hf6, hwLamEq] at he6 hp6
  simp only [ho0Eq, ho1Eq] at hv7 hv11
  rw [hf8, hw1RndEq] at he8 hp8 hl8
  rw [hle8] at hl8
  rw [hf9, ← hl8] at he9 hp9
  rw [hL1d, hw1PosEq] at he10 hp10
  rw [hf12, hw1SumEq] at he12 hp12
  have hans0 : ∀ j < 6, ev2 M (ansAt a0Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o0.pd0 + j))) :=
    ev2_ansAt_of_pos (b0 := 4) hplan hlink.size hM ho0pd ho0pd1 (by simpa using ho0l0) ho0lR (by omega)
  have hans1 : ∀ j < 4, ev2 M (ansAt a1Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o1.pd0 + j))) :=
    ev2_ansAt_of_pos (b0 := 0) hplan hlink.size hM ho1pd ho1pd1 (by simpa using ho1l0) ho1lR (by omega)
  have hAfter := open4_afterV_of_cc hplan hlink.size hM isPure B gate hg
    a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum
    o0 o1 ho0t ho0h ho0per ho0row ho0pd ho1t ho1h ho1per ho1row ho1pd
    cl hclMA σc hσ w0 Pre hPre hw0 pL0 hOk
    hp1 hn1 he1 hp2 hn2 he2 ha0B hp4 hn4 he4 ha0Y hp5 hn5 he5 hans0
    hp6 hn6 he6 hp8 hn8 he8 hp9 hn9 he9 ha1B hp10 hn10 he10 hans1 hp12 hn12 he12
  set segOpen := s12 ++ s11 ++ s10 ++ s9 ++ s8 ++ s7 ++ s6 ++ s5 ++ s4 ++ s3 ++ s2 ++ s1
  have hAcc : ns12.acc = segOpen ++ nsO.acc := by
    rw [ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1]
    simp only [segOpen, List.append_assoc]
  have hVals : valsOfNV4 π segOpen =
      valsOfNV4 π s1 ++ valsOfNV4 π s2 ++ [.cap 20 64] ++ valsOfNV4 π s4 ++ valsOfNV4 π s5 ++
      valsOfNV4 π s6 ++
      [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
        (rowsOf M (canonOpenRows4 o0 (o0.row / 8) (eLane6 P o0.i0 + 1)))] ++
      valsOfNV4 π s8 ++ valsOfNV4 π s9 ++ valsOfNV4 π s10 ++
      [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
        (rowsOf M (canonOpenRows4 o1 (o1.row / 8) (eLane6 P o1.i0 + 1)))] ++
      valsOfNV4 π s12 := by
    simp only [segOpen, valsOfNV4, List.reverse_append, List.map_append, List.append_assoc] at hv3 hv7 hv11 ⊢
    rw [hv3, hv7, hv11]
  have hwEnd12 : (walkPlan4Sim L (stepPlan4 L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 (.pos 1 20)).2 (.open4 1)).2 (rep4 9 (rnd4 2 2))).2.i = P.length := by
    simpa only [hwa, hws1, hws2] using hwEnd
  have hOffFin : π.size ≤ ns12.off := by
    have h1 := hI12.2.2.2.2.1
    rw [hwEnd12] at h1
    rw [h1]
    exact le_rfl
  refine ⟨segOpen, ns12, hAcc, hOffFin, fun k => ?_, ?_⟩
  · unfold openPart2Inner4
    have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
        walk4 π' L [it] ns f = stepItem4 π' L it ns f := fun _ _ _ _ => rfl
    simp only [walk4_append]
    dsimp only [π, tr]
    rw [hr1, hr2, hSing, hr3, hr4, hSing, hr5, hr6, hSing, hr7, hr8, hr9, hSing, hr10, hSing, hr11, hr12, hwEnd12,
      List.drop_eq_nil_of_le (by rw [decode6_length])]
  · rw [hVals]
    exact hAfter

/-! ## 4b. `Leaf4` (`b = 0`) Full Replay & `ChildOk4` Soundness -/

/-- Exact static lane/index alignment of `schedLeaf4_t8` against `geoLeaf4` and `opensLeaf4_t8` (single-pass incremental `decide +kernel`). -/
theorem leaf4_phase_lanes :
    let P := planLeaf4_t8
    let L := PLeaf4_t8.levels
    let os := opensLeaf4_t8
    let w0 : WS4Sim := ⟨2, 1, 0, [], 0⟩
    let w1 := (stepPlan4 L w0 (.cap4 0)).2
    let w2 := (walkPlan4Sim L w1 [.D 42, .E 2]).2
    let w3 := (walkPlan4Sim L w2 PLeaf4_t8.treePart).2
    let w4 := (walkPlan4Sim L w3 (PLeaf4_t8.ringPart false)).2
    let w5 := (walkPlan4Sim L w4 (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2
    let w6 := (walkPlan4Sim L w5 [.D 28, .E 2]).2
    let w7 := (walkPlan4Sim L w6 [.pos 0 21]).2
    let w8 := (walkPlan4Sim L w7 [.G 16, .open4 0]).2
    let w9 := (walkPlan4Sim L w8 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2
    let w10 := (walkPlan4Sim L w9 [.pos 1 20, .open4 1]).2
    let w11 := (walkPlan4Sim L w10 (rep4 9 (rnd4 2 2))).2
    let o0 := os.getD 0 default
    let o1 := os.getD 1 default
    P.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ ∧
    P.length ≤ Lvm.T.qVlvm ∧
    (L.getD 0 default).ht = 22 ∧ (L.getD 0 default).leafB / 8 = 96 ∧
    (L.getD 0 default).draws = 6 ∧ (L.getD 1 default).draws = 4 ∧
    (L.getD 1 default).ht = 20 ∧ (L.getD 1 default).leafB / 8 = 64 ∧
    o0.t = 27 ∧ o0.h = 22 ∧ o0.per = 5 ∧ o0.row = 768 ∧ o0.pd0 + 6 ≤ P.length ∧ 1 ≤ o0.pd0 ∧
    (P.getD o0.pd0 default).len = 72 ∧
    ([1, 2, 3, 4, 5].all fun j => (P.getD (o0.pd0 + j) default).len == 32) = true ∧
    o1.t = 20 ∧ o1.h = 20 ∧ o1.per = 6 ∧ o1.row = 512 ∧ o1.pd0 + 4 ≤ P.length ∧ 1 ≤ o1.pd0 ∧
    (P.getD o1.pd0 default).len = 40 ∧
    ([1, 2, 3].all fun j => (P.getD (o1.pd0 + j) default).len == 32) = true ∧
    PLeaf4_t8.treePart.all isPlain4 = true ∧
    PLeaf4_t8.treePart.filterMap toItem6 = Lvm6.QK.treeItems 18 ∧
    PLeaf4_t8.openPart2 = openPart2Inner4 ∧
    laneW4 P w1 = geoLeaf4.laneAt 1 ∧
    geoLeaf4.laneAt 1 + 9 * 42 = geoLeaf4.laneAt 2 ∧
    laneW4 P w2 = aTreeLeaf4 ∧
    laneW4 P w3 = geoLeaf4.laneAt iR_L4 ∧
    laneW4 P w4 = geoLeaf4.laneAt iO_L4 ∧
    geoLeaf4.laneAt iO_L4 + 7 * 27 = geoLeaf4.laneAt (iO_L4 + 21) ∧
    laneW4 P w5 = geoLeaf4.laneAt (iO_L4 + 24) ∧
    geoLeaf4.laneAt (iO_L4 + 25) = geoLeaf4.laneAt (iO_L4 + 24) + 9 * 28 ∧
    laneW4 P w6 = geoLeaf4.laneAt (iO_L4 + 26) ∧
    geoLeaf4.laneAt (iO_L4 + 26) = eLane6 P o0.pd0 + 9 ∧
    laneW4 P w7 = geoLeaf4.laneAt (iO_L4 + 27) ∧
    laneW4 P w8 = geoLeaf4.laneAt (iO_L4 + 29) ∧
    geoLeaf4.laneAt (iO_L4 + 29) + 5 * 27 = geoLeaf4.laneAt (iO_L4 + 44) ∧
    laneW4 P w9 = geoLeaf4.laneAt (iO_L4 + 46) ∧
    geoLeaf4.laneAt (iO_L4 + 46) = eLane6 P o1.pd0 + 5 ∧
    laneW4 P w10 = geoLeaf4.laneAt (iO_L4 + 48) ∧
    w11.i = P.length ∧
    geoLeaf4.drawsIn 1 2 = (List.range 42).map (fun j => ld2 (geoLeaf4.laneAt 1 + 9 * j)) ∧
    geoLeaf4.scalarsAt 2 = [ld2 (geoLeaf4.laneAt 2), ld2 (geoLeaf4.laneAt 2 + 2)] := by
  decide +kernel

/-- Helper: `treeCols4 x.h out` claims are all multiaffine in 21 variables. -/
theorem treeCols4_multiaffine (h : Digest) (out : Lvm6.K.TreeOut) (hρ : out.ρ.length = 17) :
    ∀ cl ∈ treeCols4 h out, cl.Multiaffine 21 := by
  intro cl hcl
  unfold treeCols4 at hcl
  rcases List.mem_append.mp hcl with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h1
      exact multiaffine_eqPt21 _ (by simp [hρ]) _
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h2
      exact multiaffine_eqPt21 _ (by simp [hρ]) _
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h3
    exact multiaffine_eqPt21 _ (by simp) _

private theorem byteOf_laneAt4 (b : ByteArray) (o : ℕ) {k : ℕ} (hk : k < 8) :
    Lvm6.byteOf (Lvm.laneAt b o) k = b.get! (o + k) := by
  apply UInt8.toNat_inj.mp
  change (Lvm.laneAt b o >>> (8 * k).toUInt64).toUInt8.toNat = (b.get! (o + k)).toNat
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Lvm.VEq.toNat_laneAt]
  let f : ℕ → ℕ := fun i => (b.get! (o + i)).toNat
  have hsum : (∑ i : Fin 8, (b.get! (o + i.val)).toNat * 256 ^ (i : ℕ)) =
      f 0 + f 1 * 256 + f 2 * 256 ^ 2 + f 3 * 256 ^ 3 + f 4 * 256 ^ 4 +
      f 5 * 256 ^ 5 + f 6 * 256 ^ 6 + f 7 * 256 ^ 7 := by
    rw [Fin.sum_univ_eight]; dsimp only [f, Fin.isValue]; norm_num
  rw [hsum]
  have h0 : f 0 < 256 := (b.get! (o + 0)).toNat_lt
  have h1 : f 1 < 256 := (b.get! (o + 1)).toNat_lt
  have h2 : f 2 < 256 := (b.get! (o + 2)).toNat_lt
  have h3 : f 3 < 256 := (b.get! (o + 3)).toNat_lt
  have h4 : f 4 < 256 := (b.get! (o + 4)).toNat_lt
  have h5 : f 5 < 256 := (b.get! (o + 5)).toNat_lt
  have h6 : f 6 < 256 := (b.get! (o + 6)).toNat_lt
  have h7 : f 7 < 256 := (b.get! (o + 7)).toNat_lt
  change _ / 2 ^ ((8 * k).toUInt64.toNat % 64) % 256 = f k
  interval_cases k <;>
    simp only [UInt64.toNat_ofNat', Nat.reduceMul, Nat.reduceMod, Nat.reducePow] <;> omega

/-- Helper: `dLane` of a digest read from `M.k (sbC + hdrW (3 + m))` equals `kv M (hdrLaneC (3 + m))`! -/
private theorem kOfLane_dLane_hdr4 {P : List PE6} {ws : List Word} {M : Mem}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    {hdrB : ℕ} (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩) (hhdrB : 56 ≤ hdrB)
    (hsz : hashedLen6 P ≤ 8 * ws.length) (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {m : ℕ} (hm : m < 4) :
    K.ofLane (dLane (Lvm.digestAt ((reassemble4 P (decode6 P ws)).extract 0 hdrB) 24) m) =
      kv M (hdrLaneC (3 + m)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hb1 : bOff6 P 1 = 48 := by
    cases P with
    | nil => simp at hP2
    | cons a r =>
      simp only [List.getD_cons_zero] at h0; subst h0; rfl
  have hb2 : bOff6 P 2 = 48 + (8 + (32 + hdrB) + 32) := by
    cases P with
    | nil => simp at hP2
    | cons a r => cases r with
      | nil => simp at hP2
      | cons b r' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 hP1
        subst h0; subst hP1
        simp only [bOff6, Lvm6.Q.lens6, Lvm.QLink.slenS, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  have h1 : ∀ l < 4, Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l) = (M.k (sbC + Lvm6.Q.hdrW (3 + l))).val := by
    intro l hl
    have hcell : Lvm6.Q.hdrW (3 + l) < ws.length := by
      have hbd := bOff6_mono4 P (a := 2) (b := P.length) hP2
      rw [bOff6_end4, hb2] at hbd
      have := hsz
      simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
    have hM1 : M.k (sbC + Lvm6.Q.hdrW (3 + l)) = laneK ws (Lvm6.Q.hdrW (3 + l)) := by
      simpa [sbC] using hM (Lvm6.Q.hdrW (3 + l)) hcell
    have hlane : Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l) =
        Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l)) := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l)).toNat = (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat
      rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_laneAt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((π.extract 0 hdrB).get! (24 + 8 * l + k.val)) = ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + k.val)) := by
        rw [Lvm.Replay.get!_bl, Lvm.Replay.get!_bl, hblHdr, Lvm6.Q.hdrOf6,
          List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        congr 1; omega
      rw [hk]
    rw [hlane, hM1]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat = (laneK ws (Lvm6.Q.hdrW (3 + l))).val.toNat
    have hq1 : Lvm.Replay.bl (Lvm.Replay.qOf tr 1) = ((wordsBytes ws).drop 56).take (32 + hdrB) := by
      have := bl_qOf6 P ws (by omega : 1 < P.length)
      rw [hP1, hb1] at this; exact this
    have hleEq : (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat =
        Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) := by
      rw [Lvm.VEq.toNat_laneAt, Lvm.QLink.lw]
      have hwb : ∀ b < 8, (((wordsBytes ws).drop 56).take (32 + hdrB)).getD (32 + (24 + 8 * l) + b) 0 =
          (wordsBytes ws).getD (8 * Lvm6.Q.hdrW (3 + l) + b) 0 := fun b hb => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          ← List.getD_eq_getElem?_getD, show 56 + (32 + (24 + 8 * l) + b) = 8 * Lvm6.Q.hdrW (3 + l) + b by
            simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega]
      have hstep : ∀ b < 8, ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + b)).toNat =
          Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) / 256 ^ b % 256 := fun b hb => by
        rw [Lvm.Replay.get!_bl, hq1, hwb b hb, Lvm.QLink.byte_of_lane ws (Lvm6.Q.hdrW (3 + l)) b hb]
        simp [Nat.toUInt8]
      have hsum : ∑ i : Fin 8, ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + i.val)).toNat * 256 ^ (i : ℕ) =
          ∑ i : Fin 8, (Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) / 256 ^ (i : ℕ) % 256) * 256 ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i _ => by rw [hstep i.val i.isLt]
      rw [hsum, Fin.sum_univ_eight]
      set xw := Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l))
      have hlt : xw < 2 ^ 64 := (ws.getD (Lvm6.Q.hdrW (3 + l)) 0).isLt
      change (xw / 1 % 256) * 1 + (xw / 256 % 256) * 256 + (xw / 256 ^ 2 % 256) * 256 ^ 2 +
        (xw / 256 ^ 3 % 256) * 256 ^ 3 + (xw / 256 ^ 4 % 256) * 256 ^ 4 +
        (xw / 256 ^ 5 % 256) * 256 ^ 5 + (xw / 256 ^ 6 % 256) * 256 ^ 6 +
        (xw / 256 ^ 7 % 256) * 256 ^ 7 = xw
      omega
    rw [hleEq]
    rfl
  have hd : dLane (Lvm.digestAt (π.extract 0 hdrB) 24) m = Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * m) := by
    refine Lvm6.word_ext fun k hk => ?_
    rw [Lvm6.byteOf_dLane _ _ hk, byteOf_laneAt4 _ _ hk]
    simp only [Lvm.digestAt, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
      Vector.getElem?_eq_getElem (by omega : 8 * m + k < 32), Vector.getElem_ofFn, Option.getD_some]
    rw [show 24 + (8 * m + k) = 24 + 8 * m + k by omega]
  rw [hd, h1 m hm]
  unfold kv hdrLaneC
  simp only [sbC, Lvm6.Q.hdrW, Lvm6.Q.seedW, Nat.zero_add]
  rfl

/-! ### Abstract `afterV` Output Length Lemmas (Zero Circuit Evaluation!) -/

private theorem afterV_bind_elim {α β : Type} :
    ∀ (vs : List V.Val) (p : VerifierProgram α) (f : α → VerifierProgram β) {b : β},
      afterV (p >>= f) vs = some (.ret b) →
      ∃ l₁ l₂ a, vs = l₁ ++ l₂ ∧ afterV p l₁ = some (.ret a) ∧ afterV (f a) l₂ = some (.ret b)
  | [], .ret a, _, _, h => ⟨[], [], a, rfl, rfl, h⟩
  | v :: vs, .ret a, _, _, h => ⟨[], v :: vs, a, rfl, rfl, h⟩
  | [], .fail, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | _ :: _, .fail, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .read _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .sample _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .grind _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | _ :: _, .grind _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .commit _ _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .query _ _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | v :: vs, .read k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
      exact ⟨_ :: l₁, l₂, a, rfl, h1, h2⟩
  | v :: vs, .sample k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
      exact ⟨_ :: l₁, l₂, a, rfl, h1, h2⟩
  | v :: vs, .commit ht w k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      split at h
      · rename_i hc
        obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs k f h
        exact ⟨_ :: l₁, l₂, a, rfl, by simp [afterV, hc, h1], h2⟩
      · simp at h
  | v :: vs, .query i ps k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      split at h
      · rename_i hc
        obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
        exact ⟨_ :: l₁, l₂, a, rfl, by simp [afterV, hc, h1], h2⟩
      · simp at h

private theorem afterV_pure_elim {α : Type} {a b : α} {vs : List V.Val}
    (h : afterV (pure a : VerifierProgram α) vs = some (.ret b)) : vs = [] ∧ a = b := by
  cases vs with
  | nil => simp [Pure.pure, afterV] at h; exact ⟨rfl, h⟩
  | cons _ _ => simp [Pure.pure, afterV] at h

private theorem afterV_e2Reads_len : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm.E2V.e2Reads n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm.E2V.e2Reads at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_e2Reads_len n l₃ xs h3]

private theorem afterV_dDraws_len : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm6.K.dDraws n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm6.K.dDraws at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_dDraws_len n l₃ xs h3]

private theorem afterV_gPoint_len (g n : ℕ) (vs : List V.Val) (out : List E2)
    (h : afterV (Lvm6.K.gPoint g n) vs = some (.ret out)) : out.length = n + 1 := by
  unfold Lvm6.K.gPoint at h
  obtain ⟨_, l₂, c, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, cs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, rfl⟩ := afterV_pure_elim h4
  simp [afterV_dDraws_len n l₃ cs h3]

private theorem afterV_packRoundsN_len (g : ℕ) :
    ∀ (rs : List E2) (v : E2) (vs : List V.Val) (out : E2 × List E2),
      afterV (Lvm6.KPack.packRoundsN g rs v) vs = some (.ret out) → out.2.length = rs.length
  | [], _, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | r :: rs, v, vs, out, h => by
      unfold Lvm6.KPack.packRoundsN at h
      obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨l₄, l₅, res, _, h4, h5⟩ := afterV_bind_elim l₃ _ _ h3
      obtain ⟨_, rfl⟩ := afterV_pure_elim h5
      simp [afterV_packRoundsN_len g rs _ l₄ res h4]

private theorem afterV_sumcheckE2_len (g count : ℕ) :
    ∀ (modes : List (Option E2)) (claim : E2) (vs : List V.Val) (out : List E2 × E2),
      afterV (Lvm.E2V.sumcheckE2 g claim count modes) vs = some (.ret out) → out.1.length = modes.length
  | [], _, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | m :: ms, cl, vs, out, h => by
      unfold Lvm.E2V.sumcheckE2 at h
      obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨l₄, l₅, res, _, h4, h5⟩ := afterV_bind_elim l₃ _ _ h3
      obtain ⟨_, rfl⟩ := afterV_pure_elim h5
      simp [afterV_sumcheckE2_len g count ms _ l₄ res h4]

private theorem afterV_layer6_ptLen (κ step : ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
    (cl' : Lvm.E2V.KClaim E2) (h : afterV (Lvm6.K.layer6 κ step cl) vs = some (.ret cl')) :
    cl'.point.length = cl.point.length := by
  unfold Lvm6.K.layer6 at h
  obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₄, _, _, _, h4⟩ := afterV_bind_elim l₃ _ _ h3
  obtain ⟨l₅, l₆, vp, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₇, lv, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  unfold Lvm6.KPack.layerTailE2N at h7
  obtain ⟨_, l₈, _, _, _, h8⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨_, l₉, _, _, _, h9⟩ := afterV_bind_elim l₈ _ _ h8
  obtain ⟨_, l₁₀, _, _, _, h10⟩ := afterV_bind_elim l₉ _ _ h9
  obtain ⟨_, rfl⟩ := afterV_pure_elim h10
  exact afterV_packRoundsN_len _ _ _ l₅ vp h5

private theorem afterV_layers6_ptLen (κ : ℕ) :
    ∀ (steps : List ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
      (cl' : Lvm.E2V.KClaim E2),
      afterV (Lvm6.K.layers6 κ steps cl) vs = some (.ret cl') → cl'.point.length = cl.point.length
  | [], _, vs, cl', h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | s :: ss, cl, vs, cl', h => by
      unfold Lvm6.K.layers6 at h
      obtain ⟨l₁, l₂, c1, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
      exact (afterV_layers6_ptLen κ ss c1 l₂ cl' h2).trans (afterV_layer6_ptLen κ s cl l₁ c1 h1)

private theorem afterV_treeProg18_lens (vs : List V.Val) (outT : Lvm6.K.TreeOut)
    (h : afterV (Lvm6.K.treeProg 18) vs = some (.ret outT)) :
    outT.ρ.length = 17 ∧ outT.en.pt.length = 22 ∧ outT.en.s.length = 64 := by
  unfold Lvm6.K.treeProg at h
  obtain ⟨_, l₂, δ, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, ρ, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₅, dd, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₆, u, _, _, h6⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨_, l₇, o', _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨l₈, l₉, hd, _, h8, h9⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨l₁₀, l₁₁, en, _, h10, h11⟩ := afterV_bind_elim l₉ _ _ h9
  obtain ⟨_, rfl⟩ := afterV_pure_elim h11
  have hρLen : ρ.length = 17 := afterV_gPoint_len _ _ l₃ ρ h3
  unfold Lvm6.K.kHead6 at h8
  obtain ⟨_, l₈b, lanes, _, _, h8b⟩ := afterV_bind_elim l₈ _ _ h8
  obtain ⟨l₈c, l₈d, cl, _, h8c, h8d⟩ := afterV_bind_elim l₈b _ _ h8b
  obtain ⟨_, rfl⟩ := afterV_pure_elim h8d
  have hclPt : cl.point.length = 14 := by
    rw [afterV_layers6_ptLen 18 _ _ l₈c cl h8c]
    simp [Lvm6.K.firstClaimT, hρLen]
  unfold Lvm6.K.treeEnd6 at h10
  obtain ⟨l₁₀a, l₁₀b, lv, _, h10a, h10b⟩ := afterV_bind_elim l₁₀ _ _ h10
  obtain ⟨l₁₀c, l₁₀d, s, _, h10c, h10d⟩ := afterV_bind_elim l₁₀b _ _ h10b
  obtain ⟨_, l₁₀e, _, _, _, h10e⟩ := afterV_bind_elim l₁₀d _ _ h10d
  obtain ⟨_, rfl⟩ := afterV_pure_elim h10e
  have hlvLen : lv.1.length = 8 := by
    simpa using afterV_sumcheckE2_len _ _ _ _ l₁₀a lv h10a
  have hsLen : s.length = 64 := afterV_e2Reads_len 64 l₁₀c s h10c
  refine ⟨hρLen, ?_, hsLen⟩
  simp [hlvLen, hclPt]

/-- Abstract `Leaf4` phase-replay helper: takes abstract `(tOut : TreeOutC)` and `(pC : Ptr)`
so `treeG6` / `progLeaf4` are NEVER unfolded during replay proof checking. -/
private theorem leaf4_replay_of_ok
    {cCtx : Ctx} {M : Mem} {ws : List Word} {vk c : Digest}
    (hGuard : guardInner4All = true)
    (hPlanL : plan4OkB planLeaf4_t8 opensLeaf4_t8 = true)
    (hLink : LaneLink4 planLeaf4_t8 opensLeaf4_t8 ws)
    (hMws0 : ∀ j < ws.length, M.k j = laneK ws j)
    (hPowLanes : PowLanes6 planLeaf4_t8 ws)
    (hGateC : gateC.val M = 1)
    (hHdr : ChildHdr4 false vk c (decode6 planLeaf4_t8 ws))
    (tOut : TreeOutC)
    (hTreeRuns : Runs M (layItems (Lvm6.QK.treeItems 18) aTreeLeaf4) (Lvm6.K.treeProg 18) (TreeRep M tOut))
    (pC : Ptr)
    (hCcOk : Ok cCtx M (ccGoLeaf4 tOut ccbC gateC) pC) :
    (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c
      (reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws))).runSeq (decode6 planLeaf4_t8 ws) = some true := by
  obtain ⟨hSLFull, hSPFull, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hP1, hPLen, hL0ht, hL0lb, hL0d, hL1d, hL1ht, hL1lb,
    ho0t, ho0h, ho0per, ho0row, ho0pd, ho0pd1, ho0l0, ho0lRB,
    ho1t, ho1h, ho1per, ho1row, ho1pd, ho1pd1, ho1l0, ho1lRB,
    hTreePlain, hTreeFilt, hOpenEq, hLW1, hComE, hLW2, hLW3, hLW4,
    ha0Hi, ha0Ood, ha0Y, ha0Pos, ha0PosE, ha0Lam, ha1Rnd, ha1Sc, ha1Pos, ha1PosE, ha1Sum, hwEnd,
    hDrawsIn12, hScAt2⟩ := leaf4_phase_lanes
  have ho0lR : ∀ j, 1 ≤ j → j < 6 → (planLeaf4_t8.getD ((opensLeaf4_t8.getD 0 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj6
    have hall := List.all_eq_true.mp ho0lRB
    have hmem : j ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  have ho1lR : ∀ j, 1 ≤ j → j < 4 → (planLeaf4_t8.getD ((opensLeaf4_t8.getD 1 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj4
    have hall := List.all_eq_true.mp ho1lRB
    have hmem : j ∈ ([1, 2, 3] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  refine VInner4Fast_runSeq_of_walk4 (isPure := false) hPlanL hLink hP1 hHdr
    plans4_sched_static.1 plans4_sched_static.2.1 ⟨rfl, rfl⟩ fun ns0 hns0 hInv0 => ?_
  set tr := decode6 planLeaf4_t8 ws
  set π := reassemble4 planLeaf4_t8 tr
  have hSchSplit : schedLeaf4_t8 =
      [.cap4 0] ++ ([.D 42, .E 2] ++ (PLeaf4_t8.treePart ++ (PLeaf4_t8.ringPart false ++ openPart2Inner4))) := by
    unfold schedLeaf4_t8 Shape4.commitPart2
    rw [hOpenEq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [hSchSplit] at hInv0 ⊢
  -- Phase 1: commit (`.cap4 0` + `[.D 42, .E 2]`)
  obtain ⟨sC0, nsC0, haC0, hIC0, hrC0, hvC0⟩ :=
    sim_stepItem4 hPlanL hLink hMws0 hPowLanes (.cap4 0) hInv0
  dsimp only [stepMeta4] at hIC0
  obtain ⟨sC1, nsC1, haC1, hIC1, hrC1, heC1, hnC1, hpC1, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes [.D 42, .E 2] (List.all_eq_true.mp (by decide)) hIC0
  simp only [hL0ht, hL0lb] at hvC0
  have hfC1 : ([.D 42, .E 2] : List Item4).filterMap toItem6 = [.D 42, .E 2] := rfl
  rw [hfC1, hLW1] at heC1 hpC1
  have hComV := commit4_afterV (M := M) 96 (geoLeaf4.laneAt 1) hpC1 hnC1 heC1
  -- Phase 2: tree (`treeG6 18` -> `tree4Leaf x`)
  obtain ⟨sT, nsT, haT, hIT, hrT, heT, hnT, hpT, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes PLeaf4_t8.treePart (List.all_eq_true.mp hTreePlain) hIC1
  rw [hTreeFilt, hLW2] at heT hpT
  obtain ⟨outT, houtTV, hTreeRep⟩ := afterV_of_runs hTreeRuns hpT hnT heT
  obtain ⟨hδ, hρ, hdd, hu, hpt, hs⟩ := hTreeRep
  obtain ⟨hρLen, hptLen, hsLen⟩ := afterV_treeProg18_lens _ outT houtTV
  -- Phase 3: ring (`ringPhaseLeafGen 16` -> `ring4 16`)
  obtain ⟨sR, nsR, haR, hIR, hrR, heR, hnR, hpR, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes (PLeaf4_t8.ringPart false) (List.all_eq_true.mp (by decide)) hIT
  have hfR : (PLeaf4_t8.ringPart false).filterMap toItem6 = [.B, .G 16, .D 16] := rfl
  rw [hfR, hLW3] at heR hpR
  -- Decompose `ccGoLeaf4` via `ok_bind'`!
  unfold ccGoLeaf4 at hCcOk
  obtain ⟨hPreOk, hCc1, _⟩ := Lvm.QSig.ok_bind' hCcOk
  obtain ⟨hRingOk, hOpenOk, _⟩ := Lvm.QSig.ok_bind' hCc1
  set pr := (Lvm6.Leaf.Dep.ccPreL tOut pC).1
  obtain ⟨hprZ, hprOne, hprTv⟩ := hsA_of_ok (hsA_of_hs (hs_ccPreL tOut)) hPreOk
  set xHdr := hdr4OfProof π
  have hb0 : Lvm.u64At π 8 = 0 := by
    obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hPlanL
    have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 43 := by
      rw [qOf_size6 planLeaf4_t8 ws (by omega) (Lvm6.Q.hB6 hLink.size (by omega)), hP1]
    obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr planLeaf4_t8 hP2 h0 ⟨hdrLen4 43, hP1⟩
    have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrLen4 43 := by
      rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left]
    have hu8 : Lvm.u64At π 8 = le8 (Lvm.Replay.bl π) 8 := by
      show (Lvm.laneAt π 8).toNat = _; rw [Lvm.VEq.toNat_laneAt]
      simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, Lvm.Replay.get!_bl]
      norm_num
    rw [hu8, hrest]
    have hle8 : le8 (Lvm6.Q.hdrOf6 tr ++ rest) 8 = le8 (Lvm6.Q.hdrOf6 tr) 8 := by
      unfold le8; apply congrArg List.sum; apply List.map_congr_left; intro k hk
      have hk8 := List.mem_range.mp hk
      have h8k : 8 + k < (Lvm6.Q.hdrOf6 tr).length := by rw [hlenH]; exact lt_of_lt_of_le (by omega) (by decide : 16 ≤ hdrLen4 43)
      rw [List.getD_append _ _ _ _ h8k]
    rw [hle8]; exact hHdr.2.2.1
  have hxH : xHdr.h = Lvm.digestAt (π.extract 0 (hdrLen4 43)) 24 := by
    unfold xHdr hdr4OfProof hdrView4 modeHdrLen4
    simp only [hb0, beq_self_eq_true, ↓reduceIte]
    apply Vector.ext; intro i hi
    simp only [Lvm6.rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Lvm.Replay.get!_bl]
  set c0 : List StackClaim6 :=
    [(fun pt => eqPt ((draws M (geoLeaf4.laneAt 1) 42).take 21) pt, ev2 M (ld2 (geoLeaf4.laneAt 1 + 9 * 42))),
     (fun pt => eqPt ((draws M (geoLeaf4.laneAt 1) 42).drop 21) pt, ev2 M (ld2 (geoLeaf4.laneAt 1 + 9 * 42 + 2)))]
  set sl : SliceClaim := ⟨outT.en.pt.take 21, fun z => outT.en.s.getD z 0⟩
  set st : List StackClaim6 := c0 ++ treeCols4 xHdr.h outT
  have hSlS : List.ofFn sl.s = tOut.s.map (ev2 M) := by
    rw [hs]
    refine List.ext_getElem (by rw [List.length_ofFn, hsLen]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem outT.en.s 0 (by rw [hsLen]; exact hi)
  have hStV : st.map (·.2) =
      (geoLeaf4.scalarsAt 2 ++ pr.2.2 ++ ((List.range 4).map fun m => tOut.dd.getD (4 + m) pr.1) ++
        ((List.range 4).map fun m => (⟨hdrLaneC (3 + m), pr.1.re⟩ : C2))).map (ev2 M) := by
    have hz2 : ev2 M pr.1 = 0 := Lvm6.QC.ev2_of_zero hprZ
    have hzk : kv M pr.1.re = 0 := kv_re_zero hz2
    have hC1 : c0.map (·.2) = (geoLeaf4.scalarsAt 2).map (ev2 M) := by
      simp only [c0, hScAt2, hComE, List.map_cons, List.map_nil]
    have hC2 : ((List.range 4).map fun m => outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0)) =
        pr.2.2.map (ev2 M) := by
      rw [hprTv]
      apply List.map_congr_left; intro m _
      have hδM : outT.δ.getD m 0 = kv M (tOut.δ.getD m pr.1.re) := by
        rw [← hδ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases tOut.δ[m]? <;> simp [hzk]
      rw [← hdd, hδM, ← hρ]
    have hC3 : ((List.range 4).map fun m => outT.dd.getD (4 + m) 0) =
        ((List.range 4).map fun m => tOut.dd.getD (4 + m) pr.1).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m _
      simp only [Function.comp_def, ← hdd, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases tOut.dd[4 + m]? <;> simp [hz2]
    have hC4 : ((List.range 4).map fun m => kF (K.ofLane (dLane xHdr.h m))) =
        ((List.range 4).map fun m => (⟨hdrLaneC (3 + m), pr.1.re⟩ : C2)).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m hm
      have hm4 := List.mem_range.mp hm
      simp only [Function.comp_def, ev2_mk]
      have hdl := kOfLane_dLane_hdr4 (plan4OkB_full hPlanL).1 (plan4OkB_full hPlanL).2.1
        hP1 (by decide : 56 ≤ hdrLen4 43) hLink.size hMws0 hm4
      rw [hxH, hdl, show kv M pr.1.re = 0 from hzk]; rfl
    have hTC : (treeCols4 xHdr.h outT).map (·.2) =
        ((List.range 4).map fun m => outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0)) ++
        ((List.range 4).map fun m => outT.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m => kF (K.ofLane (dLane xHdr.h m))) := by
      simp only [treeCols4, List.map_append, List.map_map, Function.comp_def]
    simp only [st, List.map_append, hTC, hC1, hC2, hC3, hC4, List.append_assoc]
  have hRingRuns := hsA_of_ok (ringPhaseLeafGen_har (by decide : 16 ≤ 64) sl st tOut.s _
    (geoLeaf4.laneAt iR_L4) gateC) hRingOk
  obtain ⟨clR, hRingV, hRingEq⟩ := afterV_of_runsO_bl hRingRuns hpR hnR heR
  obtain ⟨hclEq, hvalEq⟩ := hRingEq hSlS hStV
  set rp := (Lvm6.Leaf.Dep.ringPhaseLeafGen 16 tOut.s _ (geoLeaf4.laneAt iR_L4) gateC _).1
  -- Multiaffine & `WAt` for `wBatchGMulti` of the 15 `Leaf4` claims!
  have hSlLen : sl.pt.length = 21 := by simp [sl, hptLen]
  have hStMA : ∀ cl ∈ st, cl.Multiaffine 21 := fun cl hcl => by
    rcases List.mem_append.mp hcl with h1 | h2
    · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact multiaffine_eqPt21 _ (by simp [draws]) _
    · exact treeCols4_multiaffine xHdr.h outT hρLen cl h2
  have hclRMA : clR.Multiaffine 21 := by
    rw [hclEq]
    exact (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st _ hSlLen fun cl hcl => (Lvm6.multiaffine_iff_mle 21 cl).mp (hStMA cl hcl))
  have hCssEq :
      ([[c0.getD 0 default],
        [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
        [c0.getD 1 default],
        ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
          if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)),
        ((List.range 4).map fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
          kF (K.ofLane (dLane xHdr.h m))))] : List (List Lvm6.Ring.Claim)).flatten =
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC (Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))) st := by
    have h8 : ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
        if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)) =
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
          outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0))) ++
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF (4 + m) 3) pt,
          outT.dd.getD (4 + m) 0)) := by
      rw [show List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) by decide, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun m hm => by have hm4 := List.mem_range.mp hm; simp [hm4])
        (List.map_congr_left fun m _ => by simp only [Function.comp_def, show ¬ (4 + m < 4) by omega, ↓reduceIte])
    rw [h8]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC, st, c0, treeCols4, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_assoc]
  have hPreEq : ∀ M', M' = M → ((geoLeaf4.drawsIn 1 2).take 21).map (ev2 M') = (draws M (geoLeaf4.laneAt 1) 42).take 21 := by
    intro M' hMM; rw [hMM, hDrawsIn12, List.map_take, List.map_map]; rfl
  have hPreEq' : ∀ M', M' = M → ((geoLeaf4.drawsIn 1 2).drop 21).map (ev2 M') = (draws M (geoLeaf4.laneAt 1) 42).drop 21 := by
    intro M' hMM; rw [hMM, hDrawsIn12, List.map_drop, List.map_map]; rfl
  set cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG ((geoLeaf4.drawsIn 1 2).take 21)),
     wSingle (ringClaimG 21 (tOut.pt.take 21) rp.ft rp.gt),
     wSingle (eqClaimG ((geoLeaf4.drawsIn 1 2).drop 21)),
     eqBitsEvenFanG tOut.ρ 3,
     fun x g => do
       let z' ← g2Zero ⟨g, g⟩; let one' ← g2Const 1 z'
       let e0 ← eqAtG z' one' (x.take 18) 0; let eTop ← g2Mul e0 (x.getD 20 z') z'
       eqTreeScaledG z' eTop ((x.drop 18).take 2)]
  have hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G) cGs
      [[c0.getD 0 default],
       [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
       [c0.getD 1 default],
       ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
         if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)),
       ((List.range 4).map fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
         kF (K.ofLane (dLane xHdr.h m))))] := by
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq)) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have hRO : Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) =
          Lvm6.Ring.ringClaim 21 sl.pt (List.ofFn sl.s) [] (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) := by
        unfold Lvm6.ringOf; rw [hSlLen]
      rw [hRO]
      exact ringClaim_ok _ 21 (tOut.pt.take 21) rp.ft rp.gt sl.pt (List.ofFn sl.s)
        (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) fun M' hMM => by
          rw [hMM]; exact ⟨by rw [List.map_take, hpt], rfl, rfl⟩
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq')) ?_
    refine List.Forall₂.cons ?_ ?_
    · exact eqBitsEvenFanG_okN 21 _ tOut.ρ outT.ρ 3 (by omega) _ fun M' hMM => by rw [hMM]; exact hρ
    refine List.Forall₂.cons (leaf4RootFan_okN _ _) List.Forall₂.nil
  have hw0 : WAt (ℓ := 7) (fun M' => M' = M) (w₀4 clR) (wBatchGMulti cGs rp.lam) := by
    have hMA0 := hclEq ▸ hclRMA
    unfold claimOf4 at hMA0
    rw [← hCssEq] at hMA0
    have hW := wBatchGMulti_ok _ cGs (ev2 M rp.lam) rp.lam (fun M' => M' = M) hGs
      (fun M' hMM => by rw [hMM]) hMA0
    rw [hclEq]; unfold claimOf4; rw [← hCssEq]; exact hW
  -- Phase 4: openPart2Inner4 via `walk4_openPart2_afterV`!
  obtain ⟨segOpen, nsFin, hAccOpen, hOffFin, hRunOpen, hOpenV⟩ :=
    walk4_openPart2_afterV hPlanL hLink hMws0 hPowLanes false ccbC gateC hGateC
      hIR (geoLeaf4.laneAt iO_L4) (geoLeaf4.laneAt (iO_L4 + 21)) (geoLeaf4.laneAt (iO_L4 + 21) + 14)
      (geoLeaf4.laneAt (iO_L4 + 24)) (geoLeaf4.laneAt (iO_L4 + 25)) (geoLeaf4.laneAt (iO_L4 + 26))
      (geoLeaf4.laneAt (iO_L4 + 27)) (geoLeaf4.laneAt (iO_L4 + 29)) (geoLeaf4.laneAt (iO_L4 + 44))
      (geoLeaf4.laneAt (iO_L4 + 44) + 2 * 517) (geoLeaf4.laneAt (iO_L4 + 46)) (geoLeaf4.laneAt (iO_L4 + 48))
      (opensLeaf4_t8.getD 0 default) (opensLeaf4_t8.getD 1 default) rfl rfl
      ho0t ho0h ho0per ho0row ho0pd ho0pd1 ho0l0 ho0lR
      ho1t ho1h ho1per ho1row ho1pd ho1pd1 ho1l0 ho1lR
      hL0d hL1d hL1ht hL1lb hLW4 ha0Hi rfl ha0Ood ha0Y ha0Pos ha0PosE ha0Lam
      ha1Rnd ha1Sc rfl ha1Pos ha1PosE ha1Sum hwEnd
      clR hclRMA rp.val hvalEq _ (fun M' => M' = M) rfl hw0 _ hOpenOk
  -- Combine all 4 phases into `afterV (progInner4 inner4Phases 0 xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true)`!
  have hProgV : afterV (progInner4 inner4Phases 0 xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true) := by
    have hTree4V : afterV (tree4Leaf xHdr) (valsOfNV4 π sT) = some (.ret (sl, treeCols4 xHdr.h outT)) := by
      unfold tree4Leaf
      rw [show valsOfNV4 π sT = valsOfNV4 π sT ++ [] by simp, afterV_bind_append _ houtTV]; rfl
    have hAllVals : valsOfNV4 π nsFin.acc =
        (.cap 22 96 :: valsOfNV4 π sC1) ++ valsOfNV4 π sT ++ valsOfNV4 π sR ++ valsOfNV4 π segOpen := by
      rw [hAccOpen, haR, haT, haC1, haC0, hns0]
      simp only [valsOfNV4, List.reverse_append, List.reverse_nil, List.nil_append,
        List.map_append, List.append_assoc] at hvC0 ⊢
      rw [hvC0, List.singleton_append, List.cons_append]
    rw [hAllVals]
    unfold progInner4 inner4Phases
    simp only [List.append_assoc]
    rw [afterV_bind_append _ hComV, afterV_bind_append _ hTree4V, afterV_bind_append _ hRingV]
    exact hOpenV
  have hFTrue : guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) π nsFin.acc = true := by
    unfold guardGate4
    rw [hGuard, Bool.true_and,
      FInner4_eq_spec twin4_leaf4 (twin4_pure4_step2 hSLFull hSPFull) (twin4_pure4_rec hSLFull hSPFull)]
    unfold FInner4Spec
    rw [hb0]
    exact Lvm6.Node.replay_of_afterV _ _ hProgV
  refine ⟨nsFin, ?_⟩
  have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
      walk4 π' PLeaf4_t8.levels [it] ns f = stepItem4 π' PLeaf4_t8.levels it ns f := fun _ _ _ _ => rfl
  simp only [walk4_append, hSing]
  dsimp only [π, tr]
  rw [hrC0, hrC1, hrT, hrR, hRunOpen]
  simp only [OProg.runSeq]
  rw [decide_eq_true hOffFin, Bool.and_true]
  exact congrArg some hFTrue

/-- Explicit-witness `Leaf4` `ChildOk4` soundness at abstract `ly`: returns `ChildOk4` on the exact
concrete `(wsOfQ4 copy q, sigOfQ4 copy q)` read directly from stack `q`! -/
theorem leaf4_childOk_of_wiring_at_explicit {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {ly : Lay} (hSL : StaticOkLeaf4At ly)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 11 + l) = digWordK vk l)
    (hW : WiringRelE (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay (zViewOf4 (tiLeaf4At copy ly) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 (wsOfQ4 copy q)) (sigOfQ4 copy q) := by
  set ti := tiLeaf4At copy ly
  set ti0 := tiLeaf4Of ly
  set z := zViewOf4 ti pw q
  set M := memOf ly z
  have hPub : PubCells ti := fun l hl => by
    obtain ⟨h1, h2, h3⟩ := hSL.pub l hl
    have hpb : Lvm6.QD.pubBase ti = Lvm6.QD.pubBase (tiLeaf4Of ly) := by unfold Lvm6.QD.pubBase; rfl
    refine ⟨h1, by rw [hpb]; exact h2, ?_⟩
    rw [Lvm6.Ty.src?_eq, hpb]
    exact (Lvm6.Ty.src?_eq (tiLeaf4Of ly) _).symm.trans h3
  have hStreamC : StreamCells ti (cellPar6 (regBase6 ly .sflat) (regBase6 ly .sigma)) :=
    fun j hj => hSL.grd.streamCells j hj
  have hKs : ksAliasPB (ksPInner4 copy false) ti = true := by
    rcases hcopy with rfl | rfl
    · exact hSL.ks0
    · exact hSL.ks1
  -- 1. Extract circuit segments + aux rows from `WiringRelE` (via `ti0 = tiLeaf4Of ly`, identical `.Q` and `.lay`!)
  have hTiOne : ti.src? ly.one = some .one := by
    rw [Lvm6.Ty.src?_eq]
    exact (Lvm6.Ty.src?_eq (tiLeaf4Of ly) ly.one).symm.trans hSL.one
  have hZOne : z ly.one = 1 := zViewOf4_one ti pw q hTiOne
  have hOkAll : Ok (ctxOf progLeaf4) M famLeaf4 ⟨nK, 0⟩ :=
    segs_of_wiringRelE famLeaf4 nK 0 ti0 z rfl hSL.lay hSL.grd.wf hSL.grd.twinsOk hSL.grd.noE3
      hSL.asm.readd hZOne hW
  have hAuxRow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r :=
    fun b hb r hr => blkRows_of_wiringRelE ti0 z hSL.lay hSL.grd.noE3 hZOne hW hb r hr
  have hGateK : M.k (pbC + 1) = 1 := by
    have h := (pub_cell_zView4 hPub pw q (by decide : 1 < 2 ^ 10)).trans hpw1
    simpa only [M, z, ti, tiLeaf4At] using h
  have hGateC : gateC.val M = 1 := by
    show Lvm.FE.ofK (M.k (pbC + 1)) = 1; rw [hGateK]; rfl
  have hC : digAt M.k (pbC + 7) = c := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hPub pw q (by omega : 7 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwC l hl] at h
    simpa only [M, z, ti, tiLeaf4At, Nat.add_assoc] using h
  have hVk : digAt M.k (pbC + 11) = vk := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hPub pw q (by omega : 11 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwV l hl] at h
    simpa only [M, z, ti, tiLeaf4At, Nat.add_assoc] using h
  -- 2. Stream words `ws := wsOf M` (`2^16` words, matching `STREAM_{copy}` on `j < 2^15`!)
  set ws : List Word := wsOf M
  have hwsLen : ws.length = 2 ^ 16 := wsOf_length M
  have hMws : ∀ j < ws.length, M.k (sbC + j) = laneK ws j := fun j hj =>
    (laneK_wsOf M (by omega)).symm
  have hMws0 : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by simpa [sbC] using hMws j hj
  have hStreamQ : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j)) := fun j hj =>
    stream_cell_zView4 (ti := ti) hSL.disj hSL.sflat rfl hcopy hStreamC pw q hj
  -- 3. Decompose `famLeaf4` via `ok_bind'`
  unfold famLeaf4 at hOkAll
  obtain ⟨hTreeOk, hRest1, _⟩ := Lvm.QSig.ok_bind' hOkAll
  obtain ⟨hLinkOk, hRest2, _⟩ := Lvm.QSig.ok_bind' hRest1
  obtain ⟨hSigBindOk, hCcOk, _⟩ := Lvm.QSig.ok_bind' hRest2
  obtain ⟨hSigOk, _, _⟩ := Lvm.QSig.ok_bind' hSigBindOk
  -- 4. Extract `PowLanes6`, `PosBits`, `SigBits`, `LaneLink4`, `PadOkB`, `SigOk`, `ChildHdr4`
  have hPlanL : plan4OkB planLeaf4_t8 opensLeaf4_t8 = true := plans4_verified.2.2.2.2.1
  have hHashedL : hashedLen6 planLeaf4_t8 = 216192 := plans4_verified.2.1
  have hNBlkL : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = 1590 := plans4_verified.2.2.1
  have hSzL : hashedLen6 planLeaf4_t8 ≤ 8 * ws.length := by rw [hHashedL, hwsLen]; decide
  have hBitsOut := bitsOuts4 hSL.bits hAuxRow
  have hPowLanes : PowLanes6 planLeaf4_t8 ws :=
    powLanes4_of_rows hPlanL plans4_static_facts.2.2.2.2.2.2.2.2.1 hSL.pow hAuxRow hSzL
  have hPosBits := posBits_of_outs4
    (fun S hS => List.mem_append_right _ hS) hBitsOut
  have hPerL : ∀ o ∈ opensLeaf4_t8, o.per * o.h ≤ 128 ∧ 0 < o.per := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hHi0L : ∀ o ∈ opensLeaf4_t8, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ planLeaf4_t8.length := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.1, h.2.2.2.2.2.2.2.1⟩
  have hPdBoundL : ∀ k < opensLeaf4_t8.length, ∀ qIdx < nDraws4 opensLeaf4_t8 k,
      ansLane6 planLeaf4_t8 ((opensLeaf4_t8.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16 := by
    obtain ⟨hP2, hP0, hPtail, _, _, _⟩ := plan4OkB_full hPlanL
    have h0' : (planLeaf4_t8.getD 0 default).len = 7 := by rw [hP0]
    have hmod : ∀ i, 1 ≤ i → i < planLeaf4_t8.length → (planLeaf4_t8.getD i default).len % 8 = 0 :=
      fun i h1 hi => (hPtail i h1 hi).1
    intro k hk qIdx hqIdx
    have hlt : (opensLeaf4_t8.getD k default).pd0 + qIdx < planLeaf4_t8.length := by
      have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.2.1 k (List.mem_range.mpr hk)
      simp only [decide_eq_true_eq] at h; omega
    have hbd := ansLane6_bound4 h0' hP2 hmod hSzL hlt
    rw [hwsLen] at hbd; omega
  have hQIn : QIn4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 ws M :=
    qIn4_of_bits4 rfl rfl rfl rfl hGateK hSL.cst hPerL hPdBoundL hPosBits
  have hOBL : ∀ o ∈ opensLeaf4_t8,
      eLane6 planLeaf4_t8 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Leaf4.m ∧
      eLane6 planLeaf4_t8 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Leaf4.m := fun o ho =>
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : opensLeaf4_t8.all (fun o =>
      decide (eLane6 planLeaf4_t8 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Leaf4.m ∧
        eLane6 planLeaf4_t8 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Leaf4.m)) = true) o ho)
  have hCellsLt : (ctxOf progLeaf4).cells .K < 2 ^ 64 - 1 := hSL.asm.cellsLt
  obtain ⟨hLink, hPad⟩ := linkProgram4_sound qOk4_leaf4 hQIn (by rw [hwsLen]; decide)
    (by rw [hHashedL]) hOBL (ginj4 (max_lt hCellsLt (by decide : lay6Leaf4.sb + 2 ^ lay6Leaf4.m < 2 ^ 64 - 1)))
    (le_max_left _ _) (le_max_right _ _) hLinkOk.1 hLinkOk.2
  obtain ⟨hSigKS, hMd⟩ := sigKSin_and_md_of_sGood4 hcopy hKs pw hS
  have hSigBits : SigBits sigI4 soRLeaf4 M.k :=
    sigBits_of_outs M.k sigI4 soRLeaf4 (fun _ => noPl) (bitsSpecsLeaf4 soRLeaf4)
      (fun B hB => List.mem_append_left _ hB) (by simp [sigI4, sigI]) hBitsOut
  change Ok (ctxOf progLeaf4) M (qsigLeaf4 sigI4 sbC) pSLeaf4 at hSigOk
  obtain ⟨hSigOkRaw, hChildS, hHdrPairs, hMagic, hMode0, hNStar⟩ :=
    qsigLeaf4_sound (so := soRLeaf4) (by simp [sigI4, sigI]) hSigOk hGateK hSigKS rfl hSigBits pow_inj1024
  have hTrDig : digAt M.k sigI4.md = traceDigest (decode6 planLeaf4_t8 ws) := by
    have hB : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = if copy = 0 then B0Of isB2 else 1590 := by
      rw [hNBlkL]; rcases hcopy with rfl | rfl
      · simp [hCopyB rfl, B0Of]
      · simp
    have hBK : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = if copy = 0 then (if false then 1163 else 1590) else 1590 := by
      rw [hNBlkL]; rcases hcopy with rfl | rfl <;> simp
    exact traceDigest_of_sGood4 hcopy hS hPlanL plans4_static_facts.1 plans4_static_facts.2.2.1
      hHi0L hLink hPad hB hBK hStreamQ hMd
  have hSigOk' : SigOk vk (traceDigest (decode6 planLeaf4_t8 ws)) (sigAt' M.k sigI4.sg) = true := by
    rw [← hVk, ← hTrDig]; exact hSigOkRaw
  have hP1 : planLeaf4_t8.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ := leaf4_phase_lanes.1
  have hPLen : planLeaf4_t8.length ≤ Lvm.T.qVlvm := leaf4_phase_lanes.2.1
  have hHdr : ChildHdr4 false vk c (decode6 planLeaf4_t8 ws) := by
    obtain ⟨hP2, hP0, _, _, _, _⟩ := plan4OkB_full hPlanL
    have h152 : 152 ≤ (planLeaf4_t8.getD 1 default).len := by rw [hP1]; unfold hdrLen4; decide
    have hB1 : 56 + (planLeaf4_t8.getD 1 default).len ≤ (wordsBytes ws).length := by
      rw [hP1, wordsBytes_length, hwsLen]; unfold hdrLen4; decide
    have hch := childHdr4_leaf4 (by rw [hP0]) hP2 h152 hB1
      (fun j hj => hMws j (by rw [hwsLen]; omega)) hHdrPairs hMagic hMode0 hNStar hChildS
    rw [show digAt M.k sigI4.vk = vk from hVk, show digAt M.k sigI4.cL = c from hC] at hch
    exact hch
  have hTreeRuns : Runs M (layItems (Lvm6.QK.treeItems 18) aTreeLeaf4) (Lvm6.K.treeProg 18)
      (TreeRep M (treeG6 18 aTreeLeaf4 gateC ⟨nK, 0⟩).1) :=
    hsA_of_ok (Lvm6.QK.treeHar 18 (by decide) aTreeLeaf4 gateC (ctxOf progLeaf4) M hGateC) hTreeOk
  have hReplay := leaf4_replay_of_ok hGuard hPlanL hLink hMws0 hPowLanes hGateC hHdr
    _ hTreeRuns _ hCcOk
  have hCh : ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 ws) (sigAt' M.k sigI4.sg) :=
    ⟨hHdr, reassemble4_size_lt hLink.size (by rw [hHashedL]; decide),
      by rw [decode6_length]; exact hPLen, tr_caps_of_plan hPlanL hLink.size,
      hReplay, hSigOk'⟩
  have hdecEq : decode6 planLeaf4_t8 ws = decode6 planLeaf4_t8 (wsOfQ4 copy q) :=
    decode6_eq_wsOfQ4 (by rw [hHashedL]; decide) hStreamQ
  have hsigEq : sigAt' M.k sigI4.sg = sigOfQ4 copy q :=
    sigAt'_eq_sigOfQ4 fun j hj =>
      sigma_cell_zView4 (ti := ti) hSL.disj hSL.sigma rfl (fun k hk => hSL.grd.sigCells k hk) pw q (by omega)
  rwa [hdecEq, hsigEq] at hCh

theorem leaf4_childOk_of_wiring_at {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {ly : Lay} (hSL : StaticOkLeaf4At ly)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 11 + l) = digWordK vk l)
    (hW : WiringRelE (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay (zViewOf4 (tiLeaf4At copy ly) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
        (decode6 planLeaf4_t8 ws) σ :=
  ⟨wsOfQ4 copy q, sigOfQ4 copy q, leaf4_childOk_of_wiring_at_explicit hcopy hGuard hSL hS hCopyB hpw1 hpwC hpwV hW⟩

private theorem tiLeaf4_eq_of : tiLeaf4 = tiLeaf4Of layLeaf4 := rfl

/-- Deployed explicit-witness specialization of `leaf4_childOk_of_wiring_at_explicit` to `layLeaf4`. -/
theorem leaf4_childOk_of_wiring_explicit {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 11 + l) = digWordK vk l)
    (hW : WiringRelE tiLeaf4.Q tiLeaf4.lay (zViewOf4 (tiLeaf4At copy layLeaf4) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 (wsOfQ4 copy q)) (sigOfQ4 copy q) := by
  rw [tiLeaf4_eq_of] at hW
  exact leaf4_childOk_of_wiring_at_explicit hcopy hGuard (guardInner4All_ok hGuard).1 hS hCopyB hpw1 hpwC hpwV hW

/-- Deployed specialization of `leaf4_childOk_of_wiring_at` to `layLeaf4`. -/
theorem leaf4_childOk_of_wiring {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 11 + l) = digWordK vk l)
    (hW : WiringRelE tiLeaf4.Q tiLeaf4.lay (zViewOf4 (tiLeaf4At copy layLeaf4) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
        (decode6 planLeaf4_t8 ws) σ := by
  rw [tiLeaf4_eq_of] at hW
  exact leaf4_childOk_of_wiring_at hcopy hGuard (guardInner4All_ok hGuard).1 hS hCopyB hpw1 hpwC hpwV hW

/-! ### 4c.6. `Pure4` (`b ∈ {1, 2}`) Full Replay & `ChildOk4` Soundness -/

private def spCorePartD8 : List Item4 :=
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 12 [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 25])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.G 4, .D 6, .E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 8 (rep4 14 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 7 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 7 (rnd4 2 2))
    ([.E 64]))))))))

private def lkPart2 : List Item4 :=
  rep4 17 [.G 1] ++ rep4 12 (rnd4 2 2) ++ [.E 6]

/-- Exact static lane/index alignment of `schedPure4_t7` against `geoPure4` and `opensPure4_t7`
(single-pass incremental `decide +kernel`). -/
theorem pure4_phase_lanes :
    let P := planPure4_t7
    let L := levsPure4_t7
    let os := opensPure4_t7
    let w0 : WS4Sim := ⟨2, 1, 0, [], 0⟩
    let w1 := (stepPlan4 L w0 (.cap4 0)).2
    let w2 := (walkPlan4Sim L w1 [.D 42, .E 2]).2
    let w3 := (walkPlan4Sim L w2 spCorePartD8).2
    let w4 := (walkPlan4Sim L w3 lkPart2).2
    let w5 := (walkPlan4Sim L w4 typedPart2).2
    let w6 := (walkPlan4Sim L w5 (shPure4.ringPart false)).2
    let w7 := (walkPlan4Sim L w6 (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2
    let w8 := (walkPlan4Sim L w7 [.D 28, .E 2]).2
    let w9 := (walkPlan4Sim L w8 [.pos 0 21]).2
    let w10 := (walkPlan4Sim L w9 [.G 16, .open4 0]).2
    let w11 := (walkPlan4Sim L w10 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2
    let w12 := (walkPlan4Sim L w11 [.pos 1 20, .open4 1]).2
    let w13 := (walkPlan4Sim L w12 (rep4 9 (rnd4 2 2))).2
    let o0 := os.getD 0 default
    let o1 := os.getD 1 default
    P.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩ ∧
    P.length ≤ Lvm.T.qVlvm ∧
    (L.getD 0 default).ht = 22 ∧ (L.getD 0 default).leafB / 8 = 98 ∧
    (L.getD 0 default).draws = 6 ∧ (L.getD 1 default).draws = 4 ∧
    (L.getD 1 default).ht = 20 ∧ (L.getD 1 default).leafB / 8 = 64 ∧
    o0.t = 27 ∧ o0.h = 22 ∧ o0.per = 5 ∧ o0.row = 784 ∧ o0.pd0 + 6 ≤ P.length ∧ 1 ≤ o0.pd0 ∧
    (P.getD o0.pd0 default).len = 72 ∧
    ([1, 2, 3, 4, 5].all fun j => (P.getD (o0.pd0 + j) default).len == 32) = true ∧
    o1.t = 20 ∧ o1.h = 20 ∧ o1.per = 6 ∧ o1.row = 512 ∧ o1.pd0 + 4 ≤ P.length ∧ 1 ≤ o1.pd0 ∧
    (P.getD o1.pd0 default).len = 40 ∧
    ([1, 2, 3].all fun j => (P.getD (o1.pd0 + j) default).len == 32) = true ∧
    spongePartD8 12 = spCorePartD8 ++ lkPart2 ∧
    spCorePartD8.all isPlain4 = true ∧
    spCorePartD8.filterMap toItem6 = spItemsD8 12 ∧
    lkPart2.all isPlain4 = true ∧
    lkPart2.filterMap toItem6 = linkItems2 12 ∧
    typedPart2.all isPlain4 = true ∧
    typedPart2.filterMap toItem6 = typedItems2 ∧
    shPure4.openPart2 = openPart2Inner4 ∧
    laneW4 P w1 = geoPure4.laneAt 1 ∧
    geoPure4.laneAt 1 + 9 * 42 = geoPure4.laneAt 2 ∧
    laneW4 P w2 = aSpPure4 ∧
    laneW4 P w3 = aLinkPure4 ∧
    laneW4 P w4 = aTyPure4 ∧
    laneW4 P w5 = geoPure4.laneAt iR_P4 ∧
    laneW4 P w6 = geoPure4.laneAt iO_P4 ∧
    geoPure4.laneAt iO_P4 + 7 * 27 = geoPure4.laneAt (iO_P4 + 21) ∧
    laneW4 P w7 = geoPure4.laneAt (iO_P4 + 24) ∧
    geoPure4.laneAt (iO_P4 + 25) = geoPure4.laneAt (iO_P4 + 24) + 9 * 28 ∧
    laneW4 P w8 = geoPure4.laneAt (iO_P4 + 26) ∧
    geoPure4.laneAt (iO_P4 + 26) = eLane6 P o0.pd0 + 9 ∧
    laneW4 P w9 = geoPure4.laneAt (iO_P4 + 27) ∧
    laneW4 P w10 = geoPure4.laneAt (iO_P4 + 29) ∧
    geoPure4.laneAt (iO_P4 + 29) + 5 * 27 = geoPure4.laneAt (iO_P4 + 44) ∧
    laneW4 P w11 = geoPure4.laneAt (iO_P4 + 46) ∧
    geoPure4.laneAt (iO_P4 + 46) = eLane6 P o1.pd0 + 5 ∧
    laneW4 P w12 = geoPure4.laneAt (iO_P4 + 48) ∧
    w13.i = P.length ∧
    geoPure4.drawsIn 1 2 = (List.range 42).map (fun j => ld2 (geoPure4.laneAt 1 + 9 * j)) ∧
    geoPure4.scalarsAt 2 = [ld2 (geoPure4.laneAt 2), ld2 (geoPure4.laneAt 2 + 2)] := by
  decide +kernel

private theorem afterV_e2Samples_len (g : ℕ) : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm.E2V.e2Samples g n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm.E2V.e2Samples at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_e2Samples_len g n l₃ xs h3]

private theorem afterV_layer6D8_ptLen (h step : ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
    (cl' : Lvm.E2V.KClaim E2) (hA : afterV (layer6D8 h step cl) vs = some (.ret cl')) :
    cl'.point.length = cl.point.length ∧ cl'.weights.length = 1600 := by
  unfold layer6D8 at hA
  obtain ⟨l₁, l₂, vp, _, h1, h2⟩ := afterV_bind_elim vs _ _ hA
  obtain ⟨_, l₄, lv, _, _, h4⟩ := afterV_bind_elim l₂ _ _ h2
  unfold Lvm6.KB.layerTailB at h4
  obtain ⟨_, l₅, _, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₆, _, _, _, h6⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨_, l₇, _, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7
  exact ⟨afterV_packRoundsN_len _ _ _ l₁ vp h1, by simp [Lvm.E2V.linearTransposeF]⟩

private theorem afterV_layers6D8_ptLen (h : ℕ) :
    ∀ (steps : List ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val) (cl' : Lvm.E2V.KClaim E2),
      afterV (layers6D8 h steps cl) vs = some (.ret cl') →
      cl'.point.length = cl.point.length ∧ (steps ≠ [] → cl'.weights.length = 1600)
  | [], _, vs, cl', hA => by obtain ⟨_, rfl⟩ := afterV_pure_elim hA; exact ⟨rfl, fun h => (h rfl).elim⟩
  | s :: ss, cl, vs, cl', hA => by
      unfold layers6D8 at hA
      obtain ⟨l₁, l₂, c1, _, h1, h2⟩ := afterV_bind_elim vs _ _ hA
      have hL1 := afterV_layer6D8_ptLen h s cl l₁ c1 h1
      have hL2 := afterV_layers6D8_ptLen h ss c1 l₂ cl' h2
      refine ⟨hL2.1.trans hL1.1, fun _ => ?_⟩
      cases ss with
      | nil => obtain ⟨_, rfl⟩ := afterV_pure_elim h2; exact hL1.2
      | cons _ _ => exact hL2.2 (by simp)

private theorem afterV_spCaller6D8_lens (vs : List V.Val) (outSp : Lvm6.K.SpOut)
    (h : afterV (spCaller6D8 12) vs = some (.ret outSp)) :
    SpongeShapeD8 12 outSp := by
  unfold spCaller6D8 at h
  obtain ⟨l₁, l₂, r, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, v, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨l₅, l₆, core, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, rfl⟩ := afterV_pure_elim h6
  unfold spongeCore6D8 at h5
  obtain ⟨l₅h, l₅e, hd, _, h5h, h5e⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨l₇, l₈, en, _, h7, h8⟩ := afterV_bind_elim l₅e _ _ h5e
  obtain ⟨_, rfl⟩ := afterV_pure_elim h8
  have hrLen : r.length = 12 := afterV_e2Samples_len _ 12 l₁ r h1
  have hvLen : v.length = 25 := afterV_e2Reads_len 25 l₃ v h3
  unfold kHead6D8 at h5h
  obtain ⟨l₅a, l₅b, sl, _, h5a, h5b⟩ := afterV_bind_elim l₅h _ _ h5h
  obtain ⟨_, l₅c, cst, _, _, h5c⟩ := afterV_bind_elim l₅b _ _ h5b
  obtain ⟨l₅d, l₅e', cl, _, h5d, h5e'⟩ := afterV_bind_elim l₅c _ _ h5c
  obtain ⟨l₅f, l₅g, om, _, h5f, h5g⟩ := afterV_bind_elim l₅e' _ _ h5e'
  obtain ⟨_, l₅h', cout, _, _, h5h'⟩ := afterV_bind_elim l₅g _ _ h5g
  obtain ⟨_, l₅i, _, _, _, h5i⟩ := afterV_bind_elim l₅h' _ _ h5h'
  obtain ⟨_, rfl⟩ := afterV_pure_elim h5i
  have hslLen : sl.length = 7 := afterV_gPoint_len _ 6 l₅a sl h5a
  have hclShape : ClaimShapeD8 12 cl := by
    obtain ⟨hp, hw⟩ := afterV_layers6D8_ptLen 12 (List.range 8) _ l₅d cl h5d
    exact ⟨by rw [hp]; simp [firstClaimD8, hrLen, hslLen], hw (by decide)⟩
  have homLen : om.1.length = 7 := by simpa using afterV_sumcheckE2_len _ _ _ _ l₅f om h5f
  unfold spongeEnd6D8 at h7
  obtain ⟨l₇a, l₇b, lv, _, h7a, h7b⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨l₇c, l₇d, s, _, h7c, h7d⟩ := afterV_bind_elim l₇b _ _ h7b
  obtain ⟨_, l₇e, _, _, _, h7e⟩ := afterV_bind_elim l₇d _ _ h7d
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7e
  have hlvLen : lv.1.length = 7 := by simpa using afterV_sumcheckE2_len _ _ _ _ l₇a lv h7a
  have hsLen : s.length = 64 := afterV_e2Reads_len 64 l₇c s h7c
  refine ⟨hrLen, hvLen, hslLen, hclShape, homLen, hlvLen, ?_, hsLen⟩
  simp [hclShape.1, hlvLen]

private theorem afterV_ksLinkProg2_lens (isB2 : Bool) (vs : List V.Val) (outLk : Link2Out)
    (h : afterV (ksLinkProg2 isB2) vs = some (.ret outLk)) :
    outLk.kchal.length = 17 ∧ outLk.shift.length = 12 ∧ outLk.vals.length = 6 := by
  unfold ksLinkProg2 at h
  obtain ⟨l₁, l₂, kc, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, sh, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨l₅, l₆, vals, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₇, _, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7
  exact ⟨afterV_e2Samples_len _ 17 l₁ kc h1,
    by simpa using afterV_sumcheckE2_len _ _ _ _ l₃ sh h3,
    afterV_e2Reads_len 6 l₅ vals h5⟩

private theorem afterV_ty2Inner4Prog3_lens (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (vs : List V.Val) (outTy : Ty2Out)
    (h : afterV (ty2Inner4Prog3 QP layP QL layL isB2 virtFn aIn yIn) vs = some (.ret outTy)) :
    outTy.ry.length = 22 ∧ outTy.rv.length = 4 := by
  unfold ty2Inner4Prog3 at h
  obtain ⟨_, l₂, z, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, w, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₅, _, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, rfl⟩ := afterV_pure_elim h5
  unfold wire2Inner4Prog at h3
  obtain ⟨_, l₃b, _, _, _, h3b⟩ := afterV_bind_elim l₃ _ _ h3
  obtain ⟨l₃c, l₃d, rf, _, h3c, h3d⟩ := afterV_bind_elim l₃b _ _ h3b
  obtain ⟨_, l₃e, _, _, _, h3e⟩ := afterV_bind_elim l₃d _ _ h3d
  obtain ⟨_, l₃f, _, _, _, h3f⟩ := afterV_bind_elim l₃e _ _ h3e
  obtain ⟨l₃g, l₃h, rv, _, h3g, h3h⟩ := afterV_bind_elim l₃f _ _ h3f
  obtain ⟨_, l₃i, _, _, _, h3i⟩ := afterV_bind_elim l₃h _ _ h3h
  obtain ⟨_, rfl⟩ := afterV_pure_elim h3i
  exact ⟨by simpa [Lvm.Typed.yVars] using afterV_sumcheckE2_len _ _ _ _ l₃c rf h3c,
    afterV_e2Reads_len 4 l₃g rv h3g⟩

/-- Generic word-to-`kOfBytes` link for ANY 8-byte aligned header lane `k` inside `reassemble4 P (decode6 P ws)`. -/
private theorem kOfBytes_hdr4_eq {P : List PE6} {ws : List Word} {M : Mem}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    {hdrB : ℕ} (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩)
    (hsz : hashedLen6 P ≤ 8 * ws.length) (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {k : ℕ} (hk : 8 * k + 8 ≤ hdrB) :
    Lvm.FS.kOfBytes ((Lvm.Replay.bl ((reassemble4 P (decode6 P ws)).extract 0 hdrB)).drop (8 * k)) =
      FK.toBF64 (M.k (sbC + Lvm6.Q.hdrW k)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hb1 : bOff6 P 1 = 48 := by
    cases P with
    | nil => simp at hP2
    | cons a r => simp only [List.getD_cons_zero] at h0; subst h0; rfl
  have hb2 : bOff6 P 2 = 48 + (8 + (32 + hdrB) + 32) := by
    cases P with
    | nil => simp at hP2
    | cons a r => cases r with
      | nil => simp at hP2
      | cons b r' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 hP1
        subst h0; subst hP1
        simp only [bOff6, Lvm6.Q.lens6, Lvm.QLink.slenS, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  have hcell : Lvm6.Q.hdrW k < ws.length := by
    have hbd := bOff6_mono4 P (a := 2) (b := P.length) hP2
    rw [bOff6_end4, hb2] at hbd
    simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
  have hq1 : Lvm.Replay.bl (Lvm.Replay.qOf tr 1) = ((wordsBytes ws).drop 56).take (32 + hdrB) := by
    have := bl_qOf6 P ws (by omega : 1 < P.length)
    rw [hP1, hb1] at this; exact this
  rw [hblHdr, show M.k (sbC + Lvm6.Q.hdrW k) = laneK ws (Lvm6.Q.hdrW k) by simpa [sbC] using hM _ hcell]
  refine kOf_lane4 hcell fun i hi => ?_
  rw [Lvm6.Q.hdrOf6, hq1, List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1; simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega

/-- Tie every field of `hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))` (`b ∈ {1, 2}`)
to `M.k (sbC + hdrW ...)` and `(ainC44, yInC44)`! -/
private theorem hdr4OfProof_pure4_eq {ws : List Word} {M : Mem}
    (hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true)
    (hP1 : planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩)
    (hsz : hashedLen6 planPure4_t7 ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {isB2 : Bool} (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2 then 2 else 1)) :
    let π := reassemble4 planPure4_t7 (decode6 planPure4_t7 ws)
    let xHdr := hdr4OfProof π
    Lvm.u64At π 8 = (if isB2 then 2 else 1) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (3 + l)) = digWordK xHdr.h l) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (7 + l)) = digWordK xHdr.c' l) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (11 + l)) = digWordK xHdr.vk l) ∧
    (∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 xHdr).getD j 0) ∧
    ainC44.map (ev2 M) = xHdr.accIn.1 ∧
    ev2 M yInC44 = xHdr.accIn.2 ∧
    xHdr.accIn.1.length = phiVarsBoth := by
  obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hPlanP
  set tr := decode6 planPure4_t7 ws
  set π := reassemble4 planPure4_t7 tr
  set hbBytes := Lvm.Replay.bl (π.extract 0 (hdrLen4 44))
  have hkOf : ∀ k, 8 * k + 8 ≤ hdrLen4 44 →
      Lvm.FS.kOfBytes (hbBytes.drop (8 * k)) = FK.toBF64 (M.k (sbC + Lvm6.Q.hdrW k)) :=
    fun k hk => kOfBytes_hdr4_eq hP2 h0 hP1 hsz hM hk
  have hu8 : Lvm.u64At π 8 = if isB2 then 2 else 1 := by
    have hk1 := hkOf 1 (by unfold hdrLen4; decide)
    rw [hb] at hk1
    have hblEq : ∀ i < 8, (Lvm.Replay.bl π).getD (8 + i) 0 = (hbBytes.drop 8).getD i 0 := fun i hi => by
      have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 44 := by
        rw [qOf_size6 planPure4_t7 ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
      obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr planPure4_t7 hP2 h0 ⟨hdrLen4 44, hP1⟩
      have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrLen4 44 := by
        rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left]
      have hblH : hbBytes = Lvm6.Q.hdrOf6 tr := extract_hdr_reassemble4 hP2 h0 hP1 hsz1
      rw [hrest, hblH, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_append_left (by rw [hlenH]; unfold hdrLen4; omega)]
    have htoNat : (Lvm.laneAt π 8).toNat = (Lvm.FS.kOfBytes (hbBytes.drop 8)).toBitVec.toNat := by
      rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_kOfBytes]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Lvm.Replay.get!_bl, hblEq i.val i.isLt]
    change (Lvm.laneAt π 8).toNat = _
    rw [htoNat, hk1]
    cases isB2 <;> decide
  have hxEq : hdr4OfProof π = hdrView4 44 hbBytes := by
    unfold hdr4OfProof modeHdrLen4
    have hne0 : (Lvm.u64At π 8 == 0) = false := by rw [hu8]; cases isB2 <;> decide
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]; rfl
  have hdig : ∀ (off : ℕ), 8 * (off + 4) ≤ hdrLen4 44 →
      ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (off + l)) = digWordK (Lvm6.rdD hbBytes (8 * off)) l := by
    intro off hoff l hl
    have hh840 : hdrLen4 44 = 840 := rfl
    have hk := hkOf (off + l) (by omega)
    have hlenH : hbBytes.length = 840 := by
      have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 44 := by
        rw [qOf_size6 planPure4_t7 ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
      rw [show hbBytes = Lvm6.Q.hdrOf6 tr from extract_hdr_reassemble4 hP2 h0 hP1 hsz1,
        Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left, hh840]
    have hdrop : (Lvm6.rdD hbBytes (8 * off)).toList.drop (8 * l) =
        ((hbBytes.drop (8 * off)).take 32).drop (8 * l) := by
      apply List.ext_getElem
      · simp [Lvm6.rdD, Lvm.FS.dg, hlenH]; omega
      · intro i hi1 hi2
        simp only [Lvm6.rdD, Lvm.FS.dg, Vector.toList_ofFn, List.getElem_drop, List.getElem_ofFn,
          List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have hlt : 8 * off + (8 * l + i) < hbBytes.length := by
          rw [hlenH]; simp only [Lvm6.rdD, Lvm.FS.dg, List.length_drop, Vector.length_toList] at hi1; omega
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hkeq : Lvm.FS.kOfBytes ((Lvm6.rdD hbBytes (8 * off)).toList.drop (8 * l)) =
        Lvm.FS.kOfBytes (hbBytes.drop (8 * (off + l))) := by
      rw [hdrop]
      apply BF64.ext; apply BitVec.eq_of_toNat_eq
      rw [Lvm.VEq.toNat_kOfBytes, Lvm.VEq.toNat_kOfBytes]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show 8 * off + (8 * l + i.val) = 8 * (off + l) + i.val by omega]
    unfold digWordK
    rw [hkeq, hk, FK.ofBF64_toBF64]
  have hrdE : ∀ i < 45,
      ev2 M (ld2 (sbC + Lvm6.Q.hdrW (15 + 2 * i))) = Lvm6.rdE hbBytes (120 + 16 * i) := by
    intro i hi
    have hk0 := hkOf (15 + 2 * i) (by unfold hdrLen4; omega)
    have hk1 := hkOf (15 + 2 * i + 1) (by unfold hdrLen4; omega)
    have hhdr1 : sbC + Lvm6.Q.hdrW (15 + 2 * i) + 1 = sbC + Lvm6.Q.hdrW (15 + 2 * i + 1) := by
      simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
    have ho0 : 8 * (15 + 2 * i) = 120 + 16 * i := by omega
    have ho1 : 8 * (15 + 2 * i + 1) = 120 + 16 * i + 8 := by omega
    rw [ho0] at hk0; rw [ho1] at hk1
    unfold Lvm6.rdE
    rw [hk0, hk1]
    change FE2.toE2 ⟨M.k (sbC + Lvm6.Q.hdrW (15 + 2 * i)), M.k (sbC + Lvm6.Q.hdrW (15 + 2 * i) + 1)⟩ = _
    rw [hhdr1]; rfl
  have hainEq : ainC44.map (ev2 M) = (hdr4OfProof π).accIn.1 := by
    rw [hxEq]; unfold ainC44 hdrView4
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => hrdE i (by have := List.mem_range.mp hi; omega)
  have hyInEq : ev2 M yInC44 = (hdr4OfProof π).accIn.2 := by
    rw [hxEq]; unfold yInC44 hdrView4
    exact hrdE 44 (by decide)
  have haccW : ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 (hdr4OfProof π)).getD j 0 := by
    intro j hj
    have hflat : ∀ (xs : List E2), xs.length = 44 → ∀ y : E2, ∀ k < 90,
        (((List.range 44).flatMap fun i => e2WordsFK (xs.getD i 0)) ++ e2WordsFK y).getD k 0 =
          if k < 88 then
            if k % 2 = 0 then FK.ofBF64 (xs.getD (k / 2) 0).re else FK.ofBF64 (xs.getD (k / 2) 0).im
          else if k = 88 then FK.ofBF64 y.re else FK.ofBF64 y.im := by
      intro xs _ y k hk
      have hflLen : ∀ n, ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      have hflGet : ∀ n m, m < 2 * n →
          ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).getD m 0 =
            if m % 2 = 0 then FK.ofBF64 (xs.getD (m / 2) 0).re else FK.ofBF64 (xs.getD (m / 2) 0).im := by
        intro n; induction n with
        | zero => intro _ hm; omega
        | succ n ih =>
          intro m hm
          rw [List.range_succ, List.flatMap_append]
          by_cases hlt : m < 2 * n
          · rw [List.getD_append _ _ _ _ (by rw [hflLen n]; exact hlt)]
            exact ih m hlt
          · rw [List.getD_append_right _ _ _ _ (by rw [hflLen n]; omega), hflLen n]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2WordsFK]
            have hcases : m = 2 * n ∨ m = 2 * n + 1 := by omega
            rcases hcases with rfl | rfl
            · simp [Nat.sub_self]
            · simp [show 2 * n + 1 - 2 * n = 1 by omega, show (2 * n + 1) / 2 = n by omega]
      by_cases h88 : k < 88
      · rw [if_pos h88, List.getD_append _ _ _ _ (by rw [hflLen 44]; omega)]
        exact hflGet 44 k h88
      · rw [if_neg h88, List.getD_append_right _ _ _ _ (by rw [hflLen 44]; omega), hflLen 44]
        have hcases : k = 88 ∨ k = 89 := by omega
        rcases hcases with rfl | rfl <;> simp [e2WordsFK]
    have hlenA : (hdr4OfProof π).accIn.1.length = 44 := by rw [hxEq]; simp [hdrView4]
    rw [accWordsOf4, hflat _ hlenA _ j hj]
    by_cases h88 : j < 88
    · rw [if_pos h88]
      have hi : j / 2 < 44 := by omega
      have hget : (hdr4OfProof π).accIn.1.getD (j / 2) 0 = Lvm6.rdE hbBytes (120 + 16 * (j / 2)) := by
        rw [hxEq]; simp [hdrView4, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rw [hget]
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]; unfold Lvm6.rdE
        have hk := hkOf (15 + j) (by unfold hdrLen4; omega)
        rw [show 120 + 16 * (j / 2) = 8 * (15 + j) by omega, hk, FK.ofBF64_toBF64]
      · rw [if_neg hev]; unfold Lvm6.rdE
        have hk := hkOf (15 + j) (by unfold hdrLen4; omega)
        rw [show 120 + 16 * (j / 2) + 8 = 8 * (15 + j) by omega, hk, FK.ofBF64_toBF64]
    · rw [if_neg h88]
      have hy : (hdr4OfProof π).accIn.2 = Lvm6.rdE hbBytes (120 + 16 * 44) := by rw [hxEq]; rfl
      rw [hy]
      have hcases : j = 88 ∨ j = 89 := by omega
      rcases hcases with rfl | rfl
      · simp only [↓reduceIte]; unfold Lvm6.rdE
        have hk := hkOf (15 + 88) (by unfold hdrLen4; decide)
        rw [show 120 + 16 * 44 = 8 * (15 + 88) by decide, hk, FK.ofBF64_toBF64]
      · simp only [show ¬ (89 = 88) by decide, ↓reduceIte]; unfold Lvm6.rdE
        have hk := hkOf (15 + 89) (by unfold hdrLen4; decide)
        rw [show 120 + 16 * 44 + 8 = 8 * (15 + 89) by decide, hk, FK.ofBF64_toBF64]
  refine ⟨hu8, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, haccW, hainEq, hyInEq, by rw [hxEq]; simp [hdrView4, phiVarsBoth]⟩
  · rw [hxEq]; exact hdig 3 (by unfold hdrLen4; decide) l hl
  · rw [hxEq]; exact hdig 7 (by unfold hdrLen4; decide) l hl
  · rw [hxEq]; exact hdig 11 (by unfold hdrLen4; decide) l hl

/-- Abstract `Pure4` (`b ∈ {1, 2}`) phase-replay helper: takes abstract `(lyL lyP : Lay)`, `(pOut : PureOutE)`,
and `(pC : Ptr)` so `pure4E` / `progPure4` / hex layouts are NEVER unfolded during replay proof checking! -/
private theorem pure4_replay_of_ok
    {cCtx : Ctx} {M : Mem} {ws : List Word} {vk c : Digest} {lyL lyP : Lay}
    (hGuard : guardInner4All = true)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    (hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true)
    (hLink : LaneLink4 planPure4_t7 opensPure4_t7 ws)
    (hMws0 : ∀ j < ws.length, M.k j = laneK ws j)
    (hPowLanes : PowLanes6 planPure4_t7 ws)
    (hGateC : gateC.val M = 1)
    (hHdr : ChildHdr4 true vk c (decode6 planPure4_t7 ws))
    (isB2Child : Bool)
    (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2Child then 2 else 1))
    (pOut : PureOutE)
    (hisB2 : ev2 M pOut.isB2 = if isB2Child then 1 else 0)
    (hSpRuns : Runs M (layItems (spItemsD8 12) aSpPure4) (spCaller6D8 12) (Lvm6.QK.SpRep M pOut.sp))
    (hLkRuns : Runs M (layItems (linkItems2 12) aLinkPure4) (ksLinkProg2 isB2Child) (Link2Rep M pOut.link))
    (hTyRuns : Runs M (layItems typedItems2 aTyPure4)
      (ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        isB2Child (virtFn4At lyL lyP isB2Child (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))))
        (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).accIn.1
        (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).accIn.2)
      (fun out => pOut.ty.rx.map (ev2 M) = out.rx ∧ pOut.ty.ry.map (ev2 M) = out.ry ∧
        pOut.ty.vPure.map (ev2 M) = out.vPure ∧ pOut.ty.vLeaf.map (ev2 M) = out.vLeaf ∧
        pOut.ty.rv.map (ev2 M) = out.rv))
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (pC : Ptr)
    (hCcOk : Ok cCtx M (ccGoPure4 pOut lyL lyP ccbC gateC) pC) :
    (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c
      (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).runSeq (decode6 planPure4_t7 ws) = some true := by
  obtain ⟨hSLFull, hSPFull, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hP1, hPLen, hL0ht, hL0lb, hL0d, hL1d, hL1ht, hL1lb,
    ho0t, ho0h, ho0per, ho0row, ho0pd, ho0pd1, ho0l0, ho0lRB,
    ho1t, ho1h, ho1per, ho1row, ho1pd, ho1pd1, ho1l0, ho1lRB,
    hSpSplit, hSpPlain, hSpFilt, hLkPlain, hLkFilt, hTyPlain, hTyFilt, hOpenEq,
    hLW1, hComE, hLW2, hLW3, hLW4, hLW5, hLW6,
    ha0Hi, ha0Ood, ha0Y, ha0Pos, ha0PosE, ha0Lam, ha1Rnd, ha1Sc, ha1Pos, ha1PosE, ha1Sum, hwEnd,
    hDrawsIn12, hScAt2⟩ := pure4_phase_lanes
  have ho0lR : ∀ j, 1 ≤ j → j < 6 → (planPure4_t7.getD ((opensPure4_t7.getD 0 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj6
    have hall := List.all_eq_true.mp ho0lRB
    have hmem : j ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  have ho1lR : ∀ j, 1 ≤ j → j < 4 → (planPure4_t7.getD ((opensPure4_t7.getD 1 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj4
    have hall := List.all_eq_true.mp ho1lRB
    have hmem : j ∈ ([1, 2, 3] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  refine VInner4Fast_runSeq_of_walk4 (isPure := true) hPlanP hLink hP1 hHdr
    plans4_sched_static.2.2.1 plans4_sched_static.2.2.2 ⟨rfl, rfl⟩ fun ns0 hns0 hInv0 => ?_
  set tr := decode6 planPure4_t7 ws
  set π := reassemble4 planPure4_t7 tr
  set xHdr := hdr4OfProof π
  obtain ⟨hu8, _, _, _, _, _, _, hxAccLen⟩ := hdr4OfProof_pure4_eq hPlanP hP1 hLink.size hMws0 hb
  have hSchSplit : schedPure4_t7 =
      [.cap4 0] ++ ([.D 42, .E 2] ++ (spCorePartD8 ++ (lkPart2 ++ (typedPart2 ++ (shPure4.ringPart false ++ openPart2Inner4))))) := by
    unfold schedPure4_t7 Shape4.commitPart2
    change [.cap4 0, .D 42, .E 2] ++ spongePartD8 12 ++ typedPart2 ++ shPure4.ringPart false ++ shPure4.openPart2 = _
    rw [hSpSplit, hOpenEq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hSchSplit] at hInv0 ⊢
  -- Phase 1: commit (`.cap4 0` + `[.D 42, .E 2]`)
  obtain ⟨sC0, nsC0, haC0, hIC0, hrC0, hvC0⟩ :=
    sim_stepItem4 hPlanP hLink hMws0 hPowLanes (.cap4 0) hInv0
  dsimp only [stepMeta4] at hIC0
  obtain ⟨sC1, nsC1, haC1, hIC1, hrC1, heC1, hnC1, hpC1, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes [.D 42, .E 2] (List.all_eq_true.mp (by decide)) hIC0
  simp only [hL0ht, hL0lb] at hvC0
  have hfC1 : ([.D 42, .E 2] : List Item4).filterMap toItem6 = [.D 42, .E 2] := rfl
  rw [hfC1, hLW1] at heC1 hpC1
  have hComV := commit4_afterV (M := M) 98 (geoPure4.laneAt 1) hpC1 hnC1 heC1
  -- Phase 2a: sponge core (`spCorePartD8` -> `spCaller6D8 12`)
  obtain ⟨sSp, nsSp, haSp, hISp, hrSp, heSp, hnSp, hpSp, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes spCorePartD8 (List.all_eq_true.mp hSpPlain) hIC1
  rw [hSpFilt, hLW2] at heSp hpSp
  obtain ⟨outSp, houtSpV, hSpRep⟩ := afterV_of_runs hSpRuns hpSp hnSp heSp
  have hSpShape : SpongeShapeD8 12 outSp := afterV_spCaller6D8_lens _ outSp houtSpV
  -- Phase 2b: 2-half sponge link (`lkPart2` -> `ksLinkProg2 isB2Child`)
  obtain ⟨sLk, nsLk, haLk, hILk, hrLk, heLk, hnLk, hpLk, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes lkPart2 (List.all_eq_true.mp hLkPlain) hISp
  rw [hLkFilt, hLW3] at heLk hpLk
  obtain ⟨outLk, houtLkV, hLkRep⟩ := afterV_of_runs hLkRuns hpLk hnLk heLk
  obtain ⟨hkcLen, hshLen, hvsLen⟩ := afterV_ksLinkProg2_lens isB2Child _ outLk houtLkV
  -- Phase 3: 2-child typed phase (`typedPart2` -> `ty2Inner4Prog3`)
  obtain ⟨sTy, nsTy, haTy, hITy, hrTy, heTy, hnTy, hpTy, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes typedPart2 (List.all_eq_true.mp hTyPlain) hILk
  rw [hTyFilt, hLW4] at heTy hpTy
  obtain ⟨outTy, houtTyV, hTyRep⟩ := afterV_of_runs hTyRuns hpTy hnTy heTy
  obtain ⟨hryTyLen, hrvTyLen⟩ := afterV_ty2Inner4Prog3_lens _ _ _ _ _ _ _ _ _ outTy houtTyV
  -- Phase 4: ring (`shPure4.ringPart false` -> `ring4 17`)
  obtain ⟨sR, nsR, haR, hIR, hrR, heR, hnR, hpR, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes (shPure4.ringPart false) (List.all_eq_true.mp (by decide)) hITy
  have hfR : (shPure4.ringPart false).filterMap toItem6 = [.B, .G 17, .D 16] := rfl
  rw [hfR, hLW5] at heR hpR
  -- Decompose `ccGoPure4` via `ok_bind'`!
  unfold ccGoPure4 at hCcOk
  obtain ⟨hZOk, hCc1, _⟩ := Lvm.QSig.ok_bind' hCcOk
  obtain ⟨hOneOk, hCc2, _⟩ := Lvm.QSig.ok_bind' hCc1
  obtain ⟨hRingOk, hOpenOk, _⟩ := Lvm.QSig.ok_bind' hCc2
  set zC2 := (g2Zero pOut.sp.cout pC).1
  set oneC2 := (g2Const 1 zC2 (pC.adv (g2Zero pOut.sp.cout pC).2)).1
  have hZVal : zC2.val M = 0 := hsA_of_ok (hsA_of_hs (hs_g2Zero _)) hZOk
  have hZ2 : ev2 M zC2 = 0 := Lvm6.QC.ev2_of_zero hZVal
  have hOneVal : oneC2.val M = 1 := hsA_of_ok (hsA_of_hs (hs_g2Const 1 zC2)) hOneOk
  have hOne2 : ev2 M oneC2 = 1 := by simp [ev2, hOneVal]
  set c0 : List StackClaim6 :=
    [(fun pt => eqPt ((draws M (geoPure4.laneAt 1) 42).take 21) pt, ev2 M (ld2 (geoPure4.laneAt 1 + 9 * 42))),
     (fun pt => eqPt ((draws M (geoPure4.laneAt 1) 42).drop 21) pt, ev2 M (ld2 (geoPure4.laneAt 1 + 9 * 42 + 2)))]
  set sl : SliceClaim := ⟨outSp.2.2.2.pt ++ [0, 0], fun z => outSp.2.2.2.s.getD z 0⟩
  set st : List StackClaim6 := c0 ++ spClaims4 outSp outLk ++ ty2Claims4At lyL lyP isB2Child outTy
  obtain ⟨hSpR, hSpV, hSpϱm, hSpCout, hSpPt, hSpS⟩ := hSpRep
  obtain ⟨hLkKc, hLkSh, -, hLkVals⟩ := hLkRep
  obtain ⟨_, hTyRy, _, _, hTyRv⟩ := hTyRep
  have hSlS : List.ofFn sl.s = pOut.sp.s.map (ev2 M) := by
    rw [hSpS]
    refine List.ext_getElem (by rw [List.length_ofFn, hSpShape.2.2.2.2.2.2.2]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem outSp.2.2.2.s 0 (by rw [hSpShape.2.2.2.2.2.2.2]; exact hi)
  have hStV : st.map (·.2) =
      (geoPure4.scalarsAt 2 ++ [pOut.sp.cout] ++ pOut.sp.v ++ pOut.link.vals ++
        [pOut.ty.rv.getD 1 zC2, pOut.ty.rv.getD 2 zC2, pOut.ty.rv.getD 0 zC2, pOut.ty.rv.getD 3 zC2]).map (ev2 M) := by
    have hC0 : c0.map (·.2) = (geoPure4.scalarsAt 2).map (ev2 M) := by
      simp only [c0, hScAt2, hComE, List.map_cons, List.map_nil]
    have hSpVMap : ((List.range 25).map fun l => outSp.2.1.getD l 0) = pOut.sp.v.map (ev2 M) := by
      rw [hSpV]
      refine List.ext_getElem (by simp [hSpShape.2.1]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem outSp.2.1 0 (by rw [hSpShape.2.1]; simpa using hi)
    have hLkVMap : [outLk.vals.getD 0 0, outLk.vals.getD 1 0, outLk.vals.getD 2 0,
        outLk.vals.getD 3 0, outLk.vals.getD 4 0, outLk.vals.getD 5 0] = pOut.link.vals.map (ev2 M) := by
      rw [hLkVals]
      match hvs : outLk.vals, hvsLen with
      | [a0, a1, a2, a3, a4, a5], _ => rfl
    have hTyVMap : [outTy.rv.getD 1 0, outTy.rv.getD 2 0, outTy.rv.getD 0 0, outTy.rv.getD 3 0] =
        [pOut.ty.rv.getD 1 zC2, pOut.ty.rv.getD 2 zC2, pOut.ty.rv.getD 0 zC2, pOut.ty.rv.getD 3 zC2].map (ev2 M) := by
      simp only [List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hTyRv]
    have hSpClV : (spClaims4 outSp outLk).map (·.2) =
        [outSp.2.2.1.cout] ++ ((List.range 25).map fun l => outSp.2.1.getD l 0) ++
        [outLk.vals.getD 0 0, outLk.vals.getD 1 0, outLk.vals.getD 2 0,
         outLk.vals.getD 3 0, outLk.vals.getD 4 0, outLk.vals.getD 5 0] := by
      simp only [spClaims4, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    have hTyClV : (ty2Claims4At lyL lyP isB2Child outTy).map (·.2) =
        [outTy.rv.getD 1 0, outTy.rv.getD 2 0, outTy.rv.getD 0 0, outTy.rv.getD 3 0] := by
      simp only [ty2Claims4At, reg2Claim4, List.map_cons, List.map_nil]
    simp only [st, List.map_append, hC0, hSpClV, hTyClV, ← hSpCout, hSpVMap, hLkVMap, hTyVMap,
      List.map_cons, List.map_nil, List.append_assoc]
  have hRingRuns := hsA_of_ok (ringPhaseLeafGen_har (g := 17) (by decide : 17 ≤ 64) sl st pOut.sp.s _
    (geoPure4.laneAt iR_P4) gateC) hRingOk
  obtain ⟨clR, hRingV, hRingEq⟩ := afterV_of_runsO_bl hRingRuns hpR hnR heR
  obtain ⟨hclEq, hvalEq⟩ := hRingEq hSlS hStV
  set rp := (Lvm6.Leaf.Dep.ringPhaseLeafGen 17 pOut.sp.s _ (geoPure4.laneAt iR_P4) gateC _).1
  have hSlLen : sl.pt.length = 21 := by simp [sl, hSpShape.2.2.2.2.2.2.1]
  have hStMA : ∀ cl ∈ st, cl.Multiaffine 21 := fun cl hcl => by
    rcases List.mem_append.mp hcl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> exact multiaffine_eqPt21 _ (by simp [draws]) _
      · exact spClaims4_multiaffine hSpShape hshLen cl h2
    · simp only [ty2Claims4At, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> exact reg2Claim4_multiaffine lyL lyP isB2Child _ outTy.ry _
  have hclRMA : clR.Multiaffine 21 := by
    rw [hclEq]
    exact (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st _ hSlLen fun cl hcl => (Lvm6.multiaffine_iff_mle 21 cl).mp (hStMA cl hcl))
  -- Match `ccGoPure4`'s 15 claim generators `cGs` (39 claims) to `placeLeafC (ringOf sl ...) st`!
  set z0All := geoPure4.drawsIn 1 2
  have hz0AllEq : z0All.map (ev2 M) = draws M (geoPure4.laneAt 1) 42 := by
    rw [show z0All = (List.range 42).map (fun j => ld2 (geoPure4.laneAt 1 + 9 * j)) from hDrawsIn12]
    simp [draws, List.map_map]
  have hPreEq : ∀ M', M' = M → (z0All.take 21).map (ev2 M') = (draws M (geoPure4.laneAt 1) 42).take 21 :=
    fun M' hMM => by rw [hMM, List.map_take, hz0AllEq]
  have hPreEq' : ∀ M', M' = M → (z0All.drop 21).map (ev2 M') = (draws M (geoPure4.laneAt 1) 42).drop 21 :=
    fun M' hMM => by rw [hMM, List.map_drop, hz0AllEq]
  set rS := pOut.sp.r
  set rhoP := pOut.link.shift
  set lamL := pOut.link.kchal.drop 12
  set rY := pOut.ty.ry.take 21
  set tY := pOut.ty.ry.getD 21 zC2
  set rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 zC2]
  set rhoXLo64 := rhoP.take 6 ++ [zC2, zC2, zC2, rhoP.getD 11 zC2]
  set rhoX60_63 := rhoP.take 2 ++ [oneC2, oneC2, oneC2, oneC2, zC2, zC2, zC2, rhoP.getD 11 zC2]
  have hlamEq : lamL.map (ev2 M) = outLk.kchal.drop 12 := by rw [List.map_drop, hLkKc]
  have hlamLen : (outLk.kchal.drop 12).length = 5 := by simp [hkcLen]
  have hrYEq : rY.map (ev2 M) = outTy.ry.take 21 := by rw [List.map_take, hTyRy]
  have htYEq : ev2 M tY = outTy.ry.getD 21 0 := by rw [Lvm6.QC.ev2_getD hZ2, hTyRy]
  have hrhoXFullEq : rhoXFull.map (ev2 M) = outLk.shift.take 9 ++ [outLk.shift.getD 11 0] := by
    simp only [rhoXFull, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh]
  have hrhoXLo64Eq : rhoXLo64.map (ev2 M) = outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [rhoXLo64, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2]
  have hrhoX60Eq : rhoX60_63.map (ev2 M) = outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [rhoX60_63, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2, hOne2]
  set clList : List (List Lvm6.Ring.Claim) :=
    [[c0.getD 0 default],
     [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
     [c0.getD 1 default],
     [(fun pt => eqPt (outSp.1 ++ outSp.2.2.1.ϱm ++ [0, 0]) pt, outSp.2.2.1.cout)],
     (List.range 25).map fun l => (fun pt => eqPt (outSp.1 ++ bitsF (96 + l) 9) pt, outSp.2.1.getD l 0),
     [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF (96 + l) 9) pt, outLk.vals.getD 0 0)],
     [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF l 9) pt, outLk.vals.getD 1 0)],
     [(fun pt => ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF (outLk.kchal.drop 12) p.1.1 * eqAtF [outLk.shift.getD 11 0] p.1.2 * eqAtF (outLk.shift.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, outLk.vals.getD 2 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 9 ++ [outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 3 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 4 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 5 0)],
     [reg2Claim4 lyL lyP isB2Child .sflat outTy.ry (outTy.rv.getD 1 0)],
     [reg2Claim4 lyL lyP isB2Child .sigma outTy.ry (outTy.rv.getD 2 0)],
     [reg2Claim4 lyL lyP isB2Child .com   outTy.ry (outTy.rv.getD 0 0)],
     [reg2Claim4 lyL lyP isB2Child .ks    outTy.ry (outTy.rv.getD 3 0)]]
  have hCssEq : clList.flatten =
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC (Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))) st := by
    simp only [clList, st, c0, spClaims4, ty2Claims4At, Lvm6.Inner4Ary.Whir4Ext.placeLeafC,
      List.flatten_cons, List.flatten_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
  set cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG (z0All.take 21)),
     wSingle (ringClaimG 21 ((pOut.sp.pt ++ bitC zC2 oneC2 0 2).take 21) rp.ft rp.gt),
     wSingle (eqClaimG (z0All.drop 21)),
     wSingle (eqBitsClaimG (rS ++ pOut.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY pOut.isB2 (sflatBgOf lyL) (sflatBgOf lyP)),
     wSingle (sig2ClaimG rY tY pOut.isB2 (sigBgOf lyL) (sigBgOf lyP)),
     wSingle (reg2ClaimG rY tY pOut.isB2
       (Lvm6.QC.regQs (regsOf4 0 false lyL .com)) (Lvm6.QC.regQs (regsOf4 0 true lyP .com))
       (Lvm6.QC.regQs (regsOf4 1 false lyL .com))),
     wSingle (reg2ClaimG rY tY pOut.isB2
       (Lvm6.QC.regQs (regsOf4 0 false lyL .ks)) (Lvm6.QC.regQs (regsOf4 0 true lyP .ks))
       (Lvm6.QC.regQs (regsOf4 1 false lyL .ks)))]
  have hComL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .com (tiLeaf4At 0 lyL).comW (regsOf4 0 false lyL .com) :=
    comRegAff4 rfl hSL.disj hSL.comReg
  have hComP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .com (tiPure4Of lyL lyP).comW (regsOf4 0 true lyP .com) :=
    comRegAff4 rfl hSP.disj hSP.comReg
  have hComL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .com (tiLeaf4At 1 lyL).comW (regsOf4 1 false lyL .com) :=
    comRegAff4 rfl hSL.disj hSL.comReg
  have hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G) cGs clList := by
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq)) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have hRO : Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) =
          Lvm6.Ring.ringClaim 21 sl.pt (List.ofFn sl.s) [] (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) := by
        unfold Lvm6.ringOf; rw [hSlLen]
      rw [hRO]
      exact ringClaim_ok _ 21 ((pOut.sp.pt ++ bitC zC2 oneC2 0 2).take 21) rp.ft rp.gt sl.pt (List.ofFn sl.s)
        (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) fun M' hMM => by
          rw [hMM]
          refine ⟨?_, rfl, rfl⟩
          rw [List.map_take, List.map_append, hSpPt, Lvm6.QC.bitC_map hZ2 hOne2]
          have hb02 : bitsF 0 2 = ([0, 0] : List E2) := by simp [bitsF]
          rw [hb02, List.take_of_length_le (le_of_eq hSlLen)]
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq')) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have h02 : bitsF 0 2 = ([0, 0] : List E2) := by simp [bitsF]
      have heq := Lvm6.QC.eqBitsClaim_ok (fun M' => M' = M) (rS ++ pOut.sp.ϱm)
        (outSp.1 ++ outSp.2.2.1.ϱm) 0 2 outSp.2.2.1.cout fun M' hMM => by
          rw [hMM, List.map_append, hSpR, hSpϱm]
      simpa only [h02, List.append_assoc] using heq
    refine List.Forall₂.cons ?_ ?_
    · exact eqBitsFanG_okN 21 _ rS outSp.1 5 3 4 25 (by decide) (by rw [hSpShape.1]) _
        fun M' hMM => by rw [hMM]; exact hSpR
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoP (outLk.kchal.drop 12) outLk.shift 9 (outLk.vals.getD 0 0)
        (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have h0 := Lvm6.QC.laneClaim_ok (fun M' => M' = M) lamL rhoP (outLk.kchal.drop 12) outLk.shift
        (N := 25) (t := 0) (m := 5) 9 (outLk.vals.getD 1 0) (by decide) (by decide)
        fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
      simpa only [Nat.zero_add] using h0
    refine List.Forall₂.cons ?_ ?_
    · exact cM2G_okN _ (outLk.kchal.drop 12) outLk.shift _ lamL rhoP fun M' hMM => by
        rw [hMM]; exact ⟨hlamEq, hLkSh⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoXFull (outLk.kchal.drop 12) (outLk.shift.take 9 ++ [outLk.shift.getD 11 0])
        11 (outLk.vals.getD 3 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXFullEq⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoXLo64 (outLk.kchal.drop 12) (outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0])
        11 (outLk.vals.getD 4 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXLo64Eq⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoX60_63 (outLk.kchal.drop 12) (outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0])
        11 (outLk.vals.getD 5 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoX60Eq⟩
    refine List.Forall₂.cons ?_ ?_
    · exact sflat2ClaimG_okN _ lyL lyP hSL hSP isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2
        fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ ?_
    · exact sig2ClaimG_okN _ lyL lyP hSL hSP isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2
        fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ ?_
    · exact reg2ClaimG_okN _ lyL lyP hSL hSP .com (Or.inl rfl)
        (by simpa using hComL0) (by simpa using hComP0) (by simpa using hComL1)
        isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    · exact reg2ClaimG_okN _ lyL lyP hSL hSP .ks (Or.inr rfl)
        (by simpa using hKsL0) (by simpa using hKsP0) (by simpa using hKsL1)
        isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
  have hw0 : WAt (ℓ := 7) (fun M' => M' = M) (w₀4 clR) (wBatchGMulti cGs rp.lam) := by
    have hMA0 := hclEq ▸ hclRMA
    unfold claimOf4 at hMA0
    rw [← hCssEq] at hMA0
    have hW := wBatchGMulti_ok _ cGs (ev2 M rp.lam) rp.lam (fun M' => M' = M) hGs
      (fun M' hMM => by rw [hMM]) hMA0
    rw [hclEq]; unfold claimOf4; rw [← hCssEq]; exact hW
  -- Phase 5: openPart2Inner4 via `walk4_openPart2_afterV (isPure := true)`!
  obtain ⟨segOpen, nsFin, hAccOpen, hOffFin, hRunOpen, hOpenV⟩ :=
    walk4_openPart2_afterV hPlanP hLink hMws0 hPowLanes true ccbC gateC hGateC
      hIR (geoPure4.laneAt iO_P4) (geoPure4.laneAt (iO_P4 + 21)) (geoPure4.laneAt (iO_P4 + 21) + 14)
      (geoPure4.laneAt (iO_P4 + 24)) (geoPure4.laneAt (iO_P4 + 25)) (geoPure4.laneAt (iO_P4 + 26))
      (geoPure4.laneAt (iO_P4 + 27)) (geoPure4.laneAt (iO_P4 + 29)) (geoPure4.laneAt (iO_P4 + 44))
      (geoPure4.laneAt (iO_P4 + 44) + 2 * 517) (geoPure4.laneAt (iO_P4 + 46)) (geoPure4.laneAt (iO_P4 + 48))
      (opensPure4_t7.getD 0 default) (opensPure4_t7.getD 1 default) rfl rfl
      ho0t ho0h ho0per ho0row ho0pd ho0pd1 ho0l0 ho0lR
      ho1t ho1h ho1per ho1row ho1pd ho1pd1 ho1l0 ho1lR
      hL0d hL1d hL1ht hL1lb hLW6 ha0Hi rfl ha0Ood ha0Y ha0Pos ha0PosE ha0Lam
      ha1Rnd ha1Sc rfl ha1Pos ha1PosE ha1Sum hwEnd
      clR hclRMA rp.val hvalEq _ (fun M' => M' = M) rfl hw0 _ hOpenOk
  -- Combine all 5 phases into `afterV (progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true)`!
  have hProgV : afterV (progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true) := by
    have hSp4V : afterV (sponge4Pure isB2Child xHdr) (valsOfNV4 π sSp ++ valsOfNV4 π sLk) =
        some (.ret (sl, spClaims4 outSp outLk)) := by
      unfold sponge4Pure spongePhaseInner4
      rw [show valsOfNV4 π sSp ++ valsOfNV4 π sLk = valsOfNV4 π sSp ++ (valsOfNV4 π sLk ++ []) by simp,
        bind_assoc, afterV_bind_append _ houtSpV, bind_assoc, afterV_bind_append _ houtLkV]; rfl
    have hTy4V : afterV (typed4PureAt lyL lyP isB2Child xHdr) (valsOfNV4 π sTy) =
        some (.ret (ty2Claims4At lyL lyP isB2Child outTy)) := by
      unfold typed4PureAt
      have hreq : afterV (VerifierProgram.require (xHdr.accIn.1.length = phiVarsBoth)) [] = some (.ret ()) := by
        unfold VerifierProgram.require; rw [if_pos hxAccLen]; rfl
      rw [show valsOfNV4 π sTy = [] ++ (valsOfNV4 π sTy ++ []) by simp,
        afterV_bind_append _ hreq, afterV_bind_append _ houtTyV]; rfl
    have hAllVals : valsOfNV4 π nsFin.acc =
        (.cap 22 98 :: valsOfNV4 π sC1) ++ (valsOfNV4 π sSp ++ valsOfNV4 π sLk) ++
        valsOfNV4 π sTy ++ valsOfNV4 π sR ++ valsOfNV4 π segOpen := by
      rw [hAccOpen, haR, haTy, haLk, haSp, haC1, haC0, hns0]
      simp only [valsOfNV4, List.reverse_append, List.reverse_nil, List.nil_append,
        List.map_append, List.append_assoc] at hvC0 ⊢
      rw [hvC0, List.singleton_append, List.cons_append]
    rw [hAllVals]
    have hpMode : progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr =
        (commit4 98 >>= fun c0 => sponge4Pure isB2Child xHdr >>= fun s =>
          typed4PureAt lyL lyP isB2Child xHdr >>= fun ty =>
          ring4 17 s.1 (c0 ++ s.2 ++ ty) >>= fun cl => open4Pure cl) := by
      rw [hLayEq.1, hLayEq.2]
      cases isB2Child <;> rfl
    rw [hpMode]
    simp only [List.append_assoc]
    rw [afterV_bind_append _ hComV,
      show valsOfNV4 π sSp ++ (valsOfNV4 π sLk ++ (valsOfNV4 π sTy ++ (valsOfNV4 π sR ++ valsOfNV4 π segOpen))) =
        (valsOfNV4 π sSp ++ valsOfNV4 π sLk) ++ (valsOfNV4 π sTy ++ (valsOfNV4 π sR ++ valsOfNV4 π segOpen)) by
        simp only [List.append_assoc],
      afterV_bind_append _ hSp4V, afterV_bind_append _ hTy4V]
    dsimp only
    rw [← List.append_assoc c0]
    rw [afterV_bind_append _ hRingV]
    exact hOpenV
  have hFTrue : guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) π nsFin.acc = true := by
    unfold guardGate4
    rw [hGuard, Bool.true_and,
      FInner4_eq_spec twin4_leaf4 (twin4_pure4_step2 hSLFull hSPFull) (twin4_pure4_rec hSLFull hSPFull)]
    unfold FInner4Spec
    rw [hu8]
    exact Lvm6.Node.replay_of_afterV _ _ hProgV
  refine ⟨nsFin, ?_⟩
  have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
      walk4 π' levsPure4_t7 [it] ns f = stepItem4 π' levsPure4_t7 it ns f := fun _ _ _ _ => rfl
  simp only [walk4_append, hSing]
  dsimp only [π, tr]
  rw [hrC0, hrC1, hrSp, hrLk, hrTy, hrR, hRunOpen]
  simp only [OProg.runSeq]
  rw [decide_eq_true hOffFin, Bool.and_true]
  exact congrArg some hFTrue

/-- Explicit-witness `Pure4` `ChildOk4` soundness at abstract `(lyL, lyP)`: returns `ChildOk4` on the exact
concrete `(wsOfQ4 0 q, sigOfQ4 0 q)` read directly from stack `q`! -/
theorem pure4_childOk_of_wiring_at_explicit
    (hGuard : guardInner4All = true)
    {lyL lyP : Lay} (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (zViewOf4 (tiPure4Of lyL lyP) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 (wsOfQ4 0 q)) (sigOfQ4 0 q) := by
  set ti := tiPure4Of lyL lyP
  set z := zViewOf4 ti pw q
  set M := memOf ti.lay z
  have hZOne : z lyP.one = 1 := zViewOf4_one ti pw q hSP.one
  have hOkAll : Ok (ctxOf (progPure4 lyL lyP)) M (famPure4 lyL lyP) ⟨nK, 0⟩ :=
    segs_of_wiringRelE (famPure4 lyL lyP) nK 0 ti z rfl hSP.lay hSP.grd.wf hSP.grd.twinsOk hSP.grd.noE3
      hSP.asm.readd hZOne hW
  have hAuxRow : ∀ b ∈ lyP.aux, ∀ r ∈ b.rows, ARowHolds lyP z 0 r :=
    fun b hb r hr => blkRows_of_wiringRelE ti z hSP.lay hSP.grd.noE3 hZOne hW hb r hr
  have hGateK : M.k (pbC + 1) = 1 := (pub_cell_zView4 hSP.pub pw q (by decide : 1 < 2 ^ 10)).trans hpw1
  have hGateC : gateC.val M = 1 := by
    show Lvm.FE.ofK (M.k (pbC + 1)) = 1; rw [hGateK]; rfl
  have hC : digAt M.k (pbC + 7) = c := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hSP.pub pw q (by omega : 7 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwC l hl] at h
    simpa only [M, z, ti, Nat.add_assoc] using h
  have hVk : digAt M.k (pbC + 11) = vk := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hSP.pub pw q (by omega : 11 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwV l hl] at h
    simpa only [M, z, ti, Nat.add_assoc] using h
  have hOwnA : ownC44.map (ev2 M) = aIn := by
    have hflat : ∀ i < 44,
        (((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)) ++ e2WordsFK yIn).getD (2 * i) 0 =
          FK.ofBF64 (aIn.getD i 0).re ∧
        (((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)) ++ e2WordsFK yIn).getD (2 * i + 1) 0 =
          FK.ofBF64 (aIn.getD i 0).im := by
      have hflLen : ∀ n, ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      have hflGet : ∀ n m, m < 2 * n →
          ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).getD m 0 =
            if m % 2 = 0 then FK.ofBF64 (aIn.getD (m / 2) 0).re else FK.ofBF64 (aIn.getD (m / 2) 0).im := by
        intro n; induction n with
        | zero => intro _ hm; omega
        | succ n ih =>
          intro m hm
          rw [List.range_succ, List.flatMap_append]
          by_cases hlt : m < 2 * n
          · rw [List.getD_append _ _ _ _ (by rw [hflLen n]; exact hlt)]; exact ih m hlt
          · rw [List.getD_append_right _ _ _ _ (by rw [hflLen n]; omega), hflLen n]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2WordsFK]
            rcases (by omega : m = 2 * n ∨ m = 2 * n + 1) with rfl | rfl
            · simp [Nat.sub_self]
            · simp [show 2 * n + 1 - 2 * n = 1 by omega, show (2 * n + 1) / 2 = n by omega]
      intro i hi
      constructor
      · rw [List.getD_append _ _ _ _ (by rw [hflLen 44]; omega), hflGet 44 (2 * i) (by omega)]
        simp
      · rw [List.getD_append _ _ _ _ (by rw [hflLen 44]; omega), hflGet 44 (2 * i + 1) (by omega)]
        simp [show (2 * i + 1) / 2 = i by omega]
    refine List.ext_getElem (by simp [ownC44, haIn, phiVarsBoth]) fun i hi _ => ?_
    have hi44 : i < 44 := by simpa [ownC44] using hi
    have h0 : M.k (pbC + 15 + 2 * i) = FK.ofBF64 (aIn.getD i 0).re := by
      have h1 := pub_cell_zView4 hSP.pub pw q (by omega : 15 + 2 * i < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc (2 * i) (by omega), (hflat i hi44).1] at h1
      simpa only [M, z, ti, Nat.add_assoc] using h1
    have h1 : M.k (pbC + 15 + 2 * i + 1) = FK.ofBF64 (aIn.getD i 0).im := by
      have h1' := pub_cell_zView4 hSP.pub pw q (by omega : 15 + (2 * i + 1) < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc (2 * i + 1) (by omega), (hflat i hi44).2] at h1'
      simpa only [M, z, ti, show pbC + 15 + 2 * i + 1 = pbC + (15 + (2 * i + 1)) by omega] using h1'
    simp only [ownC44, List.getElem_map, List.getElem_range]
    change FE2.toE2 ⟨M.k (pbC + 15 + 2 * i), M.k (pbC + 15 + 2 * i + 1)⟩ = aIn[i]
    rw [h0, h1, List.getD_eq_getElem aIn 0 (by rw [haIn, phiVarsBoth]; exact hi44)]
    change (⟨(FK.ofBF64 aIn[i].re).toBF64, (FK.ofBF64 aIn[i].im).toBF64⟩ : E2) = aIn[i]
    rw [FK.toBF64_ofBF64, FK.toBF64_ofBF64]
  have hOwnY : ev2 M ownYC44 = yIn := by
    have hflLen : ((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 88 := by
      have : ∀ n, ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      exact this 44
    have h0 : M.k (pbC + 15 + 88) = FK.ofBF64 yIn.re := by
      have h1 := pub_cell_zView4 hSP.pub pw q (by decide : 15 + 88 < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc 88 (by decide),
        List.getD_append_right _ _ _ _ (by rw [hflLen]), hflLen] at h1
      simpa only [M, z, ti, Nat.add_assoc, e2WordsFK, Nat.sub_self, List.getD_cons_zero] using h1
    have h1 : M.k (pbC + 15 + 88 + 1) = FK.ofBF64 yIn.im := by
      have h1' := pub_cell_zView4 hSP.pub pw q (by decide : 15 + 89 < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc 89 (by decide),
        List.getD_append_right _ _ _ _ (by rw [hflLen]; decide), hflLen] at h1'
      simpa only [M, z, ti, show pbC + 15 + 88 + 1 = pbC + (15 + 89) by decide,
        e2WordsFK, show 89 - 88 = 1 by decide, List.getD_cons_succ, List.getD_cons_zero] using h1'
    change FE2.toE2 ⟨M.k (pbC + 15 + 88), M.k (pbC + 15 + 88 + 1)⟩ = yIn
    rw [h0, h1]
    change (⟨(FK.ofBF64 yIn.re).toBF64, (FK.ofBF64 yIn.im).toBF64⟩ : E2) = yIn
    rw [FK.toBF64_ofBF64, FK.toBF64_ofBF64]
  -- 2. Stream words `ws := wsOf M` (`2^16` words, matching `STREAM_0` on `j < 2^15`!)
  set ws : List Word := wsOf M
  have hwsLen : ws.length = 2 ^ 16 := wsOf_length M
  have hMws : ∀ j < ws.length, M.k (sbC + j) = laneK ws j := fun j hj => (laneK_wsOf M (by omega)).symm
  have hMws0 : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by simpa [sbC] using hMws j hj
  have hStreamQ : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + 0) + j)) := fun j hj =>
    stream_cell_zView4 (ti := ti) hSP.disj hSP.sflat rfl (Or.inl rfl) (fun k hk => hSP.grd.streamCells k hk) pw q hj
  -- 3. Decompose `famPure4` via `ok_bind'`
  unfold famPure4 at hOkAll
  obtain ⟨hPureEOk, hRest1, _⟩ := Lvm.QSig.ok_bind' hOkAll
  obtain ⟨hLinkOk, hRest2, _⟩ := Lvm.QSig.ok_bind' hRest1
  obtain ⟨hSigBindOk, hCcOk, _⟩ := Lvm.QSig.ok_bind' hRest2
  obtain ⟨hSigOk, _, _⟩ := Lvm.QSig.ok_bind' hSigBindOk
  -- 4. Extract `PowLanes6`, `PosBits`, `SigBitsW`, `s8Pure4Hdr`, `LaneLink4`, `PadOkB`, `SigOk`, `ChildHdr4`
  have hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true := plans4_verified.2.2.2.2.2.2.2.2.2
  have hHashedP : hashedLen6 planPure4_t7 = 158064 := plans4_verified.2.2.2.2.2.2.1
  have hNBlkP : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = 1163 := plans4_verified.2.2.2.2.2.2.2.1
  have hSzP : hashedLen6 planPure4_t7 ≤ 8 * ws.length := by rw [hHashedP, hwsLen]; decide
  have hBitsOut := bitsOuts4 hSP.bits hAuxRow
  have hPowLanes : PowLanes6 planPure4_t7 ws :=
    powLanes4_of_rows hPlanP plans4_static_facts.2.2.2.2.2.2.2.2.2.1 hSP.pow hAuxRow hSzP
  have hPosBits := posBits_of_outs4 (fun S hS => List.mem_append_right _ hS) hBitsOut
  have hPerP : ∀ o ∈ opensPure4_t7, o.per * o.h ≤ 128 ∧ 0 < o.per := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hHi0P : ∀ o ∈ opensPure4_t7, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ planPure4_t7.length := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.1, h.2.2.2.2.2.2.2.1⟩
  have hPdBoundP : ∀ k < opensPure4_t7.length, ∀ qIdx < nDraws4 opensPure4_t7 k,
      ansLane6 planPure4_t7 ((opensPure4_t7.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16 := by
    obtain ⟨hP2, hP0, hPtail, _, _, _⟩ := plan4OkB_full hPlanP
    have h0' : (planPure4_t7.getD 0 default).len = 7 := by rw [hP0]
    have hmod : ∀ i, 1 ≤ i → i < planPure4_t7.length → (planPure4_t7.getD i default).len % 8 = 0 :=
      fun i h1 hi => (hPtail i h1 hi).1
    intro k hk qIdx hqIdx
    have hlt : (opensPure4_t7.getD k default).pd0 + qIdx < planPure4_t7.length := by
      have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.2.2.1 k (List.mem_range.mpr hk)
      simp only [decide_eq_true_eq] at h; omega
    have hbd := ansLane6_bound4 h0' hP2 hmod hSzP hlt
    rw [hwsLen] at hbd; omega
  have hQIn : QIn4 planPure4_t7 opensPure4_t7 lay6Pure4 ws M :=
    qIn4_of_bits4 rfl rfl rfl rfl hGateK hSP.cst hPerP hPdBoundP hPosBits
  have hOBP : ∀ o ∈ opensPure4_t7,
      eLane6 planPure4_t7 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Pure4.m ∧
      eLane6 planPure4_t7 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Pure4.m := fun o ho =>
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : opensPure4_t7.all (fun o =>
      decide (eLane6 planPure4_t7 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Pure4.m ∧
        eLane6 planPure4_t7 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Pure4.m)) = true) o ho)
  have hCellsLt : (ctxOf (progPure4 lyL lyP)).cells .K < 2 ^ 64 - 1 := hSP.asm.cellsLt
  obtain ⟨hLink, hPad⟩ := linkProgram4_sound qOk4_pure4 hQIn (by rw [hwsLen]; decide)
    (by rw [hHashedP]) hOBP (ginj4 (max_lt hCellsLt (by decide : lay6Pure4.sb + 2 ^ lay6Pure4.m < 2 ^ 64 - 1)))
    (le_max_left _ _) (le_max_right _ _) hLinkOk.1 hLinkOk.2
  obtain ⟨hSigKS, hMd⟩ := sigKSin_and_md_of_sGood4 (copy := 0) (isB2S := true) (isB2K := true) (Or.inl rfl) hSP.ks pw hS
  have hBitsW : ∀ S ∈ sigSpecsW sigI4 (soRPure4 lyL lyP) (fun _ => noPl), ∀ x < S.n,
      ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
        ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩ :=
    fun S hS x hx => hBitsOut S (List.mem_append_left _ (List.mem_append_left _ hS)) x hx
  have hs8Hdr : ∀ x < 8, ∃ wv : FK, M.k ((s8Pure4Hdr sigI4 noPl).wc x) = wv ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 0 x) = ⟨(BOut.shl 8).word wv.val⟩ ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 1 x) = ⟨(BOut.shr 56).word wv.val⟩ := by
    intro x hx
    obtain ⟨wv, hrd, hout⟩ := hBitsOut (s8Pure4Hdr sigI4 noPl)
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) x hx
    exact ⟨wv, hrd rfl, hout 0 (by decide) (by unfold s8Pure4Hdr BSpec.out BOut.Valid; simp),
      hout 1 (by decide) (by unfold s8Pure4Hdr BSpec.out BOut.Valid; simp)⟩
  change Ok (ctxOf (progPure4 lyL lyP)) M (qsigPure4 sigI4 sbC) (pSPure4 lyL lyP) at hSigOk
  obtain ⟨hSigOkRaw, hCL, hVkEq, hHdrPairs, hMagic, hMode12, hN0⟩ :=
    qsigPure4_full_sound (so := soRPure4 lyL lyP) (by decide) hSigOk hGateK hSigKS rfl hBitsW hs8Hdr pow_inj1024
  have hTrDig : digAt M.k sigI4.md = traceDigest (decode6 planPure4_t7 ws) := by
    have hB : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = if (0 : ℕ) = 0 then B0Of true else 1590 := by
      rw [hNBlkP]; simp [B0Of]
    have hBK : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = if (0 : ℕ) = 0 then (if true then 1163 else 1590) else 1590 := by
      rw [hNBlkP]; simp
    exact traceDigest_of_sGood4 (copy := 0) (Or.inl rfl) hS hPlanP plans4_static_facts.2.1
      plans4_static_facts.2.2.2.1 hHi0P hLink hPad hB hBK hStreamQ hMd
  have hSigOk' : SigOk vk (traceDigest (decode6 planPure4_t7 ws)) (sigAt' M.k sigI4.sg) = true := by
    rw [← hVk, ← hTrDig]; exact hSigOkRaw
  have hP1 : planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩ := pure4_phase_lanes.1
  have hPLen : planPure4_t7.length ≤ Lvm.T.qVlvm := pure4_phase_lanes.2.1
  have hHdr : ChildHdr4 true vk c (decode6 planPure4_t7 ws) := by
    obtain ⟨hP2, hP0, _, _, _, _⟩ := plan4OkB_full hPlanP
    have h152 : 152 ≤ (planPure4_t7.getD 1 default).len := by rw [hP1]; unfold hdrLen4; decide
    have hB1 : 56 + (planPure4_t7.getD 1 default).len ≤ (wordsBytes ws).length := by
      rw [hP1, wordsBytes_length, hwsLen]; unfold hdrLen4; decide
    have hch := childHdr4_pure4 (by rw [hP0]) hP2 h152 hB1
      (fun j hj => hMws j (by rw [hwsLen]; omega)) hHdrPairs hMagic hMode12 hN0 hVkEq hCL
    rw [show digAt M.k sigI4.vk = vk from hVk, show digAt M.k sigI4.cL = c from hC] at hch
    exact hch
  obtain ⟨isB2Child, hbChild⟩ : ∃ isB2Child : Bool, M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2Child then 2 else 1) := by
    rcases hMode12 with h1 | h2
    · exact ⟨false, h1⟩
    · exact ⟨true, h2⟩
  obtain ⟨_, hH, hCp, hVkW, hAccW, hainEq, hyInEq, _⟩ :=
    hdr4OfProof_pure4_eq hPlanP hP1 hLink.size hMws0 hbChild
  obtain ⟨hisB2, hSpRuns, hLkRuns, hTyRunsFn⟩ := hsA_of_ok
    (pure4E_har lyL lyP isB2Child (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws)))
      ainC44 yInC44 ownC44 ownYC44 (by simp [ainC44, phiVarsBoth]) (by simp [ownC44, phiVarsBoth])
      gateC hGateC hbChild hH hCp hVkW (fun _ => hAccW)) hPureEOk
  have hTyRuns := hTyRunsFn (by rw [hOwnA, hOwnY]; exact hPhi)
  rw [hainEq, hyInEq] at hTyRuns
  have hReplay := pure4_replay_of_ok hGuard hSL hSP hKsL0 hKsP0 hKsL1 hPlanP hLink hMws0 hPowLanes hGateC hHdr
    isB2Child hbChild _ hisB2 hSpRuns hLkRuns hTyRuns hLayEq _ hCcOk
  have hCh : ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 ws) (sigAt' M.k sigI4.sg) :=
    ⟨hHdr, reassemble4_size_lt hLink.size (by rw [hHashedP]; decide),
      by rw [decode6_length]; exact hPLen, tr_caps_of_plan hPlanP hLink.size,
      hReplay, hSigOk'⟩
  have hdecEq : decode6 planPure4_t7 ws = decode6 planPure4_t7 (wsOfQ4 0 q) :=
    decode6_eq_wsOfQ4 (by rw [hHashedP]; decide) hStreamQ
  have hsigEq : sigAt' M.k sigI4.sg = sigOfQ4 0 q :=
    sigAt'_eq_sigOfQ4 fun j hj =>
      sigma_cell_zView4 (ti := ti) hSP.disj hSP.sigma rfl (fun k hk => hSP.grd.sigCells k hk) pw q (by omega)
  rwa [hdecEq, hsigEq] at hCh

theorem pure4_childOk_of_wiring_at
    (hGuard : guardInner4All = true)
    {lyL lyP : Lay} (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (zViewOf4 (tiPure4Of lyL lyP) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
        (decode6 planPure4_t7 ws) σ :=
  ⟨wsOfQ4 0 q, sigOfQ4 0 q,
    pure4_childOk_of_wiring_at_explicit hGuard hSL hSP hLayEq hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW⟩

/-- Abstract KS region-affinity runtime guard over `(lyL, lyP)` (so hex layouts are NEVER unfolded in proofs!). -/
def ksRegAffInner4BAt (lyL lyP : Lay) : Bool :=
  Lvm6.Node.Dep.regAffB (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks) &&
  Lvm6.Node.Dep.regAffB (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks) &&
  Lvm6.Node.Dep.regAffB (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks)

theorem ksRegAffInner4BAt_sound (lyL lyP : Lay) (h : ksRegAffInner4BAt lyL lyP = true) :
    Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks) ∧
    Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks) ∧
    Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks) := by
  simp only [ksRegAffInner4BAt, Bool.and_eq_true] at h
  exact ⟨Lvm6.Node.Dep.regAffB_sound h.1.1, Lvm6.Node.Dep.regAffB_sound h.1.2, Lvm6.Node.Dep.regAffB_sound h.2⟩

/-- Runtime-checked KS region-affinity guard for all 3 deployed `Pure4` copies
(`Copy 0 Leaf4`, `Copy 1 Leaf4`, `Copy 0 Pure4`). Evaluated once as a memoized CAF (`= true`). -/
def ksRegAffInner4B : Bool :=
  Lvm6.Node.Dep.regAffB (tiLeaf4At 0 layLeaf4) .ks (tiLeaf4At 0 layLeaf4).ksW (regsOf4 0 false layLeaf4 .ks) &&
  Lvm6.Node.Dep.regAffB (tiLeaf4At 1 layLeaf4) .ks (tiLeaf4At 1 layLeaf4).ksW (regsOf4 1 false layLeaf4 .ks) &&
  Lvm6.Node.Dep.regAffB (tiPure4) .ks (tiPure4).ksW (regsOf4 0 true layPure4 .ks)

theorem ksRegAffInner4B_sound (h : ksRegAffInner4B = true) :
    Lvm6.QC.RegAff (tiLeaf4At 0 layLeaf4) .ks (tiLeaf4At 0 layLeaf4).ksW (regsOf4 0 false layLeaf4 .ks) ∧
    Lvm6.QC.RegAff (tiLeaf4At 1 layLeaf4) .ks (tiLeaf4At 1 layLeaf4).ksW (regsOf4 1 false layLeaf4 .ks) ∧
    Lvm6.QC.RegAff (tiPure4Of layLeaf4 layPure4) .ks (tiPure4Of layLeaf4 layPure4).ksW (regsOf4 0 true layPure4 .ks) :=
  ksRegAffInner4BAt_sound layLeaf4 layPure4 h

private theorem tiPure4_eq_of : tiPure4 = tiPure4Of layLeaf4 layPure4 := rfl
private theorem qCopy0_false (QP QL : Program) : qCopy0 QP QL false = QL := rfl
private theorem qCopy0_true (QP QL : Program) : qCopy0 QP QL true = QP := rfl
private theorem layCopy0_false (layP layL : Lay) : layCopy0 layP layL false = layL := rfl
private theorem layCopy0_true (layP layL : Lay) : layCopy0 layP layL true = layP := rfl

/-- Deployed explicit-witness specialization of `pure4_childOk_of_wiring_at_explicit` to `(layLeaf4, layPure4)`. -/
theorem pure4_childOk_of_wiring_explicit
    (hGuard : guardInner4All = true) (hKsAff : ksRegAffInner4B = true)
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase tiPure4 + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE tiPure4.Q tiPure4.lay (zViewOf4 tiPure4 pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 (wsOfQ4 0 q)) (sigOfQ4 0 q) := by
  rw [tiPure4_eq_of] at hPhi hpw1 hpwC hpwV hpwAcc hW
  rw [tiLeaf4_eq_of] at hPhi
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hKsL0, hKsL1, hKsP0⟩ := ksRegAffInner4B_sound hKsAff
  exact pure4_childOk_of_wiring_at_explicit hGuard hSL hSP ⟨rfl, rfl⟩ hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW

/-- Deployed specialization of `pure4_childOk_of_wiring_at` to `(layLeaf4, layPure4)`. -/
theorem pure4_childOk_of_wiring
    (hGuard : guardInner4All = true) (hKsAff : ksRegAffInner4B = true)
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase tiPure4 + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE tiPure4.Q tiPure4.lay (zViewOf4 tiPure4 pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
        (decode6 planPure4_t7 ws) σ := by
  rw [tiPure4_eq_of] at hPhi hpw1 hpwC hpwV hpwAcc hW
  rw [tiLeaf4_eq_of] at hPhi
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hKsL0, hKsL1, hKsP0⟩ := ksRegAffInner4B_sound hKsAff
  exact pure4_childOk_of_wiring_at hGuard hSL hSP ⟨rfl, rfl⟩ hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW

/-! ## 5. Concrete `VInner4` `RecursionFast.KS` Exports & Top-Level Milestone Theorem -/

/-- **Concrete fast executable `VInner4` transcript verifier (`FInner4Concrete`)**:
checks the memoized KS region-affinity startup guard `ksRegAffInner4B` and dispatches
`FInner4 fLeaf4Concrete fPure4Concrete` (`phiFastLeaf4G` for `b = 0`, `inner4PhiBothG` for `b ∈ {1, 2}`). -/
def FInner4Concrete (π : ByteArray) (acc : List NV4) : Bool :=
  ksRegAffInner4B && FInner4 fLeaf4Concrete fPure4Concrete π acc

/-- **Concrete recursive child-proof acceptance predicate (`VInner4Acc`)** for `RecursionFast.Rel`. -/
def VInner4Acc (vk c : Digest) (p : Signed) : Bool :=
  Lvm.T.accWith vk p (fun _ => VInner4Fast (guardGate4 FInner4Concrete) vk c p.π)

/-- **Concrete witness extractor (`extInner4Rel`)** for `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`. -/
noncomputable def extInner4Rel (vk c : Digest) (π : Proof) (_L : Log) : Option Wit :=
  letI := Classical.dec
  if h : ∃ w : Wit, Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w then
    some (Classical.choose h)
  else none

private theorem guardGate4_FInner4Concrete_eq (hKs : ksRegAffInner4B = true) :
    guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
  funext π acc
  simp [guardGate4, FInner4Concrete, hKs]

private inductive AllLeavesFalse4 : OProg Bool → Prop where
  | ret : AllLeavesFalse4 (.ret false)
  | query (q : ByteArray) (k : Digest → OProg Bool) :
      (∀ a, AllLeavesFalse4 (k a)) → AllLeavesFalse4 (.query q k)

private theorem AllLeavesFalse4.runLog_ne_true {p : OProg Bool} (h : AllLeavesFalse4 p) :
    ∀ {L : Log}, p.runLog L ≠ some true := by
  induction h with
  | ret => intro _; simp [OProg.runLog]
  | query q k _ ih =>
    intro L; simp only [OProg.runLog]
    cases hfind : L.find? (fun e => decide (e.1 = q)) with
    | none => simp
    | some e => exact ih e.2

private theorem allLeavesFalse4_absorbCapChunks4 (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ st' o, AllLeavesFalse4 (k st' o)) → AllLeavesFalse4 (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4; dsimp only; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse4_absorbCapChunks4 π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse4_climbN4W (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse4 (k d' o)) → AllLeavesFalse4 (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse4_climbN4W π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse4_openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse4 (k o os)) → AllLeavesFalse4 (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W; split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse4_climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse4_openN4W π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse4_posRest4 (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4; split
    · exact .query _ _ fun a => allLeavesFalse4_posRest4 π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse4_rdStep4 (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (rdStep4 π w ns k) := by
  unfold rdStep4; split
  · exact .ret
  · exact hk _

private theorem allLeavesFalse4_drawStep4 (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse4_repStep4 (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse4_repStep4 f hf m ns' k hk

private theorem allLeavesFalse4_stepItem4 (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_rdStep4 π 16) m ns k hk
  | K m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_rdStep4 π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse4_absorbCapChunks4 π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse4_rdStep4 π 8 ns _ fun ns' => allLeavesFalse4_drawStep4 (Lvm6.V.pw g) Lvm6.V.keepPs ns' k hk
  | D m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_drawStep4 Lvm6.V.tt Lvm6.V.keepPs) m ns k hk
  | B => exact allLeavesFalse4_drawStep4 Lvm6.V.tt Lvm6.V.keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse4_rdStep4 π 8 _ _ fun ns' =>
      allLeavesFalse4_drawStep4 (Lvm6.V.pw g) _ ns' _ fun ns'' => allLeavesFalse4_posRest4 π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩
      dsimp only; split
      · exact allLeavesFalse4_openN4W π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse4_walk4 (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse4_stepItem4 π L it ns _ fun ns' => allLeavesFalse4_walk4 π L r ns' k hk

private theorem ksRegAffInner4B_of_accept {vk c : Digest} {π : Proof} {L : Log}
    (h : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ksRegAffInner4B = true := by
  by_contra hf
  have hfalse : ksRegAffInner4B = false := Bool.eq_false_iff.mpr hf
  have hleaf : AllLeavesFalse4 (VInner4Fast (guardGate4 FInner4Concrete) vk c π) := by
    unfold VInner4Fast; dsimp only
    by_cases h16 : π.size < 16
    · simp only [h16, ↓reduceIte]; exact .ret
    · simp only [h16, ↓reduceIte]
      set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
      by_cases hsz : π.size < hlen
      · simp only [hsz, ↓reduceIte]; exact .ret
      · simp only [hsz, ↓reduceIte]
        cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
        · simp only [Bool.not_false, ↓reduceIte]; exact .ret
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine .query _ _ fun _ => .query _ _ fun _ => ?_
          have hfin : ∀ ns' : NS4, AllLeavesFalse4 (.ret (guardGate4 FInner4Concrete π ns'.acc && decide (π.size ≤ ns'.off))) :=
            fun ns' => by simp only [guardGate4, FInner4Concrete, hfalse, Bool.false_and, Bool.and_false]; exact .ret
          by_cases hb0 : (Lvm.u64At π 8 == 0) = true
          · simp only [ite_eq_left hb0]; exact allLeavesFalse4_walk4 π _ _ _ _ hfin
          · simp only [ite_eq_right hb0]
            by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
            · simp only [ite_eq_left hb12]; exact allLeavesFalse4_walk4 π _ _ _ _ hfin
            · simp only [ite_eq_right hb12]; exact .ret
  exact hleaf.runLog_ne_true h

/-- Helper: extract witness from `extInner4Rel` whenever any `Inner4ModeWitness` exists. -/
private theorem extInner4Rel_of_exists {vk c : Digest} {π : Proof} {L : Log}
    (hex : ∃ w : Wit, Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w) :
    ∃ w, extInner4Rel vk c π L = some w ∧
      Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w := by
  classical
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  unfold extInner4Rel
  simp only [dif_pos hex]

/-- Helper: decode `hdrOkWith4 = true` into statement/header equalities for all 3 modes (`b ∈ {0, 1, 2}`). -/
private theorem hdrOkWith4_elim {vk c : Digest} {hdr : ByteArray}
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c hdr = true) :
    Lvm.digestAt hdr 88 = vk ∧
    (Lvm.u64At hdr 8 = 0 →
      Lvm.u64At hdr 16 = 2 ^ 17 ∧ Lvm.digestAt hdr 56 = Lvm.zeroDigest ∧
      c = leafStmt (Lvm.digestAt hdr 24) (2 ^ 17)) ∧
    ((Lvm.u64At hdr 8 = 1 ∨ Lvm.u64At hdr 8 = 2) →
      Lvm.u64At hdr 16 = 0 ∧ c = nodeStmt (Lvm.digestAt hdr 56) (Lvm.digestAt hdr 24)) := by
  unfold hdrOkWith4 at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  obtain ⟨⟨_, hvk⟩, hmode⟩ := hhdr
  refine ⟨hvk, fun hb0 => ?_, fun hb12 => ?_⟩
  · simp only [hb0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hmode
    exact ⟨hmode.1, hmode.2.1, hmode.1 ▸ hmode.2.2⟩
  · rcases hb12 with hb1 | hb2
    · simp only [hb1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.true_or, decide_eq_true_eq] at hmode
      exact hmode
    · simp only [hb2, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.or_true, decide_eq_true_eq] at hmode
      exact hmode

private theorem u64At_extract_8 {π : Proof} {n : ℕ} (hn : 16 ≤ n) (hsz : n ≤ π.size) :
    Lvm.u64At (π.extract 0 n) 8 = Lvm.u64At π 8 := by
  show (Lvm.laneAt (π.extract 0 n) 8).toNat = (Lvm.laneAt π 8).toNat
  rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_laneAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 8 + i.val < n := by omega
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hsz]
  have hget : ∀ (b : ByteArray) (k : ℕ) (hk : k < b.size), b.get! k = b[k]'hk := fun b k hk => by
    change b.data.getD k 0 = b.data[k]'hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  rw [hget (π.extract 0 n) (8 + i.val) (by rw [h1]; exact hi), hget π (8 + i.val) (by omega),
    ByteArray.getElem_extract]
  simp

private theorem z2Of4_0_false (lyL lyP : Lay) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP false x q 0 =
      zViewOf4 (tiLeaf4At 0 lyL) (pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 lyL))) q := rfl

private theorem z2Of4_0_true (lyL lyP : Lay) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP true x q 0 =
      zViewOf4 (tiPure4Of lyL lyP) (pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiPure4Of lyL lyP))) q := rfl

private theorem z2Of4_1 (lyL lyP : Lay) (isB2 : Bool) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP isB2 x q 1 =
      zViewOf4 (tiLeaf4At 1 lyL) (pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))) q := rfl

private theorem hdr4OfProof_digests (π : Proof) :
    (hdr4OfProof π).h = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24 ∧
    (hdr4OfProof π).c' = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56 ∧
    (hdr4OfProof π).vk = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 := by
  have hrdD : ∀ (b : ByteArray) (o : ℕ), Lvm6.rdD (Lvm.Replay.bl b) o = Lvm.digestAt b o := fun b o => by
    apply Vector.ext; intro i hi
    simp only [Lvm6.rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Lvm.Replay.get!_bl]
  unfold hdr4OfProof hdrView4 modeHdrLen4
  split_ifs <;> exact ⟨hrdD _ 24, hrdD _ 56, hrdD _ 88⟩

/-- **Complete Milestone B3-4 `Inner4B34Obligations` bundle for `VInner4Fast (guardGate4 FInner4Concrete) vk`**. -/
noncomputable def inner4B34Obligations (vk : Digest) :
    Inner4B34Obligations (VInner4Acc vk) FInner4Concrete (extInner4Rel vk) vk ε4_nn where
  μI    := μI_inner4
  empty := μI_inner4_empty
  step  := fun L q hlen hnb hμ hq => μI_inner4_step L q hlen hnb hμ hq
  leafCase := fun L c π _ hnb hμ _ hhdr hb0 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, _⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 43 := by simp [modeHdrLen4, hb0]
    rw [hb0] at hExt
    obtain ⟨q, -, hTreeOk⟩ := hExt
    have hroot : dataRoot (Lvm6.blocksOfAt 17 q) = (hdr4OfProof π).h := Lvm6.K.treeOkG_sound hTreeOk
    have hlenB : (Lvm6.blocksOfAt 17 q).length = 2 ^ 17 := by simp [Lvm6.blocksOfAt]
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 43)) 8 = 0 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb0]
    have hCStmt := ((hdrOkWith4_elim hhdr).2.1 hu8H).2.2
    have hxH : (hdr4OfProof π).h = Lvm.digestAt (π.extract 0 (hdrLen4 43)) 24 := by
      simpa [hml] using (hdr4OfProof_digests π).1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.leaf (Lvm6.blocksOfAt 17 q)) := by
      rw [hml, hb0]
      exact ⟨hlenB, by rw [hlenB]; unfold leafCap; decide, hroot.trans hxH,
        by rw [hroot, hxH, hlenB]; exact hCStmt⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb0] at hMw
    exact ⟨w, hE, hMw⟩
  step2Case := fun L c π _ hnb hμ _ _ hhdr hb1 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb1]
    rw [hb1] at hExt
    obtain ⟨q, -, hS, hT⟩ := hExt
    set x := hdr4OfProof π
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 44)) 8 = 1 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb1]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_elim hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56) (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24) :=
      (hNode (Or.inl hu8H)).2
    have hxH : x.h = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24 := by simpa [hml] using (hdr4OfProof_digests π).1
    have hxCp : x.c' = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56 := by simpa [hml] using (hdr4OfProof_digests π).2.1
    have hxVk : x.vk = vk := by rw [show x.vk = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 88 by simpa [hml] using (hdr4OfProof_digests π).2.2, hvkH]
    -- Copy 0 (`Leaf4`, `c'`) & Copy 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring`!
    obtain ⟨hW0, hW1, -⟩ := hT
    rw [qCopy0_false, layCopy0_false, z2Of4_0_false] at hW0
    rw [z2Of4_1] at hW1
    have hpw0_1 : pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws0, σ0, hCh0⟩ := leaf4_childOk_of_wiring (copy := 0) (isB2 := false) (Or.inl rfl) hGuard hS
      (fun _ => rfl) hpw0_1 hpw0_C hpw0_V hW0
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws1, σ1, hCh1⟩ := leaf4_childOk_of_wiring (copy := 1) (isB2 := false) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1
    rw [← guardGate4_FInner4Concrete_eq hKs] at hCh0 hCh1
    have hAcc0 : VInner4Acc vk x.c' ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws0), decode6 planLeaf4_t8 ws0, σ0⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh0
    have hAcc1 : VInner4Acc vk x.h ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.node x.c' x.h
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws0), decode6 planLeaf4_t8 ws0, σ0⟩
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩) := by
      rw [hml, hb1]
      exact ⟨hxCp, hxH, by rw [hxCp, hxH]; exact hCStmt, hAcc0, hAcc1⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb1] at hMw
    exact ⟨w, hE, hMw⟩
  recCase := fun L c π _ hnb hμ _ _ hhdr hb2 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb2]
    rw [hb2] at hExt
    obtain ⟨q, -, hS, hT⟩ := hExt
    set x := hdr4OfProof π
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 44)) 8 = 2 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb2]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_elim hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56) (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24) :=
      (hNode (Or.inr hu8H)).2
    have hxH : x.h = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24 := by simpa [hml] using (hdr4OfProof_digests π).1
    have hxCp : x.c' = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56 := by simpa [hml] using (hdr4OfProof_digests π).2.1
    have hxVk : x.vk = vk := by rw [show x.vk = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 88 by simpa [hml] using (hdr4OfProof_digests π).2.2, hvkH]
    have hxAccLen : x.accIn.1.length = phiVarsBoth := by
      unfold x hdr4OfProof modeHdrLen4
      simp only [hb2, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hdrView4, List.length_map, List.length_range, phiVarsBoth]
    -- Copy 0 (`Pure4`, `c'`) via `pure4_childOk_of_wiring` & Copy 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring`!
    obtain ⟨hW0, hW1, hPhi⟩ := hT
    rw [qCopy0_true, layCopy0_true, z2Of4_0_true, ← tiPure4_eq_of] at hW0
    rw [z2Of4_1] at hW1
    have hpw0_1 : pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hxVk]
    have hpw0_Acc : ∀ j < 90, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 15 + j) =
        (((List.range 44).flatMap fun i => e2WordsFK (x.accIn.1.getD i 0)) ++ e2WordsFK x.accIn.2).getD j 0 := fun j hj => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by simp; omega),
        show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]; rfl
    obtain ⟨ws0, σ0, hCh0⟩ := pure4_childOk_of_wiring hGuard hKs hxAccLen hPhi hS hpw0_1 hpw0_C hpw0_V hpw0_Acc hW0
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws1, σ1, hCh1⟩ := leaf4_childOk_of_wiring (copy := 1) (isB2 := true) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1
    rw [← guardGate4_FInner4Concrete_eq hKs] at hCh0 hCh1
    have hAcc0 : VInner4Acc vk x.c' ⟨reassemble4 planPure4_t7 (decode6 planPure4_t7 ws0), decode6 planPure4_t7 ws0, σ0⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh0
    have hAcc1 : VInner4Acc vk x.h ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.node x.c' x.h
          ⟨reassemble4 planPure4_t7 (decode6 planPure4_t7 ws0), decode6 planPure4_t7 ws0, σ0⟩
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩) := by
      rw [hml, hb2]
      exact ⟨hxCp, hxH, by rw [hxCp, hxH]; exact hCStmt, hAcc0, hAcc1⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb2] at hMw
    exact ⟨w, hE, hMw⟩

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at `logCap ≤ 2^96` (`errorCap = 2^-128`, `qV = 1,440`)!** -/
theorem VInner4_ks_rel_96 (vk : Digest) (hcap : logCap ≤ 2 ^ 96) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap 1440 :=
  (inner4B34Obligations vk).toKS_96 hcap ε4_le_96

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at `logCap ≤ 2^120` (`errorCap = 2^-128`, `qV = 1,440`)!** -/
theorem VInner4_ks_rel_120 (vk : Digest) (hcap : logCap ≤ 2 ^ 120) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap 1440 :=
  (inner4B34Obligations vk).toKS_120 hcap ε4_le_120

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at active contract `logCap` (`2^96` or `2^120`, `qVlvm = 16,384`)!** -/
theorem VInner4_ks_rel (vk : Digest) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap Lvm.T.qVlvm :=
  (inner4B34Obligations vk).toKS ε4_le_120

end Lvm6.Inner4Ary.Node

namespace Lvm6.Inner4Ary

open RecursionFast
open Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Node

/-- **Top-level Milestone B3-4b kernel-verified export (`b3_4b_vinner4_rel_verified`)**:
bundles concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` (`Leaf4` `b = 0` + Step-2 `Pure4` `b = 1` + Steps-3..15 `Pure4` `b = 2`)
at BOTH `logCap ≤ 2^96` and `logCap ≤ 2^120` (`qV = 1,440`) as well as active contract `(logCap, qVlvm)`! -/
theorem b3_4b_vinner4_rel_verified :
    (∀ vk, logCap ≤ 2 ^ 96 →
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap 1440) ∧
    (∀ vk, logCap ≤ 2 ^ 120 →
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap 1440) ∧
    (∀ vk,
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap Lvm.T.qVlvm) :=
  ⟨VInner4_ks_rel_96, VInner4_ks_rel_120, VInner4_ks_rel⟩

end Lvm6.Inner4Ary
