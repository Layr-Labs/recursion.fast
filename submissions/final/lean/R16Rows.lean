-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R15Copy
import Lvm6NodeAsmG
import Lvm6NodeFinD
import Lvm6NodeLayF
namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.BitsTab Lvm.QSig Lvm6 Q QD Lvm6.Node.Mb Lvm6.Node.Dep

/-- The R10 construction and the audited R8 computation select the same child plan and openings. -/
theorem plan24_eq : P6T24 = R15.Schedule.childPlan := rfl
theorem openings24_eq : opens24 = R15.Schedule.childOpens := rfl
theorem schedule24_eq : sched6T24 P17T24 = R15.Schedule.childSchedule := rfl

def blockCountOf (plan : List PE6) : ℕ := Lvm.KSponge.nBlk (hashedLen6 plan)

theorem lkB_eq : lkB = blockCountOf P6T24 := R15.Schedule.blocks_P17T24.2.symm

theorem streamOk24 : streamOkL6 P6T24 = true := R15.Schedule.streamOk_P17T24
end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb

def preSB24 (lay : Lay) : BM Unit :=
  node6EB24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun _ ↦
    Lvm6.Q.qlink6 P6T24 opens24 lay6

theorem rep_preSF24 (lay : Lay) : Rep (preSF24 lay) (preSB24 lay) :=
  rep_bind (rep_node6EF24 _ _ _ _ _ _ _) fun _ ↦ rep_lift _

theorem pSF24_eq (lay : Lay) (p : Ptr) :
    pSF24 lay p = p.adv ((preSB24 lay) p).2 := by
  unfold pSF24
  rw [rep_preSF24, pushAll_p]

theorem auxOf6FT24_eq (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) :
    auxOf6FT24 so base = auxOf6T24 so base := by
  simp only [auxOf6FT24, auxOf6T24, boolBlk6_eq, outBlk6_eq]

theorem bitsAuxInB24_eq (lay : Lay) :
    bitsAuxInB24 lay =
      pairsB (lay.aux.drop powAns24.length)
        (bitsRowsS24 (Lvm6.Q.qsig6 sigI sigIl sbC ((⟨nK, 0⟩ : Ptr).adv ((preSB24 lay) ⟨nK, 0⟩).2)).1) := by
  rw [bitsAuxInB24, soOf24, pSF24_eq, pairsBF_eq]

theorem ccRegsRB24_sound (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab)
    (h : ccRegsRB24 (tiOfLM24 lay pm) = true) :
    QC.RegAff (tiOfLM24 lay pm) .com (tiOfLM24 lay pm).comW (regsOf24 lay .com) ∧
    QC.RegAff (tiOfLM24 lay pm) .ks (tiOfLM24 lay pm).ksW (regsOf24 lay .ks) := by
  simp only [ccRegsRB24, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨?_, ?_⟩, regAffB_sound h.2⟩
  · simp [regsOf24, tiOfLM24, List.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hm := List.mem_filter.mp hr
    have hs : r.src = .com := by simpa using hm.2
    have ha := h.1.2 (r, regTgt24 lay r) hp
    exact ⟨ha.1, ha.2, fun i hi ↦ regW6_affine (mbPar24 lay) h.1.1 hm.1 hs hi⟩

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.QLink
open Lvm6.Q Lvm6.QD Lvm6.Node.Asm Lvm6.Node.Dep Lvm6.Node.Mb

def specsAt24 (lay : Lay) : List BSpec := bitsSpecsS24 (soOf24 lay)

theorem bitsAux24_sound {lay : Lay} (h : bitsAuxInB24 lay = true) :
    ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRowsS24 (soOf24 lay) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  rw [bitsAuxInB24, pairsBF_eq] at h
  obtain ⟨w, hb, ho⟩ := pairsB_sound h S x hm
  exact ⟨w, List.mem_of_mem_drop hb, List.mem_of_mem_drop ho⟩

section Bits

open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits

attribute [local irreducible] P6T24 opens24 posOut24

variable {lay : Typed.Lay} {z : ℕ → FK}
  (hb : ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
  (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r)
include hb hrow

theorem bitsOuts24P :
    ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hbo, hou⟩ := hb S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hbo) (hrow _ hou)

/-- `sigBits6` from the guard's Prop field. -/
theorem sigBits24P : SigBits sigI (qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (specsAt24 lay)
    (fun B hB ↦ by
      simp only [specsAt24, bitsSpecsS24, soOf24]
      exact List.mem_append_left _ (List.mem_append_left _ hB))
    ⟨by decide, by decide⟩ (bitsOuts24P hb hrow)

/-- `sigBitsC6` from the guard's Prop field. -/
theorem sigBitsC24P : SigBitsC sigIl (qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (specsAt24 lay)
    (fun B hB ↦ by
      simp only [specsAt24, bitsSpecsS24, soOf24]
      exact List.mem_append_left _ (List.mem_append_right _ hB))
    (bitsOuts24P hb hrow)

/-- `posOut6` from the guard's Prop field. -/
theorem posOut24P {k : ℕ} (hk : k < opens24.length) {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDraws24 k)
    {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOut24 k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpec24 k l ∈ specsAt24 lay := by
    simp only [specsAt24, bitsSpecsS24, posSpecs24]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOuts24P hb hrow _ hS q hq
  have hout : (posSpec24 k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpec24, hzz]) (by rw [hout]; exact hzz)
  rw [hout, show (posSpec24 k l).oc zz q = posOut24 k q (64 * l + zz) by simp only [posSpec24]] at this
  have e := h1 (by simp only [posSpec24])
  change (memOf lay z).k (sbC + ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l) = wv at e
  rw [e]
  exact this

end Bits

abbrev PosBits24 (ws : List RecursionFast.Word) (M : Lvm.Loop.Mem) : Prop :=
  ∀ k < opens24.length, ∀ j < (opens24.getD k default).t, ∀ z < (opens24.getD k default).h,
    M.k (bitBase6 opens24 lay6 k + (opens24.getD k default).h * j + z) =
      if ansBit6 P6T24 ws ((opens24.getD k default).pd0 + j / (opens24.getD k default).per)
        (j % (opens24.getD k default).per * (opens24.getD k default).h + z) then 1 else 0

theorem openingGeometry24 : ∀ o ∈ opens24,
    0 < o.per ∧ o.pd0 + o.t / o.per < P6T24.length ∧ o.per * o.h ≤ 128 := by
  have h : opens24.all (fun o => decide
      (0 < o.per ∧ o.pd0 + o.t / o.per < P6T24.length ∧ o.per * o.h ≤ 128)) = true := checkedPlan24.2.1.2
  exact fun o ho => of_decide_eq_true (List.all_eq_true.mp h o ho)

theorem draw_facts24 {k : ℕ} (hk : k < opens24.length) {j : ℕ} (hj : j < (opens24.getD k default).t) :
    let o := opens24.getD k default
    o.pd0 + j / o.per < P6T24.length ∧ j % o.per * o.h + o.h ≤ 128 := by
  let o := opens24.getD k default
  have ho : o ∈ opens24 := by
    rw [show o = opens24.getD k default from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  obtain ⟨hp, ht, hh⟩ := openingGeometry24 o ho
  refine ⟨lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right hj.le) _) ht, ?_⟩
  rw [← Nat.add_one_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mod_lt _ hp)).trans hh

theorem posBits24_of {lay : Typed.Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    PosBits24 (wsOf (memOf lay z)) (memOf lay z) := by
  intro k hk j hj zb hzb
  obtain ⟨hdraw, hsh⟩ := draw_facts24 hk hj
  have hmem : opens24.getD k default ∈ opens24 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hper : 0 < (opens24.getD k default).per := by
    exact (openingGeometry24 _ hmem).1
  generalize hO : opens24.getD k default = o at hdraw hsh hper hj hzb ⊢
  have hh : 0 < o.h := by omega
  have hn128 : j % o.per * o.h + zb < 128 := by omega
  have hq : j / o.per < nDraws24 k := by
    have h1 : (j / o.per + 1) * o.per ≤ o.t + o.per - 1 := by
      have := Nat.div_mul_le_self j o.per
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 := (Nat.le_div_iff_mul_le hper).mpr h1
    unfold nDraws24; rw [hO]; omega
  have hl2 : (j % o.per * o.h + zb) / 64 < 2 := by omega
  have hz64 : (j % o.per * o.h + zb) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hP := posOut24P hb hrow hk hl2 hq hz64
  rw [show 64 * ((j % o.per * o.h + zb) / 64) + (j % o.per * o.h + zb) % 64 = j % o.per * o.h + zb by omega,
    hO] at hP
  have hpos : posOut24 k (j / o.per) (j % o.per * o.h + zb) = bitBase6 opens24 lay6 k + o.h * j + zb := by
    have hnu : j % o.per * o.h + zb < usedBits24 k := by
      unfold usedBits24; rw [hO]
      have h3 : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right _ (Nat.mod_lt _ hper)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    have hdiv : (j % o.per * o.h + zb) / o.h = j % o.per := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hzb, Nat.add_zero]
    have hmod : (j % o.per * o.h + zb) % o.h = zb := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hzb]
    have hjq : j / o.per * o.per + j % o.per = j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j o.per
    unfold posOut24; rw [hO, ite_eq_left hnu, hdiv, hmod, hjq]
  rw [← hpos, hP]
  have hidx : ansLane6 P6T24 (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 18 := by
    have hw : hashedLen6 P6T24 ≤ 8 * (wsOf (memOf lay z)).length := by
      rw [wsOf_length, plan24_eq, R15.Schedule.blocks_P17T24.1]; norm_num
    have h4 : ansLane6 P6T24 (o.pd0 + j / o.per) + 4 ≤ 2 ^ 18 := by
      have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R15.Schedule.streamOk_P17T24
      have := ansLane6_bound hs hw hdraw
      rw [wsOf_length] at this; exact this
    omega
  unfold ansBit6
  rw [lw, wsOf_getD _ hidx, ← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ hz64

#print axioms bitsAux24_sound
#print axioms sigBits24P
#print axioms sigBitsC24P
#print axioms posBits24_of

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 300000

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Har LeanVM.Protocol
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Node.Asm Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Ti (progOfSt st0Q bind_ret_cont toProgramB_eq_progOfSt regBase6)

attribute [local irreducible] seedBlocks24 capTaus24

section Guard

variable (lay : Lay) (P : V.PT)

local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "bs" => regBase6 lay YSrc.sflat
local notation "bg" => regBase6 lay YSrc.sigma

theorem nodeRows24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack)
    (hg : TGoodE Ti L6 (typedBusFacts_progMbT24 lay).depth pw (toPair24 q)) :
    OkAt (ctxOf (Ti).Q) (memTi Ti L6 pw (toPair24 q)) (famQ24 lay (Ti).mbT) ⟨nK, 0⟩ := by
  let b := typedBusFacts_progMbT24 lay
  have hw : GrdFacts Ti (cellPar6 bs bg) := grdB_sound h.layout h.grounded
  have hok : (Ti).Ok := ⟨h.layout, h.one⟩
  have hn := nonReadd_of_tgoodE Ti L6 b.depth pw (toPair24 q) hw.wf hw.twinsOk hw.noE3 hok hg
  let A := mbPar24 lay
  let cw := wordsOf A (capCellsF (progOfSt (preQ24 lay st0Q).2)) lay
  let wa : ℕ → ℕ := fun k ↦ (cw.getD k (0, 0)).1
  let wv : ℕ → ℕ := fun k ↦ (cw.getD k (0, 0)).2
  have hm : (Ti).mbT = mbTOf24 A wa wv := rfl
  have hrd : ReaddOk (Ti).Q (memTi Ti L6 pw (toPair24 q)) := by
    refine readdOk_of_chk24 Ti L6 pw _ _ A wa wv hm h.asm.readd ?_ ?_ hn
    · intro k hk x hx
      have hc : ∀ T, (Ti).mbT = T → ∀ hτ : ∀ t ∈ T, t.τ ≤ L6.μ,
          M3Holds (Lvm.M3.inst L6 T hτ) () (Lvm6.Mb.stackOf L6 (toPair24 q).1 (toPair24 q).2) := by
        intro T hT hτ
        subst T
        exact hg.2
      have hg' : M3Holds (Lvm.M3.inst L6 (mbTOf24 A wa wv) (hm ▸ b.depth)) ()
          (Lvm6.Mb.stackOf L6 (toPair24 q).1 (toPair24 q).2) := by
        exact hc _ hm _
      exact mbRead_seeded24 A wa wv L6 _ _ _ (hm ▸ b.layout) hg' hk hx
    · intro i hi j hj
      have hb : seedBlocks24[i] < 2 ^ 14 :=
        of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.1 _ (List.getElem_mem hi))
      have hs : 2 ^ mbBlk6 * seedBlocks24[i] + j < 2 ^ 18 := by
        norm_num [mbBlk6] at hb hj ⊢
        omega
      have hcount := h.asm.streamIn
      refine ⟨?_, ?_⟩
      · change sbC + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * j < _
        rw [Nat.one_mul, Nat.add_assoc]
        exact (Nat.add_lt_add_left hs _).trans_le hcount
      · change (memTi Ti L6 pw (toPair24 q)).k _ = _
        rw [Nat.one_mul, Nat.add_assoc]
        change (memTi Ti L6 pw (toPair24 q)).k (sbC + _) = _
        rw [stream_cell24 lay P h pw q hs, comCell_main24 q]
        · simp only [streamIdx24]
          rw [← Nat.add_assoc, Nat.add_comm recOff24 (2 ^ mbBlk6 * seedBlocks24[i])]
        · have : recOff24 = 3670016 := rfl
          simp only [streamIdx24, this]
          norm_num [mbBlk6] at hs ⊢
          omega
  exact segs_of_tgoodE (famQ24 lay (Ti).mbT) nK 0 Ti L6 _ pw (toPair24 q) (progMbT24_program lay)
    hw.wf hw.twinsOk hw.noE3 hok hrd hg

end Guard


#print axioms nodeRows24

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

namespace Lvm6.Node.R14

open RecursionFast LeanVM.Parameters
open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QLink Lvm.QSig
open Lvm6.Node.Dep Lvm6.Q Lvm6.QD Lvm6.BF

/-- `node6E` at the deployed cells. -/
def nB24 (lay : Lay) : BM NodeOut24 := node6EB24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer. -/
def pL24 (lay : Lay) (p : Ptr) : Ptr := p.adv (nB24 lay p).2

/-- `Q_sig`'s pointer. -/
def pS24 (lay : Lay) (p : Ptr) : Ptr := (pL24 lay p).adv (qlink6 P6T24 opens24 lay6 (pL24 lay p)).2

/-- The `σ_leaf` copy's pointer. -/
def pY24 (lay : Lay) (p : Ptr) : Ptr := (pS24 lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pS24 lay p)).2

/-- CC's pointer. -/
def pC24 (lay : Lay) (p : Ptr) : Ptr := (pL24 lay p).adv (famR24 (pL24 lay p)).2

/-- **The families of the deployed circuit at their pointers.** -/
theorem famQ24_parts {c : Ctx} {M : Mem} {lay : Lay} {T : List Lvm.M3.Tab} {p : Ptr} (h : OkAt c M (famQ24 lay T) p) :
    OkAt c M (nB24 lay) p ∧ OkAt c M (qlink6 P6T24 opens24 lay6) (pL24 lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pS24 lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pY24 lay p) ∧
      OkAt c M (ccGo24 (nB24 lay p).1 lay T ccbC gateC) (pC24 lay p) := by
  obtain ⟨h1, h2⟩ := Dep.ok_bind' (m := nB24 lay) (f := fun o ↦ famR24 >>= fun _ ↦ ccGo24 o lay T ccbC gateC) h
  obtain ⟨h3, h4⟩ := Dep.ok_bind' (m := famR24) (f := fun _ ↦ ccGo24 (nB24 lay p).1 lay T ccbC gateC) h2
  obtain ⟨h5, h6⟩ := Dep.ok_bind' (m := qlink6 P6T24 opens24 lay6) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := Dep.ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := Dep.ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

/-- **`hQ` and the `σ_leaf` signature** on the deployed circuit (CA's `childLink6`; the static facts at `P17`
discharged). The hypotheses are `childLink6`'s input facts: the stream, table and position-bit cells (`QIn6`),
the flags, the `KS` aliases and the signature bits at `Q_sig`'s pointer. -/
theorem famQ24_link {c : Ctx} {M : Mem} {lay : Lay} {T : List Lvm.M3.Tab} {p : Ptr} {ws : List Word}
    (h : OkAt c M (famQ24 lay T) p) (hin : QIn6 P6T24 opens24 lay6 ws M) (hws : 2 ^ 18 ≤ ws.length)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : sbC + 2 ^ 18 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hg : M.k sigI.flag = 1) (hks : SigKSin sigI M.k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS24 lay p)).1.1 M.k)
    (hgl : M.k sigIl.flag = 1) (hksL : SigKSinC sigIl M.k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS24 lay p)).1.2.pa M.k) :
    QLinkConcl P6T24 (digAt M.k sigI.cL) ws ∧ LaneLink6 P6T24 (digAt M.k sigI.cL) ws ∧
      ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6T24 ws) ∧
      SigOk (digAt M.k sigI.vk) (digAt M.k sigI.md) (sigAt' M.k sigI.sg) = true ∧
      SigOk (digAt M.k sigIl.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true := by
  obtain ⟨-, hL, hS, -, -⟩ := famQ24_parts h
  have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R15.Schedule.streamOk_P17T24
  have ho : opensOK P6T24 opens24 = true := by rw [plan24_eq, openings24_eq]; exact R15.Schedule.opensOK_P17T24
  have hq : qOk6 P6T24 opens24 lay6 = true := by
    rw [plan24_eq, openings24_eq]
    exact R15.Schedule.qOk_P17T24 lay6 (by decide) (by decide) (by decide)
  have hc : 2 ≤ P6T24.length ∧ (P6T24.getD 0 default).len = 7 ∧
      152 ≤ (P6T24.getD 1 default).len ∧ 56 + (P6T24.getD 1 default).len ≤ 8 * 2 ^ lay6.m := by
    unfold P6T24 planT24
    rw [List.length_cons, List.length_cons]
    exact ⟨Nat.le_add_left 2 _, by decide, by decide, by decide⟩
  exact childLink6 hs hc.1 ho hq hin hws hinj hN hNs hL.1 hL.2 hc.2.1 hc.2.2.1 hc.2.2.2 (by decide)
    sigI_cL (by decide) hS hg hks hbits hinj' hgl hksL hbitsL

attribute [local irreducible] node6EB24 qlink6 in
theorem pSF24_parts (lay : Lay) (p : Ptr) : pSF24 lay p = pS24 lay p := by
  rw [pSF24_eq]
  unfold preSB24 pS24 pL24 nB24
  exact Ptr.adv_append _ _ _

def PowRowsHold24 (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ a ∈ powAns24, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r

theorem powG64B24 : (P6T24.all fun e ↦ match e.k with
    | .fs _ g => decide (g ≤ 64)
    | _ => true) = true := by
  decide +kernel

theorem powG64_24 {i : ℕ} (hi : i < P6T24.length) {st g : ℕ} (hk : (P6T24.getD i default).k = .fs st g) :
    g ≤ 64 := by
  have hm : P6T24.getD i default ∈ P6T24 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp powG64B24 _ hm
  rw [hk] at h
  exact of_decide_eq_true h

/-- **`pow` from the PoW rows**: the rows of every answer's block and the stream cells give `PowLanes6`. -/
theorem powLanes24_of_rows {lay : Lay} {z : ℕ → FK} {ws : List Word} (hrows : PowRowsHold24 lay z)
    (hstream : ∀ j < 2 ^ 18, (memOf lay z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 P6T24 ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 18) : PowLanes6 P6T24 ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0
    exact (ws.getD _ 0).isLt
  have hmem : (sbC + Lvm6.Q.ansLane6 P6T24 i, g) ∈ powAns24 := by
    rw [powAns24, powAnsOf_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]
    simp only [ite_eq_left (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hrows _ hmem
  have h1 := powRange_sem lay z 0 g (powG64_24 hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + Lvm6.Q.ansLane6 P6T24 i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl hb
  have h2 : kToNat ((memOf lay z).k (sbC + (Lvm6.Q.ansLane6 P6T24 i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : Lvm6.Q.ansLane6 P6T24 i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound (plan24_eq.symm ▸ R15.Schedule.streamOk_P17T24) hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

#print axioms famQ24_parts
#print axioms famQ24_link
#print axioms powLanes24_of_rows

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QSig Lvm.QLink
open Lvm6.Q Lvm6.QD Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty

attribute [local irreducible] P6T24 opens24

/-- Wiring and the deployed startup checks supply the externally read node lanes. -/
theorem nodeInputs24 (lay : Lay) (P : V.PT) (pw : ℕ → FK) (q : Stack)
    (h : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
    (hg : TGoodE (tiOfLM24 lay (progMbT24 lay)) L6 (typedBusFacts_progMbT24 lay).depth pw (toPair24 q))
    (hflag : (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q)).k lay6.fg = 1) :
    let Ti := tiOfLM24 lay (progMbT24 lay)
    let M := memTi Ti L6 pw (toPair24 q)
    let so := soOf24 lay
    QIn6 P6T24 opens24 lay6 (wsOf M) M ∧
      SigBits sigI so.1 M.k ∧ SigBitsC sigIl so.2.pa M.k ∧
      PowLanes6 P6T24 (wsOf M) := by
  let Ti := tiOfLM24 lay (progMbT24 lay)
  let M := memTi Ti L6 pw (toPair24 q)
  let z := Ti.zOf L6 pw (toPair24 q).1 (toPair24 q).2
  have hGrd := grdB_sound h.layout h.grounded
  have hok : Ti.Ok := ⟨h.layout, h.one⟩
  have hrows : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE Ti L6 _ pw (toPair24 q) hok hGrd.noE3 hg hblk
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

#print axioms nodeInputs24

end Lvm6.Node.R14
