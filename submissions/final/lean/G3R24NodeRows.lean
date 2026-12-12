import G3R24Program
import G3R24BusRead
import G3R24Bits
import Lvm6NodeWire

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 300000

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Har LeanVM.Protocol
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Node.Asm Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Ti (progOfSt st0Q bind_ret_cont toProgramB_eq_progOfSt regBase6)

attribute [local irreducible] seedBlocks24 capTaus24

abbrev toPair24 := toPairG 24 18 recOff24

theorem comCell_rec24 (q : Stack) {n : ℕ} (hn : n < 2 ^ 18) :
    comCell L6 (toPair24 q).1 (toPair24 q).2 true n = q (recOff24 + n) := by
  simp only [comCell, toPair24, toPairG, colOf, ite_true, dite_eq_left hn, Vector.getElem_ofFn]

theorem comCell_main24 (q : Stack) {n : ℕ} (hn : n < 2 ^ 24) :
    comCell L6 (toPair24 q).1 (toPair24 q).2 false n = q n := by
  simp only [comCell, toPair24, toPairG, colOf, Bool.false_eq_true, ite_false, dite_eq_left hn, Vector.getElem_ofFn]

section Guard

variable (lay : Lay) (P : V.PT)

local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "bs" => regBase6 lay YSrc.sflat
local notation "bg" => regBase6 lay YSrc.sigma

theorem stream_cell24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 ^ 18) :
    (memTi Ti L6 pw (toPair24 q)).k (sbC + j) = FK.ofBF64 (q (recOff24 + j)) := by
  have hg : GrdFacts Ti (cellPar6 bs bg) := grdB_sound h.layout h.grounded
  obtain ⟨hc, hw⟩ := (cells6 hg).1 j hj
  rw [memTi_cell hc hw]
  have ht := h.tyRegions
  simp only [V.tyLayOkRB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  have hr : (⟨bs, relayRounds, .sflat⟩ : YReg) ∈ lay.yregs :=
    (List.mem_filter.mp (ht.1.1.1.2 ▸ List.mem_singleton_self _)).1
  have hd : yDisjB lay.yregs = true := ht.1.1.1.1
  have hsrc : (Ti).src? (bs + j) = some .sflat :=
    src?_of_mem (r := ⟨bs, relayRounds, .sflat⟩) hd hr (y := bs + j)
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  have eh : (Ti).sflatW (bs + j) = j := by
    exact (regW6_affine (mbPar24 lay) hd hr rfl hj).trans (Nat.zero_add j)
  simp only [TInst6.zOf, hsrc, eh, comCell_rec24 q hj]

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

#print axioms stream_cell24
#print axioms nodeRows24

end Lvm6.Node.T24
