import PackedBundle0308
import SparsePack015
import JointXBudget

namespace Packed674.Unified.Machine
open Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.Inner4Ary.XDesc (decInner4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000


open Lvm6.Inner4Ary.XDesc (DecOk4)

def combined : XIR := .seq checkLength (.ite 80 decoder JointInner.View.decoder)

private theorem price (t c a b d f e g : Nat)
    (hc : c ≤ 242148429141830 + 2548*t) (ha : a ≤ 11000)
    (hb : b ≤ 2^47 + 6000*t) (hd : d ≤ 2^47 + 6000*t)
    (hf : f ≤ 2^47 + 6000*t) (he : e ≤ 20) (hg : g ≤ 20) :
    e + (max c (g + (max (a + (max b d + 1) + 1) f + 1) + 1) + 1) + 1 ≤
      2^48 - 2^36 - 1000 + 8000*t := by omega

theorem combined_ok : DecOk4 combined where
  wf := ⟨check_wf,structural.1,JointInner.View.decoder_ok.wf⟩
  bounds c π L s hπ hq ht hs hm := by
    let I := (extractorInput c π L).toArray
    let z := semXIR I checkLength s
    have hz : Inv z.M := inv_sem _ check_wf hs
    have hz' : z.M.size = s.M.size := size_sem ..
    rw [combined,boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_of_noLoopT (by simp [checkLength,readAt,NoLoopT])) check_wf s hs,?_⟩
    rw [boundsOk_ite]
    split
    · exact JointInner.View.decoder_ok.bounds c π L z hπ hq ht hz (by rw [hz']; exact hm)
    next yes =>
      have sz := (check_sem c π L s hs hπ).mp yes
      exact boundsOk_of_safe (.seq (front_safe c π L sz hq ht)
        (.seq (safe_of_noLoopT structural.2.1) (safe_of_noLoopT structural.2.2))) structural.1 z hz
  cost t := by
    have c := JointInner.View.limit_ok decoder affine.1 t
    rw [affine.2.1] at c
    have slope := Nat.mul_le_mul_right t affine.2.2
    have a := JointInner.View.selector_cost t
    have b := JointInner.View.upper true t
    have d := JointInner.View.upper false t
    have f := JointInner.View.ordinary_cost t
    have e : cost checkLength t ≤ 20 := by
      simp +decide [checkLength,readAt,cost,blkSteps]
    have g : cost JointInner.View.checkLength t ≤ 20 := by
      simp +decide [JointInner.View.checkLength,readAt,cost,blkSteps]
    simp only [combined,JointInner.View.decoder,JointInner.View.projections,cost]
    exact price t _ _ _ _ _ _ _ (c.trans (Nat.add_le_add_left slope _)) a b d f e g
  outs t := by
    have h : outs checkLength t = 0 := by simp [checkLength,readAt,outs]
    have o := JointInner.View.decoder_ok.outs t
    simp only [combined,outs,h,zero_add]
    exact max_le (output_bound t).2 o

variable (terminal : XIR)
def machine : XProg := toProg XB.mem6B mpwX (program terminal combined)

private theorem comb_exact (g u v : XIR) (hg : sizeIR g = 7)
    (hu : sizeIR u = 125742) (hv : sizeIR v = 434900) :
    sizeIR (.seq g (.ite 80 u v)) = 560651 := by
  simp only [sizeIR,hg,hu,hv]

theorem combined_size : sizeIR combined = 560651 :=
  comb_exact checkLength decoder JointInner.View.decoder (by decide)
    size.1 JointInner.View.decoder_size_exact

private theorem program_count (inner : XIR) (hinner : sizeIR inner = 560651) :
    (toProg XB.mem6B mpwX (program terminal inner)).body.size = sizeIR terminal + 560735 := by
  simp only [toProg,size_compile,program,sizeIR,hinner]
  have h : blkSteps initPs.length + sizeIR parseFinalIR + sizeIR wIR = 80 := by decide +kernel
  omega

theorem program_words :
    (machine terminal).body.size = sizeIR terminal + 560735 :=
  program_count terminal combined combined_size

theorem program_size (ht : sizeIR terminal ≤ 487841) :
    (machine terminal).body.size ≤ progCap := by
  rw [program_words,progCap]
  omega

/-- Only the mathematical extractor outside the Computes domain is a
    parameter. Inside the domain the machine fixes every answer. -/
def E (outside : Digest → Proof → Log → Option Wit) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if InDomFinal c π L then Eden XB.mem6B mpwX (program terminal combined) c π L
  else outside c π L

variable (ok : TerminalOk terminal)
include ok in
theorem fuel_bound (t : ℕ) :
    XB.mem6B + mpwX * t + Lvm.X.cost (program terminal combined) t + 8 ≤ XB.fuel6B t := by
  have hB := ok.cost t
  have h4 := combined_ok.cost t
  have hp := cost_parseFinalIR t
  have hw := cost_wIR t
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
  rw [h48] at hB h4
  simp only [program, Lvm.X.cost, hw, XB.mem6B, mpwX, XB.fuel6B]
  generalize Lvm.X.cost parseFinalIR t = cp at hp ⊢
  generalize Lvm.X.cost terminal t = cB at hB ⊢
  generalize Lvm.X.cost combined t = c4 at h4 ⊢
  omega

include ok in
theorem halts (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (machine terminal).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by unfold outCap; decide)
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have hwf := wf_program ok.wf combined_ok.wf
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hsz0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := size_initSt _
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  generalize hs0 : initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hsz0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ (extractorInput c π L).length := tape_length c π L
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have hsz1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := (size_sem ..).trans hsz0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  generalize hs1 : semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 hsz1 ho1 hfK hfB hfSz
  have hB : BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (program terminal combined) s0 := by
    rw [program, boundsOk_seq]
    refine ⟨boundsOk_of_noLoopT' noLoopT_parseFinalIR _, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR hπ64 h4 (by omega)) wf_wIR s1 h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hb : rd s1.M rIsB = 0
      · rw [ite_eq_left hb]
        exact combined_ok.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm)
      · rw [ite_eq_right hb]
        exact ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm)
  have hrun := run_toProg (mem := XB.mem6B) (mpw := mpwX)
    (P := program terminal combined)
    (input := extractorInput c π L) (f := XB.fuel6B (extractorInput c π L).length)
    hreg hwf (by rw [hs0]; exact hB) (fuel_bound terminal ok (extractorInput c π L).length)
  rw [hs0] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR (extractorInput c π L).toArray (program terminal combined) s0 =
        semXIR (extractorInput c π L).toArray wIR s1 := by
      rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ64]
    have hl := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem _ s1 h1 (by rw [hw]; omega)))
    simp only [ho1, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at hl
    rw [hl]; unfold outCap at hπ ⊢; omega
  · by_cases hb : rd s1.M rIsB = 0
    · have e : semXIR (extractorInput c π L).toArray (program terminal combined) s0 =
          semXIR (extractorInput c π L).toArray combined s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length combined s1
        combined_ok.wf h1 (combined_ok.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (combined_ok.outs (extractorInput c π L).length)
    · have e : semXIR (extractorInput c π L).toArray (program terminal combined) s0 =
          semXIR (extractorInput c π L).toArray terminal s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length
        terminal s1 ok.wf h1
        (ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (ok.outs (extractorInput c π L).length)

include ok in
theorem computes (outside : Digest → Proof → Log → Option Wit) : Computes (machine terminal) (E terminal outside) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts terminal ok c π L h1 h2 h3
  have hwf := wf_program ok.wf combined_ok.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; decide) hwf ho
  rw [E,ite_eq_left ⟨h1,h2,h3⟩,Eden,← hd]

end Packed674.Unified.Machine
