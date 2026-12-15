-- Integrated terminal, child and witness machine, all inputs in the trusted domain.
import R15Total
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
namespace Lvm6.H19.Linked
open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6.X Lvm6.CompactB Lvm6.CompactB.R15
theorem halts (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, machine.run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := code_wf
  have hreg : regs ≤ XB.mem6B := by decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hs0m : XB.mem6B ≤ (initSt (XB.mem6B + mpwX * inp.length)).M.size := by simp [initSt, size_runPrims]
  generalize hs0 : initSt (XB.mem6B + mpwX * inp.length) = s0 at h0 hs0m
  generalize hI : inp.toArray = I at h4
  have h1 : Inv (semXIR I (parseIR pz24) s0).M := inv_sem I hwf.1 h0
  have hs1m : XB.mem6B ≤ (semXIR I (parseIR pz24) s0).M.size := by rw [size_sem]; exact hs0m
  have hpi : rd (semXIR I (parseIR pz24) s0).M rIsSz ≠ 0 → π.size = pz24 := by
    intro h
    rw [parse_regs pz24 I s0 h0, h4] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne ?_)
    have := congrArg BitVec.toNat he
    rwa [toNat_toWord (by (clear * - ha; omega)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pz24 < 2 ^ 64 by rw [pz24_value]; decide)] at this
  have hpo : (semXIR I (parseIR pz24) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  generalize hs1 : semXIR I (parseIR pz24) s0 = s1 at h1 hpi hpo hs1m
  have hbElse : BoundsOk I inp.length (elseBC terminal) s1 := by
    rw [← hI, elseBC, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR 0 _ _) (wf_parseIR _) _ h1, ?_⟩
    rw [boundsOk_ite]
    split
    · exact terminal_ok.bounds c π L _ hπ hq ht (inv_sem _ (wf_parseIR _) h1) (by rw [size_sem]; exact hs1m)
    · trivial
  have hB : BoundsOk I inp.length code s0 := by
    rw [code, show both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC terminal)) wIR) from rfl, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz24 _ _) hwf.1 _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) hwf.2.2 _ h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [ite_eq_left hz]; exact hbElse
      · rw [ite_eq_right hz, ← hI]
        exact boundsOk_of_safe (safe_dec24 c π L (hpi hz) hq ht) (wf_dec24) _ h1
  have hrun := run_toProg (P := code) (input := inp) (f := XB.fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB) (fuel _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I code s0 = semXIR I wIR s1 := by
      rw [code, show both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC terminal)) wIR) from rfl, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · have e : semXIR I code s0 = semXIR I (elseBC terminal) s1 := by
        rw [code, show both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC terminal)) wIR) from rfl, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hz]
      have hh := outs_le (I := I) inp.length (elseBC terminal) _ code_wf.2.1.2 h1 hbElse
      rw [hpo, ← e] at hh
      have hc : outs (elseBC terminal) inp.length ≤ outCap := by
        have hbound := terminal_ok.outs inp.length
        change 0 + max 0 (outs terminal inp.length) ≤ outCap
        rw [max_eq_right (Nat.zero_le _), Nat.zero_add]
        exact hbound
      simp only [Array.size_empty, Nat.zero_add] at hh
      rw [Array.length_toList]; exact hh.trans hc
    · have e : semXIR I code s0 = semXIR I (dec24) s1 := by
        rw [code, show both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC terminal)) wIR) from rfl, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hz]
      have := outs_le (I := I) inp.length (dec24) _ (wf_dec24) h1
        (boundsOk_of_safe (hI ▸ safe_dec24 c π L (hpi hz) hq ht) (wf_dec24) _ h1)
      rw [hpo, ← e] at this
      have h2 := outs_dec24 inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h2


theorem computes : Computes machine (Eden XB.mem6B mpwX code) XB.fuel6B :=
  computes_Eof _ (show regs ≤ XB.mem6B by decide) code_wf halts

#print axioms halts
#print axioms computes
end Lvm6.H19.Linked
