import Safety26
import Binding26
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 500000
namespace Wide.Front
open Lvm6 Lvm6.CompactB Lvm6.Subfield32.Static
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR noLoop_projectedReadMIR outs_projectedReadMIR)
open scoped NNReal ENNReal
theorem halts_wide {DD decG decB : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (hB : DecOkBC decB)
    (hf : ∀ t, 2^35 + mpwX * t + cost (extIRU3C DD decG decB) t + 8 ≤ XB.fuel6B t) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (toProg (2^35) mpwX (extIRU3C DD decG decB)).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU3C (wf_dec6 hD) hG.wf hB.wf
  have hreg : regs ≤ (2^35) := by simp only [regs]; norm_num
  have h0 : Inv (initSt ((2^35) + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hmem0 : (2^35) ≤ (initSt ((2^35) + mpwX * inp.length)).M.size := by
    rw [initSt_M, size_runPrims, Array.size_replicate]; omega
  generalize hs0 : initSt ((2^35) + mpwX * inp.length) = s0 at h0 hmem0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : Nat) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz6) s0).M := inv_sem I (wf_parseIR _) h0
  have hmem1 : (2^35) ≤ (semXIR I (parseIR pz6) s0).M.size := by rw [size_sem]; exact hmem0
  have hpo : (semXIR I (parseIR pz6) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz6 s0 h0 (by simp only [pz6]; norm_num)
  generalize hs1 : semXIR I (parseIR pz6) s0 = s1 at h1 hmem1 hpi hpo
  have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
  have hmem2 : (2^35) ≤ (semXIR I (parseIR pzG) s1).M.size := by rw [size_sem]; exact hmem1
  have hpG := hsz pzG s1 h1 (by simp only [pzG]; norm_num)
  have hpo2 : (semXIR I (parseIR pzG) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR pzG) s1 = s2 at h2 hmem2 hpG hpo2
  have h3 : Inv (semXIR I (parseIR 0) s2).M := inv_sem I (wf_parseIR _) h2
  have hmem3 : (2^35) ≤ (semXIR I (parseIR 0) s2).M.size := by rw [size_sem]; exact hmem2
  have hpo3 : (semXIR I (parseIR 0) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR 0) s2 = s3 at h3 hmem3 hpo3
  have hB' : BoundsOk I inp.length (extIRU3C DD decG decB) s0 := by
    rw [extIRU3C, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6 _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [ite_eq_right hk, decUIR3C, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [ite_eq_left hz, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR pzG _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [ite_eq_left hz2, elseBC, boundsOk_seq]
          refine ⟨boundsOk_of_safe (safe_parseIR 0 _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [ite_eq_left hz3, ← hI]
            exact hB.bounds c π L s3 hπ hq ht h3 ((show XB.mem6B ≤ 2^35 by decide).trans hmem3)
          · rw [ite_eq_right hz3]; trivial
        · rw [ite_eq_right hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [ite_eq_right hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU3C DD decG decB) (input := inp) (f := XB.fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (hf _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I wIR s1 := by
      rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · by_cases hz3 : rd s3.M rIsSz = 0
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I decB s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, decUIR3C, semXIR_ite, ite_eq_left hz, semXIR_seq, hs2,
              semXIR_ite, ite_eq_left hz2, elseBC, semXIR_seq, hs3, semXIR_ite, ite_eq_left hz3]
          have := outs_le (I := I) inp.length decB _ hB.wf h3
            (hI ▸ hB.bounds c π L s3 hπ hq ht h3 ((show XB.mem6B ≤ 2^35 by decide).trans hmem3))
          rw [hpo3, ← e] at this
          have h3' := hB.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I (.blk []) s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, decUIR3C, semXIR_ite, ite_eq_left hz, semXIR_seq, hs2,
              semXIR_ite, ite_eq_left hz2, elseBC, semXIR_seq, hs3, semXIR_ite, ite_eq_right hz3]
          have hl : (semXIR I (extIRU3C DD decG decB) s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
      · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I decG s2 := by
          rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, decUIR3C, semXIR_ite, ite_eq_left hz, semXIR_seq, hs2,
            semXIR_ite, ite_eq_right hz2]
        have := outs_le (I := I) inp.length decG _ hG.wf h2
          (boundsOk_of_safe (hI ▸ hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2)
        rw [hpo2, ← e] at this
        have h3' := hG.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
    · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I (dec6 DD) s1 := by
        rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, decUIR3C, semXIR_ite, ite_eq_right hz]
      have := outs_le (I := I) inp.length (dec6 DD) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'


def vs := Lvm6.Cert.VScU3 VSBcompactRawwide

def hdrKeyWide (π : Proof) : Digest :=
  if π.size ∈ sizesBCwide then Vector.ofFn fun i => π.data.getD (72 + i.val) 0
  else X.hdrKey6 π

def extract (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if W.InDomW c π L then Eden (2^35) mpwX fullIR c π L
  else if isS π then search (accV vs) (hdrKeyWide π) c else decode π

theorem computes : Computes extractor extract XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts_wide X.descOk6_FDep decOkG_nil dec_ok limits.2.2 c π L h1 h2 h3
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by norm_num [regs]) limits.1 ho
  rw [extract, ite_eq_left ⟨h1,h2,h3⟩, Eden, ← hd]

end Wide.Front
