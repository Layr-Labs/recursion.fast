import ProjectedWorkerCertificate
/- Adapt the inherited P17 machine proof in CompactBCert.lean,
   including the empty-proof branch. Here the declared linear fuel
   is the contract's full per-word allowance. -/
namespace Lvm6.ProjectedWorker.Fuel
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open CompactB
open Multiproof.SmallCaps (answerFallbackBytes)
open Cert (DD)
open scoped NNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
private theorem wf_parseIR (pz:Nat):WF (parseIR pz) :=
  (wf_extIRWith (pz:=pz) (dec := .blk []) (by simp [WF])).1
private theorem wf_wIR:WF wIR :=
  (wf_extIRWith (pz:=0) (dec := .blk []) (by simp [WF])).2.2
private theorem cost_parseIR (pz t:Nat):cost (parseIR pz) t=19:=by
  simp +decide only [parseIR,readAt,kindPs,cost,blkSteps,List.length_cons,List.length_nil]
private theorem cost_wIR (t:Nat):cost wIR t=23 + 8 * t:=by
  simp +decide only [wIR,wPre,readAt,wCntPs,wBody,cost,blkSteps,List.length_cons,List.length_nil,
    Aff.eval,Nat.div_one,↓reduceIte,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.zero_add,Nat.one_mul]
  omega
private theorem toWord_inj_lt {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64)
    (h:toWord a=BitVec.ofNat 64 b):a=b:=by
  have h1:=congrArg BitVec.toNat h
  change (toWord a).toNat=(toWord b).toNat at h1
  rwa [toNat_toWord ha,toNat_toWord hb] at h1
structure Checked (decB:XIR):Prop where
  wf:WF decB
  bounds : ∀ c (π:Proof) (L:Log) (s:St),π.size≤8 * outCap→(∀ e∈L,e.1.size < 2 ^ 64) →
    (extractorInput c π L).length≤2 ^ 64→Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length≤s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length decB s
  cost : ∀ t,cost decB t≤2 ^ 48 - 2 ^ 36 + 64000 * t
  outs : ∀ t,outs decB t≤outCap
theorem fuel_covers {DD decB:XIR} (h6 : ∀ t,cost (dec6F DD) t≤2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hB : ∀ t,cost decB t≤2 ^ 48 - 2 ^ 36 + 64000 * t)
    (t:Nat):XB.mem6B + mpwX * t + cost (extIRU2C DD decB) t + 8≤extractorBudget t:=by
  have a:=h6 t; have b':=hB t
  have e:blkSteps 0≤8:=by simp [blkSteps]
  simp only [extIRU2C,decUIR2C,elseBC,cost,cost_parseIR,cost_wIR,List.length_nil,XB.mem6B,mpwX,extractorBudget] at *
  generalize blkSteps 0=z at e
  (clear * - a b' e; omega)
theorem halts {DD decB:XIR} (hD:DescOk6 DD) (hB:Checked decB) (c:Digest)
    (π:Proof) (L:Log) (hπ:π.size≤8 * outCap) (hq : ∀ e∈L,e.1.size < 2 ^ 64)
    (ht:(extractorInput c π L).length≤2 ^ 64) :
    ∃ o,(extXU2C DD decB).run (extractorInput c π L) (extractorBudget (extractorInput c π L).length)=some o ∧
      o.length≤outCap:=by
  set inp:=extractorInput c π L
  have ha:π.size≤8 * outCap:=hπ
  rw [outCap] at ha
  have h4:inp.toArray.getD 4 0=toWord π.size:=by rw [getD_toArray,tape_getD4]
  have hlen:(π.size + 7) / 8 + 6≤ inp.length:=tape_length c π L
  have hwf:=wf_extIRU2C (wf_dec6F hD) hB.wf
  have hreg:regs≤XB.mem6B:=by simp only [regs,XB.mem6B]; norm_num
  have h0:Inv (initSt (XB.mem6B + mpwX * inp.length)).M:=inv_initSt (Nat.le_add_right_of_le hreg)
  have hmem0:XB.mem6B + mpwX * inp.length≤(initSt (XB.mem6B + mpwX * inp.length)).M.size:=by
    rw [initSt_M,size_runPrims,Array.size_replicate]
  generalize hs0:initSt (XB.mem6B + mpwX * inp.length)=s0 at h0 hmem0
  generalize hI:inp.toArray=I at h4
  have hsz : ∀ (pz:Nat) (s:St),Inv s.M→pz < 2 ^ 64→ rd (semXIR I (parseIR pz) s).M rIsSz≠0 →
      π.size=pz:=by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs,h4] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1:Inv (semXIR I (parseIR pz6F) s0).M:=inv_sem I (wf_parseIR _) h0
  have hmem1:XB.mem6B + mpwX * inp.length≤(semXIR I (parseIR pz6F) s0).M.size:=by rw [size_sem]; exact hmem0
  have hpo:(semXIR I (parseIR pz6F) s0).o = #[]:=by rw [parse_o,← hs0,initSt_o]
  have hpi:=hsz pz6F s0 h0 (by simp only [pz6F,answerFallbackBytes]; norm_num)
  generalize hs1:semXIR I (parseIR pz6F) s0=s1 at h1 hmem1 hpi hpo
  have h2:Inv (semXIR I (parseIR 0) s1).M:=inv_sem I (wf_parseIR _) h1
  have hmem2:XB.mem6B + mpwX * inp.length≤(semXIR I (parseIR 0) s1).M.size:=by rw [size_sem]; exact hmem1
  have hpo2:(semXIR I (parseIR 0) s1).o = #[]:=by rw [parse_o,hpo]
  generalize hs2:semXIR I (parseIR 0) s1=s2 at h2 hmem2 hpo2
  have hB':BoundsOk I inp.length (extIRU2C DD decB) s0:=by
    rw [extIRU2C,boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6F _ _) (wf_parseIR _) _ h0,?_⟩
    rw [hs1,boundsOk_ite]
    by_cases hk:rd s1.M rIsK=0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [ite_eq_right hk,decUIR2C,boundsOk_ite]
      by_cases hz:rd s1.M rIsSz=0
      · rw [ite_eq_left hz,elseBC,boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR 0 _ _) (wf_parseIR _) _ h1,?_⟩
        rw [hs2,boundsOk_ite]
        by_cases hz2:rd s2.M rIsSz=0
        · rw [ite_eq_left hz2,← hI]
          exact hB.bounds c π L s2 hπ hq ht h2 hmem2
        · rw [ite_eq_right hz2]; trivial
      · rw [ite_eq_right hz,← hI]
        exact boundsOk_of_safe (safe_dec6F hD c π L (hpi hz) hq ht) (wf_dec6F hD) _ h1
  have hrun:=run_toProg (P:=extIRU2C DD decB) (input:=inp) (f:=extractorBudget inp.length) hreg hwf
    (by rw [hs0,hI]; exact hB') (fuel_covers (cost_dec6F_le hD) hB.cost _)
  rw [hs0,hI] at hrun
  refine ⟨_,hrun,?_⟩
  by_cases hk:rd s1.M rIsK=0
  · have e:semXIR I (extIRU2C DD decB) s0=semXIR I wIR s1:=by
      rw [extIRU2C,semXIR_seq,hs1,semXIR_ite,ite_eq_left hk]
    have hw:(ceil8 (I.getD 4 0)).toNat=(π.size + 7) / 8:=by rw [h4,toNat_ceil8 (by (clear * - ha; omega))]
    have:=congrArg List.length ((congrArg (fun s':St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo,hw,Array.toList_empty,List.nil_append,List.length_map,List.length_range] at this
    rw [this,outCap]
    (clear * - ha hw this; omega)
  · by_cases hz:rd s1.M rIsSz=0
    · by_cases hz2:rd s2.M rIsSz=0
      · have e:semXIR I (extIRU2C DD decB) s0=semXIR I decB s2:=by
          rw [extIRU2C,semXIR_seq,hs1,semXIR_ite,ite_eq_right hk,decUIR2C,semXIR_ite,ite_eq_left hz,
            elseBC,semXIR_seq,hs2,semXIR_ite,ite_eq_left hz2]
        have:=outs_le (I:=I) inp.length decB _ hB.wf h2
          (hI ▸ hB.bounds c π L s2 hπ hq ht h2 hmem2)
        rw [hpo2,← e] at this
        have h3':=hB.outs inp.length
        simp only [Array.size_empty,Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
      · have e:semXIR I (extIRU2C DD decB) s0=semXIR I (.blk []) s2:=by
          rw [extIRU2C,semXIR_seq,hs1,semXIR_ite,ite_eq_right hk,decUIR2C,semXIR_ite,ite_eq_left hz,
            elseBC,semXIR_seq,hs2,semXIR_ite,ite_eq_right hz2]
        have hl:(semXIR I (extIRU2C DD decB) s0).o.toList.length=0:=by
          rw [e]; simp [semXIR,hpo2]
        rw [hl]; exact Nat.zero_le _
    · have e:semXIR I (extIRU2C DD decB) s0=semXIR I (dec6F DD) s1:=by
        rw [extIRU2C,semXIR_seq,hs1,semXIR_ite,ite_eq_right hk,decUIR2C,semXIR_ite,ite_eq_right hz]
      have:=outs_le (I:=I) inp.length (dec6F DD) _ (wf_dec6F hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6F hD c π L (hpi hz) hq ht) (wf_dec6F hD) _ h1)
      rw [hpo,← e] at this
      have h3':=outs_dec6F hD inp.length
      simp only [Array.size_empty,Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'
def prover (d:XIR):Submission:={ assembled d with fuel:=extractorBudget }
noncomputable def claim:Declared:={ XB.declared6B with fuel:=extractorBudget }
theorem computes {d:XIR} (hd:Checked d) :
    Computes (prover d).ext (prover d).E (prover d).fuel:=by
  change Computes (extXU2C DD d) (extract d) extractorBudget
  intro c π L h1 h2 h3
  obtain ⟨o,ho,hl⟩:=halts X.descOk6_FDep hd c π L h1 h2 h3
  have hwf:=wf_extIRU2C (wf_dec6F X.descOk6_FDep) hd.wf
  refine ⟨o,ho,hl,?_⟩
  have hden:=den_of_run (by simp only [regs,XB.mem6B]; norm_num) hwf ho
  by_cases hS:isS π=true
  · rw [extract,ite_eq_left hS,ite_eq_left ⟨h1,h2,h3⟩,Eden,← hden]
  · rw [extract,ite_eq_right hS,← edenU2C_W _ _ c π L (lt_of_le_of_lt h1
      (by simp only [outCap]; norm_num)) (by simpa using hS),Eden,← hden]
theorem certify {d:XIR} (hd:Checked d) (hsize:sizeIR d≤722064)
    (hmerge : ∀ (hg:V.guard6=true) (vk:Digest),∃ (S:Scheme)
      (g:ProjectedSetup.Both→ProjectedTerminalBank.Plan S)
      (f:ProjectedContract.Decisions),ProjectedTerminalSnap.LastLayout S ∧
        Final.ProjectedMerge hg vk g f d) :
    CertificateR claim (prover d):=by
  refine ⟨⟨?_,?_,computes hd,?_⟩,?_⟩
  · intro vk
    by_cases hg:V.guard6=true
    · obtain ⟨S,g,f,hs,hm⟩:=hmerge hg vk
      have h:=Final.secured hg vk hs g f d hm
      rw [← Final.assembled_price d] at h
      exact h
    exact Final.secure_disabled d vk hg
  · intro vk
    have h:=assembled_complete d vk
    rw [← Final.assembled_delta d] at h
    exact h
  · refine ⟨?_,?_,show qVlvm≤2^16 by decide +kernel,fun _ => le_rfl,?_⟩
    · exact (Final.assembled_price d).le
    · exact (Final.assembled_delta d).le.trans zero_le
    · change (assembled d).ext.body.size≤progCap
      exact Final.size (d:=d) hsize
  refine ⟨?_,?_,le_rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
  · change (assembled d).ε≤XB.declared6B.ε
    rw [Final.assembled_price];simp only [XB.declared6B];norm_num
  · exact (Final.assembled_delta d).le.trans zero_le
end Lvm6.ProjectedWorker.Fuel
