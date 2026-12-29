import Subfield32NumT
import Lvm6FormatP17B
import Lvm6WhirSL
import Lvm6WhirOpen
import Lvm6VBOod
import Lvm6WhirFollow
import Lvm6WhirGW

-- Subfield32Ladder.lean
section
-- Shape B (`M = 22`, `43L-ZeroQ-MCHG-262523-By`, `εIB = 2023·2^-139 (`εIBU`)`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [23, 22, 22]`, `R = [7, 10, 14]`, `queries = [30, 21, 16]`, `Aends = [745553, 133114, 35000]`).



set_option autoImplicit false
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal
noncomputable def wGlueE2 (κ' ℓ' ko t h:ℕ) (w:WtE.Wt 0) (o:TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ',fun y ↦ w.2 y + o.lam * eqL o.z y + o.lam ^ 2 * eqL o.z' y +
    ∑ k:Fin t,o.lam ^ ((k:ℕ) + 3) * colL (ko + 1) (o.ps k) y)
theorem den_wGlueE2 (ko ℓ h κ' ℓ' h' kq t c:ℕ) (hκ:0 + ℓ' + κ'=ko + 1)
    (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64) (hc:0 < c)
    (hch:c * h≤128) (ht:t≤(kq + 1) * c) (w:WtE.Wt 0) (hw:w.1=ko + 1)
    (o:TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2 κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps:=by
  obtain ⟨κw,Φ⟩:=w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U=_
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.coe_comp,
    Function.comp_apply,LinearMap.sum_apply,smul_eq_mul]
  show _=denE (m:=0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * mleEval o.z' (keyE κ' ℓ' ko hκ U) +
    ∑ k:Fin t,o.lam ^ ((k:ℕ) + 3) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le,mleEval_eq_sum,mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE2,add_mul,Finset.sum_mul]
  ring_nf
theorem hglue_E2 {ko ℓ κ' ℓ' t h:ℕ} (hκ:0 + ℓ' + κ'=ko + 1) (w:WtE.Wt (0 + ℓ))
    (hw:wokE (ko + 1) ℓ w) (rs:List (Rnd E2)) (o:TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2 κ' ℓ' ko t h (wFolds WtE ℓ rs w) o):=by
  refine ⟨rfl,?_⟩
  have hn:ℓ' + κ'=ko + 1:=by omega
  rw [hn]
  have hΦ:MA (ko + 1) (wFolds (m:=0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z))) (MA_mul_const _ (MA_eqL o.z')))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))
noncomputable def midEOfWS (TF TO TQ b wd':ℕ) (pl:PLv) (i ko ℓ h κ' ℓ' h' kq t c A':ℕ) (z:Bool)
    (hκ:0 + ℓ' + κ'=ko + 1) (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64)
    (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c):MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L:=tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf:=TF
  TO:=TO
  TQ:=TQ
  ht:=h'
  wd:=wd'
  i:=i
  t₀:=1
  par:=parOfB b pl i
  A':=A'
  vals:=valsE z h ℓ (ko + 1) hh
  wGlue:=wGlueE2 κ' ℓ' ko t h
  word:=wordE z i (0 + ℓ) h
  WOK:=wokE (ko + 1) ℓ
/-- **A deployed level's hypotheses at thresholds** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem midOKS_EOfWS {TF TO TQ b:ℕ} (hTF:TF≤2 ^ 64) (hTO:TO≤2 ^ 64) (hTQ:TQ≤2 ^ 64) (wd':ℕ)
    {pl:PLv} (i ko ℓ h κ' ℓ' h' kq t c A':ℕ) (z:Bool) (hκ:0 + ℓ' + κ'=ko + 1)
    (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64) (hc:0 < c)
    (hch:c * h≤128) (ht:t≤(kq + 1) * c) (hpl:levelCheckB pl i b=true)
    (hadm:Params17BS.admitsT b TF=true)
    (hN:roundN (lvOf pl i).1 (lvOf pl i).2.1=2 ^ h)
    (hD:roundD (lvOf pl i).1 (lvOf pl i).2.2.1=2 ^ (ko + 1) - 1 + ℓ) (hk:(lvOf pl i).2.2.1=ℓ)
    (hgap:2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood:Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO=true)
    (hq:2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    MidOKS Params17BS.εIB_enn (midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ'):=by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=levelRounds_okOfB (F:=E2) card_E2 hpl hadm
  rw [hN,hD,hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA:aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ=(lvOf pl i).2.2.2.1:=h6
  have heQ:=eQry2T_tailE2_le (hκ:=hκ) (hko:=hko) (hℓ:=hℓ) (hℓ':=hℓ') (hh:=hh)
    (hh':=hh') (hc:=hc) (hch:=hch) (ht:=ht) TQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO:=eOod2T_tailE2_le (hκ:=hκ) (hko:=hko) (hℓ:=hℓ) (hℓ':=hℓ') (hh:=hh)
    (hh':=hh') (hc:=hc) (hch:=hch) (ht:=ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  exact {
    hTf:=hTF
    hTO:=hTO
    hTQ:=hTQ
    hpar:=h1
    he:=h2
    heT:=h3
    hchain:=h4
    ha:=h5
    hstab:=fun cs c hl ↦ wordE_append z i (0 + ℓ) h cs c hl
    hread:=fun rs h₀ _ ps rows hans hi ↦ hread_valsE z i h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap:=hgap
    heO:=heO.trans_lt Params17BS.εIB_lt_one
    heOT:=heO
    heQ:=by dsimp only [midEOfWS]; rw [hA]; exact heQ.trans_lt Params17BS.εIB_lt_one
    heQT:=by dsimp only [midEOfWS]; rw [hA]; exact heQ
    hi':=rfl
    hdom':=rfl
    hd':=rfl
    hWH:=fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue:=fun w hw rs o ↦ hglue_E2 hκ w hw rs o
    den_wGlue:=fun w hw rs o ↦ den_wGlueE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }
noncomputable def finEOfIS (TF TQ b:ℕ) (pl:PLv) (i κ ℓ h kq t c:ℕ) (hκ:κ < 64) (hℓ:1≤ℓ)
    (hℓ':ℓ≤64) (hh:h≤64) (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv:=finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf:=TF
  Tq:=TQ
  i:=i
  t₀:=1
  par:=parOfB b pl i
  fv:=fvE false h ℓ hh
  chk:=chkDirect κ
  word:=wordE false i (0 + ℓ) h
  WOK:=wokE κ ℓ
/-- **The final level's hypotheses at thresholds** (`εIB = 2023·2^-139 (`εIBU`)`). -/
theorem finOKS_EOfIS {TF TQ b:ℕ} (hTF:TF≤2 ^ 64) (hTQ:TQ≤2 ^ 64) {pl:PLv} {i:ℕ}
    (hpl:levelCheckB pl i b=true) (hadm:Params17BS.admitsT b TF=true) (κ ℓ h kq t c:ℕ)
    (hκ:κ < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64)
    (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c)
    (hN:roundN (lvOf pl i).1 (lvOf pl i).2.1=2 ^ h)
    (hD:roundD (lvOf pl i).1 (lvOf pl i).2.2.1=2 ^ κ - 1 + ℓ) (hk:(lvOf pl i).2.2.1=ℓ)
    (hq:2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ):=by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=levelRounds_okOfB (F:=E2) card_E2 hpl hadm
  rw [hN,hD,hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA:aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ=(lvOf pl i).2.2.2.1:=h6
  have heF:=eFinT_finE2_le (hκ:=hκ) (hℓ:=hℓ) (hℓ':=hℓ') (hh:=hh) (hc:=hc) (hch:=hch)
    (ht:=ht) TQ (lvOf pl i).2.2.2.1 hq
  exact {
    hTf:=hTF
    hTq:=hTQ
    hpar:=h1
    he:=h2
    heT:=h3
    hchain:=h4
    ha:=h5
    hread:=fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk:=fun w σ hw rs s ↦ hchk_direct (le_of_lt hκ) w hw σ rs s
    heF:=by dsimp only [finEOfIS]; rw [hA]; exact heF.trans_lt Params17BS.εIB_lt_one
    heFT:=by dsimp only [finEOfIS]; rw [hA]; exact heF }
theorem hcom_valsE (z:Bool) (i h ℓ κ:ℕ) (hh:h≤64) {t:ℕ} (rs:List (Rnd E2))
    (cs:List (ℕ × ℕ × Word)) (wd0:ℕ) (Wc:Word) (hc0:cs[i]? = some (h,wd0,Wc))
    (hi:List E2) (ps:Fin t→Fin (2 ^ h)) (rows:List (List K)) (r:Fin t)
    (heq:rows.getD r.val []=Wc (ps r).val) :
    valsE z h ℓ κ hh rs hi ps rows r =
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r) - (highF κ ℓ hi).eval (domE h hh (ps r)):=by
  rw [valsE,foldsQ_eq_foldRowE]
  congr 2
  funext v
  simp only [wordE,hc0,rowAt,heq,Nat.mod_eq_of_lt (ps r).isLt]
theorem hcom_fvE (z:Bool) (i h ℓ:ℕ) (hh:h≤64) {t:ℕ} (rs:List (Rnd E2))
    (cs:List (ℕ × ℕ × Word)) (wd0:ℕ) (Wc:Word) (hc0:cs[i]? = some (h,wd0,Wc))
    (ps:Fin t→Fin (2 ^ h)) (rows:List (List K)) (r:Fin t)
    (heq:rows.getD r.val []=Wc (ps r).val) :
    fvE z h ℓ hh rs ps rows r=foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r):=by
  rw [fvE,foldsQ_eq_foldRowE]
  congr 1
  funext v
  simp only [wordE,hc0,rowAt,heq,Nat.mod_eq_of_lt (ps r).isLt]
/-- **MCHG-Merkle adaptive hypotheses for a deployed mid level** (`εIB = 2023·2^-139 (`εIBU`)`; the family's `hX`/`hM1`/`hM2` at the deployed tree). -/
theorem midOKSMchg_EOfWS {TF TO TQ b:ℕ} (hTF:TF≤2 ^ 64) (hTO:TO≤2 ^ 64) (hTQ:TQ≤2 ^ 64) (wd':ℕ)
    {pl:PLv} (i ko ℓ h κ' ℓ' h' kq t c A':ℕ) (z:Bool) (hκ:0 + ℓ' + κ'=ko + 1)
    (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64) (hc:0 < c)
    (hch:c * h≤128) (ht:t≤(kq + 1) * c) (hc_eq:Params17BS.mchgDrawC i=c)
    (hpl:levelCheckB pl i b=true) (hadm:Params17BS.admitsT b TF=true)
    (hN:roundN (lvOf pl i).1 (lvOf pl i).2.1=2 ^ h)
    (hD:roundD (lvOf pl i).1 (lvOf pl i).2.2.1=2 ^ (ko + 1) - 1 + ℓ) (hk:(lvOf pl i).2.2.1=ℓ)
    (hgap:2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood:Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO=true)
    (hq:2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      (t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t)
    (hA2:2≤(lvOf pl i).2.2.2.1)
    (hi3:i < 3) (hhT:h=treeH i) (hAT:(lvOf pl i).2.2.2.1=treeA i) (hTQi:TQ=Params17BS.mchgQT.getD i 0)
    (htW:t=treeW i) (hjl:jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')=Params17BS.nextList i) :
    MidOKSMchg Params17BS.εIB_enn (midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ'):=by
  subst hc_eq
  obtain ⟨_,_,_,_,_,h6⟩:=levelRounds_okOfB (F:=E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase:=midOKS_EOfWS hTF hTO hTQ wd' i ko ℓ h κ' ℓ' h' kq t (Params17BS.mchgDrawC i) A' z
    hκ hko hℓ hℓ' hh hh' hc hch ht hpl hadm hN hD hk hgap hood hq
  subst hhT htW hTQi
  obtain ⟨hX,hM1,hM2⟩:=hyps_deployed hi3
    (midEOfWS TF TO _ b wd' pl i ko ℓ _ κ' ℓ' h' kq _ _ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L rfl
  exact {
    base:=hbase
    hc:=hc
    hch:=hch
    ht:=ht
    hpos_eq:=rfl
    hA:=by dsimp only [midEOfWS]; rw [h6]; exact hA2
    hX:=by
      dsimp only [midEOfWS]; rw [h6,hAT]
      intro x y; have hxy:=hX x y; rw [← hjl] at hxy; exact hxy
    hM1:=by dsimp only [midEOfWS]; rw [h6,hAT]; exact hM1
    hM2:=hM2
    hcom:=fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE z i (treeH i) ℓ (ko + 1) hh rs cs wd0 Wc hc0 hi ps rows r heq }
/-- **MCHG-Merkle adaptive hypotheses for the deployed final level** (`εIB = 2023·2^-139 (`εIBU`)`; the family's `hX`/`hM1` at the deployed tree). -/
theorem finOKSMchg_EOfIS {TF TQ b:ℕ} (hTF:TF≤2 ^ 64) (hTQ:TQ≤2 ^ 64) {pl:PLv} {i:ℕ}
    (hpl:levelCheckB pl i b=true) (hadm:Params17BS.admitsT b TF=true) (κ ℓ h kq t c:ℕ)
    (hκ:κ < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64)
    (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c) (hc_eq:Params17BS.mchgDrawC i=c)
    (hN:roundN (lvOf pl i).1 (lvOf pl i).2.1=2 ^ h)
    (hD:roundD (lvOf pl i).1 (lvOf pl i).2.2.1=2 ^ κ - 1 + ℓ) (hk:(lvOf pl i).2.2.1=ℓ)
    (hq:2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t)
    (hA2:2≤(lvOf pl i).2.2.2.1)
    (hi3:i < 3) (hhT:h=treeH i) (hAT:(lvOf pl i).2.2.2.1=treeA i) (hTQi:TQ=Params17BS.mchgQT.getD i 0)
    (htW:t=treeW i) :
    FinOKSMchg Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ):=by
  subst hc_eq
  obtain ⟨_,_,_,_,_,h6⟩:=levelRounds_okOfB (F:=E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase:=finOKS_EOfIS hTF hTQ hpl hadm κ ℓ h kq t (Params17BS.mchgDrawC i) hκ hℓ hℓ' hh hc hch ht hN hD hk hq
  exact {
    base:=hbase
    hc:=hc
    hch:=hch
    ht:=ht
    hpos_eq:=rfl
    hA:=by dsimp only [finEOfIS]; rw [h6]; exact hA2
    hX:=by
      dsimp only [finEOfIS]; rw [h6,hAT]
      subst hhT htW; rw [hTQi]
      exact (hyps_deployed_fin hi3 (finEOfIS TF TQ b pl i κ ℓ _ kq _ _ hκ hℓ hℓ' hh hc hch ht).Fv rfl).1
    hM1:=by
      dsimp only [finEOfIS]; rw [h6,hAT]
      subst hhT htW
      exact (hyps_deployed_fin hi3 (finEOfIS TF TQ b pl i κ ℓ _ kq _ _ hκ hℓ hℓ' hh hc hch ht).Fv rfl).2
    hcom:=fun rs cs wd0 Wc _ hc0 ps rows r _ heq ↦
      hcom_fvE false i h ℓ hh rs cs wd0 Wc hc0 ps rows r heq
    hchk_ret:=fun w σ rs s ↦ ⟨_,rfl⟩
    hchk_ok:=fun w σ hw rs s hret ↦ by
      simp only [finEOfIS,Lvm6.Subfield32.Deployed.chkDirect,VerifierProgram.ret.injEq,decide_eq_true_eq] at hret
      dsimp only [finEOfIS,Lvm6.Subfield32.Deployed.finE2]
      rwa [Lvm6.Subfield32.Deployed.den_fpolyE hκ.le (wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        (by rw [Lvm6.Subfield32.Deployed.wFolds_fst]; exact hw.1) s] }
end Lvm6.Subfield32.Deployed
namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS
noncomputable def finB:Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 :=
  Lvm6.Subfield32.Deployed.finEOfIS 5694238778856570 96920246394096 3200 Lvm6.Params17BS.levels 2 8 4 22 3 16 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def midB1:Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 (2 ^ 22) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5701365485713713 (2 ^ 64) 1567002504826 3196 32 Lvm6.Params17BS.levels
    1 11 4 22 8 4 22 4 21 5 (35000 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def midB0L:Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 (2 ^ 22) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS 5706722233742883 (2 ^ 64) 1835111359556 3193 32 Lvm6.Params17BS.levels
    0 15 6 23 12 4 22 5 30 5 (133114 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def ladB:Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))
theorem ladB_params:foldT=[5706722233742883,5701365485713713,5694238778856570] ∧
    queryT=[1835111359556,1567002504826,96920246394096]∧oodT=[2 ^ 64,2 ^ 64,2 ^ 64] ∧
    foldNeed=[3193,3196,3200]∧queries=[30,21,16] ∧
    (List.range 3).map (fun i ↦ (Lvm6.Whir.lvOf levels i).2.2.2.1)=[745553,133114,35000] ∧
    P17B.levels.map (fun l => (l.ht,l.fold))=[(23,6),(22,4),(22,4)]:=by
  decide +kernel
/-- **The slack ladder's hypotheses** at `εIB = 2023·2^-139 (`εIBU`)`, from level 0's start agreement `2,111,257 − 6`. -/
theorem ladB_ok:Lvm6.Whir.LadOKS Lvm6.Params17BS.εIB_enn ladB (745553 - 6):=by
  have hc:=Lvm6.Whir.slackChecks
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true] at hc
  obtain ⟨hc0,ha0⟩:=hc 0 (by norm_num)
  obtain ⟨hc1,ha1⟩:=hc 1 (by norm_num)
  obtain ⟨hc2,ha2⟩:=hc 2 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 0 15 6 23 12 4 22 5 30 5 (133114 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by norm_num) (by norm_num) (by norm_num) 32 1 11 4 22 8 4 22 4 21 5 (35000 - 4) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 8 4 22 3 16 5 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **Level 0's MCHG-Merkle hypotheses** (`midB0L`, `εIB = 2023·2^-139`), at start agreement `745553 − 6` and the
level-1 interface the leader's level 1 has (index `1`, `domE 22`, degree `2^12 − 1 + 4`, `wokE 12 4`). This is the
`.mid` case of `LadOKPQ` at level 0 for an H-PQ2 level 1 with those values (H-PQ2 keeps level 0). -/
theorem midB0L_ok_mchg:Lvm6.Whir.MidOKSMchg Lvm6.Params17BS.εIB_enn midB0L (745553 - 6) 1
    (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (2 ^ 12 - 1 + 4) (wokE 12 4):=by
  have hc:=Lvm6.Whir.slackChecks
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true] at hc
  obtain ⟨hc0,ha0⟩:=hc 0 (by norm_num)
  exact midOKSMchg_EOfWS (by norm_num) (by norm_num) (by norm_num) 32
      0 15 6 23 12 4 22 5 30 5 (133114 - 4) true _ _ _ _ _ _ _ _ _ rfl hc0 ha0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **The retired leader's MCHG-Merkle ladder hypotheses for `ladB`** (`εIB = 2023·2^-139`). H-PQ2 retires
`ladB`'s last level `finB`: at H-PQ2's tree-2 ledger (`treeA 2 = 512`, `treeW 2 = 9`, `mchgQT[2] = 2^53`, new tree-2
label widths) the leader's `finB` case fails by construction (its query group is `queryT[2]`, `16` openings), so
this is now a named `Prop`, not a theorem. Only the retired leader chain (`openASpecDB`, `openGoodA_B` and their
consumers) takes it; the H-PQ2 chain (`whirPQ`) does not. -/
def LadBOkMchg:Prop:=Lvm6.Whir.LadOKSMchg Lvm6.Params17BS.εIB_enn ladB 23 (745553 - 6)
end Lvm6.Subfield32.Deployed
end

-- Subfield32Opening.lean
section
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal
def padDB (y:List E2):List E2:=List.ofFn fun i:Fin 22 ↦ y.getD i 0
noncomputable def plainW₀B (cl:(List E2→E2) × E2):WtE.Wt (0 + 6) :=
  (16,fun y ↦ cl.1 ((padDB y).drop 6 ++ (padDB y).take 6))
noncomputable def w₀B (cl:StackClaim6):WtE.Wt (0 + 6) :=
  plainW₀B cl
noncomputable def whirPB (cl:(List E2→E2) × E2):VerifierProgram Bool :=
  ladPS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2
theorem ladB_word:Lvm6.Subfield32.Deployed.ladB.word=wordE true 0 (0 + 6) 23:=rfl
theorem ladB_ok':LadOKS Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB (745553 - 6):=Lvm6.Subfield32.Deployed.ladB_ok
noncomputable def plainDecDB (U:Tup E2 (0 + 6)):Stack:=fun x ↦
  (lowMsgF 16 (U fun i ↦ x.testBit (16 + i)) fun i ↦ x.testBit i).re
noncomputable def decDB (U:Tup E2 (0 + 6)):Stack :=
  plainDecDB U
def ballDB (h:List Ev):Set Stack :=
  {q | q∈ballS Lvm6.Subfield32.Deployed.ladB decDB (745553 - 6) h}
theorem eqPt_rotB (b p:List E2) (hb:b.length=22) (hp:p.length=22) :
    eqPt b (p.drop 6 ++ p.take 6)=eqPt (b.drop 16 ++ b.take 16) p:=by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 16 b]
  conv_rhs => rw [← List.take_append_drop 6 p]
  rw [List.zipWith_append (by simp [hb,hp]),List.zipWith_append (by simp [hb,hp]),
    List.prod_append,List.prod_append,mul_comm]
theorem padDB_eq_padN (y:List E2):padDB y=padN 22 y:=rfl
theorem MA_plainW₀B (cl:StackClaim6) (hcl:cl.Multiaffine 22):MA 22 (plainW₀B cl).2:=by
  have hfun:(plainW₀B cl).2=fun y ↦ ∑ x:Fin (2 ^ 22),cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16) (padN 22 y):=by
    funext y
    show cl.1 ((padDB y).drop 6 ++ (padDB y).take 6)=_
    have hl:((padDB y).drop 6 ++ (padDB y).take 6).length=22:=by simp [padDB]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rotB _ _ (by simp [boolPt]) (by simp [padDB]),padDB_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen:((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16).length=22:=by simp [boolPt]
  have:=MA_eqPt_padN ((boolPt 22 x).drop 16 ++ (boolPt 22 x).take 16)
  rwa [hlen] at this
theorem MA_w₀B (cl:StackClaim6) (hcl:cl.Multiaffine 22):MA 22 (w₀B cl).2 :=
  MA_plainW₀B cl hcl
noncomputable def idxDB:(Fin (0 + 6)→Bool) × (Fin 16→Bool) ≃ Fin (2 ^ 22) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 22)
theorem testBit_idxDB (p:(Fin (0 + 6)→Bool) × (Fin 16→Bool)) (i:Fin 22) :
    (idxDB p:ℕ).testBit i=Fin.append p.2 p.1 i:=by
  rw [← bitsEquiv_symm_apply]
  simp only [idxDB,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.arrowCongr_apply,
    Equiv.refl_apply,Function.comp_apply,Equiv.prodComm_apply,Prod.swap]
  obtain ⟨u,c⟩:=p
  refine Fin.addCases (m:=16) (n:=6) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)
theorem boolPt_idxDB (p:(Fin (0 + 6)→Bool) × (Fin 16→Bool)) :
    boolPt 22 (idxDB p)=bl p.2 ++ bl p.1:=by
  rw [Lvm6.Whir.boolPt_eq,bl,bl,← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxDB]
  refine Fin.addCases (m:=16) (n:=6) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left,Fin.append_right]
theorem plainDecDB_idxDB (U:Tup E2 (0 + 6)) (p:(Fin (0 + 6)→Bool) × (Fin 16→Bool)) :
    plainDecDB U (idxDB p)=(lowMsgF 16 (U p.1) p.2).re:=by
  have e1:(fun i:Fin (0 + 6) ↦ (idxDB p:ℕ).testBit (16 + i))=p.1:=by
    funext i
    have:=testBit_idxDB p (Fin.natAdd 16 i)
    rwa [Fin.val_natAdd,Fin.append_right] at this
  have e2:(fun i:Fin 16 ↦ (idxDB p:ℕ).testBit i)=p.2:=by
    funext i
    have:=testBit_idxDB p (Fin.castAdd 6 i)
    rwa [Fin.val_castAdd,Fin.append_left] at this
  show (lowMsgF 16 (U fun i ↦ (idxDB p:ℕ).testBit (16 + i)) fun i ↦ (idxDB p:ℕ).testBit i).re=_
  rw [e1,e2]
theorem den_plainW₀B (cl:StackClaim6) (U:Tup E2 (0 + 6)) :
    WtE.den (plainW₀B cl) U = ∑ u:Fin (0 + 6)→Bool,∑ c:Fin 16→Bool,
      cl.1 ((bl u ++ bl c).drop 6 ++ (bl u ++ bl c).take 6) * lowMsgF 16 (U u) c:=by
  show denE (m:=0 + 6) 16 (plainW₀B cl).2 U=_
  simp only [denE,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp:padDB (bl u ++ bl c)=bl u ++ bl c :=
    List.ext_getElem (by simp [padDB,bl]) fun i h1 h2 ↦ by
      simp only [padDB,List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [plainW₀B,hp]
theorem wordE_im22B (cs:List (ℕ × ℕ × Word)) (u:Fin (0 + 6)→Bool) (p:Fin (2 ^ 23)) :
    (wordE true 0 (0 + 6) 23 cs u p).im=0:=by
  unfold wordE
  split
  · simp [laneVal,QuadraticAlgebra.algebraMap_im]
  · rfl
theorem lane_lifts22B (cs:List (ℕ × ℕ × Word)) (U:Tup E2 (0 + 6))
    (hU:DegLE (2 ^ 16 - 1 + 6) U)
    (hag:745553 - 6≤(agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (u:Fin (0 + 6)→Bool):U u∈Polynomial.lifts (algebraMap K E2):=by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p:Fin (2 ^ 23) ↦ Lvm6.Subfield32.point p) (fun p q hpq ↦ ?_)
    (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp:(p:ℕ) < 2 ^ 64:=lt_of_lt_of_le p.isLt (by norm_num)
    have hq:(q:ℕ) < 2 ^ 64:=lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have:=hx u
    rw [show domE 23 (by norm_num) x=algebraMap K E2 (Lvm6.Subfield32.point x) from rfl] at this
    rw [this,wordE_im22B]
theorem algebraMap_re_lowMsgF22B (cs:List (ℕ × ℕ × Word)) (U:Tup E2 (0 + 6))
    (hU:DegLE (2 ^ 16 - 1 + 6) U)
    (hag:745553 - 6≤(agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (u:Fin (0 + 6)→Bool) (c:Fin 16→Bool) :
    algebraMap K E2 (lowMsgF 16 (U u) c).re=lowMsgF 16 (U u) c:=by
  obtain ⟨Q,hQ⟩:=Polynomial.mem_lifts _ |>.mp (lane_lifts22B cs U hU hag u)
  rw [← hQ,lowMsgF_map (by norm_num)]
  rfl
theorem plainHoldDB (cl:StackClaim6) (cs:List (ℕ × ℕ × Word)) (U:Tup E2 (0 + 6))
    (hU:DegLE (2 ^ 16 - 1 + 6) U)
    (hag:745553 - 6≤(agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (hW:WtE.den (plainW₀B cl) U=cl.2):cl.Holds 22 (plainDecDB U):=by
  unfold StackClaim6.Holds
  rw [← hW,den_plainW₀B,← idxDB.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen:(bl u).length=6:=by simp [bl]
  rw [boolPt_idxDB,plainDecDB_idxDB,algebraMap_re_lowMsgF22B cs U hU hag u c,
    List.drop_left' hlen,List.take_left' hlen]
theorem hholdDB (cl:StackClaim6) (cs:List (ℕ × ℕ × Word)) (U:Tup E2 (0 + 6))
    (hU:DegLE (2 ^ 16 - 1 + 6) U)
    (hag:745553 - 6≤(agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card)
    (hW:WtE.den (w₀B cl) U=cl.2):cl.Holds 22 (decDB U) :=
  plainHoldDB cl cs U hU hag hW
/-- **The final shape's opening in S's `stackedSpec` form** (`I.ball := ballDB`, `εIB = 2047·2^-139`). -/
theorem openSpecDB (cl:StackClaim6) (hma:MA 22 (w₀B cl).2) :
    Nonempty (Spec (whirPB cl)
      (fun h ↦ (commits h).length=1∧Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b=false) Lvm6.Params17BS.εIB_enn 0 0) :=
  openSpecLS (I:=chalE2T) Lvm6.Subfield32.Deployed.ladB (745553 - 6) ladB_ok' decDB (fun q ↦ cl.Holds 22 q) (w₀B cl) cl.2 ⟨rfl,hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW
/-- **Adaptive MCHG-Merkle opening spec** for `whirPB cl`, from the retired leader's `LadBOkMchg` (`εIB = 2023·2^-139` at the base row; member `θ` adds `mchgX θ`). -/
theorem openASpecDB (hL:LadBOkMchg) (cl:StackClaim6) (hma:MA 22 (w₀B cl).2) :
    Nonempty (ASpecFam (whirPB cl)
      (fun h ↦ (commits h).length=1∧(∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc)) ∧
        Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b=false) Lvm6.Params17BS.εIB_enn) :=
  openASpecLS Lvm6.Subfield32.Deployed.ladB 23 (745553 - 6) hL decDB (fun q ↦ cl.Holds 22 q) (w₀B cl) cl.2
    ⟨rfl,hma⟩ fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW
theorem ballDB_append {h:List Ev} (hc:commits h≠[]) (l:List Ev) :
    ballDB (h ++ l)=ballDB h:=by
  have hw:wordE true 0 (0 + 6) 23 (commits (h ++ l))=wordE true 0 (0 + 6) 23 (commits h):=by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ballS Lvm6.Subfield32.Deployed.ladB decDB _ (h ++ l)=ballS Lvm6.Subfield32.Deployed.ladB decDB _ h
  unfold ballS
  simp only [ladB_word,hw]
def candsDB (h:List Ev):Set Stack :=
  {q | q∈ballDB h∧(claim0B h).Holds 22 q∧(claim1B h).Holds 22 q}
def pinnedDB (h:List Ev):Prop:=HasOodB h∧(candsDB h).Subsingleton
theorem candsDB_append {h:List Ev} (hp:HasOodB h) (l:List Ev):candsDB (h ++ l)=candsDB h:=by
  unfold candsDB
  rw [ballDB_append hp.1,claim0B_append hp,claim1B_append hp]
theorem ballDB_eq (h:List Ev):ballDB h=decDB '' ↑(tupleList (domE 23 (by norm_num))
    (wordE true 0 (0 + 6) 23 (commits h)) (745553 - 6) (2 ^ 16 - 1 + 6)):=by
  show decDB '' {U:Tup E2 (0 + 6) | DegLE (2 ^ 16 - 1 + 6) U ∧
    745553 - 6≤(agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 (commits h))).card}=_
  congr 1
  ext U
  simp only [Set.mem_setOf_eq,Finset.mem_coe,mem_tupleList]
theorem ballDB_card (h:List Ev):(ballDB h).Finite∧(ballDB h).ncard≤944:=by
  rw [ballDB_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _),(Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel
noncomputable def IDB:OpeningIface where
  cands:=candsDB
  pinned:=pinnedDB
  pinned_append h l hp:=⟨hp.1.append l,by rw [candsDB_append hp.1]; exact hp.2⟩
  pinned_sub _ hp:=hp.2
  ball:=ballDB
  L₀:=944
  ball_card h _:=ballDB_card h
  ball_append h l hp:=ballDB_append hp.1.1 l
  cands_append h l hp:=candsDB_append hp.1 l
  cands_sub _ _ hq:=hq.1
end Lvm6.Subfield32.Deployed
end

-- Subfield32Good.lean
section
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Lvm6.Subfield32.Whir
open scoped ENNReal
def GWB (cl:StackClaim6) (h:List Ev):Prop :=
  ∃ N₀,(commits (h.take N₀)).length=1∧(whirPB cl).after (h.drop N₀)=some (.ret true) ∧
    OpenSemS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2 (745553 - 6) (commits h) (h.drop N₀)
/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εIB = 2047·2^-139`. -/
theorem openGood_B (cl:StackClaim6):Nonempty (Spec (whirPB cl) (fun h ↦ (commits h).length=1)
    (fun b h ↦ b=true→GWB cl h) Lvm6.Params17BS.εIB_enn 0 0):=by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b,((commits h₀).length=Lvm6.Subfield32.Deployed.ladB.i + 1∧h₀.length=N) →
      (whirPB cl).Reach h₀ l→(whirPB cl).after l=some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N)=some (.ret b)∧(commits ((h₀ ++ l).take N)).length=1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha,?_⟩
      have hi:Lvm6.Subfield32.Deployed.ladB.i + 1=1:=rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecUS (I:=chalE2T) Lvm6.Subfield32.Deployed.ladB (745553 - 6) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N)=some (.ret b) ∧
      (commits (h.take N)).length=1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N,hp.2.2,hb ▸ hp.2.1,hp.1 hb⟩) le_rfl le_rfl le_rfl
/-- **Adaptive MCHG-Merkle unconditional opening spec**: from one height-26 commitment, `whirPB cl` accepts
only on histories with `GWB cl`, at `εIB = 2023·2^-139` (member `θ` of the family: `εIB + mchgX θ`). -/
theorem openGoodA_B (hL:LadBOkMchg) (cl:StackClaim6):Nonempty (ASpecFam (whirPB cl)
    (fun h ↦ (commits h).length=1 ∧ ∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc))
    (fun b h ↦ b=true→GWB cl h) Lvm6.Params17BS.εIB_enn):=by
  refine ⟨ASpecFam.atLen fun N ↦ ?_⟩
  have hR : ∀ θ h₀ σs₀ l σs b,
      ((commits h₀).length=Lvm6.Subfield32.Deployed.ladB.i + 1 ∧
        (∃ wd0 Wc,(commits h₀)[Lvm6.Subfield32.Deployed.ladB.i]? = some (23,wd0,Wc))∧h₀.length=N) →
      AReachθ θ (whirPB cl) h₀ σs₀ l σs→(whirPB cl).after l=some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N)=some (.ret b)∧(commits ((h₀ ++ l).take N)).length=1 :=
    fun _ h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha,?_⟩
      have hi:Lvm6.Subfield32.Deployed.ladB.i + 1=1:=rfl
      rw [← hp.2.2]; simpa [hi] using hp.1
  exact (((ladASpecUS Lvm6.Subfield32.Deployed.ladB 23 (745553 - 6) hL (w₀B cl) cl.2 N).mono
    (fun _ hp ↦ ⟨hp.1.1,hp.1.2,hp.2⟩) (fun _ _ hp ↦ hp) le_rfl).traceAnd
    (fun b h ↦ (whirPB cl).after (h.drop N)=some (.ret b)∧(commits (h.take N)).length=1)
    (fun θ h₀ σs₀ l σs b hp hr ha ↦ hR θ h₀ σs₀ l σs b ⟨hp.1.1,hp.1.2,hp.2⟩ hr ha)).mono
    (fun _ hp ↦ hp) (fun b h hp hb ↦ ⟨N,hp.2.2,hb ▸ hp.2.1,hp.1 hb⟩) le_rfl
theorem follows_grpT (T k:ℕ):Follows (chalE2T.grpT T k) (.rd :: List.replicate (k + 1) .smp):=by
  refine ⟨rfl,fun _ ↦ ⟨rfl,fun c ↦ ?_⟩⟩
  show Follows (if powOKT T c then _ else _) _
  split
  · simpa using follows_drawN (f:=fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o:=[]) (fun _ ↦ rfl) k
  · trivial
theorem follows_roundPT (T:ℕ):Follows (roundPT chalE2T T) roundOps:=by
  unfold roundPT roundOps
  rw [show List.replicate 4 Op.rd ++ (Op.rd :: List.replicate 2 Op.smp) =
    [Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ((Op.rd :: List.replicate (1 + 1) Op.smp) ++
      [])))) by rfl]
  exact Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
    Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
      Follows.bind' (follows_grpT T 1) fun _ ↦ rfl
theorem follows_roundsPT (T:ℕ) : ∀ j,Follows (roundsPT chalE2T T j) ((List.replicate j roundOps).flatten)
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ,List.flatten_cons,← List.append_nil (List.flatten _)]
    exact Follows.bind' (follows_roundPT T) fun _ ↦ Follows.bind' (follows_roundsPT T j) fun _ ↦ rfl
def tailOps2 (nh ht wd ko kq i:ℕ):List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])) ++ ([.rd] ++ ([] ++ []))))))))
theorem follows_tailP2 {n n' m':ℕ} (L:TailIface E2 n n' m') (ht wd i TO TQ:ℕ) (vals) :
    Follows (tailP2 L chalE2T ht wd i TO TQ vals) (tailOps2 L.nh ht wd L.ko L.kq i):=by
  unfold tailP2 tailOps2
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl,rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
        Follows.bind' (Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ rfl) fun _ ↦
          Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)) fun _ ↦ rfl
theorem follows_ladPS_mid {n ℓ n' ℓ':ℕ} (M:MidLvS E2 WtE n ℓ n' ℓ') (rest:LadS E2 WtE n' ℓ')
    (os:List Op) (hrest : ∀ w σ,Follows (ladPS WtE chalE2T rest w σ) os) (w:WtE.Wt (0 + ℓ))
    (σ:E2):Follows (ladPS WtE chalE2T (.mid M rest) w σ) ((List.replicate ℓ roundOps).flatten ++
      (tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i ++ os)) :=
  Follows.bind' (follows_roundsPT M.Tf ℓ) fun _ ↦ Follows.bind' (follows_tailP2 _ _ _ _ _ _ _)
    fun _ ↦ hrest _ _
theorem follows_ladPS_finEIS (TF TQ b:ℕ) (pl:PLv) (i κ ℓ h kq t c:ℕ) (hκ:κ < 64) (hℓ:1≤ℓ)
    (hℓ':ℓ≤64) (hh:h≤64) (hc:0 < c) (hch:c * h≤128) (ht:t≤(kq + 1) * c)
    (w:WtE.Wt (0 + ℓ)) (σ:E2) :
    Follows (ladPS WtE chalE2T (.fin (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ []))))) :=
  Follows.bind' (follows_roundsPT TF ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (o₁:=[Op.smp]) (show Follows chalE2.sep [Op.smp] from ⟨rfl,fun _ ↦ rfl⟩) fun _ ↦
    Follows.bind' (follows_grpT TQ kq) fun _ ↦ Follows.bind' (o₁:=[Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl,fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ (rfl:Follows (chkDirect _ _ _ _) []))
        (fun _ ↦ (trivial:Follows (VerifierProgram.fail:VerifierProgram Bool) _))
theorem follows_ladPS_finB (w:WtE.Wt (0 + 4)) (σ:E2) :
    Follows (ladPS WtE chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate (2 ^ 8 + 4) .rd ++ ([.smp] ++ ((.rd :: List.replicate (3 + 1) .smp) ++ ([.opn 2] ++ []))))) :=
  follows_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ
def opsDB:List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 22 32 15 5 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps2 4 22 32 11 4 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (3 + 1) .smp) ++ ([.opn 2] ++ []))))))))
theorem whirPB_follows_opsDB (cl:(List E2→E2) × E2):Follows (whirPB cl) opsDB :=
  follows_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ _ (fun _ _ ↦ follows_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ _ (fun _ _ ↦
    follows_ladPS_finB _ _) _ _) _ _
def OpsDBEq:Prop:=opsOf (levsB P17B) (openPartB P17B)=opsDB
theorem whirPB_follows (hO:OpsDBEq) (cl:(List E2→E2) × E2) :
    Follows (whirPB cl) (opsOf (levsB P17B) (openPartB P17B)):=by
  rw [hO]
  exact whirPB_follows_opsDB cl
end Lvm6.Subfield32.Deployed
end
