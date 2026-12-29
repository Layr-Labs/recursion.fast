import ProjectedLegacyDrift
import ProjectedDispatch
import CombinedBudget
import ProjectedCumulativeKS

-- ProjectedLegacyEnd.lean
section
namespace Lvm6.ProjectedWorker
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open ProjectedTranscript
open scoped NNReal Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
variable {S:Scheme} {R:Digest→Wit→Prop}
theorem legacy_verify (S:Scheme) (c:Digest) (π:Proof) :
    VBip S (fun _ => .tag228) c π=S.V c π:=by
  unfold VBip Scheme.V
  cases S.hdr π with
  | none => rfl
  | some p =>
    obtain ⟨x,b⟩:=p
    simp only [runWBip_tag228]
theorem legacy_end (modeX:S.Stmt→BipMode) (K:KCert S R)
    {L:Log} {c:Digest} {π:Proof}
    (hTag0 : ∀ x,ValidStmt S x→modeX x = .tag228→CommitsTagOK0 S (S.P x))
    (hmode : ∀ x body,S.hdr π=some (x,body)→modeX x = .tag228)
    (hp:ProjectedShort.live L) (hp17 : ¬ BadP17 L)
    (hs:ordinary modeX K L < 1)
    (hacc:(S.V c π).runLog L=some true) :
    ∃ (x:S.Stmt) (h:List Ev),
      S.preOk c x=true ∧
      ExBip S (fun _ => .tag228) (fun _ x h => (x,h)) c π L=some (x,h) ∧
      (S.P x).Reachable h∧(S.P x).after h=some (.ret true) ∧
      ¬ K.B x h∧(∀ h',h' <+: h→Boundary h' → ¬ K.B x h') ∧
      ∀ h',h' <+: h→Boundary h' → ¬ (K.cert x).D h':=by
  have hfb:=clean_full (hp L (List.prefix_refl L)).1
  have hS1:sumTP17 modeX K L < 1:=by rw [← ordinary_eq modeX K hp hp17]; exact hs
  rw [← legacy_verify] at hacc
  rw [runLog_VBip] at hacc
  cases hh:S.hdr π with
  | none => rw [hh] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨x,body⟩
    rw [hh] at hacc; dsimp only at hacc
    by_cases hok:S.preOk c x=true
    · rw [ite_eq_left hok] at hacc
      cases hf0:L.find? (fun e => decide (e.1=toQ S.q0)) with
      | none => rw [hf0] at hacc; simp at hacc
      | some e₀ =>
        rw [hf0,Option.bind_some] at hacc
        cases hf1:L.find? (fun e => decide (e.1=S.seedQ e₀.2 x)) with
        | none => rw [hf1] at hacc; simp at hacc
        | some e₁ =>
          rw [hf1,Option.bind_some] at hacc
          cases htr:trunBip (S.atS x) .tag228 L (S.P x) e₁.2 [] [] body [] with
          | none => rw [htr] at hacc; simp at hacc
          | some res =>
            rcases res with ⟨b,hf_act⟩
            rw [htr,Option.map_some,Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hpe0,r,hr,hLr,-⟩:=List.find?_eq_some_iff_getElem.mp hf0
            obtain ⟨hpe1,j,hj,hLj,-⟩:=List.find?_eq_some_iff_getElem.mp hf1
            have he0_1:e₀.1=toQ S.q0:=by simpa using hpe0
            have he1_1:e₁.1=S.seedQ e₀.2 x:=by simpa using hpe1
            have hgr:L[r]? = some (toQ S.q0,e₀.2):=by
              rw [List.getElem?_eq_some_iff]; exact ⟨hr,by rw [hLr,← he0_1]⟩
            have hgj:L[j]? = some (S.seedQ e₀.2 x,e₁.2):=by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj,by rw [hLj,← he1_1]⟩
            have hcap_seed:32 + (S.enc x).length≤queryCap:=by
              unfold Scheme.preOk at hok; simp at hok; exact hok.2
            have hrj:r < j:=by
              by_contra hle
              refine not_tgt_of_not_fullBad hfb (i:=j) (j:=r) (by omega) hgj hgr (Or.inl ⟨?_,?_,?_⟩)
              · rw [Scheme.seedQ_size]; omega
              · rw [Scheme.seedQ_size]; exact hcap_seed
              unfold win Scheme.seedQ; rw [qb_toQ,List.drop_zero,dg_toList_append]
            have hvx:ValidStmt S x:=⟨π,body,hh⟩
            have hEx : ∀ {W:Type} (ext:Digest→S.Stmt→List Ev→W),
                ExBip S (fun _ => .tag228) ext c π L=some (ext c x hf_act):=fun ext => by
              unfold ExBip; rw [hh]; dsimp only; rw [ite_eq_left hok,hf0,Option.bind_some,hf1,
                Option.bind_some,htr,Option.bind_some]; simp
            have hmx:=hmode x body hh
            have hN:IsNodeP17 S modeX L j (S.seedNI x) :=
              IsNodeP17.seed x hvx hmx hrj hgr hgj hcap_seed
            obtain ⟨h1,h2,h3,h4,h5⟩:=trunBip_accept_p17 modeX K hfb hp17 hS1 x hmx
              (S.P x) e₁.2 [] [] body [] [] j (S.seedNI x) hf_act hN rfl ⟨_,hgj,rfl⟩
              Relation.ReflTransGen.refl (fun _ hp _ hD => by
                rw [List.prefix_nil.mp hp] at hD; exact hD)
              (K.B_nil x) (fun _ hp _ => by rw [List.prefix_nil.mp hp]; exact K.B_nil x)
              rfl (fun _ hc => by simp at hc) (hTag0 x hvx hmx) htr
            exact ⟨x,hf_act,hok,hEx (fun _ x h => (x,h)),h1,h2,h3,h4,h5⟩
    · rw [ite_eq_right hok] at hacc; simp at hacc
end Lvm6.ProjectedWorker
end

-- ProjectedFallback.lean
section
namespace Lvm6.ProjectedWorker
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 ExBip)
open CompactB
open BipBridge (mode3 commitsTagOK0_of_follows leafTags_P17_ok hdrKey6_of_ExBip)
open Cert (K0 VSc6 ExtSpec6F isB isBH)
open ProjectedTranscript
open scoped NNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
theorem raw_version {π:Proof} (hs:π.size=answerFallbackBytes) (hb:isB π=false) :
    isB (π.extract 0 rawBytes)=false:=by
  have h7:7 < rawBytes:=by decide +kernel
  have h7π:7 < π.size:=by rw [hs]; decide +kernel
  have h7ex:7 < (π.data.extract 0 rawBytes).size:=by
    rw [Array.size_extract]
    change 7 < min rawBytes π.size - 0
    omega
  unfold isB at hb ⊢
  rw [ByteArray.data_extract,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h7ex,
    Option.getD_some,Array.getElem_extract]
  simp only [Nat.zero_add]
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h7π,Option.getD_some] at hb
  exact hb
theorem fallback (hg:V.guard6=true) (d:XIR)
    {L:Log} {vk c:Digest} {π:Proof}
    (hp:ProjectedShort.live L) (hp17 : ¬ BadP17 L)
    (hs:ordinary mode3 (K0 hg shape vk) L < 1)
    (hS:isS π=true) (hb:isB π=false)
    (hacc:(VSc6 vk c π).runLog L=some true) :
    ∃ w,extract d c π L=some w∧Rel (accV projection vk) c w:=by
  obtain ⟨hszπ,haccP17⟩:=Cert.VSc6_replays hg vk c π L hacc
  have hbRaw:=raw_version hszπ hb
  have hfb:=clean_full (hp L (List.prefix_refl L)).1
  let raw:=π.extract 0 rawBytes
  let S:=schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk
  have hmx (x:S.Stmt) (body:Bytes) (e:S.hdr raw=some (x,body)):mode3 x = .tag228:=by
    have hxb:isBH x=false:=(Cert.isBH_of_hdr e).trans hbRaw
    simp [mode3,hxb]
  have ht (x:S.Stmt):Lvm.Bip.CommitsTagOK0 S (S.P x):=by
    refine commitsTagOK0_of_follows S (S.P x) (opsOf P17.levs (sched6 P17))
      (prog6_sched (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk x) ?_
    intro ht w hm
    have ho:(opsOf P17.levs (sched6 P17)).all (fun o =>
        match o with
        | .cap l n => decide (Lvm.Bip.qTagLen (8 * min (V.occL P17.levs l n) n)=0)
        | _ => true)=true:=by
      rw [opsOf_P17]
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ho (.cap ht w) hm)
  obtain ⟨x,h,hpre,hE,hr,ha,hBd,hBp,hDp⟩ :=
    legacy_end mode3 (K0 hg shape vk) (fun x _ _ => ht x) hmx hp hp17 hs haccP17
  have hok:S.ok c x=true:=(Bool.and_eq_true _ _ |>.mp hpre).1
  have hR:Rel (accV projection vk) c ((K0 hg shape vk).ext c x h) :=
    (K0 hg shape vk).extract hok hr ha hBd hBp hDp
  change Rel (accV projection vk) c (ExtSpec6F (Whir.I6 P17) c x h) at hR
  rw [original d _ _ hb]
  by_cases hD:W.InDomW c π L
  · have hG:X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h:=by
      have hD0:(SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h:=by
        by_contra hD0
        exact hBd (Or.inl hD0)
      exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
        (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
    obtain ⟨hI,hO,hH⟩:=descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hE
      hszπ hD.2.1 hD.2.2 hfb hp17 hG
    have hEq:=ex6F_some_memB (accV projection) d (Whir.I6 P17) hS hszπ hD hE hI hO hH
    exact ⟨ExtSpec6F (Whir.I6 P17) c x h,hEq,hR⟩
  · have hkRaw:X.hdrKey6 raw=vk:=hdrKey6_of_ExBip hE
    have hkPi:hdrKey6C π=vk:=(hdrKey6C_eq_fallback hszπ).trans hkRaw
    rw [EXU2C,ite_eq_left hS,ite_eq_right hD,hkPi]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_,hR⟩
end Lvm6.ProjectedWorker
end

-- ProjectedFinal.lean
section
namespace Lvm6.ProjectedWorker.Final
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (BadP17 BadOff)
open CompactB
open Cert (K0)
open BipBridge (mode3)
open ProjectedContract ProjectedTranscript
open scoped NNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {f:Decisions} {a:Remaining f} {d:XIR} {vk:Digest}
def Merge (a:Remaining f) (d:XIR) (vk:Digest):Prop :=
  ∀ (L:Log) (c:Digest) (π:Proof) (x:ProjectedFront.Input),
    L.length≤logCap → ¬ BadOff L→a.covered L→isS π=true→Cert.isB π=true →
    0 < π.size→π.size < pz6F→ProjectedFront.Verified L vk c (ProjectedFront.restoreMagic π) x →
    fast_accept x=true→ProjectedFront.location π x=true →
      ∃ w,(W.InDomW c π L→Eden XB.mem6B mpwX (extIRU2C Cert.DD d) c π L=some w) ∧
        Rel (accV projection vk) c w
theorem success (hg:V.guard6=true)
    (old : ∀ L,L.length≤logCap → ¬ BadOff L→a.covered L →
      ¬ BadP17 L∧ordinary mode3 (K0 hg shape vk) L < 1)
    (merge:Merge a d vk) :
    ∀ L c π,L.length≤logCap → ¬ BadOff L→a.covered L →
      ((assembled d).V vk c π).runLog L=some true →
      ∃ w,(assembled d).E c π L=some w∧Rel ((assembled d).acc vk) c w:=by
  intro L c π hL ho hc hacc
  rw [assembled_acc]
  rw [assembled_verifier,verifier_eq] at hacc
  change ∃ w,extract d c π L=some w∧Rel (accV projection vk) c w
  cases hS:isS π
  · obtain ⟨w,hw,hR⟩:=V_W_runLog projection vk c π hS hacc
    exact ⟨w,by rw [extract,ite_eq_right (by simp [hS]),hw],hR⟩
  · rw [V_S projection vk c π hS] at hacc
    rcases projection_logged hacc with ⟨hb,h⟩|⟨hb,hs,hbnd,x,hv,h,hloc⟩
    · obtain ⟨hp17,hs⟩:=old L hL ho hc
      exact fallback hg d hc.2.1 hp17 hs hS hb h
    · obtain ⟨w,hw,hR⟩:=merge L c π x hL ho hc hS hb hs hbnd hv h hloc
      rw [extract,ite_eq_left hS]
      by_cases hD:W.InDomW c π L
      · exact ⟨w,by rw [ite_eq_left hD,hw hD],hR⟩
      · rw [ite_eq_right hD,key_eq hb hv]
        exact search_spec_acc (fun _ _ hfit => X.sFits_accV hfit) ⟨w,hR⟩
theorem assembled_price (d:XIR):(assembled d).ε=(2:ℝ≥0)⁻¹ ^ 128 :=
  submissionOf_ε projection (extract d) (assembled d).ext
theorem assembled_delta (d:XIR):(assembled d).δ=0 :=
  submissionOf_δ projection (extract d) (assembled d).ext
theorem secure_disabled (d:XIR) (vk:Digest) (h : ¬ V.guard6=true) :
    KS (Rel ((assembled d).acc vk)) ((assembled d).V vk) (assembled d).E
      (assembled d).ε (assembled d).qV:=by
  rw [assembled_verifier,verifier_eq,assembled_acc,projection_off h,assembled_price]
  have hw : ∀ c π L,isS π=false→extract d c π L=WitnessSending.decode π:=by
    intro c π L hn
    rw [extract,ite_eq_right (by simp [hn])]
  have hs:=ks_subWith W.VSoff (extract d) (assembled d).ext
    (fun _ _ _ _ _ => by simp [W.VSoff,OProg.queries]) hw vk (W.sSound_off _ _)
  rw [subWith_acc,subWith_ε] at hs
  exact hs
theorem size (h:sizeIR d≤722064):(assembled d).ext.body.size≤progCap:=by
  change (extXU2C Cert.DD d).body.size≤progCap
  apply sizeU2C_gen
  exact (Nat.add_le_add CombinedCert.sizeIR_dec6F_DD_tight h).trans (by decide +kernel)
end Lvm6.ProjectedWorker.Final
end

-- ProjectedWorkerCertificate.lean
section
namespace Lvm6.ProjectedWorker.Final
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (BadOff)
open CompactB ProjectedCumulative ProjectedContract ProjectedTranscript ProjectedSetup
open ProjectedTerminalSnap (LastLayout)
open scoped NNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
def ProjectedMerge (hg:V.guard6=true) (vk:Digest) {S:Scheme}
    (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions) (d:XIR):Prop :=
  ∀ (L:Log) (c:Digest) (π:Proof) (x:ProjectedFront.Input),
    L.length≤logCap → ¬ BadOff L → ∀ t,Coverage hg vk g f L t →
    isS π=true→Cert.isB π=true→0 < π.size→π.size < pz6F →
    ProjectedFront.Verified L vk c (ProjectedFront.restoreMagic π) x →
    fast_accept x=true→ProjectedFront.location π x=true →
      ∃ w,(W.InDomW c π L→Eden XB.mem6B mpwX (extIRU2C Cert.DD d) c π L=some w) ∧
        Rel (accV projection vk) c w
theorem secured (hg:V.guard6=true) (vk:Digest) {S:Scheme} (hs:LastLayout S)
    (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions) (d:XIR)
    (merge:ProjectedMerge hg vk g f d) :
    KS (Rel ((assembled d).acc vk)) ((assembled d).V vk) (assembled d).E
      ((2:ℝ≥0)⁻¹ ^ 128) qVlvm:=by
  apply ledger_ks (remaining hg vk hs g f)
  · rw [assembled_verifier]
    exact fun H => verifier_queries H vk
  · apply success hg
    · intro L _ ho ha
      obtain ⟨t,ht⟩:=coverage hg vk hs g f ho ha
      exact ⟨ht.p17Clear,ht.ord⟩
    · intro L c π x hL ho ha
      obtain ⟨t,ht⟩:=coverage hg vk hs g f ho ha
      exact merge L c π x hL ho t ht
end Lvm6.ProjectedWorker.Final
end
