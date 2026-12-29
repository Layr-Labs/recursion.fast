import Lvm6NodeChildOk
import Lvm6QCRing6
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK
open LeanVM.Parameters
theorem afterV_of_runsO {β:Type} {M:Mem} {lay:List QC.OEv} {p:VerifierProgram β} {P:β→Prop}
    (h:QC.RunsO M lay p P) (hp:QC.PowLayO M lay) {vs:List V.Val} (hn:NoRows vs)
    (he:QC.OEvMatch M lay (vs.map toEv)) : ∃ out,afterV p vs=some (.ret out)∧P out:=by
  obtain ⟨out,h1,h2⟩:=h hp _ he
  exact ⟨out,afterV_of_after p vs hn h1,h2⟩
theorem treeCols_length (κ:ℕ) (h:Digest) (out:K.TreeOut):(K.treeCols κ h out).length=12:=by
  simp [K.treeCols]
theorem spS_claims_length (os:K.SpOut) (lk:SP.LinkOut):(SP.spS os lk).claims.length=30:=by
  simp [SP.spS]
theorem typed_len (Ti:Lvm6.Ty.TInst6) (ry rv:List E2) :
    (Lvm6.Ty.claimsOnStack (Lvm6.Ty.typedClaimsE Ti ry rv)).length=4:=by
  simp [Lvm6.Ty.claimsOnStack,Lvm6.Ty.typedClaimsE]
theorem stacked_len (c0:StackClaim6) (h:Digest) (ot:K.TreeOut) (os:K.SpOut) (lk:SP.LinkOut)
    (ty:List StackClaim6):(stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty).length=43 + ty.length:=by
  have e1:(K.toS 18 h ot).claims.length=12:=by
    simp only [K.toS,List.length_map]
    exact treeCols_length 18 h ot
  simp only [stackedOf,List.length_cons,List.length_append,e1,spS_claims_length]
  omega
theorem J0_eq:P17.J₀=64:=rfl
theorem J0_P (c0:StackClaim6) (h:Digest) (ot:K.TreeOut) (os:K.SpOut) (lk:SP.LinkOut)
    (ty:List StackClaim6) (hty:ty.length≤7) :
    [(K.toS 18 h ot).slices,(SP.spS os lk).slices].length +
      (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty).length≤P17.J₀:=by
  rw [stacked_len,J0_eq,List.length_cons,List.length_cons,List.length_nil]
  omega
theorem ringOK_P {sl:List SliceClaim} (h2:sl.length=2) (hpt : ∀ c∈sl,c.pt.length=22) :
    ringOK P17 sl :=
  ⟨by decide,by decide,hpt,h2⟩
theorem ringPhase_runs {c:Ctx} {M:Mem} (svT svS vs:List C2) (a:ℕ) (gate:Cell) (hg:gate.val M=1) :
    HsA c M (QC.ringPhaseGen P17.gRing svT svS vs a gate) fun o ↦ ∀ (sl:List SliceClaim) (st:List StackClaim6),
      ringOK P17 sl→st.length + 2≤P17.J₀ →
      QC.RunsO M (QC.layRing6 P17.gRing a) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s)=[svT.map (ev2 M),svS.map (ev2 M)] →
          st.map (·.2)=vs.map (ev2 M)→QC.RingPhRep sl st M o out:=by
  intro p hh ha sl st hok hJ
  exact QC.ringPhaseHar P17 sl st hok hJ svT svS vs a gate c M hg p hh ha
theorem ring_afterV {M:Mem} {o:QC.RingPhC} {svT svS vs:List C2} {a:ℕ} {sl:List SliceClaim}
    {st:List StackClaim6}
    (hR:QC.RunsO M (QC.layRing6 P17.gRing a) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s)=[svT.map (ev2 M),svS.map (ev2 M)] →
          st.map (·.2)=vs.map (ev2 M)→QC.RingPhRep sl st M o out)
    (hp:QC.PowLayO M (QC.layRing6 P17.gRing a)) {vr:List V.Val} (hn:NoRows vr)
    (he:QC.OEvMatch M (QC.layRing6 P17.gRing a) (vr.map toEv))
    (h1:sl.map (fun c ↦ List.ofFn c.s)=[svT.map (ev2 M),svS.map (ev2 M)])
    (h2:st.map (·.2)=vs.map (ev2 M)) :
    ∃ cl,afterV (ringPhase6 P17 sl st) vr=some (.ret cl)∧QC.RingPhRep sl st M o cl:=by
  obtain ⟨cl,hcl,hP⟩:=afterV_of_runsO hR hp hn he
  exact ⟨cl,hcl,hP h1 h2⟩
theorem tail_ring {M:Mem} {o:QC.RingPhC} {svT svS vs:List C2} {a:ℕ}
    (hR : ∀ (sl:List SliceClaim) (st:List StackClaim6),ringOK P17 sl→st.length + 2≤P17.J₀ →
      QC.RunsO M (QC.layRing6 P17.gRing a) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s)=[svT.map (ev2 M),svS.map (ev2 M)] →
          st.map (·.2)=vs.map (ev2 M)→QC.RingPhRep sl st M o out)
    (hp:QC.PowLayO M (QC.layRing6 P17.gRing a)) {vr:List V.Val} (hn:NoRows vr)
    (he:QC.OEvMatch M (QC.layRing6 P17.gRing a) (vr.map toEv))
    (c0:StackClaim6) (h:Digest) (ot:K.TreeOut) (os:K.SpOut) (lk:SP.LinkOut) (ty:List StackClaim6)
    (hty:ty.length≤7) (hpt:ot.en.pt.length=18 + 4) (hps:os.2.2.2.pt.length=12 + 8)
    (h1:[List.ofFn (K.toS 18 h ot).slices.s,List.ofFn (SP.spS os lk).slices.s] =
      [svT.map (ev2 M),svS.map (ev2 M)])
    (h2:(stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty).map (·.2)=vs.map (ev2 M)) :
    [(K.toS 18 h ot).slices,(SP.spS os lk).slices].length +
        (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty).length≤P17.J₀ ∧
      ∃ cl,afterV (ringPhase6 P17 [(K.toS 18 h ot).slices,(SP.spS os lk).slices]
          (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty)) vr=some (.ret cl) ∧
        QC.RingPhRep [(K.toS 18 h ot).slices,(SP.spS os lk).slices]
          (stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty) M o cl:=by
  have hJ:=J0_P c0 h ot os lk ty hty
  have hok:ringOK P17 [(K.toS 18 h ot).slices,(SP.spS os lk).slices]:=by
    refine ringOK_P rfl fun c hc ↦ ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact hpt
    · simp only [SP.spS,List.length_append,bitsF_length,hps]
  have hJ2:(stackedOf c0 (K.toS 18 h ot) (SP.spS os lk) ty).length + 2≤P17.J₀:=by
    rw [List.length_cons,List.length_cons,List.length_nil] at hJ
    omega
  exact ⟨hJ,ring_afterV (hR _ _ hok hJ2) hp hn he h1 h2⟩
end Lvm6.Node
