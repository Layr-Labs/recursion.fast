import SmallCapsInput
import SmallCapsResourceFrontSize
import SmallCapsSoundBase
import Lvm6WOnly
import Lvm6VS1W
import LvmXSearch

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.VTw
open scoped NNReal

/-- The program handles every tape in the machine contract. Outside that
domain the extractor uses the same total relation search as the raw scheme. -/
def extractLayered (c : Digest) (p : Proof) (L : Log) : Option Wit :=
  if isS p = true then
    if W.InDomW c p L then Eden mem6 mpwX (layeredIR descentBody) c p L
    else search (accV fastVerifier) (digestAt p 88) c
  else WitnessSending.decode p

def canonicalSubmission : Submission := submissionOf fastVerifier extractLayered (layeredExt descentBody)

def submissionLayered : Submission :=
  {canonicalSubmission with V := VwithS fastVerifier}

theorem submissionLayered_eq : submissionLayered = canonicalSubmission := by
  unfold submissionLayered canonicalSubmission
  rw [VwithS_eq,VwithT_eq]
  rfl

theorem expanded_accepts (guard : guard6 = true) {vk c : Digest} {π : Proof} {L : Log}
    (pass : (fastVerifier vk c π).runLog L = some true) :
    ∃ raw, RawOf π raw ∧ (VSasm (Φ6 base6 guard) P17 vk c raw).runLog L = some true ∧
      (π.size = packedBytes → fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf π)) := by
  rw [fastVerifier_on guard,layeredVS] at pass
  obtain ⟨raw,accepted,short,long⟩ := runSmallCaps_log _ (F6_valExt _ P17 vk) vk c π L pass
  have r : (VSasm (phasesV (inst6 base6 guard)) P17 vk c raw).runLog L = some true := accepted
  rw [VSasm_Φ6 base6 (show staticOk6 base6 = true from guard)] at r
  by_cases size : π.size = packedBytes
  · obtain ⟨front0,front,op,expanded,filled,restored,chain⟩ := short size
    exact ⟨raw,.compact size expanded filled restored,r,fun _ => chain⟩
  · obtain ⟨h,eq⟩ := long size
    subst raw
    exact ⟨_,.fallback h,r,fun hs => absurd hs size⟩

theorem accepted_ex {S : Scheme} {c : Digest} {π : Proof} {L : Log} {x : S.Stmt} {h : List Ev}
    (hE : S.Ex (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold Scheme.Ex at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE
    cases hE
  · rw [hh] at hE
    dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE
      cases hE

theorem replay_header_key {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOf prog P17 vk).Ex (fun _ x h => (x,h)) c π L = some (x,h))
    (ok : (schemeOf prog P17 vk).ok c x = true) :
    digestAt π 88 = vk := by
  obtain ⟨rfl,hH⟩ := Ex_hdr ex
  have k := (hdrView_ok_of ok).2.2
  change rdD (π.data.toList.take (hdrLen P17)) 88 = vk at k
  rw [rdD_eq] at k
  convert k using 1
  apply Vector.ext
  intro i hi
  have wide : 824 ≤ π.data.size := hH
  have hdrSize : hdrLen P17 = 824 := rfl
  have inRaw : 88+i < π.data.size := by omega
  have inHdr : 88+i < (π.data.toList.take (hdrLen P17)).toArray.size := by
    rw [List.size_toArray,List.length_take,Array.length_toList,hdrSize]
    omega
  simp only [digestAt,Vector.getElem_ofFn,ByteArray.get!]
  rw [getElem!_pos π.data (88+i) inRaw,getElem!_pos (π.data.toList.take (hdrLen P17)).toArray (88+i) inHdr]
  simp only [List.getElem_toArray,List.getElem_take,Array.getElem_toList]

theorem layered_queries (vk c : Digest) (p : Proof) (H : ByteArray → Digest) :
    ((fastVerifier vk c p).queries H).length ≤ qVlvm := by
  by_cases h : guard6 = true
  · rw [fastVerifier_on h, layeredVS]
    exact runSmallCaps_cost _ _ _ _ _
  · simp [fastVerifier, dif_neg h, OProg.queries]

end Multiproof.SmallCaps
