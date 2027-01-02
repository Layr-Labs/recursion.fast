import SmallCapsEden2
import Lvm6XFront

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2 packedBytes2 minPackedBytes2 isCompactSize2 ckOf2 ckChain2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open Lvm6.Whir.PQ2Iface (GWDcPQ2)
open EVFullFill.Recovery EVBldWords EVDescent EVHistFill EVFallbackFront

attribute [local irreducible] semXIR

private theorem initializer_room (c : Digest) (π : Proof) (L : Log) :
    bX6 + L.length + L.length ≤ (initSt (mem6 + mpwX * (extractorInput c π L).length)).M.size := by
  have logs := log_le_input c π L
  simp only [initSt_M, size_runPrims, Array.size_replicate, bX6, mem6, mpwX]
  omega

private theorem headerRaw {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x) := by
  obtain ⟨rfl, hH⟩ := EVHistFill.Ex_hdrEV hE
  have h136 : 136 ≤ V.hdrLen (vS2) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17 (π.data.toList.take (V.hdrLen (vS2)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

private theorem decodeAtEV (I : Array Word) (s : St) (c : Digest) (x : List UInt8) (h : List Ev)
    (descended : DescendedEV s h) (header : HdrTape I (hdrView P17 x)) :
    decodeWit (semXIR I layeredOut s).o.toList =
      some (layeredWitness (Whir.I6 P17) c x h) := by
  have output := layeredOut_held I s descended.inv descended.room descended.witness (hdrView P17 x) header
  rw [descended.empty, Array.toList_empty, List.nil_append] at output
  rw [output]
  exact decodeWit_witWords _ (layeredWitFits _ _)

theorem edenLayered_of_ex2 {Φ : PhasesF}
    (hPF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (hw : Φ.whir = whirAt whirPPQ2)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (ex : (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (input : RawOf2 π raw)
    (ck : isCompactSize2 π.size → fmAns (Multiproof.SmallCapsS2.fsQS2 msg2 raw) zeroDL L ckChain2 = some (ckOf2 π))
    (is : isS π = true) (dom : W.InDomW c π L)
    (noBad : ¬ Lvm.FS.Bad L)
    (good : Lvm6.ExtAll Whir.I6 SGood TGood P17 x h ∧ Lvm6.RG Whir.I6 GWDcPQ2 P17 h) :
    Eden mem6 mpwX (layeredIR2 descentBody2) c π L = some (layeredWitness (Whir.I6 P17) c x h) := by
  obtain ⟨hp, hq, ht⟩ := dom
  have hp64 : π.size < 2 ^ 64 := by simp only [outCap] at hp; omega
  let inp := extractorInput c π L
  let I := inp.toArray
  let initial := initSt (mem6 + mpwX * inp.length)
  let parsed := semXIR I (parseIR packedBytes2) initial
  let selected := semXIR I evCheckFallbackSize2 parsed
  have inv0 : Inv initial.M := inv_initSt (Nat.le_add_right_of_le (show regs ≤ mem6 by decide))
  have inv1 : Inv parsed.M := inv_sem I wf_parseLayered2 inv0
  have inv2 : Inv selected.M := inv_sem I wf_checkSize2 inv1
  have noOutput : selected.o = #[] := by
    rw [show selected.o = parsed.o from (checkSize_sem2 I parsed inv1).2.2.2.2]
    exact (parse_o ..).trans (initSt_o _)
  have room : bX6 + L.length + L.length ≤ selected.M.size := by
    simp only [selected, parsed, size_sem]
    exact initializer_room c π L
  have ⟨choice, sized, hpos⟩ := dispatchSizes2 c π L initial inv0 hp64
  have kind := parser_flagS2 c π L is initial inv0
  have hSt : ¬ StateHit L := notStateHit_of_notBad6 noBad
  have hlabels : (L.map Multiproof.TruncatedMerkle.logicalAnswer).Nodup :=
    Lvm.FS.Scheme.nodup_logical_of_not_bad noBad
  have hFront :
      let front := semXIR I (.ite rIsSz compactFront2 fallbackFront2) selected
      Inv front.M ∧ front.o = selected.o ∧ FrontReady2 front.M raw L := by
    cases input with
    | compact size expanded filled restored =>
      have ckM : fmAns (fsQM msgs2 raw) zeroDL L ckChain2 = some (ckOf2 π) := ck size
      exact front_compact_ev c π _ _ raw L size expanded filled restored ckM selected hq ht hSt hlabels
        inv2 room (choice.mpr size) (hpos size)
    | fallback size =>
      have no : rd selected.M rIsSz = 0 := by
        by_contra hk
        have bad := choice.mp hk
        rw [size] at bad
        unfold isCompactSize2 minPackedBytes2 packedBytes2 answerFallbackBytes2 at bad
        omega
      exact front_fallback_ev c π L size selected hq ht hSt hlabels inv2 room no
  let front := semXIR I (.ite rIsSz compactFront2 fallbackFront2) selected
  have frontRoom : mem6 ≤ front.M.size := by
    have z : front.M.size = selected.M.size := size_sem I _ selected
    rw [z]
    have hle : mem6 ≤ bX6 + L.length + L.length := by
      change 2147483648 ≤ 2147483648 + L.length + L.length; omega
    exact hle.trans room
  have rsz : raw.size = 156920 := input.size
  have descended : DescendedEV (semXIR I descentBody2 (semXIR I fillBld front)) h :=
    resume_ready_ev hPF hw (p := π) ex rsz good front hFront.1 (hFront.2.1.trans noOutput) hFront.2.2 frontRoom
  have hHeader : HdrTape I (hdrView P17 x) :=
    headerTape_transfer (headerRaw c raw L x h ex) (fun j hj => input.header c L hj)
  have eval : semXIR I (layeredIR2 descentBody2) initial =
      semXIR I layeredOut (semXIR I descentBody2 (semXIR I fillBld front)) :=
    sem_layered_selected2 I initial descentBody2 kind (sized.mpr input.packed_or_fallback)
  exact (congrArg (fun v : St => decodeWit v.o.toList) eval).trans
    (decodeAtEV I _ c x h descended hHeader)

theorem edenLayered2 : LayeredEdenLaw2 := by
  intro Φ hPF hw SGood TGood vk c π raw L x h ex input ck is dom noBad good
  exact edenLayered_of_ex2 hPF hw ex input ck is dom noBad good

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.edenLayered2
