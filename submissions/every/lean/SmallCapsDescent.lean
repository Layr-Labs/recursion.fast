import SmallCapsDescentSelect

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)

attribute [local irreducible] semXIR

theorem decoded_descent (I : Array Word) (s : St) (c : Digest) (x : List UInt8) (h : List Ev)
    (descended : Descended s h) (header : HdrTape I (hdrView P17 x)) :
    decodeWit (semXIR I layeredOut s).o.toList =
      some (layeredWitness (Whir.I6 P17) c x h) := by
  have output := layeredOut_held I s descended.inv descended.room descended.witness (hdrView P17 x) header
  rw [descended.empty,Array.toList_empty,List.nil_append] at output
  rw [output]
  exact decodeWit_witWords _ (layeredWitFits _ _)

theorem edenLayered_of_ex {Φ : Phases} (hPF : PhasesFollow Φ P17)
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (ex : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (input : RawOf π raw)
    (ck : π.size = packedBytes → fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf π))
    (is : isS π = true) (dom : W.InDomW c π L)
    (noBad : ¬ Lvm.FS.Bad L) (good : G6 SGood TGood x h) :
    Eden mem6 mpwX (layeredIR descentBody) c π L = some (layeredWitness (Whir.I6 P17) c x h) := by
  obtain ⟨hp,hq,ht⟩ := dom
  have hp64 : π.size < 2^64 := by simp only [outCap] at hp; omega
  let inp := extractorInput c π L
  let I := inp.toArray
  let initial := initSt (mem6+mpwX*inp.length)
  let parsed := semXIR I (parseIR packedBytes) initial
  let selected := semXIR I checkFallbackSize parsed
  have inv0 : Inv initial.M := inv_initSt (Nat.le_add_right_of_le (show regs ≤ mem6 by decide))
  have inv1 : Inv parsed.M :=
    inv_sem I (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).1 inv0
  have inv2 : Inv selected.M := inv_sem I wf_checkSize inv1
  have noOutput : selected.o = #[] := by
    rw [show selected.o = parsed.o from (checkSize_sem I parsed inv1).2.2]
    exact (parse_o ..).trans (initSt_o _)
  have room : bX6+L.length+L.length ≤ selected.M.size := by
    simp only [selected,parsed,size_sem]
    exact initializer_room c π L
  have ⟨choice,sized⟩ := dispatchSizes c π L initial inv0 hp64
  have kind := parser_flagS c π L is initial inv0

  have rawHeader : HdrTape (extractorInput c raw L).toArray (hdrView P17 x) := hdrTape6 c raw L x h ex
  have hHeader := headerTape_transfer rawHeader (fun j hj => input.header c L hj)
  let front := semXIR I (.ite rIsSz compactFront fallbackFront) selected
  let filled := semXIR I layeredFill front
  let after := semXIR I descentBody filled
  have descended : Descended after h :=
    layeredDescends hPF hw ex input ck hq ht noBad good selected inv2 noOutput room choice
  have eval : semXIR I (layeredIR descentBody) initial = semXIR I layeredOut after :=
    sem_layered_selected I initial descentBody kind (sized.mpr input.packed_or_fallback)
  exact (congrArg (fun v : St => decodeWit v.o.toList) eval).trans
    (decoded_descent I after c x h descended hHeader)

end Multiproof.SmallCaps
