import G3C24Integration

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.V.T24N
open LeanVM.Protocol.Compile (Ev)

/-- The child dispatch can precede any existing tail with the same parse registers. -/
def extIRWithChild24 (tail : XIR) : XIR :=
  .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 tail) wIR)

private theorem sem_child_selected (I : Array Word) (s : St) (pz : ℕ) (node tail : XIR)
    (hk : rd (semXIR I (parseIR pz) s).M rIsK ≠ 0)
    (hz : rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0) :
    semXIR I (.seq (parseIR pz) (.ite rIsK (.ite rIsSz node tail) wIR)) s =
      semXIR I node (semXIR I (parseIR pz) s) := by
  rw [semXIR_seq, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hz]

attribute [local irreducible] dec24 in
theorem eden_child24 (tail : XIR) (mem : ℕ) (hm : mem6 ≤ mem)
    {c : Digest} {π : Proof} {L : Log} (hS : isS π = true) (hz : π.size = pz24) :
    Eden mem mpwX (extIRWithChild24 tail) c π L = Eden mem mpwX extIR24 c π L := by
  let inp := extractorInput c π L
  let s := initSt (mem + mpwX * inp.length)
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have hi : Inv s.M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      change 0 < π.size
      rw [hz, pz24_value]
      decide
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    exact congrArg some hg
  have hk := Lvm6.W.parse_isK pz24 inp.toArray s hi
  have hs := parse_regs pz24 inp.toArray s hi
  have hb : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hl : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hz]
    rfl
  rw [ite_eq_left hb] at hk
  rw [ite_eq_left hl] at hs
  have hk' : rd (semXIR inp.toArray (parseIR pz24) s).M rIsK ≠ 0 := by rw [hk]; decide
  have hs' : rd (semXIR inp.toArray (parseIR pz24) s).M rIsSz ≠ 0 := by rw [hs]; decide
  have ha := sem_child_selected inp.toArray s pz24 dec24 tail hk' hs'
  have hb := sem_child_selected inp.toArray s pz24 dec24 (.blk []) hk' hs'
  exact congrArg (fun t : St => decodeWit t.o.toList) (ha.trans hb.symm)

theorem accepted_child_size24 {VS : SProg} {i : Hdr → Ty.TyInst6}
    (hn : NodeSound24 VS i) {vk c : Digest} {π : Proof} {L : Log}
    (hA : Avail (childCertificate24 hn vk) c π L) : π.size = pz24 := by
  obtain ⟨w, hw, _⟩ := Scheme.final_law (childCertificate24 hn vk) L c π hA.2.2.1 hA.2.2.2
  rw [Ex_map] at hw
  obtain ⟨⟨x, hist⟩, hp, _⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨a, _, hr⟩ := ex_run24 hp
  exact ScheduleChain.replaySize24 _ vk π L x a hist hr

theorem union_extEq6_at24 (tail : XIR) {VS : SProg} {i : Hdr → Ty.TyInst6}
    (hn : NodeSound24 VS i) {vk c : Digest} {π : Proof} {L : Log}
    (hA : Avail (childCertificate24 hn vk) c π L) (hd : W.InDomW c π L) :
    Eden XB.mem6B mpwX (extIRWithChild24 tail) c π L =
      Eideal (childCertificate24 hn vk) c π L := by
  rw [eden_child24 tail _ (by decide) hA.1 (accepted_child_size24 hn hA)]
  exact extEq6_at24 XB.mem6B (by decide) hn hA hd

#print axioms eden_child24
#print axioms union_extEq6_at24

end Lvm6.X
