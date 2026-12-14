-- Union selector rendering of #140 G3C24UnionChild.lean with the actual H19 child.
import R15Halts
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
namespace Lvm6.H19.Linked
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.X Lvm6.X.Wide Lvm6.X.ScheduleChain
open Lvm6.Node.R14 (P17T24 shV24)
open Lvm6.Whir Lvm6.CompactB
open RecursionFast.WitnessSending (decode)
def extIRWithChild24 (tail : XIR) : XIR :=
  .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 tail) wIR)

private theorem sem_child_selected (I : Array Word) (s : St) (pz : ℕ) (node tail : XIR)
    (hk : rd (semXIR I (parseIR pz) s).M rIsK ≠ 0)
    (hz : rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0) :
    semXIR I (.seq (parseIR pz) (.ite rIsK (.ite rIsSz node tail) wIR)) s =
      semXIR I node (semXIR I (parseIR pz) s) := by
  rw [semXIR_seq, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hz]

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


abbrev Outside := Digest → Proof → Log → Option Wit
-- Keep the off-domain terminal extension as a parameter. On every mandatory
-- input the extractor denotes the same finite machine, including invalid proofs.
noncomputable def joined (prog : Family24) (other : Outside) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if W.InDomW c π L then Eden XB.mem6B mpwX code c π L
  else if isS π = true then (if π.size = pz24 then EX24 XB.mem6B prog c π L else other c π L) else decode π

theorem computes_joined (prog : Family24) (other : Outside) :
    Computes machine (joined prog other) XB.fuel6B := by
  intro c π L hp hq ht
  rw [joined, ite_eq_left (show W.InDomW c π L from ⟨hp,hq,ht⟩)]
  exact computes c π L hp hq ht

section Relation
variable {R : Digest → Wit → Prop} (prog : Family24)
    (other : Outside) (vk : Digest)
    (K : KCert (V.schemeP shV24 vk (prog vk)) R)
    (hop : ∀ x, Follows (prog vk x) ops24) (hql : ∀ x, QLen tPH (prog vk x))
    (hK : K.ext = fun _ => extract24)
    (hg : ∀ {c π L x h}, Avail K c π L →
      (V.schemeP shV24 vk (prog vk)).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      (Lvm6.Whir.H19.iface24 P17T24).pinned h ∧ RG Lvm6.Whir.H19.iface24 Lvm6.Whir.H19.GWDc P17T24 h)

include hop hql hK hg
theorem joined_child : ExtEq6 (joined prog other) K := by
  intro c π L hA
  have hm : mem6 ≤ XB.mem6B := by decide
  have he := extEq6_24 prog XB.mem6B hm vk K hop hql hK hg c π L hA
  have hz : π.size = pz24 := by
    obtain ⟨w, hw, -⟩ := Scheme.final_law K L c π hA.2.2.1 hA.2.2.2
    rw [Ex_map] at hw
    obtain ⟨⟨x,h⟩, hp, -⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨a, _, hr⟩ := ex_run24 hp
    exact replaySize24 _ hop hql vk π L x a h hr
  rw [joined, ite_eq_left hA.1, ite_eq_left hz, ← he]
  by_cases hd : W.InDomW c π L
  · rw [ite_eq_left hd, EX24, ite_eq_left hA.1, ite_eq_left hd]
    exact eden_child24 (elseBC Lvm6.CompactB.R15.terminal) XB.mem6B hm hA.1 hz
  · rw [ite_eq_right hd]

theorem joined_childD : ExtEqD (joined prog other) K :=
  (joined_child prog other vk K hop hql hK hg).toD
end Relation
#print axioms eden_child24
#print axioms computes_joined
#print axioms joined_child
#print axioms joined_childD
theorem eden_witness (mem : ℕ) (hm : mem6 ≤ mem) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden mem mpwX (code) c π L = decode π := by
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (mem + mpwX * (extractorInput c π L).length)
  rw [Eden, den, code, show R15.both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC R15.terminal)) wIR) from rfl]
  generalize initSt (mem + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz24) := (wf_extIRWith (pz := pz24) (dec := .blk []) (by simp [WF])).1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz24 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz24 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).o = s0.o := parse_o _ _ _
  rw [semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz24) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [ite_eq_left hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [ite_eq_right hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [ite_eq_right hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, ite_eq_right (by rw [pz24_value]; decide)]
    have hf := parse_regs 0 (extractorInput c π L).toArray s1 h1
    have hzz : rd (semXIR (extractorInput c π L).toArray (parseIR 0) s1).M rIsSz ≠ 0 := by
      rw [hf, h4, hsz]
      decide
    rw [ite_eq_left hz, elseBC, semXIR_seq, semXIR_ite, ite_eq_right hzz]
    simp [semXIR, parse_o, hpo, WitnessSending.decode, he, packBytes]

theorem joined_W (prog : Family24) (other : Outside) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : joined prog other c π L = decode π := by
  rw [joined, hW, ite_eq_right (show ¬ false = true by decide)]
  split
  next hd =>
    exact eden_witness XB.mem6B (by decide) c π L (lt_of_le_of_lt hd.1 (by simp only [outCap]; norm_num)) hW
  next => rfl

#print axioms eden_witness
#print axioms joined_W
end Lvm6.H19.Linked
