import ActualFront26
import Header26
import Run26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Lvm6.XB (witOfB HeapHoldsB)
theorem extEqBC_tape (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTapeC (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size ∈ sizesBCwide) (hD : W.InDomW c π L)
    (hI : Inv (preOutBC frontAllBCwide descent (extractorInput c π L)).M)
    (hO : (preOutBC frontAllBCwide descent (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBC frontAllBCwide descent (extractorInput c π L)).M q) :
    extract c π L = some (witOfB x q) := by
  obtain ⟨hn, t6, t10⟩ := hT
  rw [extract, if_pos hD, Eden, den, fullIR, dec, show (2 : ℕ)^35 = memWide from rfl]
  set inp := extractorInput c π L
  have hreg : regs ≤ memWide := by simp only [regs, memWide]; norm_num
  have h0 : Inv (initSt (memWide + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs 0 inp.toArray _ h2
  have hok := sizesBCwide_ok _ hlen
  have hlt := sizeBC_lt hok.1
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    have := hok.2.2.2
    omega
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := fun he =>
    hok.2.1 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := fun he =>
    hok.2.2.1 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  have hZ0 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 0 := fun he =>
    hok.2.2.2 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZG] at hzG
  rw [if_neg hZ0] at hzB
  rw [extIRU3C, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR3C, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_pos hzG, elseBC, semXIR_seq, semXIR_ite, if_pos hzB, decBOfC, semXIR_seq,
    semXIR_seq]
  rw [show semXIR inp.toArray descent (semXIR inp.toArray frontAllBCwide (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (memWide + mpwX * inp.length))))))
      = preOutBC frontAllBCwide descent inp from rfl]
  rw [(nodeOutIRBC_sem inp.toArray _ hI x.c' x.h t10 t6).1, hO, Array.toList_empty,
    List.nil_append, ← hn, XB.out_witOfB hH]
  exact XB.decodeWit_witOfB x q

end Wide.Front
