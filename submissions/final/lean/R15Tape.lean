-- Adapted from #229 CompactBCert.extEqBC_tape. Both signatures use H19 word offsets.
import R15Dispatch
import R15Lookup
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Linked
open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6.X Lvm6.CompactB Lvm6.CompactB.R15
open Lvm6.H19.Terminal

def beforeOut (inp : List Word) : St :=
  semXIR inp.toArray downward (semXIR inp.toArray frontAllBC (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz24) (initSt (XB.mem6B + mpwX * inp.length)))))

def terminalWit (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (Cert.signedChild24 (view page 0 q)) (Cert.signedChild24 (view page 1 q))

theorem term_fits (x : Hdr) (q : Stack) : (terminalWit x q).Fits :=
  ⟨childFits24 _, childFits24 _⟩

theorem distinct_child : ∀ n ∈ sizesBC, n ≠ pz24 := by rw [pz24_value]; decide +kernel

theorem terminal_tape (prog : Wide.Family24) (other : Outside) (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTapeC (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size ∈ sizesBC) (hD : W.InDomW c π L)
    (hI : Inv (beforeOut (extractorInput c π L)).M)
    (hO : (beforeOut (extractorInput c π L)).o = #[])
    (hH : XB.HeapHoldsB (beforeOut (extractorInput c π L)).M q) :
    joined prog other c π L = some (terminalWit x q) := by
  obtain ⟨hn, t6, t10⟩ := hT
  rw [joined, ite_eq_left hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz24) h0
  have hzB := parse_regs 0 inp.toArray _ h1
  have hok := sizesBC_ok _ hlen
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
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := fun he =>
    distinct_child _ hlen (toWord_inj_lt hlt (by rw [pz24_value]; decide) (hZ.symm.trans he))
  have hZ0 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 0 := fun he =>
    hok.2.2.2 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_right hZ6] at hz5
  rw [ite_eq_right hZ0] at hzB
  rw [code, show both Wide.decodeH = .seq (parseIR pz24) (.ite rIsK (.ite rIsSz dec24 (elseBC terminal)) wIR) from rfl,
    semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide), semXIR_ite, ite_eq_left hz5, elseBC, semXIR_seq,
    semXIR_ite, ite_eq_left hzB, terminal, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray downward (semXIR inp.toArray frontAllBC (semXIR inp.toArray (parseIR 0)
      (semXIR inp.toArray (parseIR pz24) (initSt (XB.mem6B + mpwX * inp.length))))) = beforeOut inp from rfl]
  rw [terminal_output _ _ hI q hH x.c' x.h t10 t6, hO, Array.toList_empty, List.nil_append, ← hn]
  exact decodeWit_witWords _ (term_fits x q)

#print axioms term_fits
#print axioms distinct_child
#print axioms terminal_tape
end Lvm6.H19.Linked
