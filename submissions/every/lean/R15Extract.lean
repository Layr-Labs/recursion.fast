-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Descends
import Lvm6VHdr
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
open Lvm.T
open Lvm6.Node.R14 (P17T24 shV24)
open Lvm6.X.ScheduleChain

noncomputable def extract24 (x : List UInt8) (h : List Ev) : Wit :=
  let q := Lvm6.H19.logical (pick6 (H19.iface24 P17T24) h)
  witOf6 (hdrView P17T24 x) q (Cert.signedChild24 q) (Cert.leafSig24 q)

theorem witness_phys (x : Hdr) (p : Stack) (a : Signed) (b : Sig) :
    witOf6 x p a b = witOf6 x (Lvm6.H19.logical p) a b := by
  simp only [witOf6, Lvm6.H19.blocks_eq]

theorem eden24_S (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hp : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L)
    (hpin : (H19.iface24 P17T24).pinned h) (hR : RG H19.iface24 H19.GWDc P17T24 h) (hS : isS π = true) :
    Eden mem mpwX extIR24 c π L = some (extract24 x h) := by
  obtain ⟨a, _, hr⟩ := ex_run24 hp
  have hlen : π.size = pz24 := replaySize24 prog hprog hqlen vk π L x a h hr
  obtain ⟨hI, hO, hH⟩ := descends24 prog hprog hqlen mem hm hp hq ht hB hpin hR
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape24 c π L x h hp
  rw [Eden, den, extIR24]
  set inp := extractorInput c π L
  -- the parse takes the `S` branch at `|π| = pz24`
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen, pz24_value]
      decide
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_left hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide), semXIR_ite,
    ite_eq_right (by rw [hz5]; decide), dec24, decodeH, semXIR_seq, semXIR_seq]
  have hpre : semXIR inp.toArray descent (semXIR inp.toArray frontIR24 (semXIR inp.toArray (parseIR pz24)
      (initSt (mem + mpwX * inp.length)))) = stageOut mem c π L := by
    rfl
  rw [hpre]
  rw [outIR24_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17T24 x).c' (hdrView P17T24 x).h
    (hdrView P17T24 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf24 hH, witness_phys]
  exact decodeWit_witWords _ (fits_witOf24 _ _)

#print axioms eden24_S
end Lvm6.X.Wide
