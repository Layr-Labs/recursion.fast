-- New for P17F (LEAN stream, milestone 3): `extEq6_at`'s computation without its knowledge certificate: on a log whose
-- `P17` replay gives `(x, h)` and on which the descent holds the stack `pick6 I h`, the extractor outputs
-- `ExtSpec6 I c x h`. The union certificate uses it with the union scheme's replay (`Ex_congrA`).
import Lvm6XDom

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm Lvm.T Lvm.FS
open RecursionFast.WitnessSending (decode)
open scoped NNReal ENNReal

/-- **The extractor's output on a replayed log** (`extEq6_at`'s computation). -/
theorem ex6_some {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} (I : OpeningIface) {descX : XIR} {c : Digest} {π : Proof} {L : Log} {x : List UInt8}
    {h : List Ev} (hS : isS π = true) (hlen : π.size = pz6)
    (hp : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hI : Inv (preOut6 descX (extractorInput c π L)).M) (hO : (preOut6 descX (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)) :
    EX6 descX c π L = some (ExtSpec6 I c x h) := by
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape6 c π L x h hp
  rw [EX6, if_pos hS, Eden, den, extIR6]
  set inp := extractorInput c π L
  -- the parse takes the `S` branch at `|π| = pz6`
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen]; simp only [pz6]; norm_num
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [if_pos hK5] at hk5
  rw [if_pos hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), semXIR_ite,
    if_neg (by rw [hz5]; decide), dec6, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descX (semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6)
    (initSt (mem6 + mpwX * inp.length)))) = preOut6 descX inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17 x).c' (hdrView P17 x).h
    (hdrView P17 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 childFits6 _ _)


end Lvm6.X
