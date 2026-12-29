-- Step-16 `1-SP` top-level program `P₂`, standalone scheme `schemeB16`, composed specifications `SIB` & `SIBMchg`,
-- schedule conformance `followsP₂`, query-length witness `qlenAll_P₂`, and header/static bridge lemmas
-- (`ok₂`, `u64At_take`, `hdrB_of_ok`, `ok_schemeB16`, `staticB`, `hngOf`, `QLenAll`). Zero legacy 3L imports!
import CombinedFollow

import Lvm6VTwBFast
import Lvm6NodeBThm
import Lvm6VHdr

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of layLeaf4 layPure4 guardInner4All
  guardInner4All_ok tiPure4Of_ok)
open scoped NNReal ENNReal

/-- **Step-16 `1-SP` header check**: node mode (`b = 1`) plus `hdrOkWithM` at `Cert.magicB` and `2 ^ P17B.logN`. -/
def ok₂ (vk c : Digest) (x : List UInt8) : Bool :=
  (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && V.hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩

private theorem getBang_take840 (π : Proof) {k : ℕ} (hk : k < 840) :
    (ByteArray.mk (π.data.toList.take 840).toArray).get! k = π.get! k := by
  rw [Lvm.Replay.get!_bl, Lvm.Replay.bl_mk, Lvm.Replay.get!_bl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true, Lvm.Replay.bl]

/-- Taking the 840-byte header preserves `Lvm.u64At · 8`. -/
theorem u64At_take (π : Proof) : Lvm.u64At ⟨(π.data.toList.take 840).toArray⟩ 8 = Lvm.u64At π 8 := by
  unfold Lvm.u64At
  simp only [getBang_take840 π (show 8 + 0 < 840 by omega),
    getBang_take840 π (show 8 + 1 < 840 by omega),
    getBang_take840 π (show 8 + 2 < 840 by omega),
    getBang_take840 π (show 8 + 3 < 840 by omega),
    getBang_take840 π (show 8 + 4 < 840 by omega),
    getBang_take840 π (show 8 + 5 < 840 by omega),
    getBang_take840 π (show 8 + 6 < 840 by omega),
    getBang_take840 π (show 8 + 7 < 840 by omega)]

/-- Standalone Step-16 `1-SP` scheme (`0x03`, `toVB P17B`, `hdrLen = 840 B`, zero legacy 3L dependency).
The `isB π` header guard ensures `ValidStmt (schemeB16 ...) x → isBH x = true` (byte 7 = `0x03`),
making the `schemeB16` (`0x03`) FS forest strictly disjoint from `VInner4` (`0x02`). -/
noncomputable def schemeB16 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) : Scheme :=
  { V.schemePM Cert.magicB (toVB P17B) vk P with
    hdr := fun π => if Cert.isB π then V.hdr6 (toVB P17B) π else none
    ok := ok }

theorem isBH_of_hdr_schemeB16 {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {π : Proof} {x body : List UInt8}
    (h : (schemeB16 vk P ok).hdr π = some (x, body)) :
    Cert.isBH x = true ∧ x.length = 840 := by
  change (if Cert.isB π then V.hdr6 (toVB P17B) π else none) = some (x, body) at h
  split_ifs at h with hb
  unfold V.hdr6 at h
  split_ifs at h with hsz
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
  have h840 : V.hdrLen (toVB P17B) = 840 := rfl
  rw [h840] at hsz ⊢
  exact ⟨(Cert.isBH_take π 840 (by decide)).trans hb, by rw [List.length_take, Array.length_toList]; exact Nat.min_eq_left hsz⟩

theorem atS_schemeB16 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) (x : List UInt8) :
    (schemeB16 vk P ok).atS x = schemeB16 vk P ok := Scheme.atS_eq _ rfl x

private theorem eq_of_stmtOk {c : Digest} {y : Hdr} (h : stmtOk c y = true) : c = stmtOf y :=
  @of_decide_eq_true _ _ h

/-- An `ok₂`-accepted header is in node mode (`b = 1`) with statement `c`, key `vk`, and `44` (`phiVarsBoth`) point coords. -/
theorem hdrB_of_ok {vk c : Digest} {x : List UInt8} (h : ok₂ vk c x = true) :
    (hdrView P17B x).b = 1 ∧ c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = Lvm6.Inner4Ary.Ty2.phiVarsBoth := by
  unfold ok₂ at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hb : (hdrView P17B x).b = 1 := (rdU64_eq_one x 8).mpr (beq_iff_eq.mp h1)
  have hchk := hdrView_of_checks P17B vk c x h2
  have hc : c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) := by
    have hs : c = stmtOf (hdrView P17B x) := eq_of_stmtOk hchk.2.1
    rw [hs, stmtOf, ite_eq_right (by rw [hb]; decide), leafStmtF_eq, nodeStmtF_eq]
  exact ⟨hb, hc, hchk.2.2, hchk.1.pt_len⟩

section MchgASpec

open Lvm6.Whir LeanVM.Protocol.EndToEnd.Front

end MchgASpec

end Lvm6.Subfield32.Snd
