-- New for H6 (shape B, helper L1f): the refinement of the final shape-B decision `VSB`: an accepting run of `VSB` on a
-- log is an accepting run, on that log, of shape B's compiled scheme `schemeBU Φ vk P₂ (ok₂ vk)` (any phases `Φ`).
-- `VSB` is the fast driver at `magicB` (`VS6M_refines`), which is `schemePM magicB (toVB P17B)` (`replay_refinesM`);
-- that scheme and `schemeBU` share the header split (both 824 bytes), caps, occupied words, widths, codecs and
-- program, and their header checks agree once `capInB` (the flag) and `b = 1` (the wrapper) hold.
import Lvm6VBFinVSB
import Lvm6UnionBSnd
import Lvm6NodeChild

/-!
# The refinement of `VSB`

* `hdr6_B`, `u64At_take`: the header split and word `b` at shape B.
* **`V_schemeBU_eq`**: on a proof with `b = 1`, with `capInB`, `schemeBU`'s compiled verifier is `schemePM magicB`'s.
* **`refB`**: `VSB` accepting gives `schemeBU` accepting.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- Shape B's header split is `P17`'s (both `hdrLen = 824`). -/
theorem hdr6_B (π : Proof) : V.hdr6 (toVB P17B) π = V.hdr6 (toV P17) π := rfl

/-- Word `b` of the header bytes is the proof's. -/
theorem u64At_take (π : Proof) : Lvm.u64At ⟨(π.data.toList.take 824).toArray⟩ 8 = Lvm.u64At π 8 := by
  rw [Node.u64At_le8, Node.u64At_le8]
  show Q.le8 (π.data.toList.take 824) 8 = Q.le8 π.data.toList 8
  unfold Q.le8
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < 8 := List.mem_range.1 ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 8 + t < 824 by omega, if_true]

section Ref

variable (Φ : Phases) (vk : Digest)

/-- **`schemeBU` is `schemePM magicB`** on a proof whose header check `ok'` is `VS6M magicB`'s (any program). -/
theorem V_schemeBU_gen (prog : List UInt8 → VerifierProgram Bool) (ok' : Digest → List UInt8 → Bool) (c : Digest)
    (π : Proof) (hok : ∀ x body, V.hdr6 (toV P17) π = some (x, body) →
      ok' c x = V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩) :
    (schemeBU Φ vk prog ok').V c π = (V.schemePM Cert.magicB (toVB P17B) vk prog).V c π := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact (UB.V_none (schemeBU Φ vk prog ok') (π := π) e c).trans
      (UB.V_none (V.schemePM Cert.magicB (toVB P17B) vk prog) (π := π) ((hdr6_B π).trans e) c).symm
  · rw [UB.V_some (schemeBU Φ vk prog ok') (π := π) (x := x) e,
      UB.V_some (V.schemePM Cert.magicB (toVB P17B) vk prog) (π := π) (x := x) ((hdr6_B π).trans e)]
    have hpre : (schemeBU Φ vk prog ok').preOk c x = (V.schemePM Cert.magicB (toVB P17B) vk prog).preOk c x := by
      show (ok' c x && _) = (V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩ && _)
      rw [hok x body e]
      rfl
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      erw [Scheme.atS_eq (V.schemePM Cert.magicB (toVB P17B) vk prog) rfl]
      have hrw : ((schemeBU Φ vk prog ok').atS x).rw = (V.schemePM Cert.magicB (toVB P17B) vk prog).rw := by
        funext n
        show max 1 (V.rwOf (sched6B P17B) n) = V.rwOf (sched6B P17B) n
        exact Nat.max_eq_right (V.rwOf_pos _ n)
      exact V.runW_congr (S := (schemeBU Φ vk prog ok').atS x) (T := V.schemePM Cert.magicB (toVB P17B) vk prog)
        hrw rfl rfl rfl rfl rfl (prog x) 0 st [] [] body
    · rfl

/-- **On a proof with `b = 1` and with `capInB`, shape B's compiled verifier is `schemePM magicB`'s.** -/
theorem V_schemeBU_eq (hcap : PhBTab.capInB = true) (c : Digest) (π : Proof) (hb : (Lvm.u64At π 8 == 1) = true) :
    (schemeBU Φ vk P₂ (ok₂ vk)).V c π = (V.schemePM Cert.magicB (toVB P17B) vk P₂).V c π := by
  refine V_schemeBU_gen Φ vk P₂ (ok₂ vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hdr6_some e, u64At_take]
  unfold ok₂
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

/-- **The refinement of `VSB`**: an accepting run of `VSB` is an accepting run of shape B's compiled scheme. -/
theorem refB (L : Log) (c : Digest) (π : Proof) (_hS : isS π = true) (_hB : isB π = true)
    (h : (VSB vk c π).runLog L = some true) : ((schemeBU Φ vk P₂ (ok₂ vk)).V c π).runLog L = some true := by
  unfold VSB bOneB at h
  split at h
  · rename_i hb
    unfold V.VSBspec at h
    split at h
    · rename_i hf
      have hcap : PhBTab.capInB = true := by
        simp only [Bool.and_eq_true] at hf; exact hf.1.2
      rw [V.VS6M_refines Cert.magicB (toVB P17B) vk (fun x acc => V.replay (P₂ x) acc.reverse)
        (ProgB.FBspec V.iBdep V.tyCdep) (fun _ _ => rfl)] at h
      rw [V_schemeBU_eq Φ vk hcap c π hb]
      exact V.replay_refinesM Cert.magicB (toVB P17B) vk P₂ L c π h
    · simp [OProg.runLog] at h
  · simp [OProg.runLog] at h

end Ref

end Lvm6.VB
