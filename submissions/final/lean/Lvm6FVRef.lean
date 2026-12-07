-- New for P17H (LEAN stream, V goals 4–5): the deployed final branch `VScF` refines the compiled two-shape program
-- at `P17H` (`VScF_refines`), and asks at most `P17H.qS` queries (`queries_VScF`).
import Lvm6FVEq
import Lvm6FVDec
import Lvm6CertPhases

/-!
# The final branch: refinement and query bound

* `prog6_phasesU_P17H`: at `P17H` the twin's and the certificate's two-shape phases have one program.
* **`Cert.VScF_refines`**: an accepting run of `VScF` on a log is an accepting run of the compiled scheme at
  `MAGIC_F` of `prog6 (Φ6U base6 h) P17H` (`VScF_eq`, `VS6M_refines`, `replay_refinesM`).
* `VS6M_queries`, `queriesG`, `VS6M_queriesG`; **`Cert.queries_VScF`**: `VScF` asks at most `P17H.qS` queries.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **At `P17H` the twin's and the certificate's two-shape phases have one program** (both open with `whirPG`). -/
theorem prog6_phasesU_P17H (inst : Hdr → Ty.TyInst6) : prog6 (phasesWU inst) P17H = prog6 (phasesVU inst) P17H := by
  have e : phasesWU inst = { phasesVU inst with whir := whirAtU } := rfl
  rw [e, V.prog6_whir (phasesVU inst) whirAtU (by
    rw [whirAtU_P17H, V.phasesVU_whir_G inst P17H openKeyG_P17H])]

end Lvm6

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS

/-- **The fast driver at the magic `m` asks at most `2 + qOf` queries** (`VS6_queries` at a magic). -/
theorem VS6M_queries (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (H : ByteArray → Digest) : ((VS6M m sh F vk c π).queries H).length ≤ 2 + qOf sh.levs sh.sched := by
  unfold VS6M
  rw [show walkH π sh.levs sh.sched = driveN π sh.levs sh.sched from walkH_eq _ _ _]
  split
  · split
    · simp only [OProg.queries, List.length_cons]
      have := qsim_walk π sh.levs H sh.sched ([], 0) (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off))) 0
        (fun _ _ => by simp [OProg.queries])
        ⟨hdrLen sh, ByteArray.empty, H (Lvm.digestBytes (H q0Q) ++ π.extract 0 (hdrLen sh)),
          [], [], [], 0⟩ rfl
      unfold qOf
      omega
    · simp [OProg.queries]
  · simp [OProg.queries]

/-- **`P17H`'s walk count is within `qS`** (`queriesD` at `P17H`). -/
theorem queriesG : 2 + qOf (toV P17H).levs (sched6 P17H) ≤ P17H.qS := by
  decide +kernel

/-- `VS6M_queries` at `P17H` with `queriesG`. -/
theorem VS6M_queriesG (m : List UInt8) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (H : ByteArray → Digest) : ((VS6M m (toV P17H) F vk c π).queries H).length ≤ P17H.qS := by
  have h := VS6M_queries m (toV P17H) F vk c π H
  rw [toV_sched] at h
  exact Nat.le_trans h queriesG

end Lvm6.V

namespace Lvm6.Cert

open RecursionFast Lvm.T LeanVM.Parameters Lvm.FS
open Lvm6.V (TyBase6 staticOk6 inst6 PT base6 guard6)

/-- **The deployed final branch refines the compiled two-shape program at `P17H`**: an accepting run of `VScF` on
a log is an accepting run, on that log, of the compiled scheme at `MAGIC_F` of `prog6 (Φ6U base6 h) P17H`. -/
theorem VScF_refines (h : guard6 = true) (vk c : Digest) (π : Proof) (L : Log) (_hS : isS π = true)
    (hacc : (VScF vk c π).runLog L = some true) :
    ((V.schemePM V.magicF (toV P17H) vk (prog6 (Φ6U base6 h) P17H vk)).V c π).runLog L = some true := by
  rw [VScF_eq vk c π h, V.VS6M_refines V.magicF (toV P17H) vk
    (fun x acc => V.replay (prog6 (phasesVU (inst6 base6 h)) P17H vk x) acc.reverse)
    (F6 (phasesVU (inst6 base6 h)) P17H vk) (fun _ _ => rfl)] at hacc
  have e : prog6 (Φ6U base6 h) P17H = prog6 (phasesVU (inst6 base6 h)) P17H :=
    prog6_phasesU_P17H (inst6 base6 h)
  rw [e]
  exact V.replay_refinesM V.magicF (toV P17H) vk (prog6 (phasesVU (inst6 base6 h)) P17H vk) L c π hacc

/-- **The final branch asks at most `P17H.qS` queries**, for either value of the guard. -/
theorem queries_VScF (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((VScF vk c π).queries H).length ≤ P17H.qS := by
  unfold VScF
  split
  · exact V.VS6M_queriesG _ _ vk c π H
  · simp [OProg.queries]

end Lvm6.Cert
