-- New for P17H (LEAN stream, V goal 1): the magic-parametrized walk scheme and its executable driver `VS6M`
-- (`VS6_eq`/`replay_refines` at a magic `m`; at `m := magic6` they are today's).
import Lvm6P17FV
import Lvm6VReplay
import Lvm6VS1Drv

/-!
# The walk scheme at a magic

* **`V.scheme6VM m sh vk dec`**: `scheme6V` with the header check at the magic `m` (`scheme6VM_magic6`).
* **`V.schemePM m sh vk prog`**: `schemeP`'s form (the program `prog` in place of the walk).
* **`V.VS6M_eq`**: the fast driver at the magic `m` is the compiled walk scheme at `m` (`VS6_eq`'s proof through
  `walkH_eq`). **`V.VS6M_refines`** on every log.
* **`V.replay_refinesM`**: the walk with the decision "replay `prog`" refines `prog` (`replay_refines`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The walk scheme at the magic `m`**: `scheme6V` with `ok` the header check `hdrOkWithM m`. -/
def scheme6VM (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) : Scheme :=
  { scheme6V sh vk dec with ok := fun c x => hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩ }

/-- At today's magic the scheme is `scheme6V`. -/
theorem scheme6VM_magic6 (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) :
    scheme6VM magic6 sh vk dec = scheme6V sh vk dec := rfl

/-- **The scheme at the magic `m` with the program `prog`** in place of the walk (`schemeP`'s form). -/
def schemePM (m : List UInt8) (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse) with P := prog }

/-- At today's magic it is `schemeP`. -/
theorem schemePM_magic6 (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) :
    schemePM magic6 sh vk prog = schemeP sh vk prog := rfl

/-- **The fast driver at the magic `m` is the compiled walk scheme at `m`**, for every decision whose executable
form agrees with it on the transcript read off `π` (`VS6_eq` at a magic). -/
theorem VS6M_eq (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool)
    (F : ByteArray → List NV → Bool)
    (hF : ∀ π acc, F π acc = dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (c : Digest) (π : Proof) :
    VS6M m sh F vk c π = (scheme6VM m sh vk dec).V c π := by
  unfold VS6M Scheme.V
  rw [show walkH π sh.levs sh.sched = driveN π sh.levs sh.sched from walkH_eq _ _ _]
  rw [show (scheme6VM m sh vk dec).hdr π = hdr6 sh π from rfl]
  unfold hdr6
  by_cases h : hdrLen sh ≤ π.size
  · rw [if_pos h, if_pos h]
    dsimp only
    have hx : π.extract 0 (hdrLen sh) = ⟨((bl π).take (hdrLen sh)).toArray⟩ :=
      ba_ext (by rw [bl_extract, List.drop_zero, Nat.sub_zero]; rfl)
    have hlen : ((bl π).take (hdrLen sh)).length = hdrLen sh := by
      rw [List.length_take, ← size_bl]; omega
    have henc : (enc6 ((bl π).take (hdrLen sh))).length = hdrLen sh := hlen
    have hpre : (scheme6VM m sh vk dec).preOk c (π.data.toList.take (hdrLen sh)) =
        (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
          decide (32 + hdrLen sh ≤ queryCap)) := by
      show (hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨((bl π).take (hdrLen sh)).toArray⟩ &&
          decide (32 + (enc6 ((bl π).take (hdrLen sh))).length ≤ queryCap)) = _
      rw [henc, leafStmtF_eq, nodeStmtF_eq, hx]
    rw [hpre]
    by_cases hok : (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap)) = true
    · rw [if_pos hok, if_pos hok]
      refine congrArg (OProg.query q0Q) (funext fun a₀ => ?_)
      have hseed : Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh) =
          (scheme6VM m sh vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh)) := by
        apply ba_ext
        rw [bl_append, bl_digestBytes, hx]
        rfl
      rw [hseed]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      erw [Scheme.atS_eq (scheme6VM m sh vk dec) rfl]
      rw [runW_congr (S := scheme6VM m sh vk dec) (T := scheme6V sh vk dec) rfl rfl rfl rfl rfl rfl]
      refine sim_walk sh vk dec π sh.sched [] (fun ns => .ret (F π ns.acc && decide (π.size ≤ ns.off)))
        (fun _ acc => .ret (dec ((bl π).take (hdrLen sh)) acc)) ?_ ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ ?_
      rotate_left
      · intro j hj
        simp only [List.append_nil] at hj ⊢
        show (widths sh.sched).getD (0 + j) 8 = _
        rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]
      intro ns _
      show OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)) =
        OProg.ret (dec ((bl π).take (hdrLen sh)) (ns.acc.map (NV.val π)) && ((bl π).drop ns.off).isEmpty)
      rw [hF, isEmpty_drop_bl]
    · rw [if_neg hok, if_neg hok]
  · rw [if_neg h, if_neg h]

/-- **On every log** the fast driver at the magic `m` and the compiled walk scheme at `m` agree. -/
theorem VS6M_refines (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool)
    (F : ByteArray → List NV → Bool)
    (hF : ∀ π acc, F π acc = dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (L : Log) (c : Digest)
    (π : Proof) : (VS6M m sh F vk c π).runLog L = ((scheme6VM m sh vk dec).V c π).runLog L := by
  rw [VS6M_eq m sh vk dec F hF]

end Lvm6.V

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The walk at the magic `m` refines every program** (`replay_refines` at a magic). -/
theorem replay_refinesM (m : List UInt8) (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool)
    (Lg : Log) (c : Digest) (π : Proof)
    (h : ((scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).V c π).runLog Lg = some true) :
    ((schemePM m sh vk prog).V c π).runLog Lg = some true := by
  rw [Scheme.runLog_V] at h ⊢
  have hhdr : (schemePM m sh vk prog).hdr π =
      (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π := rfl
  rw [hhdr]
  rcases hx : (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π with _ | ⟨x, body⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h
    simp only at h ⊢
    have hpre : (schemePM m sh vk prog).preOk c x =
        (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).preOk c x := rfl
    rw [hpre]
    split at h
    · rename_i hok
      rw [if_pos hok]
      rcases h0 : Lg.find? (fun e => decide (e.1 =
          Lvm.FS.toQ (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).q0)) with _ | e₀
      · rw [h0] at h; simp at h
      · rw [h0, Option.bind_some] at h
        have h0' : Lg.find? (fun e => decide (e.1 = Lvm.FS.toQ (schemePM m sh vk prog).q0)) = some e₀ := h0
        rw [h0', Option.bind_some]
        rcases h1 : Lg.find? (fun e => decide (e.1 =
            (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).seedQ e₀.2 x)) with _ | e₁
        · rw [h1] at h; simp at h
        · rw [h1, Option.bind_some] at h
          have h1' : Lg.find? (fun e => decide (e.1 = (schemePM m sh vk prog).seedQ e₀.2 x)) = some e₁ := h1
          rw [h1', Option.bind_some]
          erw [Scheme.atS_eq (schemePM m sh vk prog) rfl]
          erw [Scheme.atS_eq (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl] at h
          rw [← Scheme.runLog_runW] at h ⊢
          rw [runW_congr (S := schemePM m sh vk prog)
            (T := scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl rfl rfl rfl rfl rfl]
          exact rsim_walk (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) Lg (prog x) sh.levs
            sh.sched _ (kgood_final _ Lg (prog x)) [] [] (prog x) _ _ [] [] body (fun _ => rfl) h
    · simp at h

end Lvm6.V
