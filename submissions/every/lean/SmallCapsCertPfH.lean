-- Wave 1A H(0) certificate (`SmallCapsCertPfH`): composes `Whir.commitSpec6_W1`, `RideH1.rideBodyH1_doom`,
-- `AsmFrob6.batchOnly6S_spec`, `Whir.openSpec6_W1`, and `X.openGoodC_W1` directly into `SI6GH`, then proves
-- `layered_queriesH_proof`, `layered_final_offH_proof`, `layeredCertH`, `fmtH`, `layered_final_onH_proof`,
-- `layeredCertifiedH_proof`, and `shipCertifiedH_proof`.
import Lvm6VGuardAtH
import Lvm6StmtH
import Lvm6WhirFollow
import Lvm6WhirCommit
import Lvm6WhirIface
import Lvm6XCorrect
import Lvm6VTwFH
import Lvm6MultiaffPhases
import Lvm6RideH1Spec
import Lvm6AsmFrob6
import SmallCapsExpandedH
import SmallCapsHeaderTape
import SmallCapsExtractWords
import Lvm6VHdr
import Lvm6Fmt

set_option autoImplicit false

/-! ## Wave 1A schedule-following, no-grind, and whole-program specification `SI6GH` -/

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped NNReal ENNReal

/-- `whirAt whirP` is `whirP` on a shape with `P17`'s opening constants. -/
private theorem whirAt_keyH {sh : Shape} (hk : openKey sh = true) :
    whirAt Whir.whirP sh = fun cl => Whir.whirP cl :=
  funext fun _ => ite_eq_left hk

/-- The list bound of W1's seam. -/
private theorem listL_I6H : ∀ sh, (Whir.I6 sh).L₀ ≤ sh.L₀ := fun sh => by
  by_cases k : openKey sh = true
  · rw [show Whir.I6 sh = Whir.ID from ite_eq_left k]
    simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at k
    exact k.2.ge
  · rw [show Whir.I6 sh = Whir.Itriv from ite_eq_right k]
    exact Nat.zero_le _

/-- `P17H` has `P17`'s opening constants. -/
private theorem openKey_P17HP : openKey P17H = true := by decide +kernel

/-- The Wave 1A opening follows `P17H`'s opening part. -/
theorem phasesWH_whir_follows (inst : Hdr → Ty.TyInst6) (cl : StackClaim6) :
    Follows ((phasesWH inst).whir P17H cl) (opsOf P17H.levs P17H.openPart) := by
  show Follows (whirAt Whir.whirP P17H cl) _
  rw [whirAt_keyH openKey_P17HP]
  exact Whir.whirP_follows cl

/-- The Wave 1A unified middle phase follows `midItemsH1`. -/
theorem treePhaseH1_follows (inst : Hdr → Ty.TyInst6) (sh : Shape) (x : Hdr) :
    Follows (treePhaseH1 inst sh x) (opsOf sh.levs Lvm6.RideH1.midItemsH1) := by
  unfold treePhaseH1
  split_ifs
  · rw [← List.append_nil (opsOf sh.levs Lvm6.RideH1.midItemsH1)]
    exact Follows.bind' (Lvm6.RideH1.rideBodyH1_follows sh.levs _ _ _ _ _) fun _ ↦ rfl
  · trivial

/-- The Wave 1A batch-only ring phase follows `[.B, .G sh.gRing]`. -/
theorem batchOnly6L_follows (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    Follows (batchOnly6L sh sl st) (opsOf sh.levs [.B, .G sh.gRing]) := by
  unfold batchOnly6L
  have h : opsOf sh.levs [.B, .G sh.gRing] = [] ++ ([.smp] ++ ([.rd, .smp] ++ [])) := rfl
  rw [h]
  exact Follows.bind' (follows_require _) fun _ ↦
    Follows.bind' Lvm6.AsmFrob6.follows_e2Sep fun _ ↦
      Follows.bind' (Lvm6.AsmFrob6.follows_e2Sample sh.gRing) fun _ ↦ rfl

/-- **`PhasesFollowH` at `P17H`** for the Wave 1A phases. -/
theorem phasesFollowWH (inst : Hdr → Ty.TyInst6) : PhasesFollowH (phasesWH inst) P17H :=
  ⟨commit6_follows P17H, treePhaseH1_follows inst P17H, fun _ ↦ rfl, fun _ ↦ rfl,
    batchOnly6L_follows P17H, phasesWH_whir_follows inst⟩

theorem sched6H_split (sh : Shape) : opsOf sh.levs (sched6H sh) =
    opsOf sh.levs sh.commitPart ++ (opsOf sh.levs Lvm6.RideH1.midItemsH1 ++
      ([] ++ ([] ++ (opsOf sh.levs [.B, .G sh.gRing] ++ opsOf sh.levs sh.openPart)))) := by
  simp only [sched6H, Lvm6.RideH1.schedH1, opsOf_append, List.nil_append, List.append_assoc]

/-- **`prog6` follows `sched6H sh`** when every phase follows its part of it. -/
theorem prog6H_sched (Φ : Phases) {sh : Shape} (h : PhasesFollowH Φ sh) (vk : Digest) (x : List UInt8) :
    Follows (prog6 Φ sh vk x) (opsOf sh.levs (sched6H sh)) := by
  rw [sched6H_split]
  refine Follows.bind' h.commit fun c0 ↦ Follows.bind' (h.tree _) fun t ↦
    Follows.bind' (h.sponge _) fun s ↦ Follows.bind' (h.typed _) fun ty ↦
      Follows.bind' (Follows.bind' (o₁ := []) (o₂ := opsOf sh.levs [.B, .G sh.gRing])
        (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl

/-- **The Wave 1A certificate program has no `grind`.** -/
theorem prog6H_noGrind (inst : Hdr → Ty.TyInst6) (vk : Digest) (x : List UInt8) :
    (prog6H inst (whirAt Whir.whirP) P17H vk x).NoGrind :=
  (prog6H_sched (phasesWH inst) (phasesFollowWH inst) vk x).noGrind

/-- `rest6 (phasesWH inst) P17H xh c0` unfolds to `rideBodyH1 >>= require >>= batchOnly6S >>= whirAt whirP`. -/
private theorem rest6_phasesWH (inst : Hdr → Ty.TyInst6) (xh : Hdr) (c0 : StackClaim6) :
    rest6 (phasesWH inst) P17H xh c0 =
      (Lvm6.RideH1.rideBodyH1 (inst xh).Ti (inst xh).pw (inst xh).acc SP.contRows6H xh.h >>= fun out ↦
        VerifierProgram.require (2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀) >>= fun _ ↦
        Lvm6.AsmFrob6.batchOnly6S P17H out.1 (c0 :: out.2) >>= fun cl ↦
        whirAt Whir.whirP P17H cl) := by
  simp only [rest6, phasesWH, phases6H, treePhaseH1, batchJ, stackedOf, List.append_nil,
    ite_eq_left (show P17H.M = 22 ∧ P17H.logN = 17 from ⟨rfl, rfl⟩), bind_assoc, pure_bind]
  congr 1; funext out
  simp only [List.length_cons, List.length_nil]
  congr 1; funext _
  rw [batchOnly6L_eq_S]

open Classical in
/-- **Wave 1A doom branch**: no good candidate after commit ⟹ rejection (`εI`). -/
private noncomputable def doomChainH (inst : Hdr → Ty.TyInst6) (xh : Hdr) (c0 : StackClaim6)
    (h0 : c0.Multiaffine 22) :
    Spec (rest6 (phasesWH inst) P17H xh c0)
      (fun h ↦ JT Whir.I6 P17H c0 h ∧
        Doomed (Whir.I6 P17H).cands (fun q ↦ GoodAll (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H xh q) h)
      (fun b _ ↦ b = false) εI 0 0 :=
  Spec.congr (rest6_phasesWH inst xh c0).symm <|
  (((phaseSpec (I := Whir.I6) P17H
      (Lvm6.RideH1.rideBodyH1_doom (inst xh) SP.contRows6H SP.contRows6H_nodup SP.contRows6H_bounds xh.h)
      (Lvm6.RideH1.rideBodyH1_noCommit _ _ _ _ _) c0 (fun _ ↦ True)).retInv
      (fun out ↦ out.1.Multiaffine 22 ∧ ∀ c ∈ out.2, c.Multiaffine 22)
      (Lvm6.RideH1.rideBodyH1_ma 22 _ _ _ _ _).ret).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.mono fun _ hq ↦ hq.1⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun out ↦
  if hout : out.1.Multiaffine 22 ∧ ∀ c ∈ out.2, c.Multiaffine 22 then
    (Spec.require (c := 2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀)
      (Post := fun _ h ↦ (Doomed (Whir.I6 P17H).cands
          (fun q ↦ (out.1.Holds 22 q ∧ ∀ c ∈ out.2, c.Holds 22 q) ∧ True) h ∧ JT Whir.I6 P17H c0 h) ∧
        2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀ then
      let A : Stack → Prop := fun q ↦ out.1.Holds 22 q ∧ ∀ c ∈ c0 :: out.2, c.Holds 22 q
      let hmaS : ∀ c ∈ c0 :: out.2, c.Multiaffine 22 := fun c hm ↦
        (List.mem_cons.mp hm).elim (fun e ↦ e ▸ h0) (hout.2 c)
      (((Lvm6.AsmFrob6.batchOnly6S_spec P17H out.1 (c0 :: out.2) (by simp at hc ⊢; omega) hout.1 hmaS
          (Whir.I6 P17H).ball (Whir.I6 P17H).pinned (Whir.I6 P17H).ball_append
          (fun h hp ↦ ⟨((Whir.I6 P17H).ball_card h hp).1,
            ((Whir.I6 P17H).ball_card h hp).2.trans (listL_I6H P17H)⟩)).frame
        (fun h ↦ (Whir.I6 P17H).pinned h ∧ (commits h).length = 1 ∧ Doomed (Whir.I6 P17H).ball A h)
        (fun h₀ l hr hj ↦ ⟨(Whir.I6 P17H).pinned_append h₀ l hj.1,
          by rw [VerifierProgram.commits_app, Lvm6.AsmFrob6.batchOnly6S_nc P17H out.1 (c0 :: out.2) h₀ l hr,
              List.append_nil]; exact hj.2.1,
          fun q hq ↦ hj.2.2 q (by rwa [(Whir.I6 P17H).ball_append h₀ l hj.1] at hq)⟩)).mono
        (fun _ hp ↦ ⟨hp.1.2.1, hp.1.2.1, hp.1.2.2.1,
          (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono fun q hq ↦
            ⟨hq.2 c0 (List.mem_cons_self ..), ⟨hq.1, fun c hm ↦ hq.2 c (List.mem_cons_of_mem _ hm)⟩, trivial⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Whir.openSpec6_W1 P17H cl hcl).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, fun q hq hclq ↦ hp.2.2.2 q hq (hp.1.2 q hq hclq)⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hout hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **Wave 1A `ExtAll` branch**: keeps `ExtAll` and adds `RG` (`BatchTie` + `GWDc`). -/
private noncomputable def extChainGH (inst : Hdr → Ty.TyInst6) (x : List UInt8) (c0 : StackClaim6)
    (h0 : c0.Multiaffine 22) :
    Spec (rest6 (phasesWH inst) P17H (hdrView P17H x) c0)
      (ExtT Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x c0)
      (fun b h ↦ b = true →
        ExtAll Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x h ∧
          RG Whir.I6 Whir.GWDc P17H h) εI 0 0 :=
  Spec.congr (rest6_phasesWH inst (hdrView P17H x) c0).symm <|
  ((extTSpec (I := Whir.I6) (SGood := fun _ q ↦ SGood6H q) (TGood := fun x q ↦ Ty.TGood6 (inst x) q) P17H
      (Lvm6.RideH1.rideBodyH1 (inst (hdrView P17H x)).Ti (inst (hdrView P17H x)).pw
        (inst (hdrView P17H x)).acc SP.contRows6H (hdrView P17H x).h)
      (Lvm6.RideH1.rideBodyH1_noCommit _ _ _ _ _) x c0).retInv
      (fun out ↦ out.1.Multiaffine 22 ∧ ∀ c ∈ out.2, c.Multiaffine 22)
      (Lvm6.RideH1.rideBodyH1_ma 22 _ _ _ _ _).ret).bind' fun out ↦
  if hout : out.1.Multiaffine 22 ∧ ∀ c ∈ out.2, c.Multiaffine 22 then
    (Spec.require (c := 2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀)
      (Post := fun _ h ↦ ExtT Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x c0 h ∧
        2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 2 + (c0 :: out.1 :: out.2).length ≤ P17H.J₀ then
      let hmaS : ∀ c ∈ c0 :: out.2, c.Multiaffine 22 := fun c hm ↦
        (List.mem_cons.mp hm).elim (fun e ↦ e ▸ h0) (hout.2 c)
      (((Lvm6.AsmFrob6.batchOnly6S_spec P17H out.1 (c0 :: out.2) (by simp at hc ⊢; omega) hout.1 hmaS
          (Whir.I6 P17H).ball (Whir.I6 P17H).pinned (Whir.I6 P17H).ball_append
          (fun h hp ↦ ⟨((Whir.I6 P17H).ball_card h hp).1,
            ((Whir.I6 P17H).ball_card h hp).2.trans (listL_I6H P17H)⟩)).frame
        (ExtT Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x c0)
        (fun h₀ l hr hj ↦ extT_append P17H x c0 (Lvm6.AsmFrob6.batchOnly6S_nc P17H out.1 (c0 :: out.2) h₀ l hr) hj)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((X.openGoodC_W1 P17H cl).some.frame
        (fun h ↦ ExtAll Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x h ∧
          cl.Multiaffine 22 ∧ BatchTie Whir.I6 P17H cl h)
        (fun h₀ l _ h ↦ ⟨extAll_append P17H x h₀ l h.1, h.2.1, batchTie_append l h.1.1 h.2.2⟩)).mono
        (fun _ hp ↦ ⟨hp.2.1.2, hp.2.1.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (List.mem_cons_self ..))⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hout hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **After the commitment**: `ExtAll` or doom, combined via `Spec.exPre`. -/
private noncomputable def restSpecGH (inst : Hdr → Ty.TyInst6) (x : List UInt8) (c0 : StackClaim6)
    (h0 : c0.Multiaffine 22) :
    Spec (rest6 (phasesWH inst) P17H (hdrView P17H x) c0)
      (fun h ↦ (Whir.I6 P17H).pinned h ∧ (commits h).length = 1 ∧ (Whir.I6 P17H).Tied 22 c0 h)
      (fun b h ↦ b = true →
        ExtAll Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x h ∧
          RG Whir.I6 Whir.GWDc P17H h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre
    (ExtT Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x c0)
    (fun h ↦ JT Whir.I6 P17H c0 h ∧ Doomed (Whir.I6 P17H).cands
      (fun q ↦ GoodAll (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H (hdrView P17H x) q) h))
    fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChainH inst (hdrView P17H x) c0 h0).mono (fun _ h ↦ h)
        (fun b _ hb hb' ↦ by simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainGH inst x c0 h0
  · by_cases he : ExtAll Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x h
    · exact ⟨true, ⟨he, hp.2.1⟩, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **Wave 1A whole-program specification `SI6GH`**: `kcert6At`'s hypothesis `SI` for `schemeOfH (prog6H inst ...)`. -/
noncomputable def SI6GH (inst : Hdr → Ty.TyInst6) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOfH (prog6H inst (whirAt Whir.whirP)) P17H vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true →
        ExtAll Whir.I6 (fun _ q ↦ SGood6H q) (fun x q ↦ Ty.TGood6 (inst x) q) P17H x h ∧
          RG Whir.I6 Whir.GWDc P17H h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (((Whir.commitSpec6_W1 P17H).some.retInv (fun c0 ↦ c0.Multiaffine 22) (commit6_ma P17H).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine 22 then
      (restSpecGH inst x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

end Lvm6.V

/-!
# The wire-side H(0) facts for the certificate glue (Δ6 R-C step 5)

* **`walk_withinFastL`**, **`verifyCompactFastL_cost`**, **`fallbackVerifierL_cost`**, **`runSmallCapsFastL_cost`**:
  the fast decoder at a layout asks at most `queryCosts.walk + 2` queries on the compact branch (the leader's
  `walk_within`, `compactVerifier_cost` on the fast driver) and `y.qS` on the fallback (`fallback_cost`).
* **`layered_queriesH_proof : Stmt.layered_queriesH`**: at H(0) the bound is `max 9440 2413 = 9440 ≤ qVlvm`
  (`queriesH_le`; the compact count charges each opening `2816`, as the leader's).
* **`layered_final_offH_proof : Stmt.layered_final_offH`** (← `layered_final_off`).
* **`rawOfAtH_sizes`**, **`rawOfAtH_size`**, **`rawOfAtH_header`**, **`rawOfAtH_kind`**, **`rawOfAtH_key`**: a wire
  proof and its raw proof at `layoutH` agree on the first `120` bytes (`expandFrontWL layoutH` keeps the packed
  proof's first `888` bytes; `weaveAt layoutH` keeps the front's first `34184`), in the form `kind_transfer` and
  `headerKey_transfer` consume.
* **`accepted_exH`** (← `accepted_ex`, generic in the scheme), **`Ex_hdrP`** (← `Ex_hdr`, generic in the
  `VShape`), **`replay_header_keyH`** (← `replay_header_key` at `schemeOfH _ P17H`; `hdrLen_P17H : 824`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open RecursionFast.Multiproof

/-! ## The fast decoder's queries at a layout -/

/-- `within` on the fast driver (proof helper): `step` asks at most `extra` queries before its continuation. -/
def withinFastL (step : StepFast) (extra : Nat) : Prop :=
  ∀ H b k, (∀ s : DriverFast, ((k s).queries H).length ≤ b) →
    ∀ s : DriverFast, ((step s k).queries H).length ≤ extra + b

/-- **`walk_within` on the fast driver at `y`**: a schedule's walk asks at most `queryCosts.walk` queries before its
continuation. -/
theorem walk_withinFastL (y : Layout) (front : ByteArray) (levs : List Lev) (actions : List Lvm6.V.Item) :
    withinFastL ((primitivesFastL y front levs).walk levs actions) (queryCosts.walk levs actions) := by
  let P := primitivesFastL y front levs
  refine Schedule.walk P queryCosts levs withinFastL ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro H b k hk s
    simpa only [P, primitivesFastL, queryCosts, Nat.zero_add] using hk s
  · intro f g a c hf hg H b k hk s
    have ht := hf H (c + b) _ (hg H b k hk) s
    simpa only [P, primitivesFastL, queryCosts, Nat.add_assoc] using ht
  · intro width H b k hk s
    simp only [P, primitivesFastL, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro chk upd H b k hk s
    simp only [P, primitivesFastL, queryCosts]
    split
    · simp only [OProg.queries, List.length_cons]
      split
      · exact (Nat.add_le_add_right (hk _) 1).trans (by omega)
      · simp [OProg.queries]
    · simp [OProg.queries]
  · intro ht wd H b k hk s
    simp only [P, primitivesFastL, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro H b k hk s
    simpa only [P, primitivesFastL, queryCosts, Nat.zero_add] using hk { s with ps := [] }
  · intro i H b k hk s
    simp only [P, primitivesFastL, queryCosts]
    split
    · rename_i co ht wd frame hc hf
      split
      · simp [OProg.queries]
      · rename_i okay
        rw [OProg.queries_bind, List.length_append]
        have once := openCompressed_queries_le H (ht - capOfL levs ht wd)
          0 (rowTailOfL y front s.fastAcc i).bytes
          (8 * min (occL levs ht wd) wd) (rowTailOfL y front s.fastAcc i).fill s.ps s.read
        have bounded : s.ps.length * (ht - capOfL levs ht wd + 1) ≤ 3072 := by
          have h₁ : s.ps.length ≤ 108 := by omega
          have h₂ : ht - capOfL levs ht wd + 1 ≤ 28 := by omega
          exact (Nat.mul_le_mul h₁ h₂).trans (by decide)
        apply Nat.add_le_add (once.trans bounded)
        split
        · simp [OProg.queries]
        · split
          · split
            · simp [OProg.queries]
            · exact hk _
          · simp [OProg.queries]
    · simp [OProg.queries]

/-- **`compactVerifier_cost` for the fast compact decoder at `y`**. -/
theorem verifyCompactFastL_cost (y : Layout) (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((verifyCompactFastL y shape f vk c π).queries H).length ≤ queryCosts.walk shape.levs shape.sched + 2 := by
  unfold verifyCompactFastL
  split
  · simp [OProg.queries]
  · rename_i front _
    unfold verifyWithFastL
    split
    · dsimp only
      split
      · simp only [OProg.queries, List.length_cons]
        refine Nat.add_le_add_right ?_ 2
        refine (walk_withinFastL y front shape.levs shape.sched H 0 (finishFastL y f) ?_ _).trans (by omega)
        intro s
        unfold finishFastL
        split <;> rfl
      · simp [OProg.queries]
    · simp [OProg.queries]

/-- **`fallback_cost` at `y`**: the fallback asks at most `y.qS` queries. -/
theorem fallbackVerifierL_cost (y : Layout) (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((fallbackVerifierL y shape decision vk c proof).queries H).length ≤ y.qS := by
  unfold fallbackVerifierL
  split
  · dsimp only
    split
    · exact (compareAnswers_count _ _).trans (by simp [physicalOrderL])
    · simp [OProg.queries]
  · simp [OProg.queries]

/-- **`runSmallCaps_cost` at `y`**: the decoder at `y` asks at most the compact walk's cost plus two, or `y.qS`. -/
theorem runSmallCapsFastL_cost (y : Layout) (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((runSmallCapsFastL y shape f vk c π).queries H).length ≤
      max (queryCosts.walk shape.levs shape.sched + 2) y.qS := by
  unfold runSmallCapsFastL
  split
  · exact (verifyCompactFastL_cost ..).trans (le_max_left _ _)
  · exact (fallbackVerifierL_cost ..).trans (le_max_right _ _)

/-- **The H(0) numbers**: the compact bound at `toVH P17H` is `queryCosts.walk + 2 = 9440`, the fallback's `2413`,
both within `qVlvm = 16384`. -/
theorem queriesH_le :
    max (queryCosts.walk (toVAt sched6H P17H).levs (toVAt sched6H P17H).sched + 2) layoutH.qS ≤ qVlvm := by
  decide +kernel

/-- **R-C, `Stmt.layered_queriesH` holds** (`layered_queries` at H(0)). -/
theorem layered_queriesH_proof : Stmt.layered_queriesH := by
  intro vk c p H
  rw [fastVerifierH_at]
  unfold fastVerifierAt
  split
  · exact (runSmallCapsFastL_cost ..).trans queriesH_le
  · simp [OProg.queries]

end Multiproof.SmallCaps

/-! ## `layered_final_off` at H(0) -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Cert Lvm6.V

/-- **R-C, `Stmt.layered_final_offH` holds** (`layered_final_off` at H(0)): without the guard the `S` branch rejects,
and an accepted `W` proof decodes to a witness of the relation. -/
theorem layered_final_offH_proof : Stmt.layered_final_offH := by
  intro irH vk guard L c p pass
  change ((Vwith fastVerifierH vk c p).runLog L = some true) at pass
  change ∃ w, extractLayeredWith fastVerifierH (Eden mem6 mpwX irH) c p L = some w ∧
    Rel ((canonicalLayeredAt fastVerifierH irH).acc vk) c w
  rw [canonicalLayeredAt, submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifierH vk c p kind, fastVerifierH_at, fastVerifierAt,
      dif_neg (show ¬ guard6HG base6H = true from guard)] at pass
    change some false = some true at pass
    cases pass
  · obtain ⟨w, hw, hr⟩ := V_W_runLog fastVerifierH vk c p (Bool.eq_false_iff.mpr kind) pass
    exact ⟨w, by simp only [extractLayeredWith, if_neg kind, hw], hr⟩

end Multiproof.SmallCaps

/-! ## The header of a raw proof at `layoutH` -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X

private theorem push_prefixH (a : ByteArray) (b : UInt8) : a.data.toList <+: (a.push b).data.toList :=
  ⟨[b], by simp [ByteArray.data_push]⟩

private theorem append_prefixH (a b : ByteArray) : a.data.toList <+: (a ++ b).data.toList :=
  ⟨b.data.toList, by simp [ByteArray.data_append]⟩

private theorem pushVals_prefixH (vals : Array UInt64) :
    ∀ (n ci : Nat) (acc : ByteArray), acc.data.toList <+: (pushVals vals n ci acc).data.toList
  | 0, _, _ => List.prefix_refl _
  | n + 1, ci, acc => by
    refine List.IsPrefix.trans ?_ (pushVals_prefixH vals n (ci + 1) _)
    unfold pushWord
    repeat refine List.IsPrefix.trans ?_ (push_prefixH _ _)
    exact List.prefix_refl _

private theorem assembleW_prefixH (packed : ByteArray) (vals : Array UInt64) :
    ∀ (segs : List (Nat × Nat)) (off ci : Nat) (acc : ByteArray),
      acc.data.toList <+: (assembleW packed vals segs off ci acc).data.toList
  | [], _, _, _ => List.prefix_refl _
  | (0, _) :: rest, _, _, _ =>
    (append_prefixH _ _).trans (assembleW_prefixH packed vals rest _ _ _)
  | (1, n) :: rest, _, ci, acc =>
    (pushVals_prefixH vals n ci acc).trans (assembleW_prefixH packed vals rest _ _ _)
  | (_ + 2, _) :: rest, _, _, _ =>
    (append_prefixH _ _).trans (assembleW_prefixH packed vals rest _ _ _)

private theorem extract_zero_of_prefixH {a b : ByteArray} {n : Nat} (h : a.data.toList <+: b.data.toList)
    (hn : n ≤ a.size) : b.extract 0 n = a.extract 0 n := by
  obtain ⟨t, ht⟩ := h
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, ← ht,
    Nat.sub_zero]
  exact List.take_append_of_le_length (by simpa using hn)

/-- **`expandFrontWL layoutH` keeps the packed proof's first bytes**: the H(0) word table starts with a copy of the
packed proof's first `231` words, so the expanded front's first `120` bytes are the packed proof's. -/
theorem expandFrontWL_H_head {π front : Proof} (h : expandFrontWL layoutH π = some front) :
    front.extract 0 120 = π.extract 0 120 ∧ 120 ≤ front.size := by
  unfold expandFrontWL at h
  split at h
  · cases h
  · rename_i hs
    have hsize : π.size = 88376 := Classical.not_not.mp hs
    rw [← Option.some.inj h]
    rw [show layoutH.segs = (0, 111) :: frontSegsH.tail from rfl, assembleW]
    have hp := assembleW_prefixH π (codedValuesWL layoutH π) frontSegsH.tail (0 + 8 * 111) 0
      (ByteArray.emptyWithCapacity 53360 ++ π.extract 0 (0 + 8 * 111))
    have he : ByteArray.emptyWithCapacity 53360 = ByteArray.empty := rfl
    generalize hg : ByteArray.emptyWithCapacity 53360 ++ π.extract 0 (0 + 8 * 111) = acc at hp ⊢
    have hacc : acc = ByteArray.empty ++ π.extract 0 888 := by rw [← hg, he]
    generalize assembleW π (codedValuesWL layoutH π) frontSegsH.tail (0 + 8 * 111) 0 acc = fr at hp ⊢
    have ha : acc.size = 888 := by
      rw [hacc, ByteArray.size_append, ByteArray.size_extract, hsize]
      rfl
    refine ⟨?_, ?_⟩
    · rw [extract_zero_of_prefixH hp (by rw [ha]; omega), hacc]
      apply ByteArray.ext
      apply Array.toList_inj.mp
      simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    · have h3 : acc.size ≤ fr.size := by simpa using hp.length_le
      omega

/-- A proof's header words (tape words `5 … 19`) are its first `120` bytes'. -/
theorem headerWords_of_headH (c : Digest) (p raw : Proof) (L : Log) (hp : 120 ≤ p.size) (hr : 120 ≤ raw.size)
    (h : p.extract 0 120 = raw.extract 0 120) {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 = (extractorInput c raw L).toArray.getD (5+j) 0 := by
  have len : 8*j+8 ≤ 120 := by omega
  have e (b : Proof) (bound : 8*j+8 ≤ b.size) :
      (extractorInput c b L).toArray.getD (5+j) 0 = toWord (ofLE (b.extract (8*j) (8*j+8)).data.toList) := by
    rw [getD_toArray, tape_getD_proof c b L (by omega), ← List.getD_eq_getElem _ 0, alignedWord b bound]
  have s (b : Proof) : b.extract (8*j) (8*j+8) = (b.extract 0 120).extract (8*j) (8*j+8) := by
    rw [ByteArray.extract_extract]
    simp only [Nat.zero_add, Nat.min_eq_left len]
  rw [e p (len.trans hp), e raw (len.trans hr), s p, s raw, h]

/-- **`RawOf.size` at `layoutH`**: the raw proof has the H(0) raw size. -/
theorem rawOfAtH_size {π raw : Proof} (h : RawOfAt layoutH π raw) : raw.size = layoutH.rawBytes := by
  cases h with
  | compact _ _ hr => exact restoredAt_size rawOk_H hr
  | fallback size => rw [ByteArray.size_extract, size]; decide

/-- **`RawOf.packed_or_fallback` at `layoutH`.** -/
theorem rawOfAtH_sizes {π raw : Proof} (h : RawOfAt layoutH π raw) :
    π.size = layoutH.packed ∨ π.size = layoutH.fallbackBytes := by
  cases h with
  | compact size _ _ => exact Or.inl size
  | fallback size => exact Or.inr size

/-- **Both proofs hold a header**: `120` bytes or more (what `kind_transfer` and `headerKey_transfer` ask). -/
theorem rawOfAtH_min {π raw : Proof} (h : RawOfAt layoutH π raw) : 120 ≤ π.size ∧ 120 ≤ raw.size := by
  refine ⟨?_, ?_⟩
  · rcases rawOfAtH_sizes h with a | a <;> rw [a] <;> decide
  · rw [rawOfAtH_size h]; decide

/-- **A wire proof and its raw proof at `layoutH` share their first `120` bytes**: `expandFrontWL layoutH` keeps
the packed proof's and `weaveAt layoutH` the front's (region `0` of `layoutH`), or the raw proof is the fallback's
prefix. -/
theorem rawOfAtH_head {π raw : Proof} (h : RawOfAt layoutH π raw) : π.extract 0 120 = raw.extract 0 120 := by
  cases h with
  | compact _ expanded restored =>
    have r := (restoredAt_region rawOk_H restored (start := 0) (stop := 34184) (dest := 0) (off := 0)
      (len := 120) (by decide) le_rfl (by decide)).1
    simp only [Nat.zero_add, Nat.sub_zero] at r
    rw [r, (expandFrontWL_H_head expanded).1]
  | fallback size =>
    rw [ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rfl

/-- **`RawOf.header` at `layoutH`**: the wire proof's header words are its raw proof's, in the form
`kind_transfer` and `headerKey_transfer` consume. -/
theorem rawOfAtH_header {π raw : Proof} (h : RawOfAt layoutH π raw) (c : Digest) (L : Log) {j : Nat}
    (hj : j < 15) :
    (extractorInput c π L).toArray.getD (5+j) 0 = (extractorInput c raw L).toArray.getD (5+j) 0 :=
  headerWords_of_headH c π raw L (rawOfAtH_min h).1 (rawOfAtH_min h).2 (rawOfAtH_head h) hj

/-- **`kind_transfer` at `layoutH`**: a wire proof is an `S` proof iff its raw proof is. -/
theorem rawOfAtH_kind {π raw : Proof} (h : RawOfAt layoutH π raw) : isS π = isS raw :=
  kind_transfer default π raw [] (fun _ hj => rawOfAtH_header h default [] hj) (rawOfAtH_min h).1
    (rawOfAtH_min h).2

/-- **`headerKey_transfer` at `layoutH`**: a wire proof's header key is its raw proof's. -/
theorem rawOfAtH_key {π raw : Proof} (h : RawOfAt layoutH π raw) : digestAt π 88 = digestAt raw 88 :=
  headerKey_transfer default π raw [] (fun _ hj => rawOfAtH_header h default [] hj) (rawOfAtH_min h).1
    (rawOfAtH_min h).2

end Multiproof.SmallCaps

/-! ## The header key of an extraction at H(0) -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.T Lvm.FS Lvm6 Lvm6.V
open LeanVM.Protocol.Compile (Ev VerifierProgram)

/-- **`accepted_ex`, generic in the scheme** (a copy of the leader's in `SmallCapsCertLogic`, removed
in the swap): an extraction
passes the scheme's header check. -/
theorem accepted_exH {S : Scheme} {c : Digest} {π : Proof} {L : Log} {x : S.Stmt} {h : List Ev}
    (hE : S.Ex (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold Scheme.Ex at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE
    cases hE
  · rw [hh] at hE
    dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE
      cases hE

/-- **`Ex_hdr` at a `VShape`**: the header bytes an extraction of `schemeP shape vk P` replays are the proof's first
`hdrLen shape` bytes. -/
theorem Ex_hdrP {shape : VShape} {vk : Digest} {P : List UInt8 → VerifierProgram Bool} {c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeP shape vk P).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (hdrLen shape) ∧ hdrLen shape ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeP shape vk P).hdr π = hdr6 shape π := rfl
  rw [hh] at hE
  by_cases hs : hdrLen shape ≤ π.size
  · rw [hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [hdr6, if_neg hs] at hE
    cases hE

/-- The H(0) header is `824` bytes (`P17`'s). -/
theorem hdrLen_P17H : hdrLen (toVH P17H) = 824 := by decide +kernel

/-- **`replay_header_key` at H(0)**: an extraction of the H(0) scheme of any program at `P17H` whose header passes
the scheme's check has the key `vk` at byte `88`. -/
theorem replay_header_keyH {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOfH prog P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (ok : (schemeOfH prog P17H vk).ok c x = true) :
    digestAt π 88 = vk := by
  obtain ⟨rfl, hH⟩ := Ex_hdrP ex
  have k := (hdrView_of_ok P17H vk c _ ok).2.2
  change rdD (π.data.toList.take (hdrLen (toVH P17H))) 88 = vk at k
  rw [rdD_eq] at k
  convert k using 1
  apply Vector.ext
  intro i hi
  have wide : 824 ≤ π.data.size := hdrLen_P17H ▸ hH
  have inRaw : 88+i < π.data.size := by omega
  have inHdr : 88+i < (π.data.toList.take (hdrLen (toVH P17H))).toArray.size := by
    rw [List.size_toArray, List.length_take, Array.length_toList, hdrLen_P17H]
    omega
  simp only [digestAt, Vector.getElem_ofFn, ByteArray.get!]
  rw [getElem!_pos π.data (88+i) inRaw, getElem!_pos (π.data.toList.take (hdrLen (toVH P17H))).toArray (88+i) inHdr]
  simp only [List.getElem_toArray, List.getElem_take, Array.getElem_toList]

/-- **The H(0) header key of an extraction** (`replay_header_key ex (accepted_ex ex)` at H(0)). -/
theorem extract_keyH {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOfH prog P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    digestAt π 88 = vk :=
  replay_header_keyH ex (accepted_exH ex)

end Multiproof.SmallCaps

/-!
# The H(0) knowledge certificate (Δ6 step 5)

* **`kcert6At schedOf …`**, **`εFS_kcert6At`**, **`ext_of_availAt`**: T5's `kcert6`, its ledger and `ext_of_avail` at
  the compiled scheme of a schedule map (`schemeOfAt`); the leader's are the instance at `sched6`
  (`kcert6At_sched6`, a control), H(0)'s at `sched6H` (`schemeOfH`).
* **`hdrView_okVH_proof : Stmt.hdrView_okVH`** (S9's header bridge, `hdrView_of_ok` at `P17H`).
* **`layeredEvidenceH g vk`**: the extractor obligations at H(0) (← `layeredEvidence`): no luck, the witness
  `layeredWitnessH (Whir.I6 P17H)`, extraction by S9′ (`node6VH_final`) and the bridge (`fastVerifierH_on_proof`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

section At

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

set_option maxRecDepth 4000 in
/-- **T5 at a schedule map** (`kcert6` at `schemeOfAt schedOf`): `kcertOfInv` with no doom, luck `εI6 + εL6`. -/
noncomputable def kcert6At (schedOf : Shape → List Item) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (sh : Shape) (vk : Digest)
    (SI : ∀ x, Spec ((schemeOfAt schedOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ x, (prog sh vk x).NoGrind) (X : Ext6 (schemeOfAt schedOf prog sh vk) R Ext) :
    KCert (schemeOfAt schedOf prog sh vk) R :=
  kcertOfInv (S := schemeOfAt schedOf prog sh vk) (εI := εI6) (εL := εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (hng x) hr) X.BL X.BL_nil X.BL_read X.BL_commit
    X.BL_group εI6_add_εL6_lt_one X.ext X.extract

variable {schedOf : Shape → List Item} {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape}
  {vk : Digest}
  {SI : ∀ x, Spec ((schemeOfAt schedOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
    (εI6 : ℝ≥0∞) L 0}
  {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOfAt schedOf prog sh vk) R Ext}

set_option maxRecDepth 4000 in
/-- **The ledger at a schedule map**: `εFS (kcert6At …) = 0 + (25·2^-133 + 0) + badCount/2^256 ≤ 2^-128`. -/
theorem εFS_kcert6At : Scheme.εFS (kcert6At schedOf prog sh vk SI hL hng X) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + εL6) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)

/-- **`ext_of_avail` at a schedule map**: on an available log the replayed history satisfies `SI`'s `Ext`. -/
theorem ext_of_availAt {c : Digest} {π : Proof} {L' : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (kcert6At schedOf prog sh vk SI hL hng X) c π L')
    (hE : (schemeOfAt schedOf prog sh vk).Ex (fun _ x h ↦ (x, h)) c π L' = some (x, h)) : Ext x h := by
  obtain ⟨-, -, hμ, hacc⟩ := hA
  obtain ⟨x', h', -, hr, ha, hB, -, -, hEx⟩ := Scheme.final_good _ L' c π hμ hacc
  rw [hEx] at hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (SI x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (SI x').post (LeanVM.Protocol.Compile.VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end At

end Lvm6

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open scoped NNReal

private theorem esc_of_forallH {D : List Ev → Prop} (hD : ∀ h, D h) :
    ∀ (p : VerifierProgram Bool) (h : List Ev), esc D h p = 0
  | .ret true, h => by simp [esc, hD h]
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read k, h => by simp [esc, hD h]
  | .grind b k, h => by simp [esc, hD h]
  | .commit ht w k, h => by simp [esc, hD h]
  | .sample k, h => by simp [esc, esc_of_forallH hD (k _)]
  | .query i ps k, h => by
    simp only [esc]
    split
    · exact esc_of_forallH hD _ _
    · rfl

/-- **S9, the header bridge at H(0), holds** (`hdrView_of_ok` at `P17H`). -/
theorem hdrView_okVH_proof : Stmt.hdrView_okVH := fun vk c x _ h ↦ hdrView_of_ok P17H vk c x h

private theorem pick6_eqH {I : OpeningIface} {h : List Ev} {q : Stack} (hp : I.pinned h) (hq : q ∈ I.cands h) :
    pick6 I h = q :=
  I.pinned_sub h hp (pick6_mem ⟨q, hq⟩) hq

/-- The Wave 1A raw program at the deployed instance (`prog6H` at `inst6H base6H _`, `whirAt Whir.whirP`). -/
noncomputable abbrev progH (g : guard6H = true) : Shape → Digest → List UInt8 → VerifierProgram Bool :=
  prog6H (inst6H base6H (guard6H_ok g)) (whirAt Whir.whirP)

/-- **The extractor obligations at H(0)**: no luck, `layeredWitnessH`, extraction by S9′ (`node6VH_final`). -/
noncomputable def layeredEvidenceH (g : guard6H = true) (vk : Digest) :
    Ext6 (schemeOfH (progH g) P17H vk) (Rel (accV fastVerifierH vk))
      (fun x h ↦ ExtAll Whir.I6 (fun _ q => SGood6H q) (fun x q => Ty.TGood6 (inst6H base6H (guard6H_ok g) x) q)
        P17H x h ∧ RG Whir.I6 Whir.GWDc P17H h) where
  BL _ _ := False
  BL_nil _ := not_false
  BL_read _ _ _ _ := not_false
  BL_commit _ _ _ _ _ := not_false
  BL_group _ _ _ _ _ := by rw [esc_of_forallH (fun _ => not_false)]; exact zero_le
  ext := layeredWitnessH (Whir.I6 P17H)
  extract hok _ _ good _ _ := by
    obtain ⟨⟨pinned, q, candidate, tree, sponge, typed⟩, -⟩ := good
    obtain ⟨hwf, hst, hvk⟩ := hdrView_of_ok P17H vk _ _ hok
    rw [fastVerifierH_on_proof g]
    unfold layeredWitnessH layeredWitnessAt
    rw [pick6_eqH pinned candidate]
    exact Node.Asm.node6VH_final g vk _ _ q hwf hst hvk ⟨tree, sponge, typed⟩

/-- **The Wave 1A knowledge certificate** (`layeredCertH`). -/
noncomputable def layeredCertH (vk : Digest) (g : guard6H = true) :
    KCert (schemeOfH (progH g) P17H vk) (Rel (accV fastVerifierH vk)) :=
  kcert6At sched6H (progH g) P17H vk (SI6GH (inst6H base6H (guard6H_ok g)) vk) zero_le_εI6
    (prog6H_noGrind _ vk) (layeredEvidenceH g vk)

/-- **The Wave 1A ledger**: `εFS (layeredCertH vk g) ≤ 2^-128`. -/
theorem εFS_layeredCertH (vk : Digest) (g : guard6H = true) :
    Scheme.εFS (layeredCertH vk g) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcert6At (hL := zero_le_εI6) (hng := prog6H_noGrind _ vk)

/-- **The Wave 1A message format**. -/
noncomputable def fmtH (vk : Digest) (g : guard6H = true) : Scheme.Fmt (layeredCertH vk g) :=
  fmtOfOps (layeredCertH vk g) offsF capNF offsF_le (by decide) (fun _ => id) 8
    (fun _ => opsOf P17H.levs (sched6H P17H)) (fun _ => V.widths (sched6H P17H)) (fun _ => false)
    (fun x => prog6H_sched (phasesWH _) (phasesFollowWH _) vk x) (fun _ _ => rfl) (fun _ => fmt_P17H)
    fun _ h => by cases h

/-- **R-C, `Stmt.layered_final_onH` holds at `layeredCertH`**, for every extractor IR. -/
theorem layered_final_onH_proof (irH : XIR) : Stmt.layered_final_onH irH layeredCertH := by
  intro eden vk guard L c p hLen μ pass
  change ((Vwith fastVerifierH vk c p).runLog L = some true) at pass
  change ∃ w, extractLayeredWith fastVerifierH (Eden mem6 mpwX irH) c p L = some w ∧
    Rel ((canonicalLayeredAt fastVerifierH irH).acc vk) c w
  rw [canonicalLayeredAt, submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifierH vk c p kind] at pass
    obtain ⟨raw, layout, verified⟩ := expanded_acceptsH_proof guard pass
    have rKind : isS raw = true := (rawOfAtH_kind layout).symm.trans kind
    have alg := refines6H_holds (inst6H base6H (guard6H_ok guard)) (whirAt Whir.whirP) P17H
      vk L c raw rKind verified
    let K := layeredCertH vk guard
    have avail : Avail K c raw L := ⟨rKind, hLen, μ, alg⟩
    obtain ⟨w, ext, rel⟩ := Scheme.final_law K L c raw μ alg
    rw [Ex_map] at ext
    obtain ⟨⟨x, h⟩, ex, rfl⟩ := Option.map_eq_some_iff.mp ext
    by_cases dom : W.InDomW c p L
    · refine ⟨_, ?_, rel⟩
      rw [extractLayeredWith, if_pos kind, if_pos dom]
      exact eden (phasesFollowWH _) rfl ex layout kind dom (Scheme.mu_lt_one μ).1 (ext_of_availAt avail ex)
    · have hk := extract_keyH ex
      obtain ⟨wit, hw, hR⟩ := search_spec_acc
        (fun c' proof hA => sFits_of_acc (S := canonicalLayeredAt fastVerifierH irH) (by change qVlvm ≤ qMax; decide)
          (by rw [canonicalLayeredAt, submissionOf_acc]; exact hA)) ⟨_, rel⟩
      refine ⟨wit, ?_, hR⟩
      rw [extractLayeredWith, if_pos kind, if_neg dom, rawOfAtH_key layout, hk]
      exact hw
  · have no : isS p = false := Bool.eq_false_iff.mpr kind
    obtain ⟨w, hw, hr⟩ := V_W_runLog fastVerifierH vk c p no pass
    exact ⟨w, by rw [extractLayeredWith, if_neg kind, hw], hr⟩

/-! ## The certificate from the route's statements, at any verifier -/

section Generic

variable (VS : SProg) (ir : XIR) {G : Prop} {Sc : Digest → G → Scheme}
  (K : ∀ vk g, KCert (Sc vk g) (Rel (accV VS vk))) (Law : Prop)

/-- **`canonicalSecure` at its slots**: the knowledge soundness of `canonicalLayeredAt VS ir`, from the route's
`layered_final_onAt` under `K` (with a message format `Fmt (K vk g)` and `εFS ≤ 2^-128`), `layered_final_offAt` and
`layered_queriesAt`. -/
theorem canonicalSecureAt (hF : ∀ vk g, Scheme.Fmt (K vk g))
    (hK : ∀ vk g, Scheme.εFS (K vk g) ≤ (2 : ℝ≥0)⁻¹ ^ 128) (eden : Law)
    (hon : Stmt.layered_final_onAt K Law (canonicalLayeredAt VS ir))
    (hoff : Stmt.layered_final_offAt G (canonicalLayeredAt VS ir)) (hq : Stmt.layered_queriesAt VS)
    (vk : Digest) :
    KS (Rel ((canonicalLayeredAt VS ir).acc vk)) ((canonicalLayeredAt VS ir).V vk) (canonicalLayeredAt VS ir).E
      (canonicalLayeredAt VS ir).ε (canonicalLayeredAt VS ir).qV := by
  have queries (H : ByteArray → Digest) (c : Digest) (p : Proof) :
      (((canonicalLayeredAt VS ir).V vk c p).queries H).length ≤ (canonicalLayeredAt VS ir).qV := by
    change ((Vwith VS vk c p).queries H).length ≤ qVlvm
    exact V_queries_le VS H (fun vk c p _ => hq vk c p H) vk c p
  classical
  by_cases hG : G
  · let F := hF vk hG
    let old := Scheme.kstate_of_kcert (K vk hG) F
    let new : KState (Rel ((canonicalLayeredAt VS ir).acc vk)) ((canonicalLayeredAt VS ir).V vk)
        (canonicalLayeredAt VS ir).E (max (Scheme.εFS (K vk hG)) F.εCap) :=
      ⟨old.μ, old.empty, old.step, fun L c π hl hμ hacc =>
        hon eden vk hG L c π hl (Scheme.muC_lt_one hμ).2 hacc⟩
    have hε : (canonicalLayeredAt VS ir).ε = (2 : ℝ≥0)⁻¹ ^ 128 := submissionOf_ε VS _ _
    rw [hε]
    exact (new.mono (max_le (hK vk hG) F.εCap_le)).ks queries
  · let new := KState.zero (R := Rel ((canonicalLayeredAt VS ir).acc vk)) (V := (canonicalLayeredAt VS ir).V vk)
        (E := (canonicalLayeredAt VS ir).E) 0 (hoff vk hG)
    exact (new.mono zero_le).ks queries

/-- **`layeredCertifiedWith` at its slots**: an IR meeting `IrOk y VS ir` and the route's statements give
`Stmt.layeredCertifiedAt Law VS ir` (the certificate of `submissionLayeredAt VS ir` against `declared6`). -/
theorem layeredCertifiedAt_of {y : Layout} (hok : IrOk y VS ir) (hF : ∀ vk g, Scheme.Fmt (K vk g))
    (hK : ∀ vk g, Scheme.εFS (K vk g) ≤ (2 : ℝ≥0)⁻¹ ^ 128)
    (hon : Stmt.layered_final_onAt K Law (canonicalLayeredAt VS ir))
    (hoff : Stmt.layered_final_offAt G (canonicalLayeredAt VS ir)) (hq : Stmt.layered_queriesAt VS) :
    Stmt.layeredCertifiedAt Law VS ir := fun eden ↦ by
  have heq : submissionLayeredAt VS ir = canonicalLayeredAt VS ir := by
    unfold submissionLayeredAt canonicalLayeredAt
    rw [VTw.VwithS_eq, VTw.VwithT_eq]
    rfl
  rw [heq]
  refine ⟨⟨canonicalSecureAt VS ir K Law hF hK eden hon hoff hq, fun vk => ?_, hok.computes, ?_⟩, ?_⟩
  · rw [show (canonicalLayeredAt VS ir).δ = 0 from submissionOf_δ _ _ _]
    exact complete VS _ rfl rfl rfl vk
  · refine ⟨by rw [show (canonicalLayeredAt VS ir).ε = _ from submissionOf_ε _ _ _]; rfl,
      by rw [show (canonicalLayeredAt VS ir).δ = 0 from submissionOf_δ _ _ _]; exact zero_le,
      show qVlvm ≤ 2^16 by decide, fun t => ?_, hok.size⟩
    simp only [canonicalLayeredAt, submissionOf, fuel6, extractorBudget]
    omega
  · refine ⟨?_, by simp [canonicalLayeredAt, submissionOf, declared6], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [canonicalLayeredAt, submissionOf, declared6]
      push_cast
      norm_num
    · simp [canonicalLayeredAt, submissionOf, declared6, fuel6]
    · simp only [declared6, extractorBudget]
      omega

end Generic

/-- **R-C, `Stmt.layeredCertifiedH` holds**: every IR meeting `IrOkH` gets the ship's certificate from its
extraction law. -/
theorem layeredCertifiedH_proof : Stmt.layeredCertifiedH := fun irH hok ↦
  layeredCertifiedAt_of fastVerifierH irH layeredCertH (LayeredEdenLawH irH) hok fmtH εFS_layeredCertH
    (layered_final_onH_proof irH) (layered_final_offH_proof irH) layered_queriesH_proof

/-- **The ship's certificate from its obligations**: `ShipObligH irH` gives `Stmt.shipCertifiedH irH`. -/
theorem shipCertifiedH_proof (irH : XIR) (o : ShipObligH irH) : Stmt.shipCertifiedH irH :=
  layeredCertifiedH_proof irH o.1 o.2

end Multiproof.SmallCaps
