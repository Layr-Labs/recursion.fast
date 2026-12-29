-- New for every H(0) (Δ6 step 5, proofs): the H(0) certificate. The H(0) phase facts (← `Lvm6CertPhases`: the
-- sponge spec over `contRows6H`, `PhaseSpecs`, `PhasesFollowH`, no grind), the wire-side glue (← `layered_queries`,
-- `layered_final_off`, the `RawOf` header transfer at `layoutH`, `replay_header_key`/`accepted_ex` without leader
-- data), the knowledge certificate `layeredCertH` (← `kcert6`, `layeredEvidence`, `layeredCert`) and the route's
-- certificate (← `layered_final_on`, `canonicalSecure`, `layeredCertifiedWith`). One module, to save files.
-- Δ6 swap: the leader modules named here as sources (`Lvm6CertPhases`, `SmallCapsCertLogic`) were removed in the swap.
import Lvm6VGuardAtH
import Lvm6StmtH
import Lvm6SpPhase
import Lvm6TyFollows
import Lvm6TyStmt
import Lvm6WhirFollow
import Lvm6WhirCommit
import Lvm6WhirIface
import Lvm6XCorrect
import Lvm6KTreeSpecH
import Lvm6VTwFH
import Lvm6MultiaffPhases
import Lvm6AsmRing
import Lvm6KS6
import Lvm6KLayerH
import SmallCapsExpandedH
import SmallCapsInplace30Facts
import SmallCapsHeaderTape
import SmallCapsExtractWords
import Lvm6VHdr
import Lvm6Fmt

/-!
# The H(0) certificate's phase facts

The leader's `Lvm6CertPhases` (removed in the swap) at H(0), without importing it (nor the controls). The H(0)
phases `phasesWH inst` differ from `phasesW inst` only in the tree phase `K.treeProgS6H` and the sponge phase
`SP.spongePhaseH`; the commitment, typed, ring and opening facts are the leader's, phase-generic.

* **The H(0) sponge phase**: `SP.spongeSpecS6H : Stmt.spongeSpec6 SP.spongePhaseH (fun _ q ↦ SGood6H q)` (the
  leader's `spongeSpecS6` over `contRows6H`: `ksLinkSpecE2` is generic in the rows, with `contRows6H_nodup` and
  `contRows6H_bounds`), `SP.spongePhaseH_follows`, `SP.spongePhaseH_noCommit`.
* **The H(0) tree phase**: `K.treeProgS6H_followsP` (it follows `treePartH`; the control `treeProgS6H_follows`
  re-proved here from private copies of the controls' operation lists), `K.treeProgS6H_noCommit`.
* **`V.phaseSpecsWH_proof`**: `Stmt.phaseSpecsWH inst` at every instance map.
* **`V.phasesFollowWH`**: `PhasesFollowH (phasesWH inst) P17H` (from `V.phasesFollowWH_of` at any shape).
* **`V.prog6H_sched`**, **`V.prog6H_noGrind`**: under `PhasesFollowH`, `prog6` follows `sched6H`, so it has no `grind`;
  at the certificate's phases `prog6H (V.typedV inst) ringPhase6 (whirAt Whir.whirP) P17H vk x` has none.
* **`V.openGoodWH`**: `Stmt.openGoodC Whir.GWDc (phasesWH inst).whir` (the leader's `X.openGoodC_W1`).
-/

set_option autoImplicit false

/-! ## The H(0) sponge phase -/

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The H(0) sponge body in season 1's doom shape** (`bodySpec` over `contRows6H`): multi-segment caller and core
with the link relation carried, the link over `contRows6H` with the caller's claims carried, then the placement. -/
noncomputable def bodySpecH (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyH (Doomed C (fun q ↦ V.SGood6H (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 12 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf (stk q))
      (fun q ↦ yOf (stk q))
      (fun q ↦ Lvm.KG.SpongeLink 12 contRows6H (spOf (stk q)) (fun i l ↦ yOf (stk q) l i)
        (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (mOf (stk q)) (xOf (stk q))) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 12 o then
    ((ksLinkSpecE2 hst hcard 12 10 (by norm_num) contRows6H contRows6H_nodup contRows6H_bounds
        (fun q ↦ spOf (stk q)) (fun q x l ↦ yOf (stk q) l x) (fun q ↦ mOf (stk q))
        (fun q ↦ xOf (stk q)) (fun q ↦ KB.SpongeClaimsB 12 25 (spOf (stk q)) (yOf (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
        (spS o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holds hs hd.1 hH).1, (claims_of_holds hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The H(0) sponge obligation**: `Stmt.spongeSpec6 spongePhaseH` with the relation `SGood6H`. -/
theorem spongeSpecS6H : Stmt.spongeSpec6 spongePhaseH (fun _ q ↦ V.SGood6H q) := by
  intro sh x
  unfold spongePhaseH
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨bodySpecH hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

theorem spongeBodyH_follows (L : List V.Lev) :
    Follows spongeBodyH (opsOf L (KB.spItemsB 12 ++ QK.linkItems 12)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 12))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 12 (by norm_num)) fun _ ↦
    Follows.bind' (QK.ksLink_follows L 12 10 contRows6H) fun _ ↦ rfl

/-- **The H(0) sponge phase follows `Shape.spongePart`** at every shape. -/
theorem spongePhaseH_follows (sh : Shape) (x : Hdr) :
    Follows (spongePhaseH sh x) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhaseH
  split_ifs with hs
  · rw [hs.2, spongePart_P17]
    exact spongeBodyH_follows sh.levs
  · trivial

/-- **The H(0) sponge phase commits nothing.** -/
theorem spongePhaseH_noCommit (sh : Shape) (x : Hdr) : Stmt.noCommit (spongePhaseH sh x) := by
  unfold spongePhaseH
  split_ifs
  · refine QK.nc_of_follows (spongeBodyH_follows []) (QK.ops_nocap [] _ ?_)
    refine QK.allS_append ?_ ?_
    · rw [KB.spItemsB_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (by simp [QK.AllS, QK.simpleB])
          (QK.allS_append (KB.allS_headB 12) (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _)
            (by simp [QK.AllS, QK.simpleB]))))
    · rw [QK.linkItems_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))
  · intro _ _ hl
    exact VerifierProgram.NoCommit.reach_commits (show VerifierProgram.NoCommit VerifierProgram.fail from trivial) hl

end Lvm6.SP

/-! ## The H(0) tree phase -/

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack

/-- The operations of one unpacked H(0) layer with an `n`-coordinate claim point. -/
private def layerOpsHP (n : ℕ) : List Op :=
  prOps n ++ (scOps 2 6 ++ (scOps 1 3 ++ (List.replicate 2 .rd ++ [.rd, .smp])))

private theorem fq_layerTailHP (claim : KClaim E2) (point pHi : List E2) (lv : List E2 × E2) (n : ℕ)
    (h : point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layerTailH claim point pHi lv)
      (List.replicate 2 .rd ++ [.rd, .smp]) := by
  unfold layerTailH
  exact (fq_e2Reads 2).bind fun _ _ ↦ (fq_e2Sample _).bind_pure fun _ _ ↦ h

private theorem fq_layer6HP (step : ℕ) (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layer6H step claim) (layerOpsHP n) := by
  subst h
  unfold layer6H
  exact (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
    (fq_sumcheckE2 _ 2 6 vp.1).bind fun zv _ ↦ (fq_sumcheckE2 _ 1 3 zv.2).bind fun lv _ ↦
      fq_layerTailHP claim vp.2 zv.1 lv _ hvp

private theorem fq_layers6HP : ∀ (steps : List ℕ) (claim : KClaim E2) (n : ℕ),
    claim.point.length = n → FollowsQ (fun c : KClaim E2 ↦ c.point.length = n)
      (layers6H steps claim) (List.replicate steps.length (layerOpsHP n)).flatten
  | [], _, _, h => ⟨rfl, h⟩
  | step :: steps, claim, n, h => by
    simp only [layers6H]
    exact (fq_layer6HP step claim n h).bind fun c hc ↦ fq_layers6HP steps c n hc

private theorem fq_treeLayersHP (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (treeLayersH claim)
      (layerOps n ++ (List.replicate 23 (layerOpsHP n)).flatten) := by
  have h23 := fq_layers6HP (List.range' 1 23)
  simp only [List.length_range'] at h23
  unfold treeLayersH
  exact (fq_layer6K 0 claim n h).bind fun c hc ↦ h23 c n hc

/-- The operations of rows 6–8 at unpacked H(0). -/
private def headOpsHP (κ : ℕ) : List Op :=
  (.rd :: .smp :: List.replicate 4 .smp) ++ (layerOps κ ++ (List.replicate 23 (layerOpsHP κ)).flatten)

private theorem fq_kHead6HP (κ : ℕ) (inst output : List E2) (hinst : inst.length = κ) :
    FollowsQ (fun _ ↦ True) (kHead6H inst output) (headOpsHP κ) := by
  unfold kHead6H
  exact ((fq_gPoint _ 4).bind fun _ _ ↦
    (fq_treeLayersHP _ κ (by simp only [firstClaimT, hinst])).bind_pure
      fun _ _ ↦ trivial).cast (by simp only [headOpsHP, List.replicate_succ])

/-- The operations of `treeProgH (N + 1)`. -/
private def treeOpsHP (N : ℕ) : List Op :=
  List.replicate 4 .rd ++ ((.rd :: .smp :: List.replicate (N - 1) .smp) ++ (List.replicate 8 .rd ++
    ([.rd, .smp] ++ (List.replicate 21 .rd ++ (headOpsHP (N + 1) ++ endOps)))))

private theorem fq_treeProgHP (N : ℕ) (hN : 1 ≤ N) :
    FollowsQ (fun _ ↦ True) (treeProgH (N + 1)) (treeOpsHP N) := by
  unfold treeProgH
  rw [show N + 1 - 2 = N - 1 by omega]
  exact (fq_kReads 4).bind fun _ _ ↦ (fq_gPoint _ (N - 1)).bind fun ρ hρ ↦
    (fq_e2Reads 8).bind fun _ _ ↦ (fq_e2Sample _).bind fun u _ ↦ (fq_e2Reads 21).bind fun _ _ ↦
      (fq_kHead6HP (N + 1) (u :: ρ) _ (by simp only [List.length_cons]; omega)).bind fun hd _ ↦
        (fq_treeEnd6 (N + 1) hd.claim).bind_pure fun _ _ ↦ trivial

private theorem treePartH_opsP (sh : Lvm6.Shape) (h : TreeShapeOK sh) :
    opsOf sh.levs sh.treePartH = treeOpsHP sh.logN := by
  obtain ⟨hκ, hl, hnr, hr⟩ := h
  simp only [Lvm6.Shape.treePartH, Lvm6.Shape.keccakCoreNoRmfeH, Lvm6.Shape.layerNoRmfe, Lvm6.Shape.layerNoRmfeH,
    hκ, hl, hnr, hr, Lvm6.rnd, opsOf_append, opsOf_rep, opsOf_cons', opsOf_nil, item_E, item_K, item_G, item_D,
    treeOpsHP, headOpsHP, endOps, layerOps, layerOpsHP, scOps, prOps, ↓reduceIte,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- **The H(0) tree phase follows `treePartH`** at every shape (`PhasesFollowH.tree`). -/
theorem treeProgS6H_followsP (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Follows (treeProgS6H sh x) (opsOf sh.levs sh.treePartH) := by
  unfold treeProgS6H
  split_ifs with h1 h2
  · rw [treePartH_opsP sh h1]
    exact ((fq_treeProgHP sh.logN (by omega)).bind_pure (R := fun _ ↦ True) fun _ _ ↦ trivial).follows
  · trivial
  · trivial

/-- An operation list of reads and draws only. -/
private def RdSmp (os : List Op) : Prop := ∀ o ∈ os, o = .rd ∨ o = .smp

private theorem rs_app {a b : List Op} (ha : RdSmp a) (hb : RdSmp b) : RdSmp (a ++ b) :=
  fun o h ↦ (List.mem_append.1 h).elim (ha o) (hb o)

private theorem rs_rep {o₀ : Op} (h : o₀ = .rd ∨ o₀ = .smp) (n : ℕ) : RdSmp (List.replicate n o₀) :=
  fun _ ho ↦ (List.eq_of_mem_replicate ho) ▸ h

private theorem rs_flat {l : List Op} (h : RdSmp l) (n : ℕ) : RdSmp (List.replicate n l).flatten := fun o ho ↦ by
  obtain ⟨l', hl', ho'⟩ := List.mem_flatten.1 ho
  rw [List.eq_of_mem_replicate hl'] at ho'
  exact h o ho'

private theorem rs_cons {o₀ : Op} {l : List Op} (h₀ : o₀ = .rd ∨ o₀ = .smp) (h : RdSmp l) : RdSmp (o₀ :: l) :=
  fun o ho ↦ (List.mem_cons.1 ho).elim (fun e ↦ e ▸ h₀) (h o)

private theorem rs_nil : RdSmp [] := fun _ h ↦ absurd h List.not_mem_nil

private theorem rs_rs : RdSmp [.rd, .smp] := rs_cons (Or.inl rfl) (rs_cons (Or.inr rfl) rs_nil)

private theorem rs_scOps (c n : ℕ) : RdSmp (scOps c n) := rs_flat (rs_app (rs_rep (Or.inl rfl) _) rs_rs) n

private theorem rs_prOps (n : ℕ) : RdSmp (prOps n) := rs_flat (rs_app (rs_rep (Or.inl rfl) _) rs_rs) n

private theorem rs_layerOps (n : ℕ) : RdSmp (layerOps n) :=
  rs_app (rs_prOps n) (rs_app (rs_scOps 2 11) (rs_app (rs_rep (Or.inl rfl) _) rs_rs))

private theorem rs_layerOpsHP (n : ℕ) : RdSmp (layerOpsHP n) :=
  rs_app (rs_prOps n) (rs_app (rs_scOps 2 6) (rs_app (rs_scOps 1 3) (rs_app (rs_rep (Or.inl rfl) _) rs_rs)))

private theorem rs_treeOpsHP (N : ℕ) : RdSmp (treeOpsHP N) :=
  rs_app (rs_rep (Or.inl rfl) _) (rs_app (rs_cons (Or.inl rfl) (rs_cons (Or.inr rfl) (rs_rep (Or.inr rfl) _)))
    (rs_app (rs_rep (Or.inl rfl) _) (rs_app rs_rs (rs_app (rs_rep (Or.inl rfl) _)
      (rs_app (rs_app (rs_cons (Or.inl rfl) (rs_cons (Or.inr rfl) (rs_rep (Or.inr rfl) _)))
        (rs_app (rs_layerOps _) (rs_flat (rs_layerOpsHP _) _)))
        (rs_app (rs_scOps 1 4) (rs_app (rs_rep (Or.inl rfl) _) rs_nil)))))))

/-- **The H(0) tree phase commits nothing**: it follows reads and draws only. -/
theorem treeProgS6H_noCommit (sh : Lvm6.Shape) (x : Lvm6.Hdr) : Stmt.noCommit (treeProgS6H sh x) := by
  have h : (treeProgS6H sh x).NoCommit := by
    unfold treeProgS6H
    split_ifs with h1 h2
    · refine ((fq_treeProgHP sh.logN (by omega)).bind_pure (R := fun _ ↦ True) fun _ _ ↦ trivial).follows.noCommit
        fun ht w hm ↦ ?_
      rcases rs_treeOpsHP _ _ hm with h | h <;> cases h
    · trivial
    · trivial
  exact fun _ _ hl ↦ h.reach_commits hl

end Lvm6.K

/-! ## The H(0) certificate's phases -/

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- `whirAt whirP` is `whirP` on a shape with `P17`'s opening constants (copy of `whirAt_key`). -/
private theorem whirAt_keyH {sh : Shape} (hk : openKey sh = true) :
    whirAt Whir.whirP sh = fun cl => Whir.whirP cl :=
  funext fun _ => ite_eq_left hk

/-- The list bound of W1's seam (copy of `listL_I6`). -/
private theorem listL_I6H : ∀ sh, (Whir.I6 sh).L₀ ≤ sh.L₀ := fun sh => by
  by_cases k : openKey sh = true
  · rw [show Whir.I6 sh = Whir.ID from ite_eq_left k]
    simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at k
    exact k.2.ge
  · rw [show Whir.I6 sh = Whir.Itriv from ite_eq_right k]
    exact Nat.zero_le _

/-- **R-A, the H(0) phase statements** (`Stmt.phaseSpecsWH`, proved): the leader's commitment, typed, ring and
opening statements, the H(0) tree (`treeSpecS6H`) and sponge (`spongeSpecS6H`) phases. -/
theorem phaseSpecsWH_proof (inst : Hdr → Ty.TyInst6) : Stmt.phaseSpecsWH inst :=
  ⟨Whir.commitSpec6_W1, K.treeSpecS6H, SP.spongeSpecS6H, fun sh x => Ty.typedSpec6 sh (inst x), ringSpec6_asm,
    Whir.openSpec6_W1, listL_I6H, K.treeProgS6H_noCommit, SP.spongePhaseH_noCommit,
    fun sh x => Ty.typedPhase6_noCommit sh (inst x), ringPhase6_noCommit, commit6_ma, treeProgS6H_ma,
    spongePhaseH_ma, typedPhase6_ma_at inst⟩

/-- `P17H` has `P17`'s opening constants. -/
private theorem openKey_P17HP : openKey P17H = true := by decide +kernel

/-- The H(0) certificate's opening follows `P17H`'s opening part (`whirAt whirP` is `whirP` there). -/
theorem phasesWH_whir_follows (inst : Hdr → Ty.TyInst6) (cl : StackClaim6) :
    Follows ((phasesWH inst).whir P17H cl) (opsOf P17H.levs P17H.openPart) := by
  show Follows (whirAt Whir.whirP P17H cl) _
  rw [whirAt_keyH openKey_P17HP]
  exact Whir.whirP_follows cl

/-- **`PhasesFollowH`** for the H(0) certificate's phases at a shape with `P17`'s typed sub-schedules whose opening
follows its part. -/
theorem phasesFollowWH_of (inst : Hdr → Ty.TyInst6) {sh : Shape} (hsub : sh.subT = subT17)
    (hw : ∀ cl, Follows ((phasesWH inst).whir sh cl) (opsOf sh.levs sh.openPart)) :
    PhasesFollowH (phasesWH inst) sh :=
  ⟨commit6_follows sh, K.treeProgS6H_followsP sh, SP.spongePhaseH_follows sh,
    fun x ↦ Ty.typedPhase6_follows sh hsub (inst x), ringPhase6_follows sh, hw⟩

/-- **`PhasesFollowH` at `P17H`** for the H(0) certificate's phases at every instance map. (Stated through
`phasesFollowWH_of`: building the structure at the literal `P17H` directly sends the elaborator into the sponge
phase's shape test and overflows `maxRecDepth`.) -/
theorem phasesFollowWH (inst : Hdr → Ty.TyInst6) : PhasesFollowH (phasesWH inst) P17H :=
  phasesFollowWH_of inst rfl (phasesWH_whir_follows inst)

theorem sched6H_split (sh : Shape) : opsOf sh.levs (sched6H sh) =
    opsOf sh.levs sh.commitPart ++ (opsOf sh.levs sh.treePartH ++ (opsOf sh.levs sh.spongePart ++
      (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus) ++ (opsOf sh.levs sh.ringPart ++
        opsOf sh.levs sh.openPart)))) := by
  simp only [sched6H, opsOf_append, List.append_assoc]

/-- **`prog6` follows `sched6H sh`** when every phase follows its part of it (`prog6_sched` at H(0)). -/
theorem prog6H_sched (Φ : Phases) {sh : Shape} (h : PhasesFollowH Φ sh) (vk : Digest) (x : List UInt8) :
    Follows (prog6 Φ sh vk x) (opsOf sh.levs (sched6H sh)) := by
  rw [sched6H_split]
  refine Follows.bind' h.commit fun c0 ↦ Follows.bind' (h.tree _) fun t ↦
    Follows.bind' (h.sponge _) fun s ↦ Follows.bind' (h.typed _) fun ty ↦
      Follows.bind' (Follows.bind' (o₁ := []) (o₂ := opsOf sh.levs sh.ringPart)
        (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl

/-- **The H(0) certificate's program has no `grind`** (the knowledge certificate's `hng` at H(0)). -/
theorem prog6H_noGrind (inst : Hdr → Ty.TyInst6) (vk : Digest) (x : List UInt8) :
    (prog6H (V.typedV inst) ringPhase6 (whirAt Whir.whirP) P17H vk x).NoGrind :=
  (prog6H_sched (phasesWH inst) (phasesFollowWH inst) vk x).noGrind

/-- **The opening's good-history facts** (`HG`) for the H(0) certificate's phases. -/
theorem openGoodWH (inst : Hdr → Ty.TyInst6) : Stmt.openGoodC Whir.GWDc (phasesWH inst).whir :=
  X.openGoodC_W1

end Lvm6.V

/-!
# The wire-side H(0) facts for the certificate glue (Δ6 R-C step 5)

* **`walk_withinFastL`**, **`verifyCompactFastL_cost`**, **`fallbackVerifierL_cost`**, **`runSmallCapsFastL_cost`**:
  the fast decoder at a layout asks at most `queryCosts.walk + 2` queries on the compact branch (the leader's
  `walk_within`, `compactVerifier_cost` on the fast driver) and `y.qS` on the fallback (`fallback_cost`).
* **`layered_queriesH_proof : Stmt.layered_queriesH`**: at H(0) the bound is `max 9440 2525 = 9440 ≤ qVlvm`
  (`queriesH_le`; the compact count charges each opening `2816`, as the leader's).
* **`layered_final_offH_proof : Stmt.layered_final_offH`** (← `layered_final_off`).
* **`rawOfAtH_sizes`**, **`rawOfAtH_size`**, **`rawOfAtH_header`**, **`rawOfAtH_kind`**, **`rawOfAtH_key`**: a wire
  proof and its raw proof at `layoutH` agree on the first `120` bytes (`expandFrontWL layoutH` keeps the packed
  proof's first `888` bytes; `weaveAt layoutH` keeps the front's first `41928`), in the form `kind_transfer` and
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
          have h₁ : s.ps.length ≤ 128 := by omega
          have h₂ : ht - capOfL levs ht wd + 1 ≤ 24 := by omega
          exact Nat.mul_le_mul h₁ h₂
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
    split
    · unfold verifyWithFastL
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

/-- **The H(0) numbers**: the compact bound at `toVH P17H` is `queryCosts.walk + 2 = 9440`, the fallback's `2525`,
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
    have hsize : isCompactSizeH layoutH π.size := Classical.not_not.mp hs
    have hmin : 76424 ≤ π.size := hsize.1
    rw [← Option.some.inj h]
    rw [show layoutH.segs = (0, 111) :: frontSegsH.tail from rfl, assembleW]
    have hp := assembleW_prefixH π (codedValuesWL layoutH π) frontSegsH.tail (0 + 8 * 111) 0
      (ByteArray.emptyWithCapacity 53360 ++ π.extract 0 (0 + 8 * 111))
    have he : ByteArray.emptyWithCapacity 53360 = ByteArray.empty := rfl
    generalize hg : ByteArray.emptyWithCapacity 53360 ++ π.extract 0 (0 + 8 * 111) = acc at hp ⊢
    have hacc : acc = ByteArray.empty ++ π.extract 0 888 := by rw [← hg, he]
    generalize assembleW π (codedValuesWL layoutH π) frontSegsH.tail (0 + 8 * 111) 0 acc = fr at hp ⊢
    have ha : acc.size = 888 := by
      rw [hacc, ByteArray.size_append, ByteArray.size_extract]
      change 0 + (min 888 π.size - 0) = 888
      omega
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
    isCompactSizeH layoutH π.size ∨ π.size = layoutH.fallbackBytes := by
  cases h with
  | compact size _ _ => exact Or.inl size
  | fallback size => exact Or.inr size

/-- **Both proofs hold a header**: `120` bytes or more (what `kind_transfer` and `headerKey_transfer` ask). -/
theorem rawOfAtH_min {π raw : Proof} (h : RawOfAt layoutH π raw) : 120 ≤ π.size ∧ 120 ≤ raw.size := by
  refine ⟨?_, ?_⟩
  · rcases rawOfAtH_sizes h with a | a
    · have h1 : 76424 ≤ π.size := a.1; omega
    · rw [a]; decide
  · rw [rawOfAtH_size h]; decide

/-- A view of the header only. The recovery log stays indexed by the original physical length. -/
def canonHead (p : Proof) : Proof :=
  if p.size = layoutH.fallbackBytes then p else Inplace30.restoreHead p

theorem rawOfAtH_long {π raw : Proof} (h : RawOfAt layoutH π raw) : 1072 ≤ π.size := by
  rcases rawOfAtH_sizes h with a | a
  · exact (show 1072 ≤ minPackedH by decide).trans a.1
  · rw [a]; decide

theorem canonHead_size {π : Proof} (hp : 1072 ≤ π.size) : (canonHead π).size = π.size := by
  unfold canonHead
  split
  · rfl
  · exact Inplace30.restoreHead_size π hp

theorem canonHead_compact {π : Proof} (hp : isCompactSizeH layoutH π.size) :
    canonHead π = Inplace30.restoreHead π := by
  have lt : π.size < layoutH.fallbackBytes := lt_of_le_of_lt hp.2 (by decide)
  exact if_neg (Nat.ne_of_lt lt)

theorem rawOfAtH_head {π raw : Proof} (h : RawOfAt layoutH π raw) :
    (canonHead π).extract 0 120 = raw.extract 0 120 := by
  cases h with
  | compact size expanded restored =>
    have r := (restoredAt_region rawOk_H restored (start := 0) (stop := 41928) (dest := 0) (off := 0)
      (len := 120) (by decide) le_rfl (by decide)).1
    simp only [Nat.zero_add, Nat.sub_zero] at r
    rw [canonHead_compact size, r, (expandFrontWL_H_head expanded).1]
  | fallback size =>
    rw [canonHead, if_pos size, ByteArray.extract_extract]
    simp only [Nat.zero_add]
    rfl

theorem rawOfAtH_head_min {π raw : Proof} (h : RawOfAt layoutH π raw) : 120 ≤ (canonHead π).size := by
  rw [canonHead_size (rawOfAtH_long h)]
  exact (rawOfAtH_min h).1

theorem rawOfAtH_header {π raw : Proof} (h : RawOfAt layoutH π raw) (c : Digest) (L : Log) {j : Nat}
    (hj : j < 15) :
    (extractorInput c (canonHead π) L).toArray.getD (5+j) 0 = (extractorInput c raw L).toArray.getD (5+j) 0 :=
  headerWords_of_headH c _ raw L (rawOfAtH_head_min h) (rawOfAtH_min h).2 (rawOfAtH_head h) hj

theorem rawOfAtH_kind {π raw : Proof} (h : RawOfAt layoutH π raw) (hs : isS π = true) : isS raw = true := by
  rw [← kind_transfer default (canonHead π) raw [] (fun _ hj => rawOfAtH_header h default [] hj)
    (rawOfAtH_head_min h) (rawOfAtH_min h).2]
  unfold canonHead
  split
  · exact hs
  · exact Inplace30.restoreHead_isS π hs

theorem rawOfAtH_key {π raw : Proof} (h : RawOfAt layoutH π raw) : digestAt π 88 = digestAt raw 88 := by
  rw [← headerKey_transfer default (canonHead π) raw [] (fun _ hj => rawOfAtH_header h default [] hj)
    (rawOfAtH_head_min h) (rawOfAtH_min h).2]
  unfold canonHead
  split
  · rfl
  · exact (Inplace30.restoreHead_key π).symm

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

/-- The H(0) raw program at the deployed instance (`prog6H` at V's typed phase of `inst6H base6H _`, ring
switching and the shape-keyed opening): the program of `Stmt.layered_final_onH`'s scheme. -/
noncomputable abbrev progH (g : guard6H = true) : Shape → Digest → List UInt8 → VerifierProgram Bool :=
  prog6H (V.typedV (inst6H base6H (guard6H_ok g))) ringPhase6 (whirAt Whir.whirP)

/-- **The extractor obligations at H(0)** (← `layeredEvidence`): no luck; the witness `layeredWitnessH` at W1's
seam; extraction from S9′ (`node6VH_final`) through the bridge (`fastVerifierH_on_proof`). -/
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

/-! ## `layered_final_on` at H(0), from the phase facts -/

/-- **The H(0) knowledge certificate from its phase facts** (`layeredCert` at H(0) with its inputs as arguments):
`kcert6At sched6H` of the deployed raw program, with `SI6G` of the phase statements and `layeredEvidenceH`. -/
noncomputable def layeredCertHWith (g : guard6H = true) (vk : Digest)
    (HP : Stmt.phaseSpecsWH (inst6H base6H (guard6H_ok g)))
    (HG : Stmt.openGoodC Whir.GWDc (phasesWH (inst6H base6H (guard6H_ok g))).whir)
    (hng : ∀ x, (progH g P17H vk x).NoGrind) :
    KCert (schemeOfH (progH g) P17H vk) (Rel (accV fastVerifierH vk)) :=
  kcert6At sched6H (progH g) P17H vk (SI6G HP HG P17H vk) zero_le_εI6 hng (layeredEvidenceH g vk)

/-- **`layered_final_on` at H(0)** for the certificate built from any proofs of its phase facts. -/
theorem layered_final_onH_with
    (HP : ∀ g : guard6H = true, Stmt.phaseSpecsWH (inst6H base6H (guard6H_ok g)))
    (HG : ∀ g : guard6H = true, Stmt.openGoodC Whir.GWDc (phasesWH (inst6H base6H (guard6H_ok g))).whir)
    (hng : ∀ (g : guard6H = true) vk x, (progH g P17H vk x).NoGrind)
    (hPF : ∀ g : guard6H = true, PhasesFollowH (phasesWH (inst6H base6H (guard6H_ok g))) P17H) (irH : XIR) :
    Stmt.layered_final_onH irH (fun vk g ↦ layeredCertHWith g vk (HP g) (HG g) (hng g vk)) := by
  intro eden vk guard L c p hLen μ pass
  change ((Vwith fastVerifierH vk c p).runLog L = some true) at pass
  change ∃ w, extractLayeredWith fastVerifierH (Eden mem6 mpwX irH) c p L = some w ∧
    Rel ((canonicalLayeredAt fastVerifierH irH).acc vk) c w
  rw [canonicalLayeredAt, submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifierH vk c p kind] at pass
    obtain ⟨raw, layout, verified⟩ := expanded_acceptsH_proof guard pass
    have rKind : isS raw = true := rawOfAtH_kind layout kind
    have alg := refines6H_holds (V.typedV (inst6H base6H (guard6H_ok guard))) ringPhase6 (whirAt Whir.whirP) P17H
      vk L c raw rKind verified
    let K := layeredCertHWith guard vk (HP guard) (HG guard) (hng guard vk)
    have avail : Avail K c raw L := ⟨rKind, hLen, μ, alg⟩
    obtain ⟨w, ext, rel⟩ := Scheme.final_law K L c raw μ alg
    rw [Ex_map] at ext
    obtain ⟨⟨x, h⟩, ex, rfl⟩ := Option.map_eq_some_iff.mp ext
    by_cases dom : W.InDomW c p L
    · refine ⟨_, ?_, rel⟩
      rw [extractLayeredWith, if_pos kind, if_pos dom]
      exact eden (hPF guard) rfl ex layout kind dom (Scheme.mu_lt_one μ).1 (ext_of_availAt avail ex)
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

/-! ## The H(0) certificate -/

/-- **The H(0) knowledge certificate** (`layeredCert` at H(0); the `K` of `Stmt.layered_final_onH`): `kcert6At
sched6H` of the deployed raw program `progH g` at `P17H`, with `SI6G` of the H(0) phase statements
(`phaseSpecsWH_proof`, `openGoodWH`), no grind (`prog6H_noGrind`) and the extractor obligations `layeredEvidenceH`.
Its leader twin is `layeredCert` (`layeredCert_at`); its error is `εFS ≤ 2^-128` (`εFS_layeredCertH`). -/
noncomputable def layeredCertH (vk : Digest) (g : guard6H = true) :
    KCert (schemeOfH (progH g) P17H vk) (Rel (accV fastVerifierH vk)) :=
  layeredCertHWith g vk (phaseSpecsWH_proof _) (openGoodWH _) (prog6H_noGrind _ vk)

/-- **The H(0) ledger**: `εFS (layeredCertH vk g) = 0 + (25·2^-133 + 0) + badCount/2^256 ≤ 2^-128`. -/
theorem εFS_layeredCertH (vk : Digest) (g : guard6H = true) :
    Scheme.εFS (layeredCertH vk g) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcert6At (hL := zero_le_εI6) (hng := prog6H_noGrind _ vk)

/-- **The H(0) message format**: the certificate's program follows the H(0) list `sched6H P17H`
(`prog6H_sched`), whose node segments put their caps at the offsets `offsF` (`fmt_P17H`, at most `capNF = 32` a
segment) and are never 32 bytes. -/
noncomputable def fmtH (vk : Digest) (g : guard6H = true) : Scheme.Fmt (layeredCertH vk g) :=
  fmtOfOps (layeredCertH vk g) offsF capNF offsF_le (by decide) (fun _ => id) 8
    (fun _ => opsOf P17H.levs (sched6H P17H)) (fun _ => V.widths (sched6H P17H)) (fun _ => false)
    (fun x => prog6H_sched (phasesWH _) (phasesFollowWH _) vk x) (fun _ _ => rfl) (fun _ => fmt_P17H)
    fun _ h => by cases h

/-- **R-C, `Stmt.layered_final_onH` holds at `layeredCertH`**, for every extractor IR. -/
theorem layered_final_onH_proof (irH : XIR) : Stmt.layered_final_onH irH layeredCertH :=
  layered_final_onH_with (fun _ ↦ phaseSpecsWH_proof _) (fun _ ↦ openGoodWH _) (fun _ vk ↦ prog6H_noGrind _ vk)
    (fun _ ↦ phasesFollowWH _) irH

/-- **R-C, `Stmt.layeredCertifiedH` holds**: every IR meeting `IrOkH` gets the ship's certificate from its
extraction law. -/
theorem layeredCertifiedH_proof : Stmt.layeredCertifiedH := fun irH hok ↦
  layeredCertifiedAt_of fastVerifierH irH layeredCertH (LayeredEdenLawH irH) hok fmtH εFS_layeredCertH
    (layered_final_onH_proof irH) (layered_final_offH_proof irH) layered_queriesH_proof

/-- **The ship's certificate from its obligations**: `ShipObligH irH` gives `Stmt.shipCertifiedH irH`. -/
theorem shipCertifiedH_proof (irH : XIR) (o : ShipObligH irH) : Stmt.shipCertifiedH irH :=
  layeredCertifiedH_proof irH o.1 o.2

end Multiproof.SmallCaps
