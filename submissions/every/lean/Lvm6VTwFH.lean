-- New for every H(0) (Δ6 step 1): the fast twins of the specification-level H(0) head (`Lvm6HeadH`), from
-- `kHead6H` to `prog6H`, and `F6H` as a fast decision (beside `Lvm6VTwH`, `Lvm6VTwX`, `Lvm6VTwF`, `Lvm6VTwFPhi`).
-- Δ6 swap: the leader modules named here as sources (`Lvm6CertMA`) were removed in the swap.
import Lvm6HeadH
import Lvm6VTwLH
import Lvm6SpH
import Lvm6VTwFPhi
import Lvm6AsmRing
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

/-!
# Fast twins of the H(0) head

Each item is the leader's with the H(0) part substituted: the tree's layers are `fTreeLayersH`
(`tw_treeLayersH`, `Lvm6VTwLH`), and the sponge phase is `fSpongePhaseH` (`tw_spongePhaseH`, `Lvm6SpH`: the link
over `contRows6H`). The tree end, the commitment, the typed, ring and opening phases are the leader's twins.

* **`fKHead6H`**, **`tw_kHead6H`** (← `fKHead6`, `tw_kHead6`); **`fTreeProgH`**, **`tw_treeProgH`**
  (← `fTreeProg`, `tw_treeProg`); **`fTreeProgS6H`**, **`tw_treeProgS6H`** (← `fTreeProgS6`, `tw_treeProgS6`);
  **`fTreePhH`**, **`tw_treePhH`** (← `fTreePh`, `tw_treePh`).
* `treeProgS6H_ma`, `spongePhaseH_ma`: the H(0) tree and sponge phases' claims are multiaffine
  (← `treeProgS6_ma`, `spongePhase6_ma`), and `ringPhase6_maH` (← `Lvm6CertMA.ringPhase6_ma`, re-proved here so
  that this module stays off the leader's instance modules), so the H(0) twins need no `MAOK` hypothesis.
* **`phasesVH inst`** = `phases6H (typedPhase6 · (inst ·)) ringPhase6 whirP` (← `phasesV`).
* `fRest6H0`, `fProg6H0`, **`FH0`** (← `fRest6`, `fProg6`, `F`, the evaluator `ev` of `Φ_Q` a parameter);
  `tw_rest6H0`, **`tw_prog6H0`** (← `tw_rest6_phi`, `tw_prog6_phi`).
* **`FH0_eq`**: `FH0 inst ev sh π acc = F6 (phasesVH inst) sh vk π acc` (← `F_eq_phi`), and
  **`FH0_eq_F6H`**: the same as `F6H` (`Lvm6HeadH`).
-/

set_option autoImplicit false

/-! ## The ring phase keeps multiaffinity (`Lvm6CertMA`'s proof, off the leader's guard modules) -/

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V
open Lvm6.Ring

/-- The ring phase's body returns only `claimOf6 sl st (ringOut6 cs)` for some draws `cs` (← `ringBody_retAll`). -/
theorem ringBody_retAllH {Q : StackClaim6 → Prop} (g : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (h : ∀ cs, Q (claimOf6 sl st (ringOut6 cs))) : RetAll Q (ringBody g sl st) := by
  unfold ringBody
  refine RetAll.bind ?_
  refine RetAll.of_forall (fun cs => ?_) _
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · exact h cs
  · trivial

/-- Every batched claim the ring phase returns is multiaffine on `sh.M` variables when the stacked claims are
(← `ringPhase6_ma`). -/
theorem ringPhase6_maH (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ringPhase6 sh sl st) := by
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ringPhase6
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hok
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    exact @ringBody_retAllH (fun c : StackClaim6 => c.Multiaffine sh.M) sh.gRing sl st fun cs =>
      (multiaffine_iff_mle sh.M (claimOf6 sl st (ringOut6 cs))).mpr
        (claimOf6_mle sh.M sl st (ringOut6 cs) hok.2.2.1 hok.2.2.2 hst')
  · trivial

end Lvm6

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The H(0) tree head and tree batch -/

/-- **Fast `kHead6H κ inst output`**: `fKHead6` with the H(0) tree layers `fTreeLayersH`. -/
def fKHead6H (κ : ℕ) (inst output : List FE2) : VF TreeHeadOutF :=
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  VF.bind (fTreeLayersH κ (fFirst inst (lanes.take 2 ++ [0, 0, 0]) output)) fun claim =>
  VF.pure ⟨lanes, claim⟩

theorem tw_kHead6H (κ : ℕ) (inst output : List FE2) :
    TwinF TreeHeadOutF.dec (Lvm6.K.kHead6H κ (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6H κ inst output) := by
  unfold Lvm6.K.kHead6H fKHead6H
  refine tw_bind (tw_gPoint _ _) fun lanes => ?_
  have h := fFirst_dec inst (lanes.take 2 ++ [0, 0, 0]) output
  simp only [List.map_append, List.map_take, List.map_cons, List.map_nil, FE2.toE2_zero] at h
  rw [← h]
  exact tw_bind (tw_treeLayersH _ _) fun claim => tw_pure rfl

/-- **Fast `treeProgH κ`**: `fTreeProg` over `fKHead6H`. -/
def fTreeProgH (κ : ℕ) : VF TreeOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fKHead6H κ (u :: ρ) (oLowF u dd ++ o')) fun hd =>
  VF.bind (fTreeEnd6 κ (toKF hd.claim)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', hd, en⟩

theorem tw_treeProgH (κ : ℕ) : TwinF TreeOutF.dec (Lvm6.K.treeProgH κ) (fTreeProgH κ) := by
  unfold Lvm6.K.treeProgH
  refine tw_bind (tw_kReads 4) fun δ => tw_bind (tw_gPoint _ _) fun ρ => tw_bind (tw_e2Reads 8) fun dd =>
    tw_bind (tw_e2Sample _) fun u => tw_bind (tw_e2Reads 21) fun o' => ?_
  rw [← List.map_cons, ← map_oLowF, ← List.map_append]
  refine tw_bind (tw_kHead6H _ _ _) fun hd => ?_
  rw [show (TreeHeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_treeEnd6 _ _) fun en => tw_pure rfl

/-- **Fast `treeProgS6H sh x`**: `fTreeProgS6` over `fTreeProgH` (the same guards). -/
def fTreeProgS6H (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if Lvm6.K.TreeShapeOK sh ∧ sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    VF.bind (fTreeProgH (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem tw_treeProgS6H (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF TreeSF.dec (Lvm6.K.treeProgS6H sh x) (fTreeProgS6H sh x) := by
  unfold Lvm6.K.treeProgS6H fTreeProgS6H
  by_cases h1 : Lvm6.K.TreeShapeOK sh <;> by_cases h2 : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    exact tw_bind (tw_treeProgH _) fun out => tw_pure (toSF_dec _ _ _)
  all_goals
    first
    | (rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; intro π tr; rw [replayP_fail]
       exact Option.Rel.none)
    | (rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]; intro π tr; rw [replayP_fail]
       exact Option.Rel.none)

/-- **The fast H(0) tree phase** as a `PhF` (`fTreePh` over `fTreeProgS6H`). -/
def fTreePhH (sh : Lvm6.Shape) (x : Hdr) : VF PhF := VF.bind (fTreeProgS6H sh x) fun t => VF.pure (treePhF t)

theorem tw_treePhH (sh : Lvm6.Shape) (x : Hdr) : TwinF PhF.dec (K.treeProgS6H sh x) (fTreePhH sh x) := by
  have h := tw_bind (f := pure) (fg := fun t => VF.pure (treePhF t)) (tw_treeProgS6H sh x)
    (fun t => tw_pure (treePhF_dec t))
  intro π tr
  have h2 := h π tr
  rwa [show (K.treeProgS6H sh x >>= pure) = K.treeProgS6H sh x from VerifierProgram.bind_ret _] at h2

/-! ## Multiaffinity of the H(0) tree and sponge phases -/

/-- The H(0) tree batch's claims are multiaffine (`treeProgS6_ma` at `treeProgS6H`). -/
theorem treeProgS6H_ma (sh : Lvm6.Shape) (x : Hdr) :
    RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (K.treeProgS6H sh x) := by
  unfold K.treeProgS6H
  split_ifs
  · refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
    exact eqClaims_multiaffine sh.M (K.treeColsS (sh.logN + 1) x.h out)
  all_goals trivial

/-- The H(0) sponge phase's claims are multiaffine (`spongePhase6_ma` at `spongePhaseH`). -/
theorem spongePhaseH_ma (sh : Lvm6.Shape) (x : Hdr) :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (SP.spongePhaseH sh x) := by
  unfold SP.spongePhaseH
  split_ifs
  · unfold SP.spongeBodyH
    refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
    show ∀ c ∈ (SP.spS o lk).claims, c.Multiaffine sh.M
    intro c hc
    simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · trivial

/-! ## The H(0) phases and the fast program -/

/-- **The H(0) phases at a typed instance map**: `phases6H` with the leader's typed, ring and opening programs. -/
noncomputable def phasesVH (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6H (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl => Whir.whirP cl)

/-- **The fast H(0) program after the commitment** (`fRest6` with `fTreePhH`, `fSpongePhaseH` and the evaluator
`ev` of `Φ_Q`). -/
def fRest6H0 (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) :
    VF Bool :=
  VF.bind (fTreePhH sh x) fun t =>
  VF.bind (fSpongePhaseH sh) fun s =>
  VF.bind (fTypedPhase6X sh (inst x) ev) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhir cl.f cl.v)

/-- **The fast H(0) program** on the header view `x`. -/
def fProg6H0 (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6 sh) fun c0 => fRest6H0 inst ev sh x c0

theorem tw_rest6H0 (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay) (hreg : ∀ x, regsOkB (inst x).Ti = true)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesVH inst) sh x c0.dec) (fRest6H0 inst ev sh x c0) := by
  unfold rest6 fRest6H0
  refine tw_bindRA (tw_treePhH sh x) (treeProgS6H_ma sh x) fun t ht => ?_
  refine tw_bindRA (tw_spongePhaseH sh x) (spongePhaseH_ma sh x) fun s hs => ?_
  refine tw_bindRA (tw_typedPhase6X sh (inst x) (hlay x) (hreg x) (hpt x)) (typedPhase6_ma_at inst sh x)
    fun ty hty => ?_
  show TwinF id ((batchJ (phasesVH inst) sh [t.dec.slices, s.dec.slices]
    (stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec))) >>= fun cl => Whir.whirP cl) _
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  have hring := tw_ringPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))
  refine tw_bindRA hring (ringPhase6_maH sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6H0 (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay) (hreg : ∀ x, regsOkB (inst x).Ti = true)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesVH inst) sh vk x) (fProg6H0 inst ev sh (hdrView sh x)) := by
  unfold prog6 fProg6H0
  exact tw_bindRA (tw_commit6 sh) (commit6_ma sh) fun c0 h0 => tw_rest6H0 inst ev hlay hpt hreg sh hM _ c0 h0

/-! ## The decision -/

/-- **The fast H(0) decision**: the fast H(0) program on the driver's transcript (oldest first), accepting when it
returns `true` with the transcript used up (`F` over `fProg6H0`). -/
def FH0 (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6H0 inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FH0` is the decision of `prog6` on the H(0) phases** (`F_eq_phi` at `phasesVH`). -/
theorem FH0_eq (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay) (hreg : ∀ x, regsOkB (inst x).Ti = true)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FH0 inst ev sh π acc = F6 (phasesVH inst) sh vk π acc := by
  unfold FH0 F6
  rw [replay_eq, ← List.map_reverse, ← hdrBytes_eq]
  have h := tw_prog6H0 inst ev hlay hpt hreg sh hM vk (hdrBytes sh π) π acc.reverse
  revert h
  generalize fProg6H0 inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phasesVH inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-- **`FH0` is the H(0) decision `F6H`** (`Lvm6HeadH`) of the leader's typed, ring and opening programs. -/
theorem FH0_eq_F6H (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay) (hreg : ∀ x, regsOkB (inst x).Ti = true)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FH0 inst ev sh π acc =
      F6H (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl => Whir.whirP cl) sh vk π acc :=
  FH0_eq inst ev hlay hpt hreg sh hM vk π acc

end Lvm6.V

namespace Lvm6.SP

/-! ## The H(0) continuation rows -/

/-- The H(0) continuation rows lie in `[1, 2^12)` (← `contRows6_bounds`). -/
theorem contRows6H_bounds : ∀ i ∈ contRows6H, 1 ≤ i ∧ i < 2 ^ 12 := by
  intro i hi
  simp only [contRows6H, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- The H(0) continuation rows are distinct (← `contRows6_nodup`). -/
theorem contRows6H_nodup : contRows6H.Nodup := by
  have h1 : ((List.range (2967 - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h2 : ((List.range 31).map (3471 + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h3 : ((List.range 31).map (3936 + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  unfold contRows6H
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega

end Lvm6.SP
