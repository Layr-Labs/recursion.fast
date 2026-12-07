-- New for P17H (LEAN stream, V goal 3): the fast decision at the final shape `P17H` is the replay decision of the
-- two-shape twin phases (`FBF_eq_F6`), and the deployed final branch is the driver at `MAGIC_F` with that decision
-- (`VScF_eq`).
import Lvm6FVTwin
import Lvm6UnionDefs
import Lvm6CertMA
import Lvm6VTwFPhi

/-!
# The decision at `P17H`

* `fRest6G`, `fProg6G`, **`FG`**: `Lvm6VTwF`'s `fRest6`, `fProg6`, `F` with the opening `fWhirF`.
* `tw_rest6G`, `tw_prog6G` (twins of `rest6`/`prog6` of `phasesVU inst` at `P17H`, under `F_eq_phi`'s hypotheses),
  **`FG_eq`**: `FG inst P P17H = F6 (phasesVU inst) P17H vk`.
* **`FBF_eq`**: `FBF inst P.eval = FG inst P` (the `B`/`H` phase twins). **`FBF_eq_F6`**.
* **`Cert.VScF_eq`**: on the guard, `VScF vk c π = VS6M magicF (toV P17H) (F6 (phasesVU (inst6 base6 h)) P17H vk)
  vk c π`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The fast program after the commitment at `P17H`'s opening** (`fRest6` with `fWhirF`). -/
def fRest6G (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh sh x) fun t =>
  VF.bind (fSpongePhase6 sh) fun s =>
  VF.bind (fTypedPhase6X sh (inst x) P.eval) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhirF cl.f cl.v)

/-- **The fast program at `P17H`'s opening** on the header view `x`. -/
def fProg6G (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6 sh) fun c0 => fRest6G inst P sh x c0

/-- **The fast decision at `P17H`'s opening** (`F` with `fWhirF`). -/
def FG (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6G inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- `P17H` has `P17`'s stack variables. -/
theorem P17H_M : P17H.M = P17.M := P17H_params.1.trans P17_params.1.symm

/-- The twin phases' opening at a shape with `P17H`'s opening constants is `whirPG`. -/
theorem phasesVU_whir_G (inst : Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (hk : openKeyG sh = true) :
    (phasesVU inst).whir sh = fun cl => Whir.whirPG cl := by
  funext cl
  simp only [phasesVU, phases6, hk, if_true]

/-- **`rest6` of the two-shape twin phases** at a shape with `P17H`'s opening constants (and `P17`'s `M`) has the
fast twin `fRest6G` (`tw_rest6_phi`'s proof). -/
theorem tw_rest6G (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst) (sh : Lvm6.Shape) (hk : openKeyG sh = true)
    (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesVU inst) sh x c0.dec) (fRest6G inst P sh x c0) := by
  unfold rest6 fRest6G
  rw [phasesVU_whir_G inst sh hk]
  refine tw_bindRA (tw_treePh sh x) (hMA.tree sh x) fun t ht => ?_
  refine tw_bindRA (tw_spongePhase6 sh x) (hMA.sponge sh x) fun s hs => ?_
  refine tw_bindRA (tw_typedPhase6X sh (inst x) (hlay x) (hreg x) (hpt x)) (hMA.typed sh x)
    fun ty hty => ?_
  show TwinF id ((batchJ (phasesVU inst) sh [t.dec.slices, s.dec.slices]
    (stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec))) >>= fun cl => Whir.whirPG cl) _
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
  refine tw_bindRA hring (hMA.ring sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  exact tw_whirPGw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

/-- **`prog6` of the two-shape twin phases** at a shape with `P17H`'s opening constants has the fast twin
`fProg6G`. -/
theorem tw_prog6G (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst) (sh : Lvm6.Shape) (hk : openKeyG sh = true)
    (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesVU inst) sh vk x) (fProg6G inst P sh (hdrView sh x)) := by
  unfold prog6 fProg6G
  exact tw_bindRA (tw_commit6 sh) (hMA.commit sh) fun c0 h0 =>
    tw_rest6G inst P hlay hpt hreg hMA sh hk hM _ c0 h0

/-- `FG` is the replay decision at every shape with `P17H`'s opening constants and `P17`'s `M`. -/
theorem FG_eqS (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst) (sh : Lvm6.Shape) (hk : openKeyG sh = true)
    (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FG inst P sh π acc = F6 (phasesVU inst) sh vk π acc := by
  unfold FG F6
  rw [replay_eq, ← List.map_reverse, ← hdrBytes_eq]
  have h := tw_prog6G inst P hlay hpt hreg hMA sh hk hM vk (hdrBytes sh π) π acc.reverse
  revert h
  generalize fProg6G inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phasesVU inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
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

/-- **`FG` at `P17H` is the replay decision of the two-shape twin phases** (`F_eq_phi`'s proof). -/
theorem FG_eq (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FG inst P P17H π acc = F6 (phasesVU inst) P17H vk π acc :=
  FG_eqS inst P hlay hpt hreg hMA P17H openKeyG_P17H P17H_M vk π acc

/-- **`FBF` is `FG`** (the `B` and `H` phase twins, `FB_eq`'s and `FH_eq`'s rewrites). -/
theorem FBF_eq (inst : Hdr → Ty.TyInst6) (P : PT) : FBF inst P.eval = FG inst P := by
  funext sh π acc
  simp only [FBF, FG, fProg6G, fRest6F, fRest6G, fCommit6B_eq, fTreePhB_eq, fSpongePhase6B_eq, fTypedPhase6XB_eq,
    fRingPhase6B_eq, fSpongePhase6H_eq, fTypedPhase6XH_eq]
  rfl

/-- **The deployed decision at `P17H` is the replay decision** of `prog6 (phasesVU inst) P17H`, under
`F_eq_phi`'s hypotheses. -/
theorem FBF_eq_F6 (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FBF inst P.eval P17H π acc = F6 (phasesVU inst) P17H vk π acc := by
  rw [FBF_eq]; exact FG_eq inst P hlay hpt hreg hMA vk π acc

end Lvm6.V

namespace Lvm6.Cert

open RecursionFast Lvm.T LeanVM.Parameters
open Lvm6.V (TyBase6 staticOk6 inst6 PT base6 guard6)

/-- **The deployed final branch on the guard** is the driver at `MAGIC_F` with the replay decision of the
two-shape twin phases at `P17H` (`VSc6_eq`'s link: `PT.eval8_eq`, `inst6F_eq`, `FBF_eq_F6` with `staticOk6_ok`,
`phiChk_ok`, `maok6`). -/
theorem VScF_eq (vk c : Digest) (π : Proof) (h : guard6 = true) :
    VScF vk c π = V.VS6M V.magicF (toV P17H) (F6 (phasesVU (inst6 base6 h)) P17H vk) vk c π := by
  unfold VScF
  rw [dif_pos h]
  have ev : base6.P.eval8 = base6.P.eval := funext (PT.eval8_eq _)
  rw [ev, inst6F_eq base6 h]
  have hF : V.FBF (inst6 base6 h) base6.P.eval P17H = F6 (phasesVU (inst6 base6 h)) P17H vk :=
    funext fun π' => funext fun acc => V.FBF_eq_F6 (inst6 base6 h) base6.P (fun _ => (V.staticOk6_ok h).tyLay)
      (fun _ => V.phiChk_ok (V.staticOk6_ok h).lay (V.staticOk6_ok h).phi) (fun _ => (V.staticOk6_ok h).regs)
      (V.maok6 base6 h) vk π' acc
  rw [hF]
  rfl

end Lvm6.Cert
