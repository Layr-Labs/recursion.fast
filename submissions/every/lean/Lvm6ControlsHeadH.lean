-- New for every H(0) (Δ5 C1): positive and negative controls of the specification-level H(0) head, the H(0)
-- carried claim, the converter and the H(0) statements' hypotheses.
import Lvm6StmtH
import Lvm6QKLaneG
import Lvm6ControlsH
import SmallCapsLayerStaticH
import Lvm6VHdr
import Lvm6QKTree
import SmallCapsMapH

/-!
# Controls of the H(0) head and statements (Δ5 C1)

Each new definition with a positive control (it holds of what it should) and a negative one (it differs where it
should). The literal memos and their checks are in `Lvm6P17MemoSH`, `Lvm6P17MemoH`, `Lvm6QLinkP17H`,
`SmallCapsLayerStaticH`.

* `K.kHead6H`, `K.treeProgH`, `K.treeProgS6H`: positive `fq_kHead6H`, `fq_treeProgH`, `treePartH_ops`,
  `treeProgS6H_follows` (they read and draw exactly `opsOf … treePartH`); negative `treeOpsH_ne` (not the leader's
  operations), `treeProgS6H_guard` (it fails off the tree shape).
* `QK.treeItemsH`: positive `treeItemsH_P17H` (`= P17H.treePartH`); negative `treeItemsH_ne`.
* `phases6H`, `prog6H`, `PhasesFollowH`: positive `phases6H_tree`, `phases6H_sponge`, `phases6H_follows_tree`;
  negative `treePartH_ops_ne` (the field `PhasesFollowH.tree` asks other operations than `PhasesFollow.tree`).
* `F6H`, `VSasmH`: positive `F6H_eq` (`F6` of the H(0) phases), `VSasmH_eq`; negative `toVH_ne` (the front walks
  another schedule).
* `Q.accOfH`: positive `sched6H_of_flat`, `accOfH_of_flat` (on a shape without the tree tape it is `accOf`);
  negative `sched6H_P17H_ne`.
* `QK.ClaimCH`, `wOfH`, `ClaimRepH`, `LyS`: positive `prodWG_eqAtG_outer` (the carried weights are the ones
  `layerTailH` writes), `wOfH_length`, `claimH_inhabited`; negative `lyS_lt` (the leader's 11 position cells are not
  the H(0) shape), `claimRepH_weights` (a claim of another weight length is not represented).
* `QK.ltToLy`: positive `ltToLy_har` (S2 holds); negative `ltToLy_first` (a `first` claim is refused).
* `Node.P6H`: positive `P6H_length`; negative `P6H_ne`.
* `NodeSound6VH`: positive `nodeSound6VH_iff`, `hdrWF_P17H` (the header facts of `P17H` are `P17`'s).
* `prodWG` (the argument of `Lᵀ` in `wOfH`): `prodWG_entry`, `prodWG_lane_ne`. `wOfH` itself is pinned by the
  proof of S2 (`ltToLy_har`).

C1-r1, the section at the end: a control that reads each statement's body.
* The generic forms `K.TreeSpecAt`, `QK.TreeHarAt`, `Node.ChildOkAt`, `Node.HdrOkAt`, `Node.IsSAt`,
  `LayerChildOkAt`: the leader's statement and the H(0) one are each an instance (`…_at`), so a leader value in an H(0)
  slot fails one line; the argument's own `≠ leader` fact is the negative (`treeItemsH_ne`, `P6H_ne`,
  `sched6H_P17H_ne`, `toVH_ne`, `semanticSizeH`).
* S1 `LayerHHarStmt`: `layerHHarStmt_def`; negative `layerHHar_pure_false` (a gadget that asserts nothing fails it).
* S3 `TreeEndHHarStmt`: `treeEndHHarStmt_def` (its negative is a Δ6 entry gate).
* S4 `TreeHarStmtH`: `treeHarStmtH_at`, `layerTapeH_P18`, and `treeItemsH_split` (`Lvm6ControlsQH`).
  S5: `treeSpecStmtH_at`, `treeBridgeStmtH_def`.
* S6 `ChildOkH`: `childOkH_at`, `childOkH_length`; negative `childOk_not_H` (a leader child is not an H(0) one).
  S6′: `accV_of_childOkH_def`.
* S7: `hdrOkH_at`, `isSH_at`. S8: `layeredVSH_eq`, `layerChildOkH_at`, `layerChildOkH_size`, `semanticTraceH_eq`,
  `childFromPhysicalH_eq`, `semanticSizeH`, `physicalSizeH`, `trOfSH_eq`; S8′ `layeredChild_accH_def`.
* S9: `node6VH_iff`, `hdrView_okVH` (proved); S9′ `node6VH_deployed_iff`, `phasesV_fields`.
* S10 `PhasesFollowH`: `phasesFollowH_tree`, `phasesFollowH_tree_P17H`.
* `accOfH`: `accOfH_def`, `accOfH_P17H`; negative `accOfH_sched_ne`.
* `toSignedH`: `toSignedH_inside`, `toSignedH_outside` (now library lemmas of `SmallCapsMapH`, Δ6 pilot),
  `toSignedH_roundtrip`; negative `toSignedH_ne`.
* `kHead6H`, `treeProgH`: `kHead6_with`/`kHead6H_with`, `treeProg_with`/`treeProgH_with` (one template each).
* `LyS`, `ltToLy`: negatives `lyS_short`, `ltToLy_short`.

C1-r2, the section after C1-r1's:
* `K.treeProgS6H`: `K.treeProgS6With` abstracts the batch; `treeProgS6_with` (the leader at `treeProg`) and
  `treeProgS6H_with` (H(0) at `treeProgH`), so the guards and the output map are the leader's verbatim.
* `layeredChildH`, `childFromPhysicalH`: `layeredChildAt` and `childFromPhysicalAt` abstract the plan and the traces;
  `layeredChild_at`/`layeredChildH_at` and `childFromPhysical_at`/`childFromPhysicalH_at`, with `P6H_ne` the
  negative.
* `layerTape_P18`: the plain layer tape of `P17H` is `P18`'s (only the tree tape differs).
-/

set_option autoImplicit false

/-! ## The tree program's operations -/

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack Lvm6.ControlsH

/-- The operations of rows 6–8 at H(0): `G(3) D(4)`, layer 0 (`layerOps`), 23 H(0) layers (`layerOpsH`). -/
def headOpsH (κ : ℕ) : List Op :=
  (.rd :: .smp :: List.replicate 4 .smp) ++ (layerOps (κ - 4) ++ (List.replicate 23 (layerOpsH (κ - 4))).flatten)

theorem fq_kHead6H (κ : ℕ) (inst output : List E2) (hinst : inst.length = κ) :
    FollowsQ (fun _ ↦ True) (kHead6H κ inst output) (headOpsH κ) := by
  unfold kHead6H
  exact ((fq_gPoint _ 4).bind fun _ _ ↦
    (fq_treeLayersH κ _ (κ - 4) (by simp only [firstClaimT, List.length_drop, hinst])).bind_pure
      fun _ _ ↦ trivial).cast (by simp only [headOpsH, List.replicate_succ])

/-- The operations of `treeProgH (N + 1)` (`1 ≤ N`). -/
def treeOpsH (N : ℕ) : List Op :=
  List.replicate 4 .rd ++ ((.rd :: .smp :: List.replicate (N - 1) .smp) ++ (List.replicate 8 .rd ++
    ([.rd, .smp] ++ (List.replicate 21 .rd ++ (headOpsH (N + 1) ++ endOps)))))

theorem fq_treeProgH (N : ℕ) (hN : 1 ≤ N) : FollowsQ (fun _ ↦ True) (treeProgH (N + 1)) (treeOpsH N) := by
  unfold treeProgH
  rw [show N + 1 - 2 = N - 1 by omega]
  exact (fq_kReads 4).bind fun _ _ ↦ (fq_gPoint _ (N - 1)).bind fun ρ hρ ↦
    (fq_e2Reads 8).bind fun _ _ ↦ (fq_e2Sample _).bind fun u _ ↦ (fq_e2Reads 21).bind fun _ _ ↦
      (fq_kHead6H (N + 1) (u :: ρ) _ (by simp only [List.length_cons]; omega)).bind fun hd _ ↦
        (fq_treeEnd6 (N + 1) hd.claim).bind_pure fun _ _ ↦ trivial

/-- **Positive** (`treePartH`): at a tree shape the H(0) tree part's operations are `treeOpsH`. -/
theorem treePartH_ops (sh : Lvm6.Shape) (h : TreeShapeOK sh) :
    opsOf sh.levs sh.treePartH = treeOpsH sh.logN := by
  obtain ⟨hκ, hl, hp, ht, hr⟩ := h
  simp only [Lvm6.Shape.treePartH, Lvm6.Shape.keccakCoreTapeH, Lvm6.Shape.layerTape, Lvm6.Shape.layerTapeH, hκ, hl,
    hp, ht, hr, Lvm6.rnd, opsOf_append, opsOf_rep, opsOf_cons', opsOf_nil, item_E, item_K, item_G, item_D,
    treeOpsH, headOpsH, endOps, layerOps, layerOpsH, scOps, prOps, ↓reduceIte,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- **Positive** (`treeProgS6H`, `PhasesFollowH.tree`): the H(0) tree phase follows `treePartH` at every shape. -/
theorem treeProgS6H_follows (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Follows (treeProgS6H sh x) (opsOf sh.levs sh.treePartH) := by
  unfold treeProgS6H
  split_ifs with h1 h2
  · rw [treePartH_ops sh h1]
    exact ((fq_treeProgH sh.logN (by omega)).bind_pure (R := fun _ ↦ True) fun _ _ ↦ trivial).follows
  · trivial
  · trivial

/-- **Negative**: the H(0) tree's operations are not the leader's (at `P17`'s `logN = 17`). -/
theorem treeOpsH_ne : treeOpsH 17 ≠ treeOps 17 := by decide +kernel

/-- **Negative** (`treeProgS6H`): off the tree shape (12 layers) the H(0) tree phase fails. -/
theorem treeProgS6H_guard (x : Lvm6.Hdr) :
    treeProgS6H { Lvm6.P17H with layers := 12 } x = VerifierProgram.fail := by
  unfold treeProgS6H
  exact ite_eq_right_of_eq_false _ _ (eq_false (by decide +kernel))

end Lvm6.K

namespace Lvm6.QK

/-- **Positive** (`treeItemsH`): at `κ = 18` the H(0) tree items are `P17H`'s tree part. -/
theorem treeItemsH_P17H : treeItemsH 18 = Lvm6.P17H.treePartH := rfl

/-- **Negative** (`treeItemsH`): they are not the leader's tree items. -/
theorem treeItemsH_ne : treeItemsH 18 ≠ treeItems 18 := by
  intro h
  have := congrArg List.length h
  revert this
  decide +kernel

end Lvm6.QK

/-! ## The phases, the decision and the decision reads -/

namespace Lvm6

open LeanVM.Protocol.Compile RecursionFast Lvm.T

variable (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
  (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
  (whir : Shape → StackClaim6 → VerifierProgram Bool)

/-- **Positive** (`phases6H`): its tree phase is `treeProgS6H`. -/
theorem phases6H_tree : (phases6H typed ring whir).tree = K.treeProgS6H := rfl

/-- **Positive** (`phases6H`): its sponge phase is `SP.spongePhaseH` (the link over `contRows6H`). -/
theorem phases6H_sponge : (phases6H typed ring whir).sponge = SP.spongePhaseH := rfl

/-- **Positive** (`phases6H`, `PhasesFollowH`): its tree phase meets `PhasesFollowH.tree` at every shape. -/
theorem phases6H_follows_tree (sh : Shape) (x : Hdr) :
    Follows ((phases6H typed ring whir).tree sh x) (opsOf sh.levs sh.treePartH) :=
  K.treeProgS6H_follows sh x

/-- **Negative** (`PhasesFollowH`): its tree field asks other operations than `PhasesFollow`'s, at `P17H`. -/
theorem treePartH_ops_ne : opsOf P17H.levs P17H.treePartH ≠ opsOf P17H.levs P17H.treePart := by
  rw [K.treePartH_ops P17H (by decide +kernel), K.treePart_ops P17H (by decide +kernel)]
  exact K.treeOpsH_ne

/-- **Positive** (`F6H`, `prog6H`): the H(0) decision is `F6` of the H(0) phases. -/
theorem F6H_eq : F6H typed ring whir = F6 (phases6H typed ring whir) := rfl

/-- **Positive** (`VSasmH`): V1's front over `toVH`, deciding by `F6H`. -/
theorem VSasmH_eq (sh : Shape) (vk c : Digest) (π : RecursionFast.Proof) :
    VSasmH typed ring whir sh vk c π = V.VS6 (toVH sh) (F6H typed ring whir sh vk) vk c π := rfl

/-- **Negative** (`VSasmH`, `F6H`): at `P17H` the front's schedule is not the leader's. -/
theorem toVH_ne : toVH P17H ≠ toV P17H := by
  intro h
  have := congrArg (fun s : V.VShape ↦ s.sched.length) h
  revert this
  decide +kernel

/-- **Positive** (`sched6H`): a shape without the tree tape has the leader's schedule. -/
theorem sched6H_of_flat (sh : Shape) (h : sh.treeTape = false) : sched6H sh = sched6 sh := by
  simp only [sched6H, sched6, Shape.treePartH, Shape.treePart, h, Bool.false_eq_true, ↓reduceIte]

/-- **Positive** (`accOfH`): on such a shape the H(0) decision reads are the leader's. -/
theorem accOfH_of_flat (sh : Shape) (h : sh.treeTape = false) : Q.accOfH sh = Q.accOf sh := by
  funext π tr
  simp only [Q.accOfH, Q.accOf, sched6H_of_flat sh h]

/-- **Negative** (`accOfH`): at `P17H` the walked schedule is not the leader's. -/
theorem sched6H_P17H_ne : sched6H P17H ≠ sched6 P17H := by
  intro h
  have := congrArg List.length h
  revert this
  decide +kernel

end Lvm6

/-! ## The carried claim and the converter -/

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V

/-- **Positive** (`wOfH`): `Lᵀ`'s argument is the outer product `layerTailH` writes (`outerUGF (eqKernelAF p) Y`). -/
theorem prodWG_eqAtG_outer (p : List E2) (Y : List E2) :
    Lvm.Q1.prodWG (Lvm.Q1.eqAtG p) Y = outerUGF (eqKernelAF p) Y.toArray := by
  simp only [Lvm.Q1.prodWG, Lvm.Q1.eqAtG, outerUGF, Lvm6.V.arr_getD_toList, Lvm6.V.eqKernelAF_toList]

/-- **Positive** (`prodWG`, `Lᵀ`'s argument in `wOfH`): entry `64ℓ + z` is `eq(p_hi, z) · Y'(ℓ)`. -/
theorem prodWG_entry (A : ℕ → E2) (Y : List E2) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (Lvm.Q1.prodWG A Y).getD (64 * l + z) 0 = A z * Y.getD l 0 := by
  rw [Lvm.Q1.prodWG_getD A Y (by omega), show (64 * l + z) % 64 = z by omega, show (64 * l + z) / 64 = l by omega]

/-- **Negative** (`prodWG`, `Lᵀ`'s argument in `wOfH`): lane weights on lane 0 and on lane 1 give other
arguments (at `A 0 ≠ 0`). -/
theorem prodWG_lane_ne (A : ℕ → E2) (hA : A 0 ≠ 0) :
    Lvm.Q1.prodWG A [1, 0] ≠ Lvm.Q1.prodWG A [0, 1] := by
  intro h
  have := congrArg (fun w ↦ w.getD 0 0) h
  simp only [Lvm.Q1.prodWG_getD A _ (show 0 < 1600 by omega)] at this
  simp only [Nat.zero_mod, Nat.zero_div, List.getD_cons_zero, mul_one, mul_zero] at this
  exact hA this

/-- **Positive** (`wOfH`): the carried weights are 1,600. -/
theorem wOfH_length (M : Mem) (o : ClaimCH) : (wOfH M o).length = 1600 := linearTransposeF_length _

/-- **Positive** (`ClaimCH`, `ClaimRepH`, `LyS`; S1, S3): the hypotheses of S1 and S3 hold together, at `κ = 18`,
a memory with the gate on and a represented H(0) claim (the statements are not vacuous). -/
theorem claimH_inhabited : ∃ (M : Mem) (gate : Cell) (o : ClaimCH) (cl : KClaim E2),
    gate.val M = 1 ∧ o.point.length = 18 - 4 ∧ LyS o ∧ ClaimRepH M o cl :=
  let M : Mem := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  let o : ClaimCH := ⟨default, [], List.replicate 14 default, List.replicate 6 default, List.replicate 25 default⟩
  ⟨M, ⟨.E, 0⟩, o, ⟨ev2 M o.value, [], o.point.map (ev2 M), wOfH M o⟩, rfl, by simp [o], by simp [o, LyS],
    rfl, rfl, rfl, rfl⟩

/-- **Negative** (`LyS`): the leader's carried shape (11 position cells) is not the H(0) one. -/
theorem lyS_lt (v : C2) (mu pt pos Y : List C2) (h : pos.length = 11) : ¬ LyS ⟨v, mu, pt, pos, Y⟩ := by
  intro hl
  have : pos.length = 6 := hl.1
  omega

/-- **Negative** (`ClaimRepH`): a claim whose weights are not 1,600 is represented by no cells. -/
theorem claimRepH_weights (M : Mem) (o : ClaimCH) (cl : KClaim E2) (h : cl.weights.length ≠ 1600) :
    ¬ ClaimRepH M o cl := fun hr ↦ h (hr.2.2.2 ▸ wOfH_length M o)

variable {c : Ctx} {M : Mem}

/-- **Negative** (`ltToLy`): a `first` claim (layer 0's input form) is refused under the gate. -/
theorem ltToLy_first {z one : C2} {gate : Cell} (v : C2) (mu pt rl : List C2) (hone : one.val M = 1)
    (hg : gate.val M = 1) {P : ClaimCH → Prop} : HsA c M (ltToLy z one ⟨v, mu, pt, .first rl⟩ gate) P :=
  hsA_bind (hsA_g2Assert one gate hg) fun _ h ↦ absurd (hone.symm.trans h) one_ne_zero

end Lvm6.QK

/-! ## The child's plan and the node statement -/

namespace Lvm6.Node

/-- **Positive** (`P6H`): the H(0) plan has `qS = 3,294` entries. -/
theorem P6H_length : P6H.length = 3294 := by rw [P6H, Lvm6.planOfH_P17H_eq]; decide +kernel

/-- **Negative** (`P6H`): it is not the leader's plan (`3,340` entries). -/
theorem P6H_ne : P6H ≠ P6 := by
  intro h
  have := congrArg List.length h
  rw [P6H_length, P6, Lvm6.planOf_P17_eq] at this
  revert this
  decide +kernel

end Lvm6.Node

namespace Lvm6

open RecursionFast Lvm.T

/-- The H(0) shape's header facts are `P17`'s (`HdrWF` reads `logN` and `phiVars`, which `P17H` keeps). -/
theorem hdrWF_P17H (x : Hdr) : HdrWF P17H x ↔ HdrWF P17 x :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

/-- **Positive** (`NodeSound6VH`): it is the leader's `NodeSound6V` (the header is unchanged). -/
theorem nodeSound6VH_iff (VS : SProg) (vk : Digest) (Good : Hdr → Stack → Prop) (child : Stack → Signed)
    (sigLeaf : Stack → Sig) : NodeSound6VH VS vk Good child sigLeaf ↔ NodeSound6V VS vk Good child sigLeaf := by
  simp only [NodeSound6VH, NodeSound6V, hdrWF_P17H]

end Lvm6

/-! ## C1-r1: controls that read each statement's body -/

/-! ### The tree head, the tree program and the tree statements -/

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.ASM (εS)
open RecursionFast
open Lvm.E2V Lvm6.KPack
open scoped ENNReal

/-- Rows 6–8 with the layers after layer 0 abstracted (the template of `kHead6` and `kHead6H`). -/
def kHeadWith (L : KClaim E2 → VerifierProgram (KClaim E2)) (κ : ℕ) (inst output : List E2) :
    VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layer6K κ 0 (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output) >>= fun c0 ↦
  L c0 >>= fun claim ↦ pure ⟨lanes, claim⟩

/-- **Positive** (template): the leader's head is the template at `layers6`. -/
theorem kHead6_with (κ : ℕ) (inst output : List E2) :
    kHead6 κ inst output = kHeadWith (layers6 κ (List.range' 1 23)) κ inst output := rfl

/-- **Positive** (`kHead6H`): the H(0) head is the same template at `layers6H`. -/
theorem kHead6H_with (κ : ℕ) (inst output : List E2) :
    kHead6H κ inst output = kHeadWith (layers6H κ (List.range' 1 23)) κ inst output := by
  simp only [kHead6H, kHeadWith, treeLayersH, bind_assoc]

/-- The tree batch with its head abstracted (the template of `treeProg` and `treeProgH`). -/
def treeProgWith (hd : ℕ → List E2 → List E2 → VerifierProgram TreeHeadOut) (κ : ℕ) :
    VerifierProgram TreeOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  hd κ (u :: ρ) (oLow u dd ++ o') >>= fun h ↦
  treeEnd6 κ h.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', h, en⟩

/-- **Positive** (template): the leader's tree batch is the template at `kHead6`. -/
theorem treeProg_with (κ : ℕ) : treeProg κ = treeProgWith kHead6 κ := rfl

/-- **Positive** (`treeProgH`): the H(0) tree batch is the same template at `kHead6H`. -/
theorem treeProgH_with (κ : ℕ) : treeProgH κ = treeProgWith kHead6H κ := by
  unfold treeProgH treeProgWith
  with_reducible rfl

/-- **T2 of a tree batch `prog`** (the body of `TreeSpecStmt`, generic in the program). -/
def TreeSpecAt (prog : ℕ → VerifierProgram TreeOut) (κ : ℕ) : Prop :=
  ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
    ∀ (stk : β → Stack) (h : Digest) (R : β → Prop) (T : ℝ≥0∞), T ≤ εS →
      Nonempty (Spec (prog κ) (Doomed C (fun q ↦ TreeOkG κ (stk q) h ∧ R q))
        (fun out hist ↦ TreeShape κ out ∧
          Doomed C (fun q ↦ TreeClaims κ (stk q) h out ∧ R q) hist) εS 0 T)

/-- **Positive** (template): the leader's S5 is `TreeSpecAt treeProg`. -/
theorem treeSpecStmt_at (κ : ℕ) : TreeSpecStmt κ = TreeSpecAt treeProg κ := by
  unfold TreeSpecStmt TreeSpecAt
  with_reducible rfl

/-- **Positive** (S5): `TreeSpecStmtH` is `TreeSpecAt treeProgH` (negative: `treeOpsH_ne`, the programs differ). -/
theorem treeSpecStmtH_at (κ : ℕ) : TreeSpecStmtH κ = TreeSpecAt treeProgH κ := by
  unfold TreeSpecStmtH TreeSpecAt
  with_reducible rfl

/-- **Positive** (S5, the bridge): from T2 on the leader's range `5 ≤ κ ≤ 26` to S's `treeSpec` of the installed
phase `treeProgS6H`. -/
theorem treeBridgeStmtH_def :
    TreeBridgeStmtH = ((∀ κ, 5 ≤ κ → κ ≤ 26 → TreeSpecAt treeProgH κ) → Stmt.treeSpec treeProgS6H) := by
  unfold TreeBridgeStmtH
  simp only [treeSpecStmtH_at]

end Lvm6.K

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-- **Positive** (S1, S4): S1's tape at `P17H` is the H(0) tape of the `P18`-based shape S4's items use. -/
theorem layerTapeH_P18 (κ : ℕ) : Lvm6.P17H.layerTapeH κ = Lvm6.P18.layerTapeH κ := rfl

/-- **A tree batch gadget re-executes `prog` on `items`** (the body of `TreeHarStmt`, generic). -/
def TreeHarAt (prog : ℕ → VerifierProgram Lvm6.K.TreeOut) (items : ℕ → List Item) (G : ℕ → ℕ → Cell → BM TreeOutC) :
    Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell), Har gate (G κ a gate) (prog κ) (layItems (items κ) a) TreeRep

/-- **Positive** (template): the leader's S4 is `TreeHarAt treeProg treeItems`. -/
theorem treeHarStmt_at (G : ℕ → ℕ → Cell → BM TreeOutC) : TreeHarStmt G = TreeHarAt treeProg treeItems G := by
  unfold TreeHarStmt TreeHarAt
  with_reducible rfl

/-- **Positive** (S4): `TreeHarStmtH` is `TreeHarAt treeProgH treeItemsH` (negative: `treeItemsH_ne`). -/
theorem treeHarStmtH_at (G : ℕ → ℕ → Cell → BM TreeOutC) :
    TreeHarStmtH G = TreeHarAt treeProgH treeItemsH G := by
  unfold TreeHarStmtH TreeHarAt
  with_reducible rfl

/-- **Positive** (S1): its body, at `layer6H` on `P17H.layerTapeH`, from and to the H(0) carried claim. -/
theorem layerHHarStmt_def (G : ℕ → ℕ → ℕ → ClaimCH → Cell → BM ClaimCH) : LayerHHarStmt G =
    ∀ κ, 5 ≤ κ → ∀ step, step < 24 → ∀ (q : ℕ) (claim : ClaimCH) (gate : Cell) (c : Ctx) (M : Mem),
      gate.val M = 1 → claim.point.length = κ - 4 → LyS claim → ∀ cl : KClaim E2, ClaimRepH M claim cl →
        HsA c M (G κ step q claim gate) fun o ↦
          Runs M (layItems (Lvm6.P17H.layerTapeH κ) q) (layer6H κ step cl)
            (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o) := by
  unfold LayerHHarStmt
  with_reducible rfl

/-- **Positive** (S3): its body, `treeEnd6` on `treeEndItems` from the H(0) carried claim, outputs `ϱ`, `pt`, `s`. -/
theorem treeEndHHarStmt_def (G : ℕ → ℕ → ClaimCH → Cell → BM (List C2 × List C2 × List C2)) :
    TreeEndHHarStmt G =
    ∀ κ, 5 ≤ κ → ∀ (q : ℕ) (claim : ClaimCH) (gate : Cell) (c : Ctx) (M : Mem),
      gate.val M = 1 → claim.point.length = κ - 4 → LyS claim →
        ∀ cl : KClaim E2, ClaimRepH M claim cl →
          HsA c M (G κ q claim gate) fun o ↦
            Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
              (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  unfold TreeEndHHarStmt
  with_reducible rfl

/-! ### S1's negative: a gadget that asserts nothing -/

/-- A program that returns on no event list. -/
def NeverRet {α : Type} (p : VerifierProgram α) : Prop := ∀ evs out, p.after evs ≠ some (.ret out)

theorem neverRet_fail {α : Type} : NeverRet (VerifierProgram.fail : VerifierProgram α) := by
  intro evs out h
  cases evs with
  | nil => cases h
  | cons e es => cases e <;> cases h

theorem neverRet_read {α : Type} {k : E → VerifierProgram α} (h : ∀ x, NeverRet (k x)) :
    NeverRet (VerifierProgram.read k) := by
  intro evs out he
  cases evs with
  | nil => cases he
  | cons e es =>
    cases e with
    | read x => exact h x es out he
    | _ => cases he

theorem neverRet_e2Reads {β : Type} (f : List E2 → VerifierProgram β) (hf : ∀ xs, NeverRet (f xs)) :
    ∀ n, NeverRet (e2Reads n >>= f)
  | 0 => hf []
  | n + 1 => by
    show NeverRet ((e2Read >>= fun x ↦ e2Reads n >>= fun xs ↦ pure (x :: xs)) >>= f)
    simp only [bind_assoc, pure_bind]
    exact neverRet_read fun x ↦ neverRet_e2Reads (fun xs ↦ f (e2OfE x :: xs)) (fun xs ↦ hf _) n

/-- `layer6H` on a claim with no `μ` and a non-zero value never returns: its product check fails. -/
theorem layer6H_never (κ step : ℕ) (cl : KClaim E2) (hmu : cl.mu = []) (hv : cl.value ≠ 0) :
    NeverRet (layer6H κ step cl) := by
  unfold layer6H layer6ShH
  refine neverRet_e2Reads _ (fun xs ↦ ?_) _
  have hc : ¬ (projectedF cl xs + iotaSF LeanVM.Protocol.KeccakGkr.Shape.tape κ step cl * sumF cl.mu =
      cl.value) := by
    simp only [projectedF, hmu, List.zip_nil_left, List.filterMap_nil, sumF_eq_sum, List.sum_nil, zero_mul,
      List.map_const', List.sum_replicate, smul_zero, add_zero, mul_zero]
    exact fun h ↦ hv h.symm
  show NeverRet ((if _ then _ else _) >>= _)
  simp only [hc, ↓reduceIte]
  exact neverRet_fail

/-- The memory of the negative: `K` lanes below `10^6` are `0`, the others `1`. -/
def mNeg : Mem := ⟨fun n ↦ if n < 1000000 then 0 else 1, fun _ ↦ 0⟩

/-- The event of a slot at `mNeg`'s zero lanes. -/
def evNeg : LEv → Ev
  | .e _ => .read 0
  | .k _ => .read 0
  | .d _ _ => .sample 0

/-- The last lane a slot reads. -/
def laneOf : LEv → ℕ
  | .e a => a + 1
  | .k a => a
  | .d a _ => a + 2

theorem lk_mNeg {a : ℕ} (h : a < 1000000) : lk mNeg a = lk mNeg 0 := by
  simp only [lk, mNeg, h, show (0 : ℕ) < 1000000 by decide, ↓reduceIte]

theorem evM_neg (x : LEv) (hx : laneOf x < 1000000) : EvM mNeg x (evNeg x) := by
  cases x with
  | e a =>
    show e2OfE 0 = ev2 mNeg (ld2 a)
    simp only [laneOf] at hx
    rw [ev2_ld2, lk_mNeg (a := a) (by omega), lk_mNeg hx]
    rfl
  | k a =>
    show (0 : E).limb 0 = lk mNeg a
    simp only [laneOf] at hx
    rw [lk_mNeg hx]
    rfl
  | d a g =>
    show (0 : E).limb 0 = lk mNeg a ∧ (0 : E).limb 1 = lk mNeg (a + 1) ∧ (0 : E).limb 2 = lk mNeg (a + 2)
    simp only [laneOf] at hx
    rw [lk_mNeg (a := a) (by omega), lk_mNeg (a := a + 1) (by omega), lk_mNeg hx]
    exact ⟨rfl, rfl, rfl⟩

theorem lanes_neg : ∀ x ∈ layItems (Lvm6.P17H.layerTapeH 5) 0, laneOf x < 1000000 := by decide +kernel

/-- The H(0) carried claim of the negative: value `(1, 1)` (lanes `10^6`, `10^6 + 1`), no `μ`, one point cell. -/
def claimNeg : ClaimCH := ⟨ld2 1000000, [], [ld2 0], List.replicate 6 (ld2 0), List.replicate 25 (ld2 0)⟩

/-- **Negative (S1)**: the gadget that asserts nothing and hands the claim on does not meet `LayerHHarStmt`. At a
memory whose product lanes are `0` and whose claimed value is `(1, 1)` with no `μ`, `layer6H`'s product check
fails, so the program does not return (the grinds pass: the PoW lanes are `0`). -/
theorem layerHHar_pure_false : ¬ LayerHHarStmt fun _ _ _ claim _ ↦ pure claim := by
  intro h
  let cl : KClaim E2 := ⟨ev2 mNeg claimNeg.value, [], [ev2 mNeg (ld2 0)], wOfH mNeg claimNeg⟩
  have hg : (kc 1000000).val mNeg = 1 := by
    simp only [Cell.val_K, mNeg, show ¬ (1000000 : ℕ) < 1000000 by decide, ↓reduceIte]
    rfl
  have hrun := h 5 le_rfl 1 (by decide) 0 claimNeg (kc 1000000) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ mNeg hg rfl
    ⟨by simp [claimNeg], by simp [claimNeg]⟩ cl ⟨rfl, rfl, rfl, rfl⟩ ⟨0, 0⟩ trivial trivial
  have hpow : PowLay mNeg (layItems (Lvm6.P17H.layerTapeH 5) 0) := fun a g hm ↦ by
    have hl := lanes_neg _ hm
    simp only [laneOf] at hl
    rw [lk_mNeg hl]
    exact Nat.lt_of_lt_of_le (by decide) Nat.one_le_two_pow
  have hmatch : EvMatch mNeg (layItems (Lvm6.P17H.layerTapeH 5) 0)
      ((layItems (Lvm6.P17H.layerTapeH 5) 0).map evNeg) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x hx ↦ evM_neg x (lanes_neg x hx))
  obtain ⟨out, hafter, -⟩ := hrun hpow _ hmatch
  have hv : cl.value ≠ 0 := by
    show ev2 mNeg (ld2 1000000) ≠ 0
    rw [ev2_ld2]
    decide
  exact layer6H_never 5 1 cl rfl hv _ out hafter

/-! ### `LyS` and `ltToLy`'s refusal -/

/-- **Negative** (`LyS`): 24 lane weights are not the H(0) shape. -/
theorem lyS_short (v : C2) (mu pt pHi Y : List C2) (h : Y.length = 24) : ¬ LyS ⟨v, mu, pt, pHi, Y⟩ := by
  intro hl
  have : Y.length = 25 := hl.2
  omega

variable {c : Ctx} {M : Mem}

/-- **Negative** (`ltToLy`): an `lt` claim with other than 11 position cells is refused under the gate. -/
theorem ltToLy_short {z one : C2} {gate : Cell} (v : C2) (mu pt pos : List C2) (β : C2) (hpos : pos.length ≠ 11)
    (hone : one.val M = 1) (hg : gate.val M = 1) {P : ClaimCH → Prop} :
    HsA c M (ltToLy z one ⟨v, mu, pt, .lt pos β⟩ gate) P := by
  unfold ltToLy
  simp only [hpos, ↓reduceIte]
  exact hsA_bind (hsA_g2Assert one gate hg) fun _ h ↦ absurd (hone.symm.trans h) one_ne_zero

end Lvm6.QK

/-! ### The phases' schedule and the decision reads -/

namespace Lvm6

open LeanVM.Protocol.Compile RecursionFast Lvm.T

/-- **Positive** (S10, `PhasesFollowH`): its tree field is on `treePartH`. -/
theorem phasesFollowH_tree (Φ : Phases) (sh : Shape) (h : PhasesFollowH Φ sh) (x : Hdr) :
    Follows (Φ.tree sh x) (opsOf sh.levs sh.treePartH) := by
  with_reducible exact h.tree x

/-- **Positive** (S10): at `P17H` its tree field asks the H(0) tree's operations `treeOpsH 17` (negative:
`treeOpsH_ne`). -/
theorem phasesFollowH_tree_P17H (Φ : Phases) (h : PhasesFollowH Φ P17H) (x : Hdr) :
    Follows (Φ.tree P17H x) (K.treeOpsH 17) := by
  have := phasesFollowH_tree Φ P17H h x
  rwa [K.treePartH_ops P17H (by decide +kernel)] at this

end Lvm6

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-- **Positive** (`accOfH`): it walks `sched6H`. -/
theorem accOfH_def (sh : Lvm6.Shape) (π : ByteArray) (tr : Trace) :
    accOfH sh π tr = ((PA π sh.levs tr).walk sh.levs (Lvm6.sched6H sh) (ns0 sh (aOf tr 1), 2)).1.acc := by
  unfold accOfH
  with_reducible rfl

/-- **Positive** (`accOfH`): at `P17H` it walks the kernel-checked H(0) schedule literal. -/
theorem accOfH_P17H (π : ByteArray) (tr : Trace) : accOfH Lvm6.P17H π tr =
    ((PA π Lvm6.P17H.levs tr).walk Lvm6.P17H.levs Lvm6.schedP17H (ns0 Lvm6.P17H (aOf tr 1), 2)).1.acc := by
  rw [accOfH_def, Lvm6.sched6H_P17H_eq]

/-- **Negative** (`accOfH`): the schedule it walks at `P17H` is not the leader's. -/
theorem accOfH_sched_ne : ∃ S, (∀ π tr, accOfH Lvm6.P17H π tr =
    ((PA π Lvm6.P17H.levs tr).walk Lvm6.P17H.levs S (ns0 Lvm6.P17H (aOf tr 1), 2)).1.acc) ∧
    S ≠ Lvm6.sched6 Lvm6.P17H :=
  ⟨_, accOfH_def Lvm6.P17H, Lvm6.sched6H_P17H_ne⟩

end Lvm6.Q

/-! ### The child: S6, S7 -/

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q

/-- **What the node establishes about a child at a plan `P`, decision `F` and decision reads `acc`** (the body of
`ChildOk`, generic in what H(0) changes). -/
def ChildOkAt (P : List PE6) (F : Digest → ByteArray → List V.NV → Bool) (acc : ByteArray → Trace → List V.NV)
    (vk c : Digest) (tr : Trace) (σ : Sig) : Prop :=
  LinkOk6 P c tr ∧ ChildHdr6 vk c tr ∧ PowOK6 P tr ∧ F vk (reassemble6 P tr) (acc (reassemble6 P tr) tr) = true ∧
    SigOk vk (traceDigest tr) σ = true

/-- **Positive** (template): the leader's `ChildOk Φ` is `ChildOkAt P6 (F6 Φ P17) (accOf P17)`. -/
theorem childOk_at (Φ : Phases) (vk c : Digest) (tr : Trace) (σ : Sig) :
    ChildOk Φ vk c tr σ ↔ ChildOkAt P6 (F6 Φ P17) (accOf P17) vk c tr σ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

variable (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
  (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
  (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)

/-- **Positive** (S6): `ChildOkH` is `ChildOkAt P6H (F6H … P17H) (accOfH P17H)` (negatives: `P6H_ne`,
`sched6H_P17H_ne`). -/
theorem childOkH_at (vk c : Digest) (tr : Trace) (σ : Sig) :
    ChildOkH typed ring whir vk c tr σ ↔ ChildOkAt P6H (F6H typed ring whir P17H) (accOfH P17H) vk c tr σ :=
  ⟨fun h ↦ by unfold ChildOkAt; with_reducible exact ⟨h.1, h.2, h.3, h.4, h.5⟩,
    fun h ↦ by unfold ChildOkAt at h; with_reducible exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **Positive** (S6): an H(0) child's trace has the H(0) plan's 3,294 entries. -/
theorem childOkH_length (vk c : Digest) (tr : Trace) (σ : Sig) (h : ChildOkH typed ring whir vk c tr σ) :
    tr.length = 3294 := h.link.1.trans P6H_length

/-- **Negative** (S6, at the leader's `F6`): a leader child (3,340 entries) is not an H(0) child. -/
theorem childOk_not_H (Φ : Phases) (vk c : Digest) (tr : Trace) (σ : Sig) (h : ChildOk Φ vk c tr σ) :
    ¬ ChildOkH typed ring whir vk c tr σ := fun hH ↦ by
  have h1 := childOkH_length typed ring whir vk c tr σ hH
  have h2 : tr.length = 3340 := h.link.1.trans (by rw [P6, Lvm6.planOf_P17_eq]; decide +kernel)
  omega

/-- **Positive** (S6′): its body, `ChildOkH` to `accV` of `VSasmH … P17H` on the reassembled proof. -/
theorem accV_of_childOkH_def : Stmt.accV_of_childOkH =
    ∀ (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
      (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
      (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest) (tr : Trace)
      (σ : Sig), ChildOkAt P6H (F6H typed ring whir P17H) (accOfH P17H) vk c tr σ →
        accV (VSasmH typed ring whir P17H) vk c ⟨reassemble6 P6H tr, tr, σ⟩ = true := by
  unfold Stmt.accV_of_childOkH
  simp only [childOkH_at]

/-- **The header bridge at a plan `P` and shape `sh`** (the body of CA3's item 1, generic). -/
def HdrOkAt (P : List PE6) (sh : Shape) : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P c tr → ChildHdr6 vk c tr →
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c ((reassemble6 P tr).extract 0 (hdrLen sh)) = true

/-- **The `'S'` byte at a plan `P`** (the body of CA3's item 2, generic). -/
def IsSAt (P : List PE6) : Prop :=
  ∀ (vk c : Digest) (tr : Trace), LinkOk6 P c tr → ChildHdr6 vk c tr → isS (reassemble6 P tr) = true

/-- **Positive** (template): the leader's item 1 is `HdrOkAt P6 P17`. -/
theorem hdrOk_at : Stmt.hdrOk_of_childHdr6 = HdrOkAt P6 P17 := by
  unfold Stmt.hdrOk_of_childHdr6 HdrOkAt
  with_reducible rfl

/-- **Positive** (S7): `hdrOk_of_childHdr6H` is `HdrOkAt P6H P17H` (negative: `P6H_ne`). -/
theorem hdrOkH_at : Stmt.hdrOk_of_childHdr6H = HdrOkAt P6H P17H := by
  unfold Stmt.hdrOk_of_childHdr6H HdrOkAt
  with_reducible rfl

/-- **Positive** (template): the leader's item 2 is `IsSAt P6`. -/
theorem isS_at : Stmt.isS_of_childHdr6 = IsSAt P6 := by
  unfold Stmt.isS_of_childHdr6 IsSAt
  with_reducible rfl

/-- **Positive** (S7): `isS_of_childHdr6H` is `IsSAt P6H`. -/
theorem isSH_at : Stmt.isS_of_childHdr6H = IsSAt P6H := by
  unfold Stmt.isS_of_childHdr6H IsSAt
  with_reducible rfl

end Lvm6.Node

/-! ### The child on the signed stream: S8 -/

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

/-- **A child on the signed stream at a signed plan `sp`, plan `P`, traces `sem`/`phys`, decision `F`, reads `acc`**
(the body of `LayerChildOk`, generic in what H(0) changes). -/
def LayerChildOkAt (sp P : List PE6) (sem phys : List Word → Trace) (F : Digest → ByteArray → List V.NV → Bool)
    (acc : ByteArray → Trace → List V.NV) (vk c : Digest) (ws : List Word) (σ : Sig) : Prop :=
  hashedLen6 sp ≤ 8 * ws.length ∧ LinkOk6 P c (sem ws) ∧ ChildHdr6 vk c (sem ws) ∧ PowOK6 P (sem ws) ∧
    F vk (reassemble6 P (sem ws)) (acc (reassemble6 P (sem ws)) (sem ws)) = true ∧
    SigOk vk (traceDigest (phys ws)) σ = true

/-- **Positive** (template): the leader's `LayerChildOk Φ` is `LayerChildOkAt` at its plans and traces. -/
theorem layerChildOk_at (Φ : Phases) (vk c : Digest) (ws : List Word) (σ : Sig) :
    LayerChildOk Φ vk c ws σ ↔
      LayerChildOkAt signedPlan P6 semanticTrace physicalTrace (F6 Φ P17) (accOf P17) vk c ws σ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

variable (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
  (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
  (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)

/-- **Positive** (S8): `LayerChildOkH` is `LayerChildOkAt` at the H(0) signed plan, plan, traces, decision, reads. -/
theorem layerChildOkH_at (vk c : Digest) (ws : List Word) (σ : Sig) :
    LayerChildOkH typed ring whir vk c ws σ ↔
      LayerChildOkAt signedPlanH P6H semanticTraceH physicalTraceH (F6H typed ring whir P17H) (accOfH P17H)
        vk c ws σ :=
  ⟨fun h ↦ by unfold LayerChildOkAt; with_reducible exact ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ by
      unfold LayerChildOkAt at h
      with_reducible exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **Positive** (S8): the H(0) child's verifier is the decoder at `layoutH` over `toVH P17H`, deciding by `F6H`
(negative: `toVH_ne`). -/
theorem layeredVSH_eq : layeredVSH typed ring whir =
    fun vk c ↦ runSmallCapsFastL layoutH (toVH P17H) (F6H typed ring whir P17H vk) vk c := by
  unfold layeredVSH
  with_reducible rfl

/-- **Negative** (S8): a stream too short for the H(0) signed plan's 403,456 bytes is not an H(0) child. -/
theorem layerChildOkH_size (vk c : Digest) (ws : List Word) (σ : Sig)
    (h : LayerChildOkH typed ring whir vk c ws σ) : 50432 ≤ ws.length := by
  have := h.size
  rw [signedGeometryH] at this
  omega

/-- **Positive** (`semanticTraceH`, `canonicalOrderH`): the semantic trace is the physical trace in H(0)
canonical order. -/
theorem semanticTraceH_eq (ws : List Word) : semanticTraceH ws = canonicalOrderH (physicalTraceH ws) := by
  unfold semanticTraceH canonicalOrderH physicalTraceH
  with_reducible rfl

/-- **Positive** (`childFromPhysicalH`, `layeredChildH`): the child read from the physical trace is the layered
child (`childFromPhysical_eq` at H(0)). -/
theorem childFromPhysicalH_eq (ws : List Word) (σ : Sig) :
    childFromPhysicalH (physicalTraceH ws) σ = layeredChildH ws σ := by
  unfold childFromPhysicalH layeredChildH
  rw [semanticTraceH_eq]

/-- **Positive** (`semanticTraceH`): it has the H(0) plan's 3,294 entries (the leader's `semanticSize`: 3,340). -/
theorem semanticSizeH (ws : List Word) : (semanticTraceH ws).length = 3294 := by
  rw [semanticTraceH, Multiproof.Plan.toCanonical_length, ← Lvm6.planOfH_P17H_eq]
  exact Lvm6.Node.P6H_length

/-- **Positive** (`physicalTraceH`): it has the H(0) signed plan's 3,294 entries. -/
theorem physicalSizeH (ws : List Word) : (physicalTraceH ws).length = 3294 := by
  rw [physicalTraceH, decode6_length, signedCountH]

/-- **Positive** (`toSignedH`): `layoutH`'s raw order undoes it on every index of the H(0) plan. -/
theorem toSignedH_roundtrip :
    (List.range 3294).all (fun i ↦ toRawItemL layoutH (toSignedH i) == i) = true := by
  decide +kernel

/-- **Negative** (`toSignedH`): it is not the leader's map (index 992 opens the leader's first group, not the
H(0) one). -/
theorem toSignedH_ne : toSignedH 992 ≠ toSigned 992 := by decide

/-- **Positive** (`Node.Asm.trOfSH`): the trace read off a stack is the H(0) physical trace of its words (negative:
`physicalSizeH`, 3,294 entries, against the leader's 3,340). -/
theorem trOfSH_eq (q : Lvm6.Stack) : Node.Asm.trOfSH q = physicalTraceH (Node.Asm.wsS q) := by
  rw [Node.Asm.trOfSH, physicalPlanH_eq]
  rfl

/-- **Positive** (S8′): its body, `LayerChildOkH` to `accV` of `layeredVSH` on `layeredChildH`. -/
theorem layeredChild_accH_def : Stmt.layeredChild_accH =
    ∀ (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
      (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
      (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool) (vk c : Digest)
      (ws : List Word) (σ : Sig),
      LayerChildOkAt signedPlanH P6H semanticTraceH physicalTraceH (F6H typed ring whir P17H) (accOfH P17H)
        vk c ws σ → accV (layeredVSH typed ring whir) vk c (layeredChildH ws σ) = true := by
  unfold Stmt.layeredChild_accH
  simp only [layerChildOkH_at]

end Multiproof.SmallCaps

/-! ### The node statement: S9 -/

namespace Lvm6

open RecursionFast Lvm.T

/-- **Positive** (S9): `node6VH` is the leader's `node6V` with the H(0) verifier at `P17H`. -/
theorem node6VH_iff (VS : Shape → SProg) (rest : Hdr → Stack → Prop) (childOf : Stack → Signed)
    (sigLeafOf : Stack → Sig) :
    Stmt.node6VH VS rest childOf sigLeafOf ↔ Stmt.node6V (fun _ ↦ VS P17H) rest childOf sigLeafOf := by
  simp only [Stmt.node6VH, Stmt.node6V, nodeSound6VH_iff]

/-- **S9's header bridge holds** (`hdrView_of_ok` is generic in the shape). -/
theorem hdrView_okVH : Stmt.hdrView_okVH :=
  fun vk c x _ h ↦ hdrView_of_ok P17H vk c x h

/-- **Positive** (`V.typedV`, `V.whirV`): they are the fields of V's phases `phasesV`. -/
theorem phasesV_fields (inst : Hdr → Ty.TyInst6) : V.phasesV inst = phases6 (V.typedV inst) ringPhase6 V.whirV :=
  rfl

/-- **Positive** (S9′): `node6VH_deployed` is the leader's `node6V` with the H(0) child's verifier at V's phases,
the H(0) child read off the stack and `σ_leaf` as stored (`node6V_final`'s arguments, H(0)). -/
theorem node6VH_deployed_iff (inst : Hdr → Ty.TyInst6) (rest : Hdr → Stack → Prop) :
    Stmt.node6VH_deployed inst rest ↔
      Stmt.node6V (fun _ ↦ Multiproof.SmallCaps.layeredVSH (V.typedV inst) ringPhase6 V.whirV) rest
        (fun q ↦ Multiproof.SmallCaps.childFromPhysicalH (Node.Asm.trOfSH q) (Node.Asm.σOfS q)) Node.Asm.σlOfS := by
  unfold Stmt.node6VH_deployed
  exact node6VH_iff _ _ _ _

end Lvm6

/-! ## C1-r2: the tree phase's guards and the child's plan, read through templates -/

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- The tree phase of `prog6` with the batch abstracted (the template of `treeProgS6` and `treeProgS6H`). -/
def treeProgS6With (prog : ℕ → VerifierProgram TreeOut) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    VerifierProgram Lvm6.TreeOut :=
  if TreeShapeOK sh then
    if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
      prog (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
    else VerifierProgram.fail
  else VerifierProgram.fail

/-- **Positive** (template): the leader's tree phase is the template at `treeProg`. -/
theorem treeProgS6_with : treeProgS6 = treeProgS6With treeProg := rfl

/-- **Positive** (`treeProgS6H`): the H(0) tree phase is the same template at `treeProgH`. -/
theorem treeProgS6H_with : treeProgS6H = treeProgS6With treeProgH := by
  unfold treeProgS6H treeProgS6With
  with_reducible rfl

end Lvm6.K

namespace Lvm6.QK

/-- **Positive** (`P17H`): its plain layer tape is `P18`'s; only the tree tape (`layerTapeH`) is new. -/
theorem layerTape_P18 (κ : ℕ) : Lvm6.P17H.layerTape κ = Lvm6.P18.layerTape κ := rfl

end Lvm6.QK

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Multiproof.Plan

/-- The layered child with its plan and its two traces abstracted (the template of `layeredChild` and
`layeredChildH`). -/
noncomputable def layeredChildAt (P : List PE6) (sem phys : List Word → Trace) (ws : List Word) (σ : Sig) :
    Signed :=
  ⟨encodeFallback (reassemble6 P (sem ws)) (sem ws), phys ws, σ⟩

/-- **Positive** (template): the leader's child is the template at `P6` and the leader's traces. -/
theorem layeredChild_at (ws : List Word) (σ : Sig) :
    layeredChild ws σ = layeredChildAt P6 semanticTrace physicalTrace ws σ := by
  unfold layeredChild layeredChildAt
  with_reducible rfl

/-- **Positive** (`layeredChildH`): the H(0) child is the template at `P6H` and the H(0) traces. -/
theorem layeredChildH_at (ws : List Word) (σ : Sig) :
    layeredChildH ws σ = layeredChildAt P6H semanticTraceH physicalTraceH ws σ := by
  unfold layeredChildH layeredChildAt
  with_reducible rfl

/-- The child read from a physical trace with its plan and canonical order abstracted (the template of
`childFromPhysical` and `childFromPhysicalH`). -/
noncomputable def childFromPhysicalAt (P : List PE6) (canon : Trace → Trace) (tr : Trace) (σ : Sig) : Signed :=
  ⟨encodeFallback (reassemble6 P (canon tr)) (canon tr), tr, σ⟩

/-- **Positive** (template): the leader's child from its physical trace is the template at `P6` and
`canonicalOrder`. -/
theorem childFromPhysical_at (tr : Trace) (σ : Sig) :
    childFromPhysical tr σ = childFromPhysicalAt P6 canonicalOrder tr σ := by
  unfold childFromPhysical childFromPhysicalAt
  with_reducible rfl

/-- **Positive** (`childFromPhysicalH`): the H(0) one is the template at `P6H` and `canonicalOrderH`. -/
theorem childFromPhysicalH_at (tr : Trace) (σ : Sig) :
    childFromPhysicalH tr σ = childFromPhysicalAt P6H canonicalOrderH tr σ := by
  unfold childFromPhysicalH childFromPhysicalAt
  with_reducible rfl

end Multiproof.SmallCaps
