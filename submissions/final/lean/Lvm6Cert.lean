import Lvm6CertRead
import Lvm6NodeAsm
import Lvm6XCorrect
import Lvm6VHdr
import Lvm6VGuard
import Lvm6SpPhase
import Lvm6TyFollows
import Lvm6WhirFollow
import Lvm6WhirCommit
import Lvm6WhirBack
import Lvm6VQueries
import Lvm6P17MemoS
import Lvm6NodeFinal
import Lvm6CertMA
import Lvm6CertOpen
import Lvm6XDom
import Lvm6VGuard6
import Lvm6WOnly
import Lvm6VS1F
import Lvm6VM2W
import Lvm6VWFast
import Lvm6VS1Drv
import Lvm6VPhiE8

section
-- Lvm6CertExt
section
-- Lvm6CertPhasesX
section
-- Lvm6CertPhases
-- New for lvm6 (WP C3 of CERT, links 5, 7, 8 and the node transport of link 11): the deployed phases with the opening
-- keyed on the shape (`whirAt`), the form `open6XD`'s `hw` asks, and their certificate inputs.

/-!
# The certificate's phases `Φ6`

* **`phasesW inst`** = `phases6 (typedPhase6 · (inst ·)) ringPhase6 (whirAt whirP)`: `phasesV inst` with W1's opening
  keyed on the shape (`whirP` on shapes with `P17`'s opening constants, rejection elsewhere).
* **`Φ6 B h`** = `phasesW (inst6 B h)`: the phases at the guard's instance; `(Φ6 B h).whir = whirAt whirP` by `rfl`.
* **`prog6_whir`**, **`VSasm_whir`**: `prog6` and `VSasm` at a shape read the opening only at that shape.
  **`VSasm_whirAt`**: `VSasm (phasesV inst) sh = VSasm (phasesW inst) sh` where `openKey sh`; `VSasm_whirAtD` at `P17`.
* **`queries_VSasm`**, **`queries_VSF6`**: `V_S` at `P17` asks at most `P17.qS` queries (`VS6_queries`, `queriesD`).
* **`phasesFollowW`** (`PhasesFollow` at `P17`), **`openGoodW`** (`openGoodC GWDc`), **`phaseSpecsW`** (`PhaseSpecs`
  with `SGood6` and `TGood6 (inst x)`), at every instance map; the `Φ6` forms are corollaries.
* **`listL_I6`**: `PhaseSpecs`'s field `listL` for W1's seam `I6` (`listL_I6_of`: `openKey` fixes `L₀ = P17.L₀`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The phases -/

/-- **The deployed phases with the shape-keyed opening** at a typed instance map: `phasesV inst` with
`whirAt whirP` in place of `fun _ cl ↦ whirP cl`. -/
noncomputable def phasesW (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6 (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (whirAt Whir.whirP)

/-- **The certificate's phases** at the guard's instance `inst6 B h`. -/
noncomputable def Φ6 (B : TyBase6) (h : staticOk6 B = true) : Phases := phasesW (inst6 B h)

theorem Φ6_whir (B : TyBase6) (h : staticOk6 B = true) : (Φ6 B h).whir = whirAt Whir.whirP := rfl

/-! ## Link 7: `VSasm` reads the opening only at its shape -/

/-- **`prog6` at a shape reads the opening only at that shape.** -/
theorem prog6_whir (Φ : Phases) (w : Shape → StackClaim6 → VerifierProgram Bool) {sh : Shape}
    (hw : w sh = Φ.whir sh) : prog6 { Φ with whir := w } sh = prog6 Φ sh := by
  funext vk x
  simp only [prog6, rest6, batchJ, hw]

/-- **`VSasm` at a shape reads the opening only at that shape.** -/
theorem VSasm_whir (Φ : Phases) (w : Shape → StackClaim6 → VerifierProgram Bool) {sh : Shape}
    (hw : w sh = Φ.whir sh) : VSasm { Φ with whir := w } sh = VSasm Φ sh := by
  unfold VSasm F6
  rw [prog6_whir Φ w hw]

/-- `whirAt whirP` is `whirP` on a shape with `P17`'s opening constants. -/
theorem whirAt_key {sh : Shape} (hk : openKey sh = true) : whirAt Whir.whirP sh = fun cl => Whir.whirP cl :=
  funext fun _ => ite_eq_left hk

/-- **`VSasm_whirAt`**: on a shape with `P17`'s opening constants, `phasesV` and `phasesW` give the same `V_S`. -/
theorem VSasm_whirAt (inst : Hdr → Ty.TyInst6) {sh : Shape} (hk : openKey sh = true) :
    VSasm (phasesV inst) sh = VSasm (phasesW inst) sh :=
  (VSasm_whir (phasesV inst) (whirAt Whir.whirP) (whirAt_key hk)).symm

/-- `VSasm_whirAt` at `P17`. -/
theorem VSasm_whirAtD (inst : Hdr → Ty.TyInst6) : VSasm (phasesV inst) P17 = VSasm (phasesW inst) P17 :=
  VSasm_whirAt inst openKey_P17

/-- `VSasm_whirAtD` at the guard's instance: `VSasm (phasesV (inst6 B h))` (`VSspec6`'s branch with the guard on)
is `VSasm (Φ6 B h)` at `P17`. -/
theorem VSasm_Φ6 (B : TyBase6) (h : staticOk6 B = true) :
    VSasm (phasesV (inst6 B h)) P17 = VSasm (Φ6 B h) P17 :=
  VSasm_whirAtD (inst6 B h)

/-! ## Link 5: the query bound -/

/-- **`P17`'s walk count is within `qS`** (`qOf`, V1's driver walk, against FORMAT6's `qS`). -/
theorem queriesD : 2 + qOf (toV P17).levs (sched6 P17) ≤ P17.qS := by
  rw [sched6_P17_eq]
  decide +kernel

theorem toV_sched (sh : Shape) : (toV sh).sched = sched6 sh := rfl

/-- `VS6_queries` at `P17` with `queriesD`. -/
theorem VS6_queriesD (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((VS6 (toV P17) F vk c π).queries H).length ≤ P17.qS := by
  have h := VS6_queries (toV P17) F vk c π H
  rw [toV_sched] at h
  exact Nat.le_trans h queriesD

/-- **`V_S` for any phases asks at most `qS` queries at `P17`.** -/
theorem queries_VSasm (Φ : Phases) (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((VSasm Φ P17 vk c π).queries H).length ≤ P17.qS :=
  VS6_queriesD (F6 Φ P17 vk) vk c π H

/-- **The guarded fast `V_S` asks at most `qS` queries at `P17`**, for either value of the guard. -/
theorem queries_VSF6 (B : TyBase6) (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((VSF6 B P17 vk c π).queries H).length ≤ P17.qS := by
  unfold VSF6
  split
  · exact VS6_queriesD _ vk c π H
  · simp [OProg.queries]

/-! ## Link 8: the certificate's phase inputs -/

/-- `whirAt whirP` follows §6.6 of `P17`'s schedule. -/
theorem whirAt_follows (cl : StackClaim6) :
    Follows (whirAt Whir.whirP P17 cl) (opsOf P17.levs P17.openPart) := by
  rw [whirAt_key openKey_P17]
  exact Whir.whirP_follows cl

/-- **`PhasesFollow` at `P17`** for the shape-keyed phases at every instance map. -/
theorem phasesFollowW (inst : Hdr → Ty.TyInst6) : PhasesFollow (phasesW inst) P17 :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17 rfl (inst x)) (ringPhase6_follows P17)
    whirAt_follows

/-- **The opening's good-history facts** (`HG`) for the shape-keyed phases. -/
theorem openGoodW (inst : Hdr → Ty.TyInst6) : Stmt.openGoodC Whir.GWDc (phasesW inst).whir :=
  X.openGoodC_W1

/-- **`listL` from a key that fixes `L₀`**: if every shape with `P17`'s opening constants has `L₀ ≥ P17.L₀`, the list
bound holds for `I6` (`ID`'s `L₀` is `111`, which is `P17.L₀` by definition; `Itriv`'s is `0`). `openKey` reads `L₀` (its last conjunct), so the hypothesis holds: `listL_I6`. -/
theorem listL_I6_of (hk : ∀ sh, openKey sh = true → P17.L₀ ≤ sh.L₀) : ∀ sh, (Whir.I6 sh).L₀ ≤ sh.L₀ := fun sh => by
  by_cases k : openKey sh = true
  · rw [show Whir.I6 sh = Whir.ID from ite_eq_left k]
    exact hk sh k
  · rw [show Whir.I6 sh = Whir.Itriv from ite_eq_right k]
    exact Nat.zero_le _

/-- **The list bound of W1's seam** (`PhaseSpecs.listL` for `I6`): `openKey` fixes `L₀ = P17.L₀`. -/
theorem listL_I6 : ∀ sh, (Whir.I6 sh).L₀ ≤ sh.L₀ :=
  listL_I6_of fun sh hk => by
    simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2.ge

/-- **`PhaseSpecs`** for the shape-keyed phases at every instance map (sponge relation `SGood6`, typed relation
`TGood6 (inst x)`), from W1's, RS's, Y1's and MA's phase statements and the list bound `listL_I6`. -/
theorem phaseSpecsW (inst : Hdr → Ty.TyInst6) :
    PhaseSpecs (phasesW inst) Whir.I6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst x) q) :=
  SP.phases6_specs Whir.commitSpec6_W1 (fun sh x => Ty.typedSpec6 sh (inst x)) ringSpec6_asm Whir.openSpec6_W1 listL_I6
    (fun sh x => Ty.typedPhase6_noCommit sh (inst x)) ringPhase6_noCommit (typedPhase6_ma_at inst)

/-! ## The `Φ6` forms -/

section Φ6

variable (B : TyBase6) (h : staticOk6 B = true)

theorem phasesFollow6 : PhasesFollow (Φ6 B h) P17 := phasesFollowW (inst6 B h)

theorem openGood6 : Stmt.openGoodC Whir.GWDc (Φ6 B h).whir := openGoodW (inst6 B h)

theorem phaseSpecs6 :
    PhaseSpecs (Φ6 B h) Whir.I6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst6 B h x) q) :=
  phaseSpecsW (inst6 B h)

end Φ6

end Lvm6.V

end

set_option autoImplicit false

namespace Lvm6

open RecursionFast Lvm.T

/-- **`node6V` reads its verifier only at `P17`**: it moves along an equality of the verifiers at `P17`. -/
theorem Stmt.node6V_of_eq {VS VS' : Shape → SProg} (e : VS P17 = VS' P17) {rest : Hdr → Stack → Prop}
    {childOf : Stack → Signed} {sigLeafOf : Stack → Sig} (H : Stmt.node6V VS rest childOf sigLeafOf) :
    Stmt.node6V VS' rest childOf sigLeafOf := fun vk => e ▸ H vk

end Lvm6

namespace Lvm6.V

open RecursionFast Lvm.T Lvm6.Node Lvm6.Node.Asm Lvm6.Node.Ti Multiproof.SmallCaps

theorem fallbackVS_whirAtD (inst : Hdr → Ty.TyInst6) :
    fallbackVS (phasesV inst) = fallbackVS (phasesW inst) := by
  funext vk c π
  unfold fallbackVS F6
  have h : prog6 (phasesW inst) P17 = prog6 (phasesV inst) P17 :=
    prog6_whir (phasesV inst) (whirAt Whir.whirP) (whirAt_key openKey_P17)
  rw [h]

theorem fallbackVS_Φ6 (B : TyBase6) (h : staticOk6 B = true) :
    fallbackVS (phasesV (inst6 B h)) = fallbackVS (Φ6 B h) :=
  fallbackVS_whirAtD (inst6 B h)

/-- **`node6V` at the shape-keyed phases** for `fallbackVS`, any layout and class table. -/
theorem node6V_phasesW (lay : Lvm.Typed.Lay) (P : PT) (h : staticOk6 (tyBaseOf lay P) = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesW (inst6 (tyBaseOf lay P) h))) (Node.Asm.rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_whirAtD _) (node6V_final_fallback lay P h)

/-- **`node6V` at `Φ6`** for `fallbackVS` on the deployed base `tiOf6 P`. -/
theorem node6V_Φ6 (P : PT) (h : staticOk6 (tiOf6 P) = true) :
    Stmt.node6V (fun _ => fallbackVS (Φ6 (tiOf6 P) h)) (Node.Asm.rest6 (tiOf6 P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_Φ6 _ h) (node6V_tiOf6_fallback P h)

end Lvm6.V

end

-- New for lvm6 (WP C5, CERT-plan link 10): the extractor's obligations `Ext6` for `kcertAsmG`, with no luck
-- (`BL := False`) and the extraction map `ExtSpec6 (I6 P17)`, from the node theorem (link 11) and the reader
-- equalities (link 12).

/-!
# `Xe`: the extractor's obligations (WP C5)

`open6XD` takes `Xe : ∀ vk, Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood)` and
`hX : ∀ vk, (Xe vk).ext = ExtSpec6 (I6 P17)`. This module builds `Xe`, so that `hX` is `rfl`.

* **No luck**: `BL := False`. Every rule about luck holds, and `esc` of the invariant `¬ False` is `0`
  (`esc_of_forall`). `extract` then has to hold on **every** accepting history whose `G6` holds.
* **`extract6`**: `G6` gives a pinned history with a candidate `q` good for the header's view (`GoodAll`); the
  extraction map's stack `pick6 (I6 P17) h` is `q` (`pick6_eq`); the scheme's header check gives the view's
  well-formedness, statement and key (`hdrView_ok`); `extSpec6_eq` puts `ExtSpec6` in the node theorem's readers;
  the node theorem `node6V` gives the relation.
* **`hdrView_ok`**: `Stmt.hdrView_okV` without its length premise. The scheme's `ok c x` is the header check on
  the bytes `x` alone (`scheme6V`), and the length of `x` is not in it; `hdrView_okV`'s proof does not use it.
* **`XeOf`**: `Xe` for any phases `Φ`, branch `VS` and relations `SGood`, `TGood` under `node6V` for their
  conjunction. **`XeB`**: at the guard's instance, `SGood := fun _ q ↦ SGood6 q`,
  `TGood := fun x q ↦ TGood6 (inst6 B h x) q`, from `node6V` for `Node.Asm.rest6 B h`.
* **`Xe6`**: `XeB` at C3's phases `Φ6 B h` and `V_S` `VSasm (Φ6 B h)`, given `node6V` there; **`Xe6T`**: at the
  deployed base `tiOf6 P`, with C3's `node6V_Φ6`. `Xe6_ext`, `Xe6T_ext`: `hX` by `rfl`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (G6 ExtSpec6 pick6 pick6_mem)

/-! ## No luck -/

/-- **An invariant that always holds is never escaped.** -/
theorem esc_of_forall {D : List Ev → Prop} (hD : ∀ h, D h) :
    ∀ (p : VerifierProgram Bool) (h : List Ev), esc D h p = 0
  | .ret true, h => by simp [esc, hD h]
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read k, h => by simp [esc, hD h]
  | .grind b k, h => by simp [esc, hD h]
  | .commit ht w k, h => by simp [esc, hD h]
  | .sample k, h => by simp [esc, esc_of_forall hD (k _)]
  | .query i ps k, h => by
    simp only [esc]
    split
    · exact esc_of_forall hD _ _
    · rfl

/-! ## The header -/

/-- **`Stmt.hdrView_okV` without the length premise**: a header the scheme's check accepts has a well-formed
view whose statement is `c` and whose key is `vk`. Both header lemmas use `hdrView_of_ok`. -/
theorem hdrView_ok (vk c : Digest) (x : List UInt8)
    (h : V.hdrOkWith leafStmt nodeStmt (2 ^ P17.logN) vk c ⟨x.toArray⟩ = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk :=
  hdrView_of_ok P17 vk c x h

/-- **The scheme's check gives the header's view**: `hdrView_ok` at `schemeOf prog P17 vk`'s `ok`. -/
theorem hdrView_ok_of {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest}
    {x : List UInt8} (hok : (schemeOf prog P17 vk).ok c x = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk :=
  hdrView_ok vk c x hok

/-! ## The extraction -/

/-- **The pinned pick is the candidate**: on a pinned history, `pick6` is any candidate. -/
theorem pick6_eq {I : OpeningIface} {h : List Ev} {q : Stack} (hp : I.pinned h) (hq : q ∈ I.cands h) :
    pick6 I h = q :=
  I.pinned_sub h hp (pick6_mem ⟨q, hq⟩) hq

section Ext

open Multiproof.SmallCaps

/-- The physical-order extraction specification for `P17` (`layeredOut` target). -/
noncomputable def ExtSpec6F (I : OpeningIface) (_c : Digest) (x : List UInt8) (h : List Ev) : Wit :=
  let q := pick6 I h
  witOf6 (hdrView P17 x) q (childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) (Node.Asm.σlOfS q)

variable {Φ : Phases} {VS : Shape → SProg} {SGood TGood : Hdr → Stack → Prop}

/-- **The extraction is sound** (`Ext6.extract` without luck) for physical-order children. -/
theorem extract6
    (hN : Stmt.node6V VS (fun x q ↦ SGood x q ∧ TGood x q)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    {vk c : Digest} {x : List UInt8} {h : List Ev} (hok : (schemeOf (prog6 Φ) P17 vk).ok c x = true)
    (hG : G6 SGood TGood x h) : Rel (accV (VS P17) vk) c (ExtSpec6F (Whir.I6 P17) c x h) := by
  obtain ⟨⟨hp, q, hq, hT, hS, hTg⟩, -⟩ := hG
  obtain ⟨hwf, hst, hvk⟩ := hdrView_ok_of hok
  unfold ExtSpec6F
  rw [pick6_eq hp hq]
  exact hN vk c (hdrView P17 x) q hwf hst hvk ⟨hT, hS, hTg⟩

/-- **`Xe`** for `kcertAsmG` at the phases `Φ`: no luck (`BL := False`), the extraction map `ExtSpec6F (I6 P17)`. -/
noncomputable def XeOf
    (hN : Stmt.node6V VS (fun x q ↦ SGood x q ∧ TGood x q)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk : Digest) : Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood) where
  BL _ _ := False
  BL_nil _ := not_false
  BL_read _ _ _ _ := not_false
  BL_commit _ _ _ _ _ := not_false
  BL_group _ _ _ _ _ := by
    rw [esc_of_forall (fun _ => not_false)]
    exact zero_le
  ext := ExtSpec6F (Whir.I6 P17)
  extract hok _ _ hG _ _ := extract6 hN hok hG

end Ext

/-! ## At the guard's instance -/

section Inst

open Multiproof.SmallCaps

variable {Φ : Phases} {VS : Shape → SProg} (B : V.TyBase6) (hB : V.staticOk6 B = true)

/-- **`Xe` at the guard's instance**: the sponge relation `SGood6` and the typed relation of `inst6 B hB` at the
header, from `node6V` for `Node.Asm.rest6 B hB`. -/
noncomputable def XeB
    (hN : Stmt.node6V VS (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk : Digest) :
    Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 B hB x) q)) :=
  XeOf hN vk

/-- **`hX`**: the extraction map is `ExtSpec6F (I6 P17)`. -/
theorem XeB_ext
    (hN : Stmt.node6V VS (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk : Digest) : (XeB (Φ := Φ) B hB hN vk).ext = ExtSpec6F (Whir.I6 P17) :=
  rfl

end Inst

/-! ## At the certificate's phases -/

open Multiproof.SmallCaps in
/-- **`Xe6`**: `Xe` at the certificate's phases `Φ6 B hB` and `V_S` `fallbackVS (Φ6 B hB)`. -/
noncomputable def Xe6 (B : V.TyBase6) (hB : V.staticOk6 B = true)
    (hN : Stmt.node6V (fun _ => fallbackVS (V.Φ6 B hB)) (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS) (vk : Digest) :
    Ext6 (schemeOf (prog6 (V.Φ6 B hB)) P17 vk) (Rel (accV (fallbackVS (V.Φ6 B hB)) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 B hB x) q)) :=
  XeB (VS := fun _ => fallbackVS (V.Φ6 B hB)) B hB hN vk

open Multiproof.SmallCaps in
/-- **`hX` for `Xe6`**, by `rfl`. -/
theorem Xe6_ext (B : V.TyBase6) (hB : V.staticOk6 B = true)
    (hN : Stmt.node6V (fun _ => fallbackVS (V.Φ6 B hB)) (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS) (vk : Digest) :
    (Xe6 B hB hN vk).ext = ExtSpec6F (Whir.I6 P17) :=
  rfl

open Multiproof.SmallCaps in
/-- **`Xe6` at the deployed base `tiOf6 P`**, with C3's `node6V_Φ6`. -/
noncomputable def Xe6T (P : V.PT) (hB : V.staticOk6 (Node.Ti.tiOf6 P) = true) (vk : Digest) :
    Ext6 (schemeOf (prog6 (V.Φ6 (Node.Ti.tiOf6 P) hB)) P17 vk)
      (Rel (accV (fallbackVS (V.Φ6 (Node.Ti.tiOf6 P) hB)) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 (Node.Ti.tiOf6 P) hB x) q)) :=
  Xe6 (Node.Ti.tiOf6 P) hB (V.node6V_Φ6 P hB) vk

open Multiproof.SmallCaps in
/-- **`hX` for `Xe6T`**, by `rfl`. -/
theorem Xe6T_ext (P : V.PT) (hB : V.staticOk6 (Node.Ti.tiOf6 P) = true) (vk : Digest) :
    (Xe6T P hB vk).ext = ExtSpec6F (Whir.I6 P17) :=
  rfl

end Lvm6.Cert

end

section
-- Lvm6VM2F
-- New for lvm6 (MUL2): the fast decision `F` over VS1's twins with the Keccak reductions, the phases' claims and the
-- opening on `m2B` (`FB`, `FB_eq`).

/-!
# MUL2: the fast decision with the reductions on `m2B`

`FH inst ev` (`Lvm6VS1F`) with the commitment phase `fCommit6B`, the tree phase `fTreePhB`, the sponge phase
`fSpongePhase6B` (`Lvm6VM2K`), the typed phase `fTypedPhase6XB`, the ring phase `fRingPhase6B` and the opening
`fWhirB` (`Lvm6VM2W`).

* `fTreePhB`, `fRest6B`, `fProg6B`, **`FB`**; **`FB_eq : FB inst ev = FH inst ev`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

/-- `fTreePh` over `fTreeProgS6B`, `treePhFB`. -/
def fTreePhB (sh : Lvm6.Shape) (x : Hdr) : VF PhF := VF.bind (fTreeProgS6B sh x) fun t => VF.pure (treePhFB t)

theorem fTreePhB_eq : fTreePhB = fTreePh := by
  funext sh x
  simp only [fTreePhB, fTreePh, fTreeProgS6B_eq, treePhFB_eq]

/-- `fRest6H` over the MUL2 phase twins. -/
def fRest6B (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePhB sh x) fun t =>
  VF.bind (fSpongePhase6B sh) fun s =>
  VF.bind (fTypedPhase6XB sh (inst x) ev) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6B sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhirB cl.f cl.v)

/-- `fProg6H` over `fRest6B`. -/
def fProg6B (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6B sh) fun c0 => fRest6B inst ev sh x c0

/-- **`FH` with the reductions, the claims and the opening on `m2B`.** -/
def FB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6B inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem fProg6B_eq (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) : fProg6B inst ev = fProg6H inst ev := by
  funext sh x
  simp only [fProg6B, fProg6H, fRest6B, fRest6H, fCommit6B_eq, fTreePhB_eq, fSpongePhase6B_eq, fTypedPhase6XB_eq,
    fRingPhase6B_eq, fWhirB_eq]

/-- **`FB` is `FH`.** -/
theorem FB_eq (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) : FB inst ev = FH inst ev := by
  funext sh π acc
  simp only [FB, FH, fProg6B_eq]
  rfl

end Lvm6.V

end

section
-- Lvm6VS1W
-- New for lvm6 (VS1): the kind test of a proof read off its byte array (`isSB = isS`), and `VwithT` behind it.

/-!
# VS1: the kind test without a copy

`isS π` reads `π.data.getD 0 0`; `π.data` turns the proof's byte array into an `Array UInt8` (a boxed copy of
every byte, `lean_byte_array_data`), about 1 ms a check in VS1's profile. `isSB` reads byte `0` of the byte array
itself.

* **`isSB`**, **`isSB_eq : isSB π = isS π`**;
* **`VwithS VS`**: the `S` branch behind `isSB`, else `VwithT VS`; **`VwithS_eq : VwithS VS = VwithT VS`**.
-/

set_option autoImplicit false

namespace Lvm6.VTw

open RecursionFast Lvm.T

/-- **`isS` off the byte array**: byte `0` (`0` past the end) is `sByte`. -/
def isSB (π : Proof) : Bool := (if h : 0 < π.size then π[0] else 0) == sByte

theorem isSB_eq (π : Proof) : isSB π = isS π := by
  rcases π with ⟨d⟩
  simp only [isSB, isS, Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    simp only [ByteArray.size] at h
    simp only [Array.getElem?_eq_getElem h, Option.getD_some]
    rfl
  · rename_i h
    simp only [ByteArray.size, Nat.not_lt, Nat.le_zero, Array.size_eq_zero_iff] at h
    simp [h]

/-- **`VwithT` behind the kind test `isSB`.** -/
def VwithS (VS : SProg) (vk c : Digest) (π : Proof) : OProg Bool :=
  if isSB π then VS vk c π else VwithT VS vk c π

theorem VwithS_eq (VS : SProg) : VwithS VS = VwithT VS := by
  funext vk c π
  unfold VwithS
  rw [isSB_eq]
  by_cases hS : isS π = true
  · simp only [hS, ite_true]
    rw [VwithT]
    simp only [hS, ite_true]
  · simp only [hS, Bool.false_eq_true, ite_false]

end Lvm6.VTw

end

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.X Lvm.FS LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V (TyBase6 staticOk6 inst6 Φ6 PT base6 guard6)
open Lvm6.X (fillIR descX6 LvD FDep finX)
open Multiproof.SmallCaps
open scoped NNReal

/-- The extractor's descent at `P17`: the fill, then the 3 levels and the final opening. -/
abbrev DD : XIR := .seq fillIR (descX6 (LvD FDep) finX)

/-- **The verifier's shape at `P17`**, a top-level constant. -/
def shV6 : V.VShape := toV P17

def le8A (a : Array UInt8) (o : ℕ) : ℕ :=
  ((List.range 8).map fun t => (a.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum

theorem le8A_toArray (l : List UInt8) (o : ℕ) : le8A l.toArray o = Q.le8 l o := by
  simp only [le8A, Q.le8, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

def pwOfA (Ti : Ty.TInst6) (a : Array UInt8) (y : ℕ) : Lvm.FK :=
  Lvm.QSig.w64 (le8A a (8 * (y - QD.pubBase Ti))).toUInt64

theorem pwOfA_toArray (Ti : Ty.TInst6) (H : List UInt8) : pwOfA Ti H.toArray = QD.pwOf Ti H := by
  funext y
  simp only [pwOfA, QD.pwOf, le8A_toArray]

def le8W (a : Array UInt8) (o : ℕ) : UInt64 :=
  (a.getD o 0).toUInt64 + (a.getD (o + 1) 0).toUInt64 * 0x100 + (a.getD (o + 2) 0).toUInt64 * 0x10000 +
    (a.getD (o + 3) 0).toUInt64 * 0x1000000 + (a.getD (o + 4) 0).toUInt64 * 0x100000000 +
    (a.getD (o + 5) 0).toUInt64 * 0x10000000000 + (a.getD (o + 6) 0).toUInt64 * 0x1000000000000 +
    (a.getD (o + 7) 0).toUInt64 * 0x100000000000000

theorem u8_toNat_ofNat64 (x : UInt8) : UInt64.ofNat x.toNat = x.toUInt64 :=
  UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_ofNat', UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by have := x.toNat_lt; omega))

theorem le8W_eq (a : Array UInt8) (o : ℕ) : (le8A a o).toUInt64 = le8W a o := by
  simp only [le8A, le8W, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.toUInt64_eq, UInt64.ofNat_add,
    UInt64.ofNat_mul, u8_toNat_ofNat64]
  simp only [Nat.reducePow, Nat.reduceMul]
  rw [show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_one]
  rfl

def pwOfW (pb : ℕ) (a : Array UInt8) (y : ℕ) : Lvm.FK := Lvm.QSig.w64 (le8W a (8 * (y - pb)))

theorem pwOfW_eq (Ti : Ty.TInst6) (a : Array UInt8) : pwOfW (QD.pubBase Ti) a = pwOfA Ti a := by
  funext y
  simp only [pwOfW, pwOfA, le8W_eq]

def inst6F (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) : Ty.TyInst6 :=
  let pb := QD.pubBase B.Ti
  { inst6 B h x with pw := pwOfW pb (Lvm6.hdrBytes x).toArray }

theorem inst6F_eq (B : TyBase6) (h : staticOk6 B = true) : inst6F B h = inst6 B h := by
  funext x
  simp only [inst6F, pwOfW_eq, pwOfA_toArray]
  rfl

/-- **The deployed `P17` `S`-branch**: pure answer-tape `fallbackVerifier` at `P17` behind `guard6`. -/
def VSc6 : SProg := fun vk c π =>
  if h : guard6 = true then
    fallbackVerifier shV6 (V.FB (inst6F base6 h) V.phiFast6 P17) vk c π
  else OProg.ret false

theorem VSc6_on (h : guard6 = true) : VSc6 = fallbackVS (Φ6 base6 h) := by
  funext vk c π
  unfold VSc6 fallbackVS fallbackVerifier
  rw [dif_pos h]
  split
  · dsimp only
    have ev : V.phiFast6 = base6.P.eval := V.phiFast6_eq
    have h' : staticOk6 base6 = true := h
    have hvs : V.VS6 shV6 (V.FB (inst6F base6 h') V.phiFast6 P17) vk c (π.extract 0 rawBytes) =
        V.VS6 (toV P17) (F6 (Φ6 base6 h') P17 vk) vk c (π.extract 0 rawBytes) := by
      change V.VS6 (toV P17) (V.FB (inst6F base6 h') V.phiFast6 P17) vk c (π.extract 0 rawBytes) = _
      rw [V.FB_eq, ev, V.FH_eq, inst6F_eq base6 h']
      have h1 : V.VSF6 base6 P17 vk c (π.extract 0 rawBytes) =
          V.VSspec6 base6 P17 vk c (π.extract 0 rawBytes) :=
        congrFun (congrFun (congrFun (V.VSF6_eqP17 base6) vk) c) (π.extract 0 rawBytes)
      simp only [V.VSF6, V.VSspec6, dif_pos h'] at h1
      have h2 : VSasm (V.phasesV (inst6 base6 h')) P17 vk c (π.extract 0 rawBytes) =
          VSasm (Φ6 base6 h') P17 vk c (π.extract 0 rawBytes) :=
        congrFun (congrFun (congrFun (V.VSasm_Φ6 base6 h') vk) c) (π.extract 0 rawBytes)
      exact h1.trans h2
    exact congrArg (fun p => match predict p (fallbackAnswerTape π) with
      | some (true, canonical) => compareAnswers (physicalOrder canonical)
      | _ => OProg.ret false) hvs
  · rfl

theorem VSc6_off (h : ¬ guard6 = true) : VSc6 = W.VSoff := by
  funext vk c π
  simp [VSc6, h, W.VSoff]

theorem queries_VSc6 (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSc6 vk c π).queries H).length ≤ qVlvm := by
  unfold VSc6
  split
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)
  · simp [OProg.queries]

theorem VSc6_replays (h : guard6 = true) (vk c : Digest) (π : Proof) (L : Log)
    (hacc : (VSc6 vk c π).runLog L = some true) :
    π.size = answerFallbackBytes ∧
      ((schemeOf (prog6 (Φ6 base6 h)) P17 vk).V c (π.extract 0 rawBytes)).runLog L = some true := by
  rw [VSc6_on h] at hacc
  unfold fallbackVS at hacc
  have hsz : π.size = answerFallbackBytes := by
    by_contra hne
    simp [fallbackVerifier, hne, OProg.runLog] at hacc
  have hvs : (VSasm (Φ6 base6 h) P17 vk c (π.extract 0 rawBytes)).runLog L = some true :=
    fallback_replays (toV P17) (F6 (Φ6 base6 h) P17 vk) vk c π L hacc
  rw [VSasm, V.VS6_refines (toV P17) vk (fun x acc ↦ V.replay (prog6 (Φ6 base6 h) P17 vk x) acc.reverse)
    (F6 (Φ6 base6 h) P17 vk) (fun _ _ ↦ rfl)] at hvs
  exact ⟨hsz, V.replay_refines (toV P17) vk (prog6 (Φ6 base6 h) P17 vk) L c (π.extract 0 rawBytes) hvs⟩

end Lvm6.Cert
