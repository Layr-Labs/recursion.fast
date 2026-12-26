-- New for lvm6 (WP N4-split). NODE3 §2 items (3) and (2) at `P17`: V1's values `(accOf ….map NV.val).reverse`
-- split into the six phase segments, the tree, sponge and typed segments match the circuit's stream slots
-- (`EvMatch`, `NoRows`, `PowLay`), and the commitment phase returns on its segment (`hc`); `dec_of_split`.
-- Δ6 (every H(0)): the `P17` sections are generic over the tree part `tp` (`Lvm6.Node.SplitAt`); the leader's
-- theorems are their instances at `P17.treePart` (statements unchanged), the H(0) child's in `Lvm6NodeSplitH`.
import Lvm6NodeSplitSim

/-!
# The stream-lane split at `P17` (WP N4-split)

The driver's walk from `st0` (V1's `ns0`, entry 2) is cut at the parts of `sched6 P17`: `segAt ws pre part` are
the values `part` adds after the items `pre` (`Lvm6NodeSplitSim.segV`).

* **`split6`**: `(accOf P17 π tr).map (NV.val π)).reverse = vc ++ vt ++ vs ++ vy ++ vr ++ vo` (the six
  `segAt`), and for `vt`, `vs`, `vy` at the circuit's slots `layItems (treeItems 18) aTree`,
  `layItems (spItems 13 ++ linkItems 13) aSp`, `layItems (tyItems ++ mbItems) aTy`: `PowLay`, `NoRows`,
  `EvMatch`. Inputs: the stream words `ws` cover the plan (`hashedLen6 P6 ≤ 8|ws|`), the memory's `K` cells
  `0 … |ws|−1` are the stream (`QIn6.stream`, `sbC = 0`), and `PowLanes6 P6 ws`.
* **`hc6`** (item (2)): `afterV (commit6 P17) vc = some (.ret c0)` for some `c0`: the kinds of `vc` and the
  grind of its ground draw (`PowOK6` from `PowLanes6`, at the plan entry the simulation names).
* **`inv_ring`**: the simulation state at the ring part (lane `partLane` of the items before it), for CC.
* **`dec_of_split`**: `dec_of_runs` with `hsplit`, the slot facts and `hc` discharged.

The lane geometry is the simulation's (`laneW w = eLane6 P6 w.i + 5 + w.pend / 8`), which equals `partLane`
of the items before each part; no concrete schedule is evaluated except `plain17`/`tyItems_P17`
(`decide +kernel`, one table each).

**Generic in the tree part** (Δ6, `Lvm6.Node.SplitAt`): the segments, `split_acc`, the simulation, `split6`
and `hc6` over a tree part `tp` (`schedAt tp`, `planAt tp`, `partLaneAt tp`), from `walkOK`, `streamOkL6` and
`tp` plain. The leader's theorems are the instances at `P17.treePart` (`P6 = planAt P17.treePart`, `rfl`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)

/-! ## The segments -/

/-- V1's driver state at the schedule's start (`accOf`). -/
def st0 (ws : List Word) : AS := (ns0 P17 (aOf (decode6 P6 ws) 1), 2)

/-- The state after the items `pre`. -/
def stAt (ws : List Word) (pre : List V.Item) : AS := nxt πW P17.levs τW pre (st0 ws)

/-- **The values the items `part` add after `pre`.** -/
def segAt (ws : List Word) (pre part : List V.Item) : List V.Val := segV πW P17.levs τW part (stAt ws pre)

/-- The items before the tree, sponge, typed, ring and opening parts. -/
def preT : List V.Item := P17.commitPart
def preS : List V.Item := preT ++ P17.treePart
def preY : List V.Item := preS ++ P17.spongePart
def preR : List V.Item := preY ++ (P17.subT.typed ++ P17.subT.bus)
def preO : List V.Item := preR ++ P17.ringPart

/-- The six segments. -/
def segC (ws : List Word) : List V.Val := segAt ws [] P17.commitPart
def segT (ws : List Word) : List V.Val := segAt ws preT P17.treePart
def segS (ws : List Word) : List V.Val := segAt ws preS P17.spongePart
def segY (ws : List Word) : List V.Val := segAt ws preY (P17.subT.typed ++ P17.subT.bus)
def segR (ws : List Word) : List V.Val := segAt ws preR P17.ringPart
def segO (ws : List Word) : List V.Val := segAt ws preO P17.openPart

/-- `accOf`'s values are the walk's from `ns0` (any shape). -/
theorem accOf_segV (sh : Shape) (π : ByteArray) (tr : Trace) :
    ((accOf sh π tr).map (V.NV.val π)).reverse = segV π sh.levs tr (sched6 sh) (ns0 sh (aOf tr 1), 2) := rfl

theorem stAt_append (ws : List Word) (pre part : List V.Item) :
    stAt ws (pre ++ part) = nxt πW P17.levs τW part (stAt ws pre) :=
  nxt_append _ _ _ pre part _

/-! ## Static facts at `P17` -/

/-- Every item of the tree, sponge, typed and bus parts is plain (one table, by the kernel). -/
theorem plain17 : (P17.treePart ++ P17.spongePart ++ (P17.subT.typed ++ P17.subT.bus)).all plainB = true := by
  decide +kernel

/-- CD's typed items are `P17`'s (one table, by the kernel). -/
theorem tyItems_P17 : Lvm6.QD.tyItems = P17.subT.typed ++ P17.subT.bus := by
  decide +kernel

theorem spItems_P17 : KB.spItemsB 12 ++ linkItems 12 = P17.spongePart := spItemsB_P17

theorem plain_of {part : List V.Item} (h : ∀ it ∈ part, it ∈ P17.treePart ++ P17.spongePart ++
    (P17.subT.typed ++ P17.subT.bus)) : ∀ it ∈ part, plainB it = true :=
  fun it hit ↦ List.all_eq_true.mp plain17 it (h it hit)

theorem commitPart_eq : P17.commitPart = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] := rfl

theorem queriesOf_append (L : List V.Lev) (a b : List V.Item) :
    V.queriesOf L (a ++ b) = V.queriesOf L a + V.queriesOf L b := by
  simp [V.queriesOf]

theorem pendL_append (L : List V.Lev) : ∀ (a b : List V.Item) (n : ℕ),
    pendL L (a ++ b) n = pendL L b (pendL L a n)
  | [], _, _ => rfl
  | it :: a, b, n => by
    rw [List.cons_append, pendL_cons, pendL_append L a b, pendL_cons L it a]

/-- The CA items of a part. -/
abbrev its17 (part : List V.Item) : List It := part.flatMap (itOfs (lvOf P17))

/-- The CA state `w` sits after the items `pre`: lane `partLane pre`. -/
def AtPre (pre : List V.Item) (w : WS6) : Prop :=
  w.i = 2 + V.queriesOf P17.levs pre ∧ w.pend / 8 = pendL P17.levs pre 0

/-- `1 < n + 1 + 1` at a variable `n` (KDN: `omega` on the closed `(walk …).1.length` made the kernel run the walk). -/
theorem one_lt_add_one_add_one (n : ℕ) : 1 < n + 1 + 1 := by omega

/-- The walk's entry at a ground draw, at variables (KDN: `hc6` and `claim0At` rewrite with it; their former
`change` to `⟨.fs _ g, _⟩ :: _` was checked by the kernel by running the walk over the whole schedule). -/
theorem walk_G_append (lv : ℕ → Lv) (w : WS6) (g : ℕ) (R : List It) :
    (walk lv w (itOfs lv (.G g) ++ R)).1 = ⟨.fs w.st g, 40 + w.pend⟩ :: (walk lv (walkIt lv w (.G g)).2 R).1 :=
  rfl

/-- Level 0's cap: V1's cap size and CA's agree (`levOK`). -/
theorem cap0 : V.capOfL P17.levs (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd = (lvOf P17 0).lv := by
  have h := simOK_P17
  simp only [simOK, Bool.and_eq_true] at h
  exact (levOK_get h.1.2 (i := 0) (by decide)).2.1

theorem lv0 : (lvOf P17 0).lv = (P17.levs.getD 0 default).lv := rfl

/-! ## Item (2): the commitment phase -/

theorem afterV_drawN {α : Type} : ∀ (cs : List E) (f : List E → VerifierProgram α),
    afterV (Lvm6.drawN cs.length f) (cs.map V.Val.c) = afterV (f cs) []
  | [], _ => rfl
  | c :: cs, f => afterV_drawN cs fun cs' ↦ f (c :: cs')

/-- **`commit6` returns** on values of its kinds (a cap of level 0's shape, the bind, the nonce, the ground
draw `x0`, `M − 1` draws, a scalar) when the ground draw passes its grind. -/
theorem commit_after (sh : Shape) {vc : List V.Val} (x0 : E)
    (hp : LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0)
    (h : ∃ (xB n y : E) (f : ℕ → E), vc = [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] ++
      ([.c xB] ++ ([.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y])))) :
    ∃ c0, afterV (commit6 sh) vc = some (.ret c0) := by
  obtain ⟨xB, n, y, f, rfl⟩ := h
  have hcap : afterV (VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd)
      [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] = some (.ret ()) := by
    simp [afterV, VerifierProgram.readCommitment]
  have hsep : afterV e2Sep [.c xB] = some (.ret ()) := rfl
  have hgrp : afterV (grp6 (sh.lvl 0).gOod (sh.M - 1)) ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) =
      some (.ret (e2OfE x0 :: ((List.range (sh.M - 1)).map f).map e2OfE)) := by
    have e := afterV_drawN ((List.range (sh.M - 1)).map f)
      (fun cs ↦ (VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE) : VerifierProgram (List E2)))
    rw [List.length_map, List.length_range] at e
    show afterV (if LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0 then
      Lvm6.drawN (sh.M - 1) (fun cs ↦ VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE)) else .fail)
        (((List.range (sh.M - 1)).map f).map V.Val.c) = _
    simp only [hp, ↓reduceIte]
    rw [e]
    rfl
  have hread : afterV e2Read [.e y] = some (.ret (e2OfE y)) := rfl
  rw [show [V.Val.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y]) =
    ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) ++ ([.e y] ++ []) by simp]
  rw [commit6, afterV_bind_append _ hcap, afterV_bind_append _ hsep, afterV_bind_append _ hgrp,
    afterV_bind_append _ hread]
  exact ⟨_, rfl⟩

end Lvm6.Node.Split

/-! ## Generic in the tree part (Δ6)

`sched6 P17` and the H(0) schedule `sched6H P17H` differ only in the tree part (`P17.treePart` against
`P17.treePartH`); the plan, the decoded trace, the transcript and the lanes are functions of the schedule. So the
segments, `split_acc`, the simulation, `split6` and `hc6` are stated over a tree part `tp`, from three facts on it:
the plan walk ends well (`walkOK`), the stream is well formed (`streamOkL6`), and `tp` is plain. The leader's
theorems below are the instances at `P17.treePart`. -/

namespace Lvm6.Node.SplitAt

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

/-! ### The bundle at `tp` -/

section Defs

variable (tp : List V.Item)

/-- The schedule `sched6 P17` with tree part `tp`. -/
def schedAt : List V.Item :=
  P17.commitPart ++ tp ++ P17.spongePart ++ P17.subT.typed ++ P17.subT.bus ++ P17.ringPart ++ P17.openPart

/-- Its CA items (`itsOf` on `schedAt tp`). -/
def itsAt : List It := (schedAt tp).flatMap (itOfs (lvOf P17))

/-- Its plan (`planOf` on `schedAt tp`). -/
def planAt : List PE6 := ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17⟩ :: (walk (lvOf P17) w06 (itsAt tp)).1

/-- The stream lane of the first item of the part after `pre` (`partLane` on `planAt tp`). -/
def partLaneAt (pre : List V.Item) : ℕ :=
  eLane6 (planAt tp) (2 + V.queriesOf P17.levs pre) + 5 + pendL P17.levs pre 0

/-- V1's transcript on `schedAt tp` (`accOf`). -/
def accAt (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π P17.levs tr).walk P17.levs (schedAt tp) (ns0 P17 (aOf tr 1), 2)).1.acc

end Defs

/-! ### The segments at `tp` -/

section Seg

variable (tp : List V.Item) (ws : List Word)

set_option hygiene false in
local notation "τA" => decode6 (planAt tp) ws
set_option hygiene false in
local notation "πA" => reassemble6 (planAt tp) (decode6 (planAt tp) ws)

/-- V1's driver state at the schedule's start (`Split.st0` at `tp`). -/
def st0 : AS := (ns0 P17 (aOf τA 1), 2)

/-- The state after the items `pre` (`Split.stAt` at `tp`). -/
def stAt (pre : List V.Item) : AS := nxt πA P17.levs τA pre (st0 tp ws)

/-- The values the items `part` add after `pre` (`Split.segAt` at `tp`). -/
def segAt (pre part : List V.Item) : List V.Val := segV πA P17.levs τA part (stAt tp ws pre)

/-- The items before the sponge part. -/
def preS : List V.Item := P17.commitPart ++ tp
/-- The items before the typed part. -/
def preY : List V.Item := preS tp ++ P17.spongePart
/-- The items before the ring part. -/
def preR : List V.Item := preY tp ++ (P17.subT.typed ++ P17.subT.bus)
/-- The items before the opening part. -/
def preO : List V.Item := preR tp ++ P17.ringPart

/-- The commitment segment. -/
def segC : List V.Val := segAt tp ws [] P17.commitPart
/-- The tree segment. -/
def segT : List V.Val := segAt tp ws P17.commitPart tp
/-- The sponge segment. -/
def segS : List V.Val := segAt tp ws (preS tp) P17.spongePart
/-- The typed segment. -/
def segY : List V.Val := segAt tp ws (preY tp) (P17.subT.typed ++ P17.subT.bus)
/-- The ring segment. -/
def segR : List V.Val := segAt tp ws (preR tp) P17.ringPart
/-- The opening segment. -/
def segO : List V.Val := segAt tp ws (preO tp) P17.openPart

theorem stAt_append (pre part : List V.Item) :
    stAt tp ws (pre ++ part) = nxt πA P17.levs τA part (stAt tp ws pre) :=
  nxt_append _ _ _ pre part _

/-- **`hsplit` at `tp`**: V1's values are the six segments. -/
theorem split_acc :
    ((accAt tp πA τA).map (V.NV.val πA)).reverse =
      segC tp ws ++ (segT tp ws ++ (segS tp ws ++ (segY tp ws ++ (segR tp ws ++ segO tp ws)))) := by
  have e0 : ((accAt tp πA τA).map (V.NV.val πA)).reverse =
      segV πA P17.levs τA (schedAt tp) (stAt tp ws []) := rfl
  have hT : nxt πA P17.levs τA P17.commitPart (stAt tp ws []) = stAt tp ws P17.commitPart := by
    rw [← stAt_append]; rfl
  have hS : nxt πA P17.levs τA tp (stAt tp ws P17.commitPart) = stAt tp ws (preS tp) :=
    (stAt_append tp ws _ _).symm
  have hY : nxt πA P17.levs τA P17.spongePart (stAt tp ws (preS tp)) = stAt tp ws (preY tp) :=
    (stAt_append tp ws _ _).symm
  have hR : nxt πA P17.levs τA (P17.subT.typed ++ P17.subT.bus) (stAt tp ws (preY tp)) = stAt tp ws (preR tp) :=
    (stAt_append tp ws _ _).symm
  have hO : nxt πA P17.levs τA P17.ringPart (stAt tp ws (preR tp)) = stAt tp ws (preO tp) :=
    (stAt_append tp ws _ _).symm
  have es : schedAt tp = P17.commitPart ++ (tp ++ (P17.spongePart ++
      ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) := by
    simp only [schedAt, List.append_assoc]
  rw [e0, es, segV_append πA P17.levs τA P17.commitPart, segV_append πA P17.levs τA tp,
    segV_append πA P17.levs τA P17.spongePart, segV_append πA P17.levs τA (P17.subT.typed ++ P17.subT.bus),
    segV_append πA P17.levs τA P17.ringPart, hT, hS, hY, hR, hO]
  rfl

end Seg

/-! ### The simulation along `schedAt tp` -/

section Sim

variable {tp : List V.Item} (hok : walkOK (lvOf P17) (itsAt tp) = true)
  (hS : streamOkL6 (planAt tp) = true) (htp : ∀ it ∈ tp, plainB it = true)
  {ws : List Word} (hw : hashedLen6 (planAt tp) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planAt tp) ws)

set_option hygiene false in
local notation "τA" => decode6 (planAt tp) ws
set_option hygiene false in
local notation "πA" => reassemble6 (planAt tp) (decode6 (planAt tp) ws)

theorem laneW_of_at {pre : List V.Item} {w : WS6} (h : AtPre pre w) :
    laneW (planAt tp) w = partLaneAt tp pre := by
  rw [laneW, partLaneAt, h.1, h.2]

include hok hw in
/-- The simulation at the start (entry 2, the cursor after `HDR`). -/
theorem inv0 : Inv (planAt tp) ws (lvOf P17) w06 (st0 tp ws) (its17 (schedAt tp)) := by
  have hP : 1 < (planAt tp).length := by
    rw [planAt, List.length_cons, List.length_cons]
    exact one_lt_add_one_add_one _
  have hb := contrib_len (P := planAt tp) (ws := ws) hw (n := 1) hP (st := 0) (g := 0)
    (len := Lvm6.seedLen P17) rfl
  have hb1 : (bodyTo τA (planAt tp) 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bodyTo_succ]; rfl
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hok.1.1, hok.1.2⟩
  show Lvm6.hdrLen P17 = (bodyTo τA (planAt tp) (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

include hS hw hM hpow in
/-- **The commitment part**: the simulation after it, and its ground draw's plan entry. -/
theorem sim_commit {R : List It}
    (h : Inv (planAt tp) ws (lvOf P17) w06 (st0 tp ws) (its17 P17.commitPart ++ R)) :
    ∃ w, Inv (planAt tp) ws (lvOf P17) w (stAt tp ws P17.commitPart) R ∧ AtPre P17.commitPart w := by
  rw [commitPart_eq] at h ⊢
  simp only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv (planAt tp) ws (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
      (nxt πA P17.levs τA [.cap 0] (st0 tp ws))
      (its17 [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] ++ R) := by
    simpa only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, q2, d2⟩ := simPart (lvOf P17) P17.levs hS hw hM hpow _
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
    ([V.Item.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1].flatMap (itOfs (lvOf P17)))).2, ?_, ?_, ?_⟩
  · rw [stAt, nxt_cons]; exact i2
  · rw [q2, hi1, queriesOf_cons P17.levs (.cap 0)]
    show 2 + _ = 2 + (0 + _); rw [Nat.zero_add]
  · rw [d2, hp1, pendL_cons P17.levs (.cap 0), lv0]
    congr 1

include hS hw hM hpow in
/-- **One plain part** after `pre`. -/
theorem sim_part {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv (planAt tp) ws (lvOf P17) w (stAt tp ws pre) (its17 part ++ R)) (ha : AtPre pre w) :
    ∃ w', Inv (planAt tp) ws (lvOf P17) w' (stAt tp ws (pre ++ part)) R ∧ AtPre (pre ++ part) w' ∧
      EvMatch M (layItems part (partLaneAt tp pre)) ((segAt tp ws pre part).map toEv) ∧
      NoRows (segAt tp ws pre part) ∧ PowLay M (layItems part (partLaneAt tp pre)) := by
  obtain ⟨i1, e1, n1, p1, -, q1, d1⟩ := simPart (lvOf P17) P17.levs hS hw hM hpow part hp h
  rw [laneW_of_at ha] at e1 p1
  refine ⟨(walk (lvOf P17) w (part.flatMap (itOfs (lvOf P17)))).2, by rw [stAt_append]; exact i1, ⟨?_, ?_⟩,
    e1, n1, p1⟩
  · rw [q1, ha.1, queriesOf_append]; omega
  · rw [d1, ha.2, pendL_append]

include hok hS htp hw hM hpow in
/-- **Items (3) at `tp`**: the tree, sponge and typed segments match their slots at `partLaneAt tp`, and the
simulation reaches the ring part. -/
theorem split6 :
    (PowLay M (layItems tp (partLaneAt tp P17.commitPart)) ∧ NoRows (segT tp ws) ∧
      EvMatch M (layItems tp (partLaneAt tp P17.commitPart)) ((segT tp ws).map toEv)) ∧
    (PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) (partLaneAt tp (preS tp))) ∧ NoRows (segS tp ws) ∧
      EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) (partLaneAt tp (preS tp))) ((segS tp ws).map toEv)) ∧
    (PowLay M (layItems Lvm6.QD.tyItems (partLaneAt tp (preY tp))) ∧ NoRows (segY tp ws) ∧
      EvMatch M (layItems Lvm6.QD.tyItems (partLaneAt tp (preY tp))) ((segY tp ws).map toEv)) ∧
    ∃ w, Inv (planAt tp) ws (lvOf P17) w (stAt tp ws (preR tp)) (its17 (P17.ringPart ++ P17.openPart)) ∧
      laneW (planAt tp) w = partLaneAt tp (preR tp) := by
  have h0 := inv0 hok hw
  have es : its17 (schedAt tp) = its17 P17.commitPart ++ (its17 tp ++ (its17 P17.spongePart ++
      (its17 (P17.subT.typed ++ P17.subT.bus) ++ its17 (P17.ringPart ++ P17.openPart)))) := by
    simp only [its17, schedAt, List.flatMap_append, List.append_assoc]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commit hS hw hM hpow h0
  have pl : ∀ it ∈ P17.treePart ++ P17.spongePart ++ (P17.subT.typed ++ P17.subT.bus), plainB it = true :=
    plain_of fun _ h ↦ h
  obtain ⟨w2, i2, a2, eT, nT, pT⟩ := sim_part hS hw hM hpow (pre := P17.commitPart) htp i1 a1
  obtain ⟨w3, i3, a3, eS, nS, pS⟩ := sim_part hS hw hM hpow (pre := preS tp)
    (fun it h ↦ pl it (by simp [h])) i2 a2
  obtain ⟨w4, i4, a4, eY, nY, pY⟩ := sim_part hS hw hM hpow (pre := preY tp)
    (fun it h ↦ pl it (by simp [h])) i3 a3
  refine ⟨⟨pT, nT, eT⟩, ⟨?_, nS, ?_⟩, ⟨?_, nY, ?_⟩, w4, i4, laneW_of_at a4⟩
  · rw [spItems_P17]; exact pS
  · rw [spItems_P17]; exact eS
  · rw [tyItems_P17]; exact pY
  · rw [tyItems_P17]; exact eY

include hok hS hw hM hpow in
/-- **Item (2), `hc` at `tp`**: the commitment phase returns on its segment. -/
theorem hc6 : ∃ c0, afterV (commit6 P17) (segC tp ws) = some (.ret c0) := by
  have h0 := inv0 hok hw
  have es : schedAt tp = P17.commitPart ++ (tp ++ (P17.spongePart ++
      ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) := by
    simp only [schedAt, List.append_assoc]
  rw [es, its17, List.flatMap_append, commitPart_eq] at h0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
  obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
  obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs hS hw hM i1
  rw [walk_G_append] at hdrop
  change (planAt tp).drop _ = _ at hdrop
  obtain ⟨hn, hg⟩ := getD_of_drop hdrop
  have hpo := powOK6_of_lanes hS hw hpow _ hn _ _ (by rw [hg])
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf τA
      (nxt πA P17.levs τA [.B] (nxt πA P17.levs τA [.cap 0] (st0 tp ws))).2)) := by
    rw [h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hD : ∀ (t : AS) (k : ℕ), (List.range k).map (fun j ↦ V.NV.val πA (.draw (aOf τA (t.2 + j)))) =
      ((List.range k).map fun j ↦ Lvm.FS.chalOf (aOf τA (t.2 + j))).map V.Val.c := fun t k ↦ by
    rw [List.map_map]; rfl
  refine commit_after P17 _ hp ?_
  rw [show segC tp ws = segV πA P17.levs τA P17.commitPart (st0 tp ws) from rfl, commitPart_eq,
    segV_cons πA P17.levs τA (.cap 0), segV_cons πA P17.levs τA .B,
    segV_cons πA P17.levs τA (.G _), segV_cons πA P17.levs τA (.D _), (item_cap πA P17.levs τA 0 _).1,
    (item_B πA P17.levs τA _).1, (item_G πA P17.levs τA _ _).1, (item_D πA P17.levs τA _ _).1,
    (item_E πA P17.levs τA _ _).1, hD]
  exact ⟨_, _, _, _, rfl⟩

end Sim

/-! ### The leader's objects are the template's at `P17.treePart` (by `rfl`, at variables) -/

theorem sched6_eq : sched6 P17 = schedAt P17.treePart := rfl
theorem itsOf_eq : itsOf P17 = itsAt P17.treePart := rfl
theorem P6_eq : P6 = planAt P17.treePart := rfl
theorem accOf_eq (π : ByteArray) (tr : Trace) : accOf P17 π tr = accAt P17.treePart π tr := by
  unfold accOf accAt; rw [sched6_eq]
theorem partLane_eq (pre : List V.Item) : partLane pre = partLaneAt P17.treePart pre := rfl
theorem st0_leader (ws : List Word) : Split.st0 ws = st0 P17.treePart ws := rfl
theorem stAt_leader (ws : List Word) (pre : List V.Item) : Split.stAt ws pre = stAt P17.treePart ws pre := rfl
theorem segAt_leader (ws : List Word) (pre part : List V.Item) :
    Split.segAt ws pre part = segAt P17.treePart ws pre part := rfl
theorem preR_leader : Split.preR = preR P17.treePart := rfl
theorem preO_leader : Split.preO = preO P17.treePart := rfl
theorem segC_leader (ws : List Word) : Split.segC ws = segC P17.treePart ws := rfl
theorem segT_leader (ws : List Word) : Split.segT ws = segT P17.treePart ws := rfl
theorem segS_leader (ws : List Word) : Split.segS ws = segS P17.treePart ws := rfl
theorem segY_leader (ws : List Word) : Split.segY ws = segY P17.treePart ws := rfl
theorem segR_leader (ws : List Word) : Split.segR ws = segR P17.treePart ws := rfl
theorem segO_leader (ws : List Word) : Split.segO ws = segO P17.treePart ws := rfl
theorem aTree_leader : aTree = partLaneAt P17.treePart P17.commitPart := rfl
theorem aSp_leader : aSp = partLaneAt P17.treePart (preS P17.treePart) :=
  partLane_eq (P17.commitPart ++ P17.treePart)
theorem aTy_leader : aTy = partLaneAt P17.treePart (preY P17.treePart) :=
  partLane_eq (P17.commitPart ++ P17.treePart ++ P17.spongePart)

/-- The leader's plan walk ends well. -/
theorem walkOK_leader : walkOK (lvOf P17) (itsAt P17.treePart) = true := planOf_P17.1

/-- The leader's tree part is plain. -/
theorem plain_leader : ∀ it ∈ P17.treePart, plainB it = true :=
  plain_of fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)

end Lvm6.Node.SplitAt

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)

/-! ## The leader: the instances at `P17.treePart` -/

/-- **`hsplit`**: V1's values are the six segments. -/
theorem split_acc (ws : List Word) :
    ((accOf P17 πW τW).map (V.NV.val πW)).reverse =
      segC ws ++ (segT ws ++ (segS ws ++ (segY ws ++ (segR ws ++ segO ws)))) := by
  rw [SplitAt.accOf_eq, SplitAt.segC_leader, SplitAt.segT_leader, SplitAt.segS_leader, SplitAt.segY_leader,
    SplitAt.segR_leader, SplitAt.segO_leader, SplitAt.P6_eq]
  exact SplitAt.split_acc P17.treePart ws

/-! ## The simulation along `sched6 P17` -/

section P17

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

theorem laneW_of_at {pre : List V.Item} {w : WS6} (h : AtPre pre w) : laneW P6 w = partLane pre :=
  SplitAt.laneW_of_at (tp := P17.treePart) h

include hw in
/-- The simulation at the start (entry 2, the cursor after `HDR`). -/
theorem inv0 : Inv P6 ws (lvOf P17) w06 (st0 ws) (its17 (sched6 P17)) :=
  SplitAt.inv0 SplitAt.walkOK_leader hw

include hw hM hpow in
/-- **The commitment part**: the simulation after it, and its ground draw's plan entry. -/
theorem sim_commit {R : List It} (h : Inv P6 ws (lvOf P17) w06 (st0 ws) (its17 P17.commitPart ++ R)) :
    ∃ w, Inv P6 ws (lvOf P17) w (stAt ws P17.commitPart) R ∧ AtPre P17.commitPart w :=
  SplitAt.sim_commit (tp := P17.treePart) streamOkP17 hw hM hpow h

include hw hM hpow in
/-- **One plain part** after `pre`. -/
theorem sim_part {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv P6 ws (lvOf P17) w (stAt ws pre) (its17 part ++ R)) (ha : AtPre pre w) :
    ∃ w', Inv P6 ws (lvOf P17) w' (stAt ws (pre ++ part)) R ∧ AtPre (pre ++ part) w' ∧
      EvMatch M (layItems part (partLane pre)) ((segAt ws pre part).map toEv) ∧ NoRows (segAt ws pre part) ∧
      PowLay M (layItems part (partLane pre)) :=
  SplitAt.sim_part (tp := P17.treePart) streamOkP17 hw hM hpow hp h ha

include hw hM hpow in
/-- **Items (3) at `P17`**: the tree, sponge and typed segments match the circuit's slots, and the simulation
reaches the ring part. -/
theorem split6 :
    (PowLay M (layItems (treeItems 18) aTree) ∧ NoRows (segT ws) ∧
      EvMatch M (layItems (treeItems 18) aTree) ((segT ws).map toEv)) ∧
    (PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) ∧ NoRows (segS ws) ∧
      EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) ((segS ws).map toEv)) ∧
    (PowLay M (layItems Lvm6.QD.tyItems aTy) ∧ NoRows (segY ws) ∧
      EvMatch M (layItems Lvm6.QD.tyItems aTy) ((segY ws).map toEv)) ∧
    ∃ w, Inv P6 ws (lvOf P17) w (stAt ws preR) (its17 (P17.ringPart ++ P17.openPart)) ∧ laneW P6 w = partLane preR := by
  rw [treeItems_P17, SplitAt.aTree_leader, SplitAt.aSp_leader, SplitAt.aTy_leader, SplitAt.segT_leader,
    SplitAt.segS_leader, SplitAt.segY_leader, SplitAt.stAt_leader, SplitAt.preR_leader, SplitAt.partLane_eq,
    SplitAt.P6_eq]
  rw [SplitAt.P6_eq] at hw hpow
  exact SplitAt.split6 SplitAt.walkOK_leader streamOkP17 SplitAt.plain_leader hw hM hpow

end P17

section P17c

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

include hw hM hpow in
/-- **Item (2), `hc`**: the commitment phase returns on its segment. -/
theorem hc6 : ∃ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) :=
  SplitAt.hc6 SplitAt.walkOK_leader streamOkP17 hw hM hpow

include hw hM hpow in
/-- **`dec_of_runs` with items (3) and (2) discharged**: what is left is the phase runs (`node6E_har`) and
CC's tail (item (1)) on the ring and opening segments `segR`, `segO`. -/
theorem dec_of_split {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2252 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTy)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6 πW)).Ti L (tyOf (hdrOf6 πW)).pw (tyOf (hdrOf6 πW)).acc) Py)
    (htail : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6 πW).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ring P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (whir P17 cl) (segO ws) = some (.ret true)) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk πW (accOf P17 πW τW) = true := by
  obtain ⟨⟨pT, nT, eT⟩, ⟨pS, nS, eS⟩, ⟨pY, nY, eY⟩, -⟩ := split6 hw hM hpow
  obtain ⟨c0, hc⟩ := hc6 hw hM hpow
  exact dec_of_runs hL hT hS hK hY (split_acc ws) pT nT eT pS nS eS pY nY eY hc (htail c0 hc)

end P17c

end Lvm6.Node.Split
