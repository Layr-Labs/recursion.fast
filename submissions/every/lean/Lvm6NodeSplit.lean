-- New for lvm6 (WP N4-split). NODE3 §2 items (3) and (2) at `P17`: V1's values `(accOf ….map NV.val).reverse`
-- split into the six phase segments, the tree, sponge and typed segments match the circuit's stream slots
-- (`EvMatch`, `NoRows`, `PowLay`), and the commitment phase returns on its segment (`hc`); `dec_of_split`.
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

/-- The ride gadget's items (the tree hosting the sponge, link and typed riders; stage 2). -/
def rideItems2 : List V.Item := Lvm6.Ride.itemsOf (Lvm6.Ride.treeEAK Lvm6.Ride.kdH Lvm6.Ride.PH K.RideP.preE)

-- M-hr: rideItems2_eq, its2S_parts, plainR in one kernel evaluation of `rideItems2` (each is a projection).
set_option maxRecDepth 25000 in
theorem rideItems2_checks :
    K.RideP.treeItemsRK Lvm6.Ride.kdH Lvm6.Ride.PH 18 (Lvm6.Ride.itemsOf K.RideP.preE) = rideItems2 ∧
    Lvm6.Plan2.its2S = P17.commitPart ++ (rideItems2 ++ (P17.ringPart ++ P17.openPart)) ∧
    rideItems2.all plainB = true := by
  decide +kernel

set_option maxRecDepth 25000 in
/-- The ride HAR's slots are laid over `rideItems2`. -/
theorem rideItems2_eq : K.RideP.treeItemsRK Lvm6.Ride.kdH Lvm6.Ride.PH 18 (Lvm6.Ride.itemsOf K.RideP.preE) = rideItems2 :=
  rideItems2_checks.1

set_option maxRecDepth 25000 in
/-- **Stage 2's schedule in parts** (kernel). -/
theorem its2S_parts :
    Lvm6.Plan2.its2S = P17.commitPart ++ (rideItems2 ++ (P17.ringPart ++ P17.openPart)) :=
  rideItems2_checks.2.1

set_option maxRecDepth 25000 in
/-- Every ride item is plain (kernel). -/
theorem plainR : rideItems2.all plainB = true :=
  rideItems2_checks.2.2

/-- The items before the ride, ring and opening parts (stage 2: `its2S`). -/
def preT : List V.Item := P17.commitPart
def preR : List V.Item := preT ++ rideItems2
def preO : List V.Item := preR ++ P17.ringPart

/-- The four segments. -/
def segC (ws : List Word) : List V.Val := segAt ws [] P17.commitPart
def segM (ws : List Word) : List V.Val := segAt ws preT rideItems2
def segR (ws : List Word) : List V.Val := segAt ws preR P17.ringPart
def segO (ws : List Word) : List V.Val := segAt ws preO P17.openPart

theorem preO_eq : preO = P17.commitPart ++ (rideItems2 ++ P17.ringPart) := by
  simp only [preO, preR, preT, List.append_assoc]

/-- The ride and ring items are plain. -/
theorem plainRR : ∀ it ∈ rideItems2 ++ P17.ringPart, plainB it = true := by
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · exact List.all_eq_true.mp plainR it hit
  · simp only [Shape.ringPart, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl

/-- `accOf`'s values are the walk's from `ns0` (any shape). -/
theorem accOf_segV (sh : Shape) (π : ByteArray) (tr : Trace) :
    ((accOf sh π tr).map (V.NV.val π)).reverse = segV π sh.levs tr (sched6 sh) (ns0 sh (aOf tr 1), 2) := rfl

theorem stAt_append (ws : List Word) (pre part : List V.Item) :
    stAt ws (pre ++ part) = nxt πW P17.levs τW part (stAt ws pre) :=
  nxt_append _ _ _ pre part _

/-- `accOfV`'s values are the walk's from `V.hdrLen v` (any transcript shape). -/
theorem accOfV_segV (v : V.VShape) (π : ByteArray) (tr : Trace) :
    ((accOfV v π tr).map (V.NV.val π)).reverse =
      segV π v.levs tr v.sched (⟨V.hdrLen v, ByteArray.empty, aOf tr 1, [], [], [], 0⟩, 2) := rfl

theorem st0_eq (ws : List Word) : stAt ws [] =
    (⟨V.hdrLen Multiproof.SmallCaps2.vS2, ByteArray.empty, aOf τW 1, [], [], [], 0⟩, 2) := rfl

/-- **`hsplit`** (stage 2): V1's values at `vS2` are the four segments. -/
theorem split_acc (ws : List Word) :
    ((accOfV Multiproof.SmallCaps2.vS2 πW τW).map (V.NV.val πW)).reverse =
      segC ws ++ (segM ws ++ (segR ws ++ segO ws)) := by
  have e0 : ((accOfV Multiproof.SmallCaps2.vS2 πW τW).map (V.NV.val πW)).reverse =
      segV πW P17.levs τW Lvm6.Plan2.its2S (stAt ws []) := by
    rw [st0_eq]
    exact accOfV_segV Multiproof.SmallCaps2.vS2 πW τW
  have hT : nxt πW P17.levs τW P17.commitPart (stAt ws []) = stAt ws preT := by rw [← stAt_append]; rfl
  have hR : nxt πW P17.levs τW rideItems2 (stAt ws preT) = stAt ws preR := (stAt_append ws preT _).symm
  have hO : nxt πW P17.levs τW P17.ringPart (stAt ws preR) = stAt ws preO := (stAt_append ws preR _).symm
  rw [e0, its2S_parts, segV_append πW P17.levs τW P17.commitPart, segV_append πW P17.levs τW rideItems2,
    segV_append πW P17.levs τW P17.ringPart, hT, hR, hO]
  rfl

/-! ## Static facts at `P17` -/

theorem commitPart_eq : P17.commitPart = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] := rfl

theorem queriesOf_append (L : List V.Lev) (a b : List V.Item) :
    V.queriesOf L (a ++ b) = V.queriesOf L a + V.queriesOf L b := by
  simp [V.queriesOf]

theorem pendL_append (L : List V.Lev) : ∀ (a b : List V.Item) (n : ℕ),
    pendL L (a ++ b) n = pendL L b (pendL L a n)
  | [], _, _ => rfl
  | it :: a, b, n => by
    rw [List.cons_append, pendL_cons, pendL_append L a b, pendL_cons L it a]

/-! ## The simulation along `sched6 P17` -/

section P17

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

/-- The CA items of a part. -/
abbrev its17 (part : List V.Item) : List It := part.flatMap (itOfs (lvOf P17))

/-- The CA state `w` sits after the items `pre`: lane `partLane pre`. -/
def AtPre (pre : List V.Item) (w : WS6) : Prop :=
  w.i = 2 + V.queriesOf P17.levs pre ∧ w.pend / 8 = pendL P17.levs pre 0

theorem laneW_of_at {pre : List V.Item} {w : WS6} (h : AtPre pre w) : laneW P6 w = partLane pre := by
  rw [laneW, partLane, h.1, h.2]

/-- `1 < n + 1 + 1` at a variable `n` (KDN: `omega` on the closed `(walk …).1.length` made the kernel run the walk). -/
theorem one_lt_add_one_add_one (n : ℕ) : 1 < n + 1 + 1 := by omega

/-- The walk's entry at a ground draw, at variables (KDN: `hc6` and `claim0At` rewrite with it; their former
`change` to `⟨.fs _ g, _⟩ :: _` was checked by the kernel by running the walk over the whole schedule). -/
theorem walk_G_append (lv : ℕ → Lv) (w : WS6) (g : ℕ) (R : List It) :
    (walk lv w (itOfs lv (.G g) ++ R)).1 = ⟨.fs w.st g, 40 + w.pend⟩ :: (walk lv (walkIt lv w (.G g)).2 R).1 :=
  rfl

include hw in
/-- The simulation at the start (entry 2, the cursor after `HDR`), on stage 2's schedule `its2S`. -/
theorem inv0 : Inv P6 ws (lvOf P17) w06 (st0 ws) (its17 Lvm6.Plan2.its2S) := by
  have hP : 1 < P6.length := by
    show 1 < Lvm6.Plan2.plan2S.length
    rw [Lvm6.Plan2.plan2S, List.length_cons, List.length_cons]
    exact one_lt_add_one_add_one _
  have hb := contrib_len (P := P6) (ws := ws) hw (n := 1) hP (st := 0) (g := 0) (len := Lvm6.seedLen P17) rfl
  have hb1 : (bodyTo τW P6 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bodyTo_succ]; rfl
  have hW : walkOK (lvOf P17) (its17 Lvm6.Plan2.its2S) = true := by
    have h := simOKS_P2
    unfold simOKS at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hW.1.1, hW.1.2⟩
  show Lvm6.hdrLen P17 = (bodyTo τW P6 (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

theorem cap0 : V.capOfL P17.levs (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd = (lvOf P17 0).lv := by
  have h := simOK_P17
  simp only [simOK, Bool.and_eq_true] at h
  exact (levOK_get h.1.2 (i := 0) (by decide)).2.1

theorem lv0 : (lvOf P17 0).lv = (P17.levs.getD 0 default).lv := rfl

include hw hM hpow in
/-- **The commitment part**: the simulation after it, and its ground draw's plan entry. -/
theorem sim_commit {R : List It} (h : Inv P6 ws (lvOf P17) w06 (st0 ws) (its17 P17.commitPart ++ R)) :
    ∃ w, Inv P6 ws (lvOf P17) w (stAt ws P17.commitPart) R ∧ AtPre P17.commitPart w := by
  rw [commitPart_eq] at h ⊢
  simp only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv P6 ws (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
      (nxt πW P17.levs τW [.cap 0] (st0 ws))
      (its17 [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] ++ R) := by
    simpa only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, q2, d2⟩ := simPart (lvOf P17) P17.levs streamOkP17 hw hM hpow _
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
    ([V.Item.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1].flatMap (itOfs (lvOf P17)))).2, ?_, ?_, ?_⟩
  · rw [stAt, nxt_cons]; exact i2
  · rw [q2, hi1, queriesOf_cons P17.levs (.cap 0)]
    show 2 + _ = 2 + (0 + _); rw [Nat.zero_add]
  · rw [d2, hp1, pendL_cons P17.levs (.cap 0), lv0]
    congr 1

include hw hM hpow in
/-- **One plain part** after `pre`. -/
theorem sim_part {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv P6 ws (lvOf P17) w (stAt ws pre) (its17 part ++ R)) (ha : AtPre pre w) :
    ∃ w', Inv P6 ws (lvOf P17) w' (stAt ws (pre ++ part)) R ∧ AtPre (pre ++ part) w' ∧
      EvMatch M (layItems part (partLane pre)) ((segAt ws pre part).map toEv) ∧ NoRows (segAt ws pre part) ∧
      PowLay M (layItems part (partLane pre)) := by
  obtain ⟨i1, e1, n1, p1, -, q1, d1⟩ := simPart (lvOf P17) P17.levs streamOkP17 hw hM hpow part hp h
  rw [laneW_of_at ha] at e1 p1
  refine ⟨(walk (lvOf P17) w (part.flatMap (itOfs (lvOf P17)))).2, by rw [stAt_append]; exact i1, ⟨?_, ?_⟩,
    e1, n1, p1⟩
  · rw [q1, ha.1, queriesOf_append]; omega
  · rw [d1, ha.2, pendL_append]

include hw hM hpow in
/-- **Item (3) at stage 2**: the ride segment matches its slots `layItems rideItems2 aTree`, and the simulation
reaches the ring part at lane `partLane preR`. -/
theorem split6 :
    (PowLay M (layItems rideItems2 aTree) ∧ NoRows (segM ws) ∧
      EvMatch M (layItems rideItems2 aTree) ((segM ws).map toEv)) ∧
    ∃ w, Inv P6 ws (lvOf P17) w (stAt ws preR) (its17 (P17.ringPart ++ P17.openPart)) ∧
      laneW P6 w = partLane preR := by
  have h0 := inv0 hw
  have es : its17 Lvm6.Plan2.its2S =
      its17 P17.commitPart ++ (its17 rideItems2 ++ its17 (P17.ringPart ++ P17.openPart)) := by
    rw [its2S_parts]
    simp only [its17, List.flatMap_append]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commit hw hM hpow h0
  obtain ⟨w2, i2, a2, eM, nM, pM⟩ := sim_part hw hM hpow (pre := preT)
    (fun it h ↦ List.all_eq_true.mp plainR it h) i1 a1
  exact ⟨⟨pM, nM, eM⟩, w2, i2, laneW_of_at a2⟩

end P17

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

section P17c

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

include hw hM hpow in
/-- **Item (2), `hc`**: the commitment phase returns on its segment. -/
theorem hc6 : ∃ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) := by
  have h0 := inv0 hw
  rw [its2S_parts, its17, List.flatMap_append, commitPart_eq] at h0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
  obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
  obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs streamOkP17 hw hM i1
  rw [walk_G_append] at hdrop
  change P6.drop _ = _ at hdrop
  obtain ⟨hn, hg⟩ := getD_of_drop hdrop
  have hpo := powOK6_of_lanes streamOkP17 hw hpow _ hn _ _ (by rw [hg])
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf τW
      (nxt πW P17.levs τW [.B] (nxt πW P17.levs τW [.cap 0] (st0 ws))).2)) := by
    rw [h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hD : ∀ (t : AS) (k : ℕ), (List.range k).map (fun j ↦ V.NV.val πW (.draw (aOf τW (t.2 + j)))) =
      ((List.range k).map fun j ↦ Lvm.FS.chalOf (aOf τW (t.2 + j))).map V.Val.c := fun t k ↦ by
    rw [List.map_map]; rfl
  refine commit_after P17 _ hp ?_
  rw [show segC ws = segV πW P17.levs τW P17.commitPart (st0 ws) from rfl, commitPart_eq,
    segV_cons πW P17.levs τW (.cap 0), segV_cons πW P17.levs τW .B,
    segV_cons πW P17.levs τW (.G _), segV_cons πW P17.levs τW (.D _), (item_cap πW P17.levs τW 0 _).1,
    (item_B πW P17.levs τW _).1, (item_G πW P17.levs τW _ _).1, (item_D πW P17.levs τW _ _).1,
    (item_E πW P17.levs τW _ _).1, hD]
  exact ⟨_, _, _, _, rfl⟩

include hw hM hpow in
/-- **`dec_of_runsR` with the split, the ride slots and `hc` discharged** (stage 2): what is left is the ride run
(`node6E2_har`) at `layItems rideItems2 aTree` and CC's tail on `segR`, `segO`. -/
theorem dec_of_split {Φ : PhasesR} {inst : Hdr → Lvm6.Ty.TyInst6}
    (hride : Φ.ride P17 = K.RideP.rideProgS inst P17) (hcommit : Φ.commit P17 = commit6 P17) {vk : Digest}
    {Pr : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop}
    (hRide : Runs M (layItems rideItems2 aTree)
      (K.RideP.rideProg (inst (hdrOfV Multiproof.SmallCaps2.vS2 πW)).Ti (inst (hdrOfV Multiproof.SmallCaps2.vS2 πW)).pw
        (inst (hdrOfV Multiproof.SmallCaps2.vS2 πW)).acc 18) Pr)
    (htail : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r →
      let t := K.toS 18 (hdrOfV Multiproof.SmallCaps2.vS2 πW).h r.1; let s := r.2.1; let ty := r.2.2
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (Φ.ring P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Φ.whir P17 cl) (segO ws) = some (.ret true)) :
    F6RV Multiproof.SmallCaps2.vS2 Φ P17 vk πW (accOfV Multiproof.SmallCaps2.vS2 πW τW) = true := by
  obtain ⟨⟨pM, nM, eM⟩, -⟩ := split6 hw hM hpow
  obtain ⟨c0, hc⟩ := hc6 hw hM hpow
  exact dec_of_runsR hride hRide (split_acc ws) pM nM eM (by rw [hcommit]; exact hc) (htail c0 hc)

end P17c

end Lvm6.Node.Split
