import Lvm6NodeAsm
import Lvm6NodeFinC
import Lvm6NodeTailHH
import Lvm6NodeCells
import Lvm6NodeSignedSlots

section
-- Lvm6NodeFinD
section
-- Lvm6NodeFinH
-- New for lvm6 (WP NODE5a). The root claims' values (tree claims 11–14): the child header's root lanes, at the
-- header `F6` replays, are the stream cells `hdrLaneC (3 + m)` (`RootLanes`), from `LinkOk6` and the stream cells.

/-!
# The root lanes (WP NODE5a)

**`rootLanes_hdr`**: `RootLanes M (hdrOf6 πW).h` from `LinkOk6` and the stream cells (`QIn6.stream`), as N4-tail's
`tyIn_hdr` reads the header's words: lane `l < 103` of `HDR` is the cell `sbC + hdrW l` (`le8_hdr`); the root `h`
is `HDR`'s bytes 24–55 (`hdrView`), its lane `m` the word of bytes `24 + 8m …` (`byteOf_dLane`, `byteOf_le8`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Hdr

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q

/-- **The root lanes are the stream's header cells.** -/
theorem rootLanes_hdr {M : Mem} {ws : List Word} {c : Digest} (hL : LinkOk6 P6 c (decode6 P6 ws))
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) :
    Fin.RootLanes M (Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws))).h := by
  set H := Lvm6.Q.hdrOf6 (decode6 P6 ws) with hH
  have hlen : H.length = 824 := hdrOf6_length hL
  have hx : Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws)) = hdrView P17 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble (decode6 P6 ws)
    show hdrView P17 ((Lvm.Replay.bl (reassemble6 P6 (decode6 P6 ws))).take (V.hdrLen (toV P17))) = _
    rw [hr, show V.hdrLen (toV P17) = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6.getD 1 default).len := by
      rw [P6_get1]
      simp only [seedLen, hdrLen, cdConsts_P17.1]
      omega
    have hj : Dep.hdrW l < 114 := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := P6) (ws := ws) (by rw [P6_get0]) P6_two hk]
  intro m hm
  rw [hx, Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m) = FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m) = K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [lane_toBF64]
  congr 1
  refine word_ext fun k hk ↦ ?_
  rw [byteOf_dLane _ _ hk, byteOf_le8 _ _ hk]
  have h32 : 8 * m + k < 32 := by omega
  simp only [rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h32,
    dite_true, Option.getD_some, getD_drop']
  congr 1
  omega

end Lvm6.Node.Hdr

end

section
-- Lvm6NodeFinZ
-- New for lvm6 (WP NODE5a). Claim 0 at the cells (`Claim0At`): the commitment's claim `q̃(z₀) = y₀` has the point of
-- `z₀`'s cells and the value of `y₀`'s cell, from N4-split's simulation of the commitment part.

/-!
# Claim 0 at the cells (WP NODE5a)

* **`commit_ret`**: `commit_after` with the returned claim: `(eq(z₀, ·), y₀)` of the values' draws and scalar.
* **`claim0At`** (`hw hM hpow`): every claim `c0` the commitment returns on its segment is `Claim0At M c0`: the
  simulation (`inv0`, `sim_cap`, `sim_part` on `[B]`, `[G, D]`, `[E]`) matches the `G`/`D` draws and the `E`
  scalar with the stream cells at `partLane` (`EvMatch`), which are `inpD`'s `z₀`, `y₀` cells (`inpD_lanes`).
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

/-- **`commit6`'s claim** on values of its kinds: `(eq(z₀, ·), y₀)`, `z₀` the ground draw and the `M − 1` draws. -/
theorem commit_ret (sh : Shape) (xB n x0 y : E) (f : ℕ → E)
    (hp : LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0) :
    afterV (commit6 sh) ([.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] ++
      ([.c xB] ++ ([.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y])))) =
      some (.ret ((fun pt ↦ eqPt (e2OfE x0 :: ((List.range (sh.M - 1)).map f).map e2OfE) pt), e2OfE y)) := by
  have hcap : afterV (VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd)
      [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] = some (.ret ()) := by
    simp [afterV, VerifierProgram.readCommitment]
  have hsep : afterV e2Sep [.c xB] = some (.ret ()) := rfl
  have hgrp : afterV (grp6 (sh.lvl 0).gOod (sh.M - 1))
      ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) =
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
  rfl

theorem forall₂_map_map_of {α β γ : Type} {R : β → γ → Prop} {l : List α} {f : α → β} {g : α → γ}
    (h : List.Forall₂ R (l.map f) (l.map g)) : ∀ a ∈ l, R (f a) (g a) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at h
  exact h

section Z

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

include hw hM hpow in
/-- **Claim 0 is `z₀`'s and `y₀`'s cells.** -/
theorem claim0At : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → Fin.Claim0At M c0 := by
  intro c0 hc
  -- the commitment segment by parts
  have t1 : nxt πW P17.levs τW [.cap 0] (stAt ws []) = stAt ws [.cap 0] := (stAt_append ws [] [.cap 0]).symm
  have t2 : nxt πW P17.levs τW [.B] (stAt ws [.cap 0]) = stAt ws [.cap 0, .B] :=
    (stAt_append ws [.cap 0] [.B]).symm
  have t3 : nxt πW P17.levs τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt ws [.cap 0, .B]) =
      stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] :=
    (stAt_append ws [.cap 0, .B] [.G (P17.lvl 0).gOod, .D (P17.M - 1)]).symm
  have eS : segC ws = segV πW P17.levs τW [.cap 0] (stAt ws []) ++
      (segV πW P17.levs τW [.B] (stAt ws [.cap 0]) ++
        (segV πW P17.levs τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt ws [.cap 0, .B]) ++
          segV πW P17.levs τW [.E 1] (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]))) := by
    rw [show segC ws = segV πW P17.levs τW ([.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++
      [.E 1]))) (stAt ws []) by rw [segC, segAt, commitPart_eq]; rfl]
    rw [segV_append, segV_append, segV_append, t1, t2, t3]
  have v3 : segV πW P17.levs τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)] (stAt ws [.cap 0, .B]) =
      [V.NV.val πW (.rd (stAt ws [.cap 0, .B]).1.off 8), V.NV.val πW (.draw (aOf τW (stAt ws [.cap 0, .B]).2))] ++
        (List.range (P17.M - 1)).map (fun j ↦ V.NV.val πW (.draw (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j)))) := by
    rw [segV_cons, (item_G πW P17.levs τW _ (stAt ws [.cap 0, .B])).1, (item_D πW P17.levs τW _ _).1, (item_G πW P17.levs τW _ (stAt ws [.cap 0, .B])).2.2]
  have v4 : segV πW P17.levs τW [.E 1] (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]) = [V.NV.val πW (.rd (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16)] := by
    rw [(item_E πW P17.levs τW 1 (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])).1]
    rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πW (.rd (stAt ws [.cap 0, .B]).1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πW (.rd (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)]).1.off 16) = .e e := ⟨_, rfl⟩
  -- the ground draw's grind (as `hc6`)
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2)) := by
    have h0 := inv0 hw
    have es : sched6 P17 = P17.commitPart ++ (P17.treePart ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) := by
      simp only [sched6, List.append_assoc]
    rw [es, its17, List.flatMap_append, commitPart_eq] at h0
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
    obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
    obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs streamOkP17 hw hM i1
    rw [walk_G_append] at hdrop
    change P6.drop _ = _ at hdrop
    obtain ⟨hn, hg⟩ := getD_of_drop hdrop
    have hpo := powOK6_of_lanes streamOkP17 hw hpow _ hn _ _ (by rw [hg])
    rw [show stAt ws [.cap 0, .B] = nxt πW P17.levs τW [.B] (nxt πW P17.levs τW [.cap 0] (st0 ws)) from
      nxt_cons πW P17.levs τW (.cap 0) [.B] (st0 ws), h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  -- the claim
  have hret := commit_ret P17 (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0]).2)) n' (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j))) hp
  have eL : segC ws = [.cap (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0]).2))] ++ ([.e n', .c (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2))] ++
        (((List.range (P17.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j))).map V.Val.c ++ [.e y']))) := by
    rw [eS, (item_cap πW P17.levs τW 0 _).1, (item_B πW P17.levs τW _).1, v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [eL, hret] at hc
  obtain rfl : _ = c0 := VerifierProgram.ret.inj (Option.some.inj hc)
  -- the simulation's events
  have h0' : Inv P6 ws (lvOf P17) w06 (st0 ws) (itOfs (lvOf P17) (.cap 0) ++ (its17 [.B] ++
      (its17 [.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ (its17 [.E 1] ++ its17 (P17.treePart ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))))))) := by
    have h0 := inv0 hw
    have es : sched6 P17 = [.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ ([.E 1] ++
        (P17.treePart ++ (P17.spongePart ++ ((P17.subT.typed ++ P17.subT.bus) ++
          (P17.ringPart ++ P17.openPart))))))) := by
      rw [show sched6 P17 = P17.commitPart ++ (P17.treePart ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart)))) by
          simp only [sched6, List.append_assoc], commitPart_eq]
      rfl
    rw [es] at h0
    simpa only [its17, List.flatMap_append, List.flatMap_singleton] using h0
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0'
  have a1 : AtPre [.cap 0] (walk (lvOf P17) w06 ([V.Item.cap 0].flatMap (itOfs (lvOf P17)))).2 := by
    refine ⟨?_, ?_⟩
    · rw [hi1, queriesOf_cons P17.levs (.cap 0)]
      rfl
    · rw [hp1, lv0]
      show (0 + 32 * 2 ^ (P17.levs.getD 0 default).lv) / 8 = 0 + 4 * 2 ^ (P17.levs.getD 0 default).lv
      omega
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_part hw hM hpow (pre := [.cap 0]) (part := [.B])
    (by intro it h; simp only [List.mem_singleton] at h; subst h; rfl) i1 a1
  obtain ⟨w3, i3, a3, eGD, -, -⟩ := sim_part hw hM hpow (pre := [.cap 0] ++ [.B])
    (part := [.G (P17.lvl 0).gOod, .D (P17.M - 1)])
    (by intro it h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl) i2 a2
  clear i1 a1 i2 a2 h0' hi1 hp1
  have i3' : Inv P6 ws (lvOf P17) w3 (stAt ws [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])
      (its17 [.E 1] ++ its17 (P17.treePart ++ (P17.spongePart ++
        ((P17.subT.typed ++ P17.subT.bus) ++ (P17.ringPart ++ P17.openPart))))) := i3
  have a3' : AtPre [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] w3 := a3
  clear i3 a3
  have hE := sim_part hw hM hpow (part := [.E 1]) (fun it h ↦ by rw [List.mem_singleton.mp h]; rfl) i3' a3'
  obtain ⟨_, _, _, eE, _, _⟩ := hE
  have hl2 : P17.commitPart.take iOodG = [.cap 0, .B] := by rw [commitPart_eq]; rfl
  have hl4 : P17.commitPart.take iY0 = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)] := by
    rw [commitPart_eq]; rfl
  have eGD' := eGD
  have eE' := eE
  simp only [segAt, List.singleton_append, List.cons_append, List.nil_append] at eGD' eE'
  rw [v3, hn'] at eGD'
  rw [v4, hy'] at eE'
  simp only [layItems, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD' eE'
  obtain ⟨-, hx0, hD⟩ := eGD'
  have hD' := forall₂_map_map_of hD
  obtain ⟨hy0, -⟩ := eE'
  refine ⟨fun X ↦ ?_, ?_⟩
  · show eqPt (Dep.inpD.z0.map (ev2 M)) X = eqPt _ X
    refine congrArg (fun z ↦ eqPt z X) ?_
    rw [inpD_lanes.z0, hl2, show List.range P17.M = List.range ((P17.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons,
      List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj ↦ ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 M (ld2 (partLane [.cap 0, .B] + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD' j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 M (ld2 (partLane [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1)])) := hy0
    show [e2OfE y'] = Dep.inpD.y0.map (ev2 M)
    rw [inpD_lanes.y0, hl4, List.map_cons, List.map_nil, hy0']

end Z

end Lvm6.Node.Split

end

section
-- Lvm6NodeTailHP
-- New for lvm6 (WP N4-tail phase 2, RV4 M4 (b) closed). The A23 promise at the node's memory: N4-cells' `PUB` cells
-- (`pub_lane`: cell `pbC + l` is header lane `l` of CD's public words) discharge `promise_of_accOk`'s `hown`.

/-!
# The A23 promise from `AccOkE` (WP N4-tail, RV4 M4 (b))

**`promise_pub`**: on the memory the typed relation reads (`memTi Ti L (pwOf Ti (hdrBytes x)) p`, public words of
the node's header `x`), with the layout fact `PubCells Ti` (N4-cells), a header with `phiVarsE` accumulator
coordinates and `AccOkE Ti (accFix x)`, the own accumulator cells satisfy `Φ_Q(own) = ownY`, the promise
`node6E_har`'s typed run is taken under.
-/

set_option autoImplicit false

namespace Lvm6.Node.Hdr

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol

/-- **The A23 promise** from `AccOkE` of the node's header and the `PUB` cells. -/
theorem promise_pub {Ti : Ty.TInst6} (hP : Dep.PubCells Ti) (L : Lvm.M3.Lay) (x : Hdr)
    (p : Column L.nuMain × Column L.nuRec) (hx : x.accIn.1.length = Ty.phiVarsE)
    (hok : Ty.AccOkE Ti (V.accFix x)) :
    Ty.PhiQE Ti.Q Ti.lay (Dep.ownC.map (QK.ev2 (Lvm6.Node.memTi Ti L (QD.pwOf Ti (hdrBytes x)) p))) =
      QK.ev2 (Lvm6.Node.memTi Ti L (QD.pwOf Ti (hdrBytes x)) p) Dep.ownYC :=
  promise_of_accOk Ti hx (fun l _ h2 ↦ Dep.pub_lane hP L (hdrBytes x) p (by
    simp only [hdrAccW, Ty.phiVarsE] at h2
    exact lt_of_lt_of_le h2 (by decide))) hok

end Lvm6.Node.Hdr

end

-- New for lvm6 (WP NODE5a). `NodeFacts6`'s decision `hdec` on the deployed circuit: `dec_fin` at CC's real inputs
-- from the node's runs (`node6E_har`, `famQ6_parts`, `ccPre`, `mbPre`), the guard, and named residual facts.

/-!
# `hdec` on the deployed circuit (WP NODE5a)

**`dec_of_node_deployed`**: on a memory where the deployed circuit's rows hold (`OkAt … (famQ6 B.Ti.lay)`), with
`NodeFacts6`'s other hypotheses (`childLink6`'s inputs, the PoW rows), the guard (`staticOk6 B`), the node's header
`x` (flag on, `pw` its public words, `AccOkE` of its accumulator), V1's decision `F6` at the instance map
`inst6 B hB` holds. The proof composes `famQ6_link` (`hw`, `LinkOk6`, the child header's magic), `powLanes6_of_rows`
(`hpow`), `node6E_har` at `famQ6_node` (the phase runs; `hY` by `tyIn_hdr`, `promise_pub`, `typedRun_hdr`),
`famQ6_parts` + `ccPre`/`mbPre`'s HARs (CC at `inpReal`), and `dec_fin` with `claimsAt_real`, `vals_real`.

Claim 0 (`Split.claim0At`) and the root lanes (`Hdr.rootLanes_hdr`) are proved. Left as hypotheses (named, each a
fact about the deployed circuit or its instance):
* `OutShape (n6 B.Ti.lay ⟨nK, 0⟩).1`: the lengths of `node6E`'s output cells;
* `B.Ti.mbT = mbTD B.Ti.lay`: the instance's mini-bus tables are the circuit's.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters Lvm.QSig Lvm.QLink LeanVM.Protocol

open Multiproof.SmallCaps

local notation "πW" ws => reassemble6 P6 (semanticTrace ws)

theorem claim0At_layered {M : Mem} {ws : List Word} (size : hashedLen6 P6 ≤ 8*ws.length)
    (view : ∀ j < ws.length, (logicalMem M).k j = laneK ws j) (work : PowLanes6 P6 ws)
    (c0 : StackClaim6) (pass : afterV (commit6 P17) (segC ws) = some (.ret c0)) :
    Claim0At M c0 := by
  have h := Split.claim0At size view work c0 pass
  have both : inpD.z0.all fixedC2 = true ∧ inpD.y0.all fixedC2 = true := by
    simp only [inpD, geoD, lanesD, planOf_P17_eq, sched6_P17_eq]
    decide +kernel
  obtain ⟨fixedZ, fixedY⟩ := both
  refine ⟨fun x => ?_, ?_⟩
  · rw [← eval2Map_original M inpD.z0 fixedZ]
    exact h.w x
  · rw [← eval2Map_original M inpD.y0 fixedY]
    exact h.v

/-- **`hdec` from the node's runs on the deployed circuit.** -/
theorem dec_of_node_deployed {B : V.TyBase6} (hB : V.staticOk6 B = true) {L : Lvm.M3.Lay} (hL : L = Ty.L6)
    {x : Hdr} {p : Column L.nuMain × Column L.nuRec} {ws : List Word} {N : ℕ} {vk : RecursionFast.Digest}
    -- the rows of the deployed circuit (`segs_of_tgoodE`)
    (hOk : OkAt (ctxOf B.Ti.Q) (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p) (famQ6 B.Ti.lay) ⟨nK, 0⟩)
    -- `NodeFacts6`'s `childLink6` inputs and PoW rows
    (hin : QIn6 physicalPlan opensP17 lay6 ws (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p)) (hwl : ws.length = 2 ^ 16)
    (hinj : GInj N) (hN : (ctxOf B.Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hfl : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigI.flag = 1)
    (hks : SigKSin sigI (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.1
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hfl' : (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k sigIl.flag = 1)
    (hksL : SigKSinC sigIl (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS B.Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p))
    (hrows : PowRowsHold B.Ti.lay (B.Ti.zOf L (QD.pwOf B.Ti (hdrBytes x)) p.1 p.2))
    -- the node's own accumulator (the A23 promise)
    (hx : x.accIn.1.length = Ty.phiVarsE) (hacc : Ty.AccOkE B.Ti (V.accFix x))
    -- residual facts
    (hshape : OutShape (n6 B.Ti.lay ⟨nK, 0⟩).1) :
    F6 (phases6 (fun sh y ↦ Ty.typedPhase6 sh (V.inst6 B hB y)) ringPhase6 (fun _ cl ↦ Whir.whirP cl)) P17 vk
      (πW ws) (accOf P17 (πW ws) (semanticTrace ws)) = true := by
  set M := memTi B.Ti L (QD.pwOf B.Ti (hdrBytes x)) p with hMdef
  have hS := V.staticOk6_ok hB
  have hok : B.Ti.Ok := ⟨hS.lay, hS.one⟩
  -- `childLink6`: the stream's length, the link, the child header's magic
  have hl := famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 P6 ≤ 8*ws.length := by rw [rawStreamSize, hwl]; decide
  have physSize : hashedLen6 signedPlan ≤ 8*ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have rawSize : hashedLen6 planP17 ≤ 8*ws.length := by simpa only [← planOf_P17_eq, ← show P6 = planOf P17 from rfl] using size
  have rawDecode : decode6 P6 (canonicalWords ws) = semanticTrace ws := by
    change decode6 (planOf P17) _ = _
    rw [planOf_P17_eq]
    exact canonicalWords_decode ws physSize rawSize
  have cwSize : hashedLen6 P6 ≤ 8*(canonicalWords ws).length := by simpa using size
  have hM : ∀ j < ws.length, M.k j = laneK ws j := fun j hj ↦ by
    have e := hin.stream j (by rw [hwl] at hj; exact hj)
    rwa [show lay6.sb + j = j by simp [lay6, sbC]] at e
  have memoryView := logicalMem_view hM (by rw [hwl]; decide)
  have hpow : PowLanes6 P6 ws := powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have work := canonicalPowLanes size hpow
  have linked : LinkOk6 P6 (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode]
    change LinkOk6 (planOf P17) _ _
    rw [planOf_P17_eq]
    exact hl.1.2.1
  have hdr : ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6 (canonicalWords ws)) := by
    rw [rawDecode, signedChildHeader]
    unfold physicalTrace
    rw [← physicalPlan_eq]
    exact hl.2.1
  have prefixCells : ∀ j < 114, M.k (lay6.sb+j) = laneK (canonicalWords ws) j := by
    intro j hj
    have bound : j < (canonicalWords ws).length := by rw [canonicalWords_length, hwl]; omega
    have equality := memoryView j bound
    change M.k (physicalWord j) = _ at equality
    rw [wordBeforeOpenings (by omega)] at equality
    simpa [lay6, sbC] using equality
  rw [← rawDecode]
  have hg : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [show M.k (pbC + 1) = 1 from hfl]
    rfl
  -- the node's families: `node6E`'s runs at `n6`'s output
  have hN6 := famQ6_node hOk
  have eo : node6E B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gateC = n6 B.Ti.lay := by
    rw [n6, node6E_congr (Ti := B.Ti) (Ti' := tiOf B.Ti.lay) rfl]
  rw [eo] at hN6
  have hain : ainC.length = Ty.phiVarsE := by simp [ainC]; rfl
  have hown : ownC.length = Ty.phiVarsE := by simp [ownC]; rfl
  have hhar := node6E_har B.Ti hok hS.tyLay L (pubCOf B.Ti.lay) ainC yInC ownC ownYC hain hown gateC hg
    (c := ctxOf B.Ti.Q)
  rw [eo] at hhar
  obtain ⟨hT, hSp, hK, -, hTy⟩ := hhar ⟨nK, 0⟩ hN6.1 hN6.2
  -- the typed run at the child's header (`hY`)
  have hz : M.k zC = 0 := by
    show (B.Ti.lay.cst? zC).getD _ = 0
    simp [Lvm.Typed.Lay.cst?, hS.node.cst]
  have hTyIn := Hdr.tyIn_hdr B.Ti linked hdr.1 prefixCells hz
  have hprom := Hdr.promise_pub (hS.node.pub : PubCells B.Ti) L x p hx hacc
  have hY := Hdr.typedRun_hdr hTyIn (hTy hprom)
  -- CC on the real inputs: `ccPre`, then `ccGI (inpReal …)`
  have hCC := (famQ6_parts hOk).2.2.2.2
  unfold ccGo at hCC
  obtain ⟨hP1, hP2⟩ := Dep.ok_bind' hCC
  obtain ⟨hz2, hone2, htv⟩ := hs_ccPre (c := ctxOf B.Ti.Q) (M := M) _ _ hP1.1
  refine dec_fin cwSize memoryView work (lanesOf_inpReal _ B.Ti.lay _ _ _) hL hT hSp hK hY hP2 hg
    (fun ot os hot hos ↦ hsh_real hshape hot hos) (fun oy hoy ↦ by subst hoy; exact hty_real B.Ti _)
    (fun c0 hc0' ot os lk oy hot hos hlk hoy ↦ ?_) (fun c0 hc0' ot os lk oy hot hos hlk hoy rp ↦ ?_)
  · subst hoy
    exact vals_real hshape hz2 htv (claim0At_layered cwSize memoryView work c0 hc0').v (Hdr.rootLanes_hdr linked prefixCells) hot hos hlk
  · subst hoy
    have hsh := hsh_real hshape hot hos
    exact claimsAt_real hok hS.tyLay hS.node.regCom hS.node.regKs hz2 hone2 hshape.ry
      (claim0At_layered cwSize memoryView work c0 hc0').w hot hos hlk hsh.1 hsh.2 rp

end Lvm6.Node.Fin

end

section
-- Lvm6NodeFinS
-- New for lvm6 (WP NODE6). NODE5a's residual 1, `OutShape`: the lengths of `node6E`'s output cells, from the
-- generators' structure (`HsA` facts generic in the batch sizes, the lanes and the gate; no layout is evaluated).

/-!
# The shape of `node6E`'s output cells (WP NODE6, residual 1)

Every statement is generic in the generators' parameters (batch exponent `κ`/`h`, first lane `a`, gate); the
deployed sizes enter only through `node6E`'s arguments (`treeG6 18`, `spG6 13`) in `hsA_node6E_shape`.
* **`hs_layBody_shape`**, **`hsA_layer6G_shape`**, **`hsA_laysG_shape`**: a layer keeps the claim's point length
  and hands on an `lt` claim (the `failG` branch asserts `1 = 0`: vacuous under the gate).
* **`hs_treeEndCore_shape`** / **`hs_spEndCore_shape`**: the ends' slice points have `κ + 6` / `h + 6` cells and
  their slices `64` (`sc2`'s answers: `hs_sc2`).
* **`hsA_treeG6_shape`**, **`hsA_spG6_shape`**, **`hs_ksLinkG6_shape`**, **`hs_wire6_shape`**, **`hs_ty6_shape`**.
* **`hsA_node6E_shape`**: `HsA … (node6E …) OutShape`; **`outShape_n6`**: `OutShape (n6 lay ⟨nK, 0⟩).1` where the
  deployed families' rows and assertions hold and the gate is on.
-/

set_option autoImplicit false

namespace Lvm6.Node.Fin

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep

variable {c : Ctx} {M : Mem}

/-! ## Binds that carry nothing -/

theorem hs_bind_n {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop} (hf : ∀ a, Hs c M (f a) Q) :
    Hs c M (m >>= f) Q := hs_bind (P := fun _ ↦ True) (fun _ _ ↦ trivial) fun a _ ↦ hf a

theorem hsA_bind_n {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop} (hf : ∀ a, HsA c M (f a) Q) :
    HsA c M (m >>= f) Q := hsA_bind (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) fun a _ ↦ hf a

theorem sc2_len {R q : ℕ} {claim : C2} {o : List C2 × C2}
    (h : o.1 = (sc2Ans R q).map ld2 ∧ o.2.val M = scFold2 (fun k ↦ (ld2 k).val M) R q (claim.val M)) :
    o.1.length = R := by
  rw [h.1]; simp [sc2Ans]

/-! ## The layers -/

/-- **A layer's body keeps the point's length and hands on an `lt` claim.** -/
theorem hs_layBody_shape (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) :
    Hs c M (layBody κ step q claim gate z one fs dotG) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layBody
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨hvp, _, _, rfl⟩

/-- **A layer 0's body (K1b, `layBodyK`) keeps the point's length and hands on an `lt` claim.** -/
theorem hs_layBodyK_shape (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) :
    Hs c M (layBodyK κ step q claim gate z one fs dotG) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layBodyK
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨hvp, _, _, rfl⟩

/-- **A layer keeps the point's length and hands on an `lt` claim** (gate on). -/
theorem hsA_layer6G_shape (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  cases hcw : claim.w with
  | first rl =>
    simp only [layW]
    exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_of_hs (hs_layBodyK_shape κ step q claim gate z one _ _)
  | lt pos β =>
    simp only [layW]
    split_ifs
    · exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦
        hsA_of_hs (hs_layBody_shape κ step q claim gate z one _ _)
    · exact hsA_failG hone hg

/-- **The layers keep the point's length**; after one layer the claim is `lt`. -/
theorem hsA_laysG_shape (κ : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC),
      HsA c M (laysG κ steps q claim gate) fun o ↦ o.point.length = claim.point.length ∧
        ((∃ pos β, claim.w = .lt pos β) ∨ steps ≠ [] → ∃ pos β, o.w = .lt pos β)
  | [], _, _ => hsA_pure ⟨rfl, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩
  | step :: steps, q, claim => by
    simp only [laysG]
    refine hsA_bind (hsA_layer6G_shape κ step q claim gate hg) fun o ho ↦ ?_
    exact hsA_mono (hsA_laysG_shape κ gate hg steps _ o) fun o2 h2 ↦
      ⟨h2.1.trans ho.1, fun _ ↦ h2.2 (Or.inl ho.2)⟩

theorem hsA_layers6G_shape (κ q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layers6G κ q claim gate) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β :=
  hsA_mono (hsA_laysG_shape κ gate hg (List.range 24) q claim) fun _ h ↦
    ⟨h.1, h.2 (Or.inr (by simp))⟩

/-- **A multi-segment layer's body keeps the point's length and hands on an `lt` claim.** -/
theorem hs_layBodyMulti_shape (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) :
    Hs c M (layBodyMulti κ step q claim gate z one fs dotG) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layBodyMulti
  iterate 2 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 8 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨hvp, _, _, rfl⟩

/-- **A multi-segment layer keeps the point's length and hands on an `lt` claim** (gate on). -/
theorem hsA_layer6MultiG_shape (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layer6MultiG κ step q claim gate) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layer6MultiG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  cases hcw : claim.w with
  | first rl =>
    simp only [layWMulti]
    exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_of_hs (hs_layBodyMulti_shape κ step q claim gate z one _ _)
  | lt pos β =>
    simp only [layWMulti]
    split_ifs
    · exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦
        hsA_of_hs (hs_layBodyMulti_shape κ step q claim gate z one _ _)
    · exact hsA_failG hone hg

theorem hsA_laysMultiG_shape (κ : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC),
      HsA c M (laysMultiG κ steps q claim gate) fun o ↦ o.point.length = claim.point.length ∧
        ((∃ pos β, claim.w = .lt pos β) ∨ steps ≠ [] → ∃ pos β, o.w = .lt pos β)
  | [], _, _ => hsA_pure ⟨rfl, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩
  | step :: steps, q, claim => by
    simp only [laysMultiG]
    refine hsA_bind (hsA_layer6MultiG_shape κ step q claim gate hg) fun o ho ↦ ?_
    exact hsA_mono (hsA_laysMultiG_shape κ gate hg steps _ o) fun o2 h2 ↦
      ⟨h2.1.trans ho.1, fun _ ↦ h2.2 (Or.inl ho.2)⟩

theorem hsA_layers6MultiG_shape (κ q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layers6MultiG κ q claim gate) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β :=
  hsA_mono (hsA_laysMultiG_shape κ gate hg (List.range 3) q claim) fun _ h ↦
    ⟨h.1, h.2 (Or.inr (by simp))⟩

/-! ## The ends -/

/-- **The tree end's slice point and slice** (`κ + 4`, `64` cells, `16:1` RMFE zero-midstate `D = 24, S = 1`). -/
theorem hs_treeEndCore_shape (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) (hκ : 5 ≤ κ)
    (hpt : claim.point.length = κ - 4) :
    Hs c M (En.treeEndCore κ q claim pos β gate) fun o ↦ o.2.1.length = κ + 4 ∧ o.2.2.length = 64 := by
  unfold En.treeEndCore
  iterate 6 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_sc2 8 q _) fun lv hlv ↦ ?_
  iterate 4 refine hs_bind_n fun _ ↦ ?_
  have hl := sc2_len hlv
  refine hs_pure ⟨?_, by simp [En.slC]⟩
  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl, hpt]
  omega

theorem hs_treeEndG_shape (κ q : ℕ) (claim : ClaimC) (gate : Cell) (hκ : 5 ≤ κ)
    (hpt : claim.point.length = κ - 4) (hw : ∃ pos β, claim.w = .lt pos β) :
    Hs c M (En.treeEndG κ q claim gate) fun o ↦ o.2.1.length = κ + 4 ∧ o.2.2.length = 64 := by
  obtain ⟨pos, β, hw⟩ := hw
  simp only [En.treeEndG, hw]
  exact hs_treeEndCore_shape κ q claim pos β gate hκ hpt

/-- **The multi-segment sponge end's slice point and slice** (`h + 8`, `64` cells). -/
theorem hs_spEndMultiCore_shape (h q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) (hh : 4 ≤ h)
    (hpt : claim.point.length = h + 3) :
    Hs c M (En.spEndMultiCore h q claim pos β gate) fun o ↦ o.2.1.length = h + 8 ∧ o.2.2.length = 64 := by
  unfold En.spEndMultiCore
  iterate 3 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_sc2 8 q _) fun lv hlv ↦ ?_
  iterate 3 refine hs_bind_n fun _ ↦ ?_
  have hl := sc2_len hlv
  refine hs_pure ⟨?_, by simp [En.slC]⟩
  simp only [List.length_append, List.length_take, hl, hpt]
  omega

theorem hs_spEndMultiG_shape (h q : ℕ) (claim : ClaimC) (gate : Cell) (hh : 4 ≤ h)
    (hpt : claim.point.length = h + 3) (hw : ∃ pos β, claim.w = .lt pos β) :
    Hs c M (En.spEndMultiG h q claim gate) fun o ↦ o.2.1.length = h + 8 ∧ o.2.2.length = 64 := by
  obtain ⟨pos, β, hw⟩ := hw
  simp only [En.spEndMultiG, hw]
  exact hs_spEndMultiCore_shape h q claim pos β gate hh hpt

/-! ## The heads -/

theorem hs_treeHeadG_shape (κ a : ℕ) (hκ : 2 ≤ κ) :
    Hs c M (treeHeadG κ a) fun hd ↦ hd.ρ.length = κ - 1 ∧ hd.rlane.length = 5 := by
  unfold treeHeadG
  iterate 7 refine hs_bind_n fun _ ↦ ?_
  refine hs_pure ⟨?_, by simp⟩
  simp only [List.length_cons, List.length_map, List.length_range]
  omega

theorem hs_spHeadGMulti_shape (h a : ℕ) :
    Hs c M (spHeadGMulti h a) fun hd ↦ hd.r.length = h ∧ hd.v.length = 25 ∧ hd.sl.length = 8 := by
  unfold spHeadGMulti
  iterate 6 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨by simp, by simp, by simp⟩

/-! ## The batches, the link, the wiring -/

/-- **The tree batch's slice point and slice** (`16:1` RMFE zero-midstate, `κ + 4` coords). -/
theorem hsA_treeG6_shape (κ a : ℕ) (hκ : 5 ≤ κ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (treeG6 κ a gate) fun o ↦ o.pt.length = κ + 4 ∧ o.s.length = 64 := by
  unfold treeG6
  refine hsA_bind (hsA_of_hs (hs_treeHeadG_shape κ a (by omega))) fun hd hhd ↦ ?_
  refine hsA_bind (hsA_layers6G_shape κ _ _ gate hg) fun cl hcl ↦ ?_
  have hpt : cl.point.length = κ - 4 := by
    rw [hcl.1]
    simp only [claim0, List.length_drop, List.length_cons, hhd.1]
    omega
  exact hsA_bind (hsA_of_hs (hs_treeEndG_shape κ _ cl gate hκ hpt hcl.2)) fun en hen ↦ hsA_pure hen

/-- **The multi-segment sponge batch's slice point, slice and scalars.** -/
theorem hsA_spG6Multi_shape (h a : ℕ) (hh : 5 ≤ h) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (spG6Multi h a gate) fun o ↦ o.pt.length = h + 8 ∧ o.s.length = 64 ∧ o.v.length = 25 := by
  unfold spG6Multi
  refine hsA_bind (hsA_of_hs (hs_spHeadGMulti_shape h a)) fun hd hhd ↦ ?_
  refine hsA_bind (hsA_layers6MultiG_shape h _ _ gate hg) fun cl hcl ↦ ?_
  have hpt : cl.point.length = h + 3 := by
    rw [hcl.1]
    simp only [claim0Multi, List.length_append, List.length_take, hhd.1, hhd.2.2]
    omega
  refine hsA_bind_n fun _ ↦ ?_
  exact hsA_bind (hsA_of_hs (hs_spEndMultiG_shape h _ cl gate (by omega) hpt hcl.2)) fun en hen ↦
    hsA_pure ⟨hen.1, hen.2, hhd.2.1⟩

/-- **The link's four values.** -/
theorem hs_ksLinkG6_shape (hk xl B K₁ K₂ a : ℕ) (gate : Cell) :
    Hs c M (ksLinkG6 hk xl B K₁ K₂ a gate) fun o ↦ o.vals.length = 4 := by
  unfold ksLinkG6
  iterate 20 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure (by simp)

/-- **The wiring's point** has `yVars` cells (`sc2 yVars`'s answers). -/
theorem hs_wire6_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) :
    Hs c M (wire6 Ti pubC v a gate) fun o ↦ o.ry.length = Lvm.Typed.yVars := by
  unfold wire6
  iterate 5 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_sc2 _ _ _) fun rf hrf ↦ ?_
  iterate 13 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure (sc2_len hrf)

theorem hs_ty6_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) :
    Hs c M (ty6 Ti pubC ain yIn own ownY a gate) fun o ↦ o.wire.ry.length = Lvm.Typed.yVars := by
  unfold ty6
  refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_wire6_shape _ _ _ _ _) fun wo hwo ↦ ?_
  refine hs_bind_n fun _ ↦ ?_
  exact hs_pure hwo

/-! ## `OutShape` -/

/-- **`node6E`'s output cells have `OutShape`'s lengths** (gate on). -/
theorem hsA_node6E_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6E Ti pubC ain yIn own ownY gate) OutShape := by
  unfold node6E
  refine hsA_bind (hsA_treeG6_shape 18 aTree (by norm_num) gate hg) fun t ht ↦ ?_
  refine hsA_bind (hsA_spG6Multi_shape 12 aSp (by norm_num) gate hg) fun s hs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ksLinkG6_shape 12 10 3021 3471 3936 aLink gate)) fun l hl ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ty6_shape Ti pubC ain yIn own ownY aTy gate)) fun y hy ↦ ?_
  exact hsA_pure ⟨ht.1, ht.2, hs.1, hs.2.1, hs.2.2, hl, hy⟩

/-- **Residual 1 (`OutShape`) on the deployed circuit**: where the deployed families' rows and assertions hold
at `⟨nK, 0⟩` and the gate is on. -/
theorem outShape_n6 {lay : Lvm.Typed.Lay} (hOk : OkAt c M (famQ6 lay) ⟨nK, 0⟩) (hg : gateC.val M = 1) :
    OutShape (n6 lay ⟨nK, 0⟩).1 :=
  hsA_node6E_shape _ _ _ _ _ _ _ hg ⟨nK, 0⟩ (famQ6_parts hOk).1.1 (famQ6_parts hOk).1.2

end Lvm6.Node.Fin

end

-- New for lvm6 (WP NODE6). The node theorem on the deployed circuit: NODE5a's decision (`dec_of_node_deployed`)
-- with its residuals discharged (`OutShape` by `Lvm6NodeFinS`, the tables by construction, the accumulator by the
-- relation and the header's well-formedness) and NODE5b's `NodeFacts6` (`nodeFacts6_static`).

/-!
# `node6V` on the deployed circuit (WP NODE6)

For a layout `lay`, a class table `P` and `B = tyBaseOf lay P` (the deployed `tiOf6 P = tyBaseOf layQ6 P`):
* **`mbT_tyBaseOf`** (NODE5a's residual 2): the instance's mini-bus tables are `mbTD` of its layout, by
  construction (`tiOfL`).
* **`decAt_deployed`**: NODE5a's decision `DecAt (phasesV (inst6 B h)) B x q` from the guard, node mode, the
  header's point length (`HdrWF.pt_len`) and `rest6`; the rows by `segs_of_tgoodE`, `childLink6`'s inputs and the
  PoW rows as in `nodeFacts6_deployed`, `AccOkE` from `TGood6`, `OutShape` by `outShape_n6`.
* **`node6V_final`**: `Stmt.node6V (VSasm (phasesV (inst6 B h))) (rest6 B h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS` from the
  guard `staticOk6 B = true` alone. **`node6V_tiOf6`**: the same at the deployed `tiOf6 P`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6)
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tyBaseOf tiOfL tiOf6)
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 inst6 phasesV)
open LeanVM.Parameters

section Deployed

variable (lay : Lay) (P : Lvm6.V.PT) (h : staticOk6 (tyBaseOf lay P) = true)
include h

/-- **The decision on the deployed circuit**: from the guard, node mode, the header's point length and `rest6`. -/
theorem decAt_io (x : Hdr) (q : Stack) (hb : x.b = 1) (hx : x.accIn.1.length = Ty.phiVarsE)
    (hr : restIO (tyBaseOf lay P) h x q) : DecAt (phasesV (inst6 (tyBaseOf lay P) h)) (tyBaseOf lay P) x q := by
  have hS := staticOk6_ok h
  have hok : (tiOfL lay).Ok := ⟨hS.lay, hS.one⟩
  have hA := hS.asm
  have hg : TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) := hr.2.1
  have hrow : ∀ blk ∈ (tiOfL lay).lay.aux, ∀ r ∈ blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd := readdOk6 lay P h hA _ q hg
  have hQ : (tiOfL lay).Q = progQ6 (tiOfL lay).lay := rfl
  have hQ' : (tiOfL lay).Q = Lvm.VF.toProgramF nK 0 (famQ6 (tiOfL lay).lay) := hQ
  have hOk := segs_of_tgoodE (famQ6 (tiOfL lay).lay) nK 0 (tiOfL lay) L6 _ (toPair q) hQ'
    hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg
  set M := memTi (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) with hMdef
  have hfl : M.k (pbC + 1) = 1 := flag_cell hS.node.pub L6 x (toPair q) hb
  have hgate : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [hfl]
    rfl
  have hks := sigKS_of_alias hr.1.1 hr.1.2 (ksAlias6 h (pwOf (tiOfL lay) (hdrBytes x)) q)
  have hin : QIn6 physicalPlan opensP17 lay6 (wsOf M) M := by
    refine ⟨hfl, fun j hj ↦ (laneK_wsOf M hj).symm, ?_, ?_⟩
    · rw [table_kept]
      exact fun _ hx ↦ qlt_of_cst hS.node.cst _ hx
    · intro k hk j hj z hz
      rw [posBits_same hk hj]
      exact posBits6_of hS.node.bits hrow k hk j hj z hz
  exact Fin.dec_of_node_deployed h rfl hOk hin (wsOf_length M) (ginj6 hA) (le_max_left _ _) (le_max_right _ _)
    pow_inj1024 hfl hks.1 (sigBits6P hS.node.bits hrow) hfl hks.2 (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow)
    (powRowsHold_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hS.node.pow)
    hx hr.2.2 (Fin.outShape_n6 hOk hgate)

theorem decAt_deployed (x : Hdr) (q : Stack) (hb : x.b = 1) (hx : x.accIn.1.length = Ty.phiVarsE)
    (hr : rest6 (tyBaseOf lay P) h x q) : DecAt (phasesV (inst6 (tyBaseOf lay P) h)) (tyBaseOf lay P) x q :=
  decAt_io lay P h x q hb hx (restIO_of_rest hr)

/-- **`node6V` on the deployed circuit**, from the guard alone: the phases are V's (`phasesV` at the instance
the guard builds), the relation `rest6`, the readers read the stack's `STREAM` slot. -/
theorem node6V_final :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 (tyBaseOf lay P) h))) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS := by
  have H := node6V_Q (phasesV (inst6 (tyBaseOf lay P) h)) (fun x q ↦ HdrWF P17 x ∧ rest6 (tyBaseOf lay P) h x q)
    trOfS σOfS σlOfS fun x q hb ht hr ↦ nodeFacts6_static lay P h _ x q hb ht hr.2
      (decAt_deployed lay P h x q hb (hr.1.pt_len.trans (cdConsts_P17.1 : P17.phiVars = Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1, hwf, hg.2⟩

end Deployed

/-- **`node6V_final` at the deployed `tiOf6 P`** (`tyBaseOf layQ6 P`). -/
theorem node6V_tiOf6 (P : Lvm6.V.PT) (h : staticOk6 (tiOf6 P) = true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 (tiOf6 P) h))) (rest6 (tiOf6 P) h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_final Lvm6.Node.LayQ.layQ6 P h

/-- **`node6V` for the pure fallback verifier** (`fallbackVS`), from the guard alone. -/
theorem node6V_final_fallback (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) (h : staticOk6 (tyBaseOf lay P) = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 (tyBaseOf lay P) h))) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS := by
  have H := node6V_Q_fallback (phasesV (inst6 (tyBaseOf lay P) h))
    (fun x q ↦ HdrWF P17 x ∧ rest6 (tyBaseOf lay P) h x q) trOfS σOfS σlOfS
    fun x q hb ht hr ↦ nodeFacts6_static lay P h _ x q hb ht hr.2
      (decAt_deployed lay P h x q hb (hr.1.pt_len.trans (cdConsts_P17.1 : P17.phiVars = Ty.phiVarsE)) hr.2)
  intro vk c x q hwf hok hvk hg
  exact H vk c x q hwf hok hvk ⟨hg.1, hwf, hg.2⟩

theorem node6V_tiOf6_fallback (P : Lvm6.V.PT) (h : staticOk6 (tiOf6 P) = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 (tiOf6 P) h))) (rest6 (tiOf6 P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_final_fallback Lvm6.Node.LayQ.layQ6 P h

end Lvm6.Node.Asm
