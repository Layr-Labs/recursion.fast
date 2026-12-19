-- New for M-c3v (C7 stage 2, deployed verifier, item 3): the stage-2 shape of the deployed verifier and the fill
-- walk at stage 2's bounds (`verifyFill2`), with the advice's cut checked against `stage2A`.
import SmallCapsDerive
import SmallCapsDense2
import Lvm6RideAdv2

/-!
# The stage-2 shape and fill

* **`vS2`**: today's `toV P17` with the schedule `itemsOf stage2A` (same leaf size, header, levels). Its raw proof is
  170,368 bytes (`Lvm6RideSound`'s `piLenS stage2A`), 3,241 queries, 762 coded nonces (`SmallCapsDense2.consts2`).
* `frontBytes2` = `8 · frontWords2` = 65,368, the expanded front's size test.
* **`walkFillB lo hi`**: `walkFill` with the fill window as parameters; `walkFillB_eq`: at today's window it is
  `walkFill`.
* **`verifyFill2`**: `verifyFill` at stage 2: `vS2`, `frontBytes2`, the window `[fillLo2, fillHi2)`.
* `Fck2`: the checkpoint at chain position `ckChain2` (818).
* `lens2_cut`: the advice's 50 calls (`Adv2.lens2`, kinds `Adv2.callKinds`) end at the tree end's slices; the tail
  cut `tailLens2` (67 items to the last opening, then the nine tail rounds) follows.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps2

open RecursionFast Lvm Lvm6 Lvm6.V Multiproof.SmallCaps
open RecursionFast.Multiproof

/-- **The stage-2 shape** of the deployed verifier. -/
def vS2 : VShape := ⟨(toV P17).nStar, (toV P17).phiVars, (toV P17).levs, Lvm6.Ride.itemsOf Lvm6.Ride.stage2A⟩

theorem vS2_hdrLen : hdrLen vS2 = hdrLen (toV P17) := rfl

/-- The expanded front's bytes at stage 2. -/
def frontBytes2 : Nat := 8 * frontWords2

theorem frontBytes2_eq : frontBytes2 = 65368 := rfl

/-- `walkFill` with the fill window `[lo, hi)` as parameters. -/
def walkFillB {σ : Type} (lo hi : Nat) (levs : List Lev) (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) :
    List (List Lvm6.V.Item) → σ → ByteArray → DriverFast →
      (ByteArray → DriverFast → OProg Bool) → OProg Bool
  | [], _, front, s, k => k front s
  | seg :: more, st, front, s, k =>
    if noOpen seg then
      (primitivesFast front levs).walk levs seg s fun s' =>
        let r := adv st front s'.off s'.fastAcc
        if lo ≤ s'.off ∧ s'.off + r.2.size ≤ hi then
          let filled := putAt front s'.off r.2
          walkFillB lo hi levs adv more r.1 filled { s' with view := filled } k
        else .ret false
    else .ret false

theorem walkFillB_eq {σ : Type} (levs : List Lev) (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) :
    ∀ (segs : List (List Lvm6.V.Item)) (st : σ) (front : ByteArray) (s : DriverFast)
      (k : ByteArray → DriverFast → OProg Bool),
      walkFillB fillLo fillHi levs adv segs st front s k = walkFill levs adv segs st front s k
  | [], _, _, _, _ => rfl
  | seg :: more, st, front, s, k => by
    simp only [walkFillB, walkFill, walkFillB_eq levs adv more]

/-- The checkpoint at stage 2: the draw at chain position `ckChain2` answered `ck`. -/
def Fck2 (ck : Digest) (F : ByteArray → List NV → Bool) : ByteArray → List NV → Bool :=
  fun π acc => F π acc && decide ((Lvm6.DriverChain.drawsOf acc)[ckChain2 - 2]? = some ck)

/-- **The fill at stage 2** (`verifyFill` with `vS2`, `frontBytes2`, `[fillLo2, fillHi2)`). -/
def verifyFill2 {σ : Type} (lens : List Nat) (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) : OProg Bool :=
  if front0.size = frontBytes2 then
    let header := front0.extract 0 (hdrLen vS2)
    if hdrOkWith leafStmtF nodeStmtF vS2.nStar vk c header && decide (32 + hdrLen vS2 ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          walkFillB fillLo2 fillHi2 vS2.levs adv (splitLens lens vS2.sched).1 st0 front0
            ⟨hdrLen vS2, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], front0, []⟩
            fun front s =>
              (primitivesFast front vS2.levs).walk vS2.levs (splitLens lens vS2.sched).2 s (finishFast F)
    else .ret false
  else .ret false

/-- The tail cut at stage 2: today's (`SmallCapsV.tailLens`, 68 items from the A23 line) less one, since stage 2's
last advised entry is the tree end's slices, followed directly by the ring phase. -/
def tailLens2 : List Nat := 67 :: List.replicate 9 2

/-- **The advice's cut at stage 2**: 50 calls, in order 24 × (product, close) with the A23 line inside layer 14,
then the tree end's slices; behind them the tail cut `tailLens2`. -/
theorem lens2_cut :
    Lvm6.K.RideP.Adv2.callKinds =
      (List.replicate 14 [0, 1]).flatten ++ [0, 2, 1] ++ (List.replicate 9 [0, 1]).flatten ++ [3] ∧
    Lvm6.K.RideP.Adv2.lens2.length = 50 ∧
    ((splitLens tailLens2 (splitLens Lvm6.K.RideP.Adv2.lens2 vS2.sched).2).1.headD []).getLast? =
      some (.open 2) ∧
    (splitLens tailLens2 (splitLens Lvm6.K.RideP.Adv2.lens2 vS2.sched).2).1.tail =
      List.replicate 9 [Lvm6.V.Item.E 2, .G 2] ∧
    (splitLens tailLens2 (splitLens Lvm6.K.RideP.Adv2.lens2 vS2.sched).2).2 = [] := by
  decide +kernel

end Multiproof.SmallCaps2
