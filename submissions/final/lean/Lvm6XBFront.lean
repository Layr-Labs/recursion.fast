-- Modified by the submitting authors to recover the revised front from the transcript.
-- Shape B (`M = 22`, `25x24x24-TIGHT-b228`, `NO B_ONEFOLD`): the shape-B branch's chain schedule, cap offsets,
-- and row geometry (`msgsB`, `nChB = 372`, `chainOKB`, `occB = [58, 32, 32]`, `zpB = [6, 0, 0]`,
-- `capWB = [194, 1241, 5057]`, `htB = [25, 24, 24]`, `wBB`, `bXB`, `pLB = 9760`, `frontDB`, `rowsB_layout`).
import Lvm6XBDesc
import Lvm6UnionBExt
import Lvm6FormatP17B

/-!
# The 3-level front metadata at Shape B (`25x24x24-TIGHT-b228`)

* `msgsB`, `nChB = 372`, `tabB`, **`chainOKB`**.
* `occB` (`58, 32, 32`), `zpB` (`6, 0, 0`), **`capWB`** `= 194, 1241, 5057`, `htB = 25, 24, 24`, `lvB = 0`,
  `pLB = posL pzB = 9,760`, rows at `XGB.wB6`, log index at `bXB = 3,154,116,608`.
* **`frontDB`** (kernel), `occB_le`, `rowsB_layout`, `sizeIR_descX6D`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-! ## The chain at Shape B (`CONV-CROWN-24`) -/

/-- **The chain's messages at Shape B**: the seed (`HDR`), then `sched6B P17B`'s draws. -/
def msgsB : List (ℕ × ℕ) := seedMsg6 P17B :: msgsAux (levsB P17B) (sched6B P17B) (hdrLen P17B) 0

/-- The message of chain position `p ≥ 1`. -/
def msgB (p : ℕ) : ℕ × ℕ := msgsB.getD (p - 1) (0, 0)

/-- The scan's targets: `q₀` and one per message (`670` at FORMAT-HPQ2's schedule with the level-1 bind; the leader's was `326`). -/
def nChB : ℕ := msgsB.length + 1

/-- A message is lane-aligned, inside a `pzB`-byte proof and its query within `queryCap`. -/
def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzB && 32 + m.2 ≤ queryCap

/-- One table entry (`chain6`'s at Shape B). -/
def tabEntB (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + (msgB p).1 / 8), 0, 0]

/-- **The table at Shape B.** -/
def tabB : List Word := (List.range (nChB + 1)).flatMap tabEntB

/-- **Retired leader fact**: `pzB` is `P17B`'s proof length. True at the leader's schedule (`79,688`);
false at FORMAT-HPQ2's schedule (CN-FMT), so it is kept only as a named `Prop` for the retired leader chain (H-PQ2's raw length is `72,360`, FORMAT-HPQ2 §4.1). -/
def PzBEq : Prop := pzB = piLenOfB P17B

/-- **The chain's static facts at Shape B (Step H + 17-round H-PQ2, `P1a`).** -/
theorem chainOKB : msgsB.all msgOkB = true ∧ nChB = 764 ∧ pzB < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel

theorem tabB_length : tabB.length = 4 * (nChB + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap tabEntB).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntB p).length = 4 := fun p => by unfold tabEntB; split <;> rfl
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

/-! ## The 3-level geometry at Shape B (`25x24x24-TIGHT-b228`) -/

/-- Level `i`'s occupied words (`43` lanes at level 0, `64` BF64 words = `32` `E2` lanes at level 1). -/
def occB : ℕ → ℕ
  | 0 => 43
  | _ => 64

/-- Level `i`'s zero words before the occupied ones (`21` at level 0, `0` at level 1). -/
def zpB : ℕ → ℕ
  | 0 => 21
  | _ => 0

/-- Level `i`'s cap: tape word `5 + off/8` (`840/8 + 5 = 110`, `8728/8 + 5 = 1096`). -/
def capWB : ℕ → ℕ
  | 0 => 110
  | _ => 1096

/-- Level `i`'s tree height (`23, 22`). -/
def htB : ℕ → ℕ
  | 0 => 23
  | _ => 22

/-- Level `i`'s cap level (`0, 0, 0`). -/
def lvB : ℕ → ℕ
  | _ => 0

/-- Level `i`'s rows (identical to `XGB.wB6`). -/
def wBB : ℕ → ℕ
  | 0 => 134217728
  | 1 => 2080374784
  | _ => 2617245696

/-- The log index base (`wBB 2 + 32 * 2^24 = 3,154,116,608`). -/
def bXB : ℕ := 3154116608

theorem htB_le (i : ℕ) : htB i ≤ 25 := by unfold htB; split <;> omega

theorem lvB_le_htB (i : ℕ) : lvB i ≤ htB i := by
  simp [lvB]

/-- The tape word of the log count (`posL 59328 = 7436`). -/
def pLB : ℕ := 7391

theorem pLB_eq : pLB = posL pzB := rfl

/-- The openings of level `i`. -/
def tPB (i : ℕ) : ℕ := ((levsB P17B).getD i default).t

/-- **The walk at Shape B (2-tree Step H + H-PQ2)** (kernel): chain messages, contiguity, 2 caps at `capWB`, levels. -/
theorem frontDB :
    msgsB.drop 1 = msgsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
      (hdrLen P17B) 0 (opsOf (levsB P17B) (sched6B P17B)) ∧
    contigOp (V.capOfL (levsB P17B)) [] (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)) = true ∧
    capsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) (hdrLen P17B)
      (opsOf (levsB P17B) (sched6B P17B)) = (List.range 2).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) ∧
    (List.range 2).all (fun i => V.capOfL (levsB P17B) (htB i) (zpB i + occB i) == lvB i &&
      V.occL (levsB P17B) (htB i) (zpB i + occB i) == occB i && 5 ≤ capWB i) = true := by
  unfold msgsB
  decide +kernel

theorem occB_le (i : ℕ) : occB i ≤ 64 := by unfold occB; split <;> omega

/-- **The rows' layout**: level `i`'s block `[wBB i, wBB i + occB i · 2^htB i)` below `bXB`. -/
theorem rowsB_layout : regs ≤ wBB 0 ∧ (∀ i < 1, wBB i + occB i * 2 ^ htB i ≤ wBB (i + 1)) ∧
    wBB 1 + occB 1 * 2 ^ htB 1 ≤ bXB := by
  refine ⟨by decide, fun i hi => ?_, by decide⟩
  interval_cases i; decide

/-- The deployed `P17` descent's statements (kernel evaluation). -/
theorem sizeIR_descX6D : sizeIR (descX6 (LvD FDep) finX) ≤ 200000 := by decide +kernel

end Lvm6.XB
