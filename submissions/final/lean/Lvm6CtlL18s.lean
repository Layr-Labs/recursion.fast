/-
Copyright (c) 2026 recursion.fast contributors. Released under Apache 2.0 license.
-/
import Lvm6VBCommit
import Lvm6VBFollow
import Lvm6WOBGW
import CompactBVerify
import Lvm6FormatP17BS

/-!
# L18s controls: the two-sample OOD wiring of shape B

Positive and negative controls for the definitions the slack wiring (ported from l14 to the `l18-k645` ladder and then to
398b348's front, folds `6, 4, 5`) adds, so that none of them is vacuous:

* `HasOodB` / `claim0B` / `claim1B` (§6.1's two OOD points and answers): a history with the commit's 51 events
  holds both claims at the halves of the 46 draws (`claimB_run`); one answer short, `HasOodB` fails.
* `eOodB2` (the two-point list-collision escape): it is at most `εI = 7·2⁻¹³¹`; the one-point escape
  `C(1004,2)·23/2¹²⁸` at the same list size is not, which is why §6.1 draws two points.
* `commitPartB` / `tailOps2` (the schedule's two-sample groups): the schedule's ops are the two-sample ones
  (`commitB_ops`, `opsDB_eq`); the one-sample tail (`tailOps`) differs from them.
* `CompactB.L2Recover.buildCtx`'s coefficient offset `coeffFrontOff`: the raw read at `coeffRawOff` (`73,696`, the
  final level's first coefficient) is front bytes `12,016 ..`; on a witness front, the base's (398b348) offset
  `11,968` reads other bytes.

Importing `Lvm6FormatP17BS` here keeps its wire-width bridges and controls in this file's build.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
open scoped ENNReal

/-- Control (`HasOodB`, `claim0B`, `claim1B`): with §6.1's 51 events both claims are the halves' (positive); one
answer short, `HasOodB` fails (negative). -/
theorem hasOodB_ctl {p : List Ev} (hp : commits p = []) {ht wd : ℕ} (W : Word) (b x y y' : E) (ds : List E)
    (hds : ds.length = 46) :
    (claim0B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
        (fun pt ↦ eqPt ((ds.map e2OfE).take 23) pt, e2OfE y) ∧
      claim1B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
        (fun pt ↦ eqPt ((ds.map e2OfE).drop 23) pt, e2OfE y')) ∧
    ¬ HasOodB (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y]))) := by
  refine ⟨⟨(claimB_run hp W b x y y' ds hds).1, (claimB_run hp W b x y y' ds hds).2.1⟩, ?_⟩
  rintro ⟨-, h⟩
  rw [firstCommit_pre _ hp] at h
  simp [firstCommit, hds] at h

/-- Control (`eOodB2`): the two-point escape is at most `εI` (positive); the one-point escape at list `1004` is not
(negative, in integers: `C(1004,2)·23·2¹³¹ > 7·2¹²⁸`). -/
theorem eOodB2_ctl : eOodB2 ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 ∧
    Nat.choose 1004 2 * 23 * 23 * 2 ^ 131 ≤ 7 * 2 ^ 256 ∧ ¬ Nat.choose 1004 2 * 23 * 2 ^ 131 ≤ 7 * 2 ^ 128 :=
  ⟨eOodB2_le, by decide +kernel, by decide +kernel⟩

/-- Control (`tailOps2`): the schedule's §6.6 ops are the two-sample tails (positive, `opsDB_eq`); with level 0's
one-sample tail (`tailOps`) they are not (negative). -/
theorem tailOps2_ctl : opsOf (levsB P17B) (openPartB P17B) = opsDB ∧
    tailOps 6 23 32 16 5 0 ≠ tailOps2 6 23 32 16 5 0 ∧
    opsOf (levsB P17B) (openPartB P17B) ≠
      (List.replicate 6 roundOps).flatten ++ (tailOps 6 23 32 16 5 0 ++
      ((List.replicate 4 roundOps).flatten ++ (tailOps2 4 22 64 12 4 1 ++
      ((List.replicate 5 roundOps).flatten ++ (List.replicate (2 ^ 8 + 5) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ sumOps 8)))))))) := by
  refine ⟨opsDB_eq, by decide +kernel, ?_⟩
  rw [opsDB_eq]
  decide +kernel

end Lvm6.Whir

namespace Lvm6.VB

open LeanVM.Protocol.Compile

/-- Control (`commitPartB`): §6.1's ops draw 46 samples then read two answers (positive); they are not the
one-point form `D(22), E(1)` (negative). -/
theorem commitPartB_ctl :
    opsOf (levsB P17B) (commitPartB P17B) =
      [.cap 24 64] ++ ([.smp] ++ ((.rd :: List.replicate 46 .smp) ++ ([.rd] ++ ([.rd] ++ [])))) ∧
    opsOf (levsB P17B) (commitPartB P17B) ≠
      [.cap 24 64] ++ ([.smp] ++ ((.rd :: List.replicate 23 .smp) ++ ([.rd] ++ []))) := by
  refine ⟨commitB_ops, ?_⟩
  rw [commitB_ops]
  decide +kernel

end Lvm6.VB

namespace Lvm6.CompactB

/-- A front of the deployed size whose coefficient window and the base's window differ (byte `12,016` is `1`). -/
def l2WitnessFront : ByteArray := ⟨(Array.replicate 16520 (0 : UInt8)).set! 12016 1⟩

/-- Control (`L2Recover.buildCtx`'s offset `coeffFrontOff`): on a front of the deployed size, the raw read at
`coeffRawOff` (the final level's first coefficient) is front bytes `coeffFrontOff .. + 16` (positive). On
`l2WitnessFront` it is not the window at the base's (398b348, one OOD sample) offset `11,968` (negative), so the
positive half would fail for that offset. `roundsSkip` (`5 + 261`) is pinned only by the probe. -/
theorem l2RecoverOff_ctl (front : ByteArray) (hf : front.size = 16520) :
    readField front L2Recover.coeffRawOff 16 =
        some (front.extract L2Recover.coeffFrontOff (L2Recover.coeffFrontOff + 16)) ∧
    readField l2WitnessFront L2Recover.coeffRawOff 16 ≠ some (l2WitnessFront.extract 11968 11984) := by
  have pos (f : ByteArray) (hf : f.size = 16520) : readField f L2Recover.coeffRawOff 16 =
      some (f.extract L2Recover.coeffFrontOff (L2Recover.coeffFrontOff + 16)) := by
    simp [readField, regions, hf, L2Recover.coeffRawOff, L2Recover.coeffFrontOff]
  refine ⟨pos front hf, ?_⟩
  rw [pos l2WitnessFront (by simp [l2WitnessFront, ByteArray.size])]
  intro he
  have := congrArg (fun x : Option ByteArray => (x.map ByteArray.data).bind (·[0]?)) he
  simp [ByteArray.data_extract, l2WitnessFront, L2Recover.coeffFrontOff] at this

end Lvm6.CompactB
