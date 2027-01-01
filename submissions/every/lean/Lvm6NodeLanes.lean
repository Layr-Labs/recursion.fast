-- New for lvm6 (WP NODE, Stage 2D EV-HPQ2 + FROB6): the circuit's lane geometry against
-- the stream geometry of `Lvm6.Plan2.plan2S` (`3,481` entries, `levsPQ2`), item by item, by the kernel.
import Lvm6QKStmt
import Lvm6QFormat
import Lvm6QLinkBridge
import Lvm6P17Memo
import Lvm6Plan2Memo

set_option autoImplicit false

namespace Lvm6.Node

open Lvm6.Q (planOf eLane6 bOff6 lens6 PE6)
open Lvm.QLink (slenS)
open Lvm6.QK (layEnd capL)

/-- **CC's `openStride`** on V's level: leaf (`lb/8 + 5`) + `path` node entries of 13 lanes each. -/
def openStrideV (l : V.Lev) : ℕ := l.lb / 8 + 5 + 13 * l.path

/-- **EV-HPQ2 L2 cursor offset**: `13*(4+10) + 64 + 10 + 30 + 10 + 95*9 + 256 + 9 + 10 + 2*9 = 1444` (`pq2OpenAt`). -/
def finOff17 : ℕ := 1444

/-- Lane advance of one item under `levsPQ2` (`pos 2` has `draws - 1 = 2`, vs `P17`'s `4`). -/
def layStepEV (L : List V.Lev) (it : V.Item) (a : ℕ) : ℕ :=
  match it with
  | .pos i _ => a + 10 + 9 * ((L.getD i default).draws - 1)
  | _ => layEnd [it] a

/-- **The lane walk** at `levsPQ2`. -/
def laneWalk (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _ => true
  | it :: its, lens, a, off, pend, aL =>
    (a == off / 8 + 5 + pend) &&
      match it with
      | .E k => laneWalk L its lens (layStepEV L it a) off (pend + 2 * k) aL
      | .K k => laneWalk L its lens (layStepEV L it a) off (pend + k) aL
      | .cap i => laneWalk L its lens (layStepEV L it a) off (pend + capL i) aL
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + slenS (lens.take n)
        let lv := L.getD i default
        (off' / 8 + 5 == a + lv.t * openStrideV lv) && (i + 1 != L.length || a == aL + finOff17) &&
          laneWalk L its (lens.drop n) (off' / 8 + 5) off' 0 (off' / 8 + 5)
      | _ =>
        let n := V.queriesI L it
        laneWalk L its (lens.drop n) (layStepEV L it a) (off + slenS (lens.take n)) 0 aL

/-- The plan's lengths from entry 2, and entry 2's stream offset. -/
def lens2 : List ℕ := (lens6 Lvm6.Plan2.plan2S).drop 2

def off2 : ℕ := bOff6 Lvm6.Plan2.plan2S 2

/-- **The check**: the walk accepts `its2S` (`stage2PQ2`) from entry 2's buffer, and every entry is used. -/
def laneChk : Bool :=
  laneWalk Lvm6.PQ2Params17.levsPQ2 Lvm6.Plan2.its2S lens2 (off2 / 8 + 5) off2 0 (off2 / 8 + 5) &&
    (V.queriesOf Lvm6.PQ2Params17.levsPQ2 Lvm6.Plan2.its2S == lens2.length)

/-- **The circuit's lanes are the schedule's** at `EV-HPQ2 + FROB6` (kernel). -/
theorem laneChk_P17 : laneChk = true := by
  decide +kernel

end Lvm6.Node
