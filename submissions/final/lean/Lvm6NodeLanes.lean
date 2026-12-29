import Lvm6QKStmt
import Lvm6QFormat
import Lvm6QLinkBridge
import Lvm6P17Memo
set_option autoImplicit false
namespace Lvm6.Node
open Lvm6.Q (planOf eLane6 bOff6 lens6 PE6)
open Lvm.QLink (slenS)
open Lvm6.QK (layEnd capL)
def openStrideV (l:V.Lev):ℕ:=l.lb / 8 + 5 + 13 * l.path
def finOff17:ℕ:=27 * 4 + 2 * P17.finalLen + 9 + 10 + 9 * 4
def laneWalk (L:List V.Lev):List V.Item→List ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | [],_,_,_,_,_ => true
  | it :: its,lens,a,off,pend,aL =>
    (a == off / 8 + 5 + pend) &&
      match it with
      | .E k => laneWalk L its lens (layEnd [it] a) off (pend + 2 * k) aL
      | .K k => laneWalk L its lens (layEnd [it] a) off (pend + k) aL
      | .cap i => laneWalk L its lens (layEnd [it] a) off (pend + capL i) aL
      | .open i =>
        let n:=V.queriesI L (.open i)
        let off':=off + slenS (lens.take n)
        let lv:=L.getD i default
        (off' / 8 + 5 == a + lv.t * openStrideV lv) && (i + 1 != L.length || a == aL + finOff17) &&
          laneWalk L its (lens.drop n) (off' / 8 + 5) off' 0 (off' / 8 + 5)
      | _ =>
        let n:=V.queriesI L it
        laneWalk L its (lens.drop n) (layEnd [it] a) (off + slenS (lens.take n)) 0 aL
def lens2:List ℕ:=(lens6 (planOf P17)).drop 2
def off2:ℕ:=bOff6 (planOf P17) 2
def laneChk:Bool :=
  laneWalk P17.levs (sched6 P17) lens2 (off2 / 8 + 5) off2 0 (off2 / 8 + 5) &&
    (V.queriesOf P17.levs (sched6 P17) == lens2.length)
theorem laneChk_P17:laneChk=true:=by
  unfold laneChk lens2 off2
  rw [Lvm6.planOf_P17_eq,Lvm6.sched6_P17_eq]
  decide +kernel
end Lvm6.Node
