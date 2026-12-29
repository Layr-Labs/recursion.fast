import Lvm6QP18
import Lvm6Format
set_option autoImplicit false
namespace Lvm6.Q
def lvOf (sh:Lvm6.Shape) (i:ℕ):Lv :=
  let L:=sh.levels.getD i default
  ⟨L.ht,L.lv,L.leafB,L.nOpen,if i + 1 < sh.levels.length then 1 else 0⟩
def itOfs (lv:ℕ→Lv):Lvm6.Item→List It
  | .E k => [.E k]
  | .K k => [.K k]
  | .cap i => [.cap i]
  | .G g => [.G g]
  | .D k => [.D k]
  | .B => [.B]
  | .pos i g => [.G g,.D ((lv i).d - 1)]
  | .open i => [.open i]
def itsOf (sh:Lvm6.Shape):List It:=(Lvm6.sched6 sh).flatMap (itOfs (lvOf sh))
def planOf (sh:Lvm6.Shape):List PE6 :=
  ⟨.q0,7⟩ :: ⟨.fs 0 0,Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (itsOf sh)).1
theorem q06_eq:q06=Lvm6.V.q06:=rfl
end Lvm6.Q
