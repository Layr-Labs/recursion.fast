import LvmDriver
import LvmDecide
import LvmDecideM3Real
import LvmLoopMleFast
set_option autoImplicit false
namespace Lvm
open RecursionFast
def VS (p:Params) (m:M3) (vk c:Digest) (π:Proof):OProg Bool :=
  if parseOk p vk c π then drive p π (decideF p m vk c) else .ret false
def VSL (p:Params) (tabs:Pub→List M3.Tab) (vk c:Digest) (π:Proof):OProg Bool :=
  VS p (M3.real p tabs) vk c π
end Lvm
