import LvmQLinkSound
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm
def sigma (p:Params) (ws:List Word):ByteArray:=⟨((wordsBytes ws).take (hashedLen p)).toArray⟩
end Lvm.QLink
