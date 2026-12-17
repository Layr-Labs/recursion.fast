import LvmQLinkSound
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm
/-- **`Σ`**: the hashed bytes of the stream (the bytes `V_S`'s decision `F` reads). -/
def sigma (p : Params) (ws : List Word) : ByteArray := ⟨((wordsBytes ws).take (hashedLen p)).toArray⟩
end Lvm.QLink
