import Lvm6KMultiTwB
import PackedBundle0266
import Lvm6Inner4Rel
import Lvm6PhBTyCheck
import PackedBundle0250
import Lvm6XBOut
import Lvm6FSCert
section BroadPackedBundle0273
section ScopeLvm6XBInd
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.X
end Lvm6.XB
end ScopeLvm6XBInd
end BroadPackedBundle0273
section BroadCombinedChain
set_option autoImplicit false
namespace Lvm6.Subfield32.Snd
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open scoped ENNReal
def IsLowB (q32 : Stack) : Prop := ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low
section Chain
variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
end Chain
section ChainG
variable (i : ProgB.InstB)
end ChainG
end Lvm6.Subfield32.Snd
end BroadCombinedChain
section BroadCombinedFollow
set_option autoImplicit false
namespace Lvm6.Subfield32.Snd
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
end Lvm6.Subfield32.Snd
end BroadCombinedFollow
