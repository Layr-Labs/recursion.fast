import SmallCapsDescendCore
import SmallCapsRunBounds

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)

theorem initializer_room (c : Digest) (π : Proof) (L : Log) :
    bX6+L.length+L.length ≤ (initSt (mem6+mpwX*(extractorInput c π L).length)).M.size := by
  have logs := log_le_input c π L
  simp only [initSt_M,size_runPrims,Array.size_replicate,bX6,mem6,mpwX]
  omega

attribute [local irreducible] semXIR

theorem sem_four_parts (I : Array Word) (s : St) (p f d o : XIR) :
    semXIR I (.seq p (.seq f (.seq d o))) s =
      semXIR I o (semXIR I d (semXIR I f (semXIR I p s))) := by
  simp only [semXIR_seq]

theorem sem_layered_selected (I : Array Word) (S : St) (D : XIR)
    (kind : rd (semXIR I (parseIR packedBytes) S).M rIsK ≠ 0)
    (selected : rd (semXIR I checkFallbackSize (semXIR I (parseIR packedBytes) S)).M rB0 ≠ 0) :
    semXIR I (layeredIR D) S = semXIR I layeredOut
      (semXIR I D (semXIR I layeredFill (semXIR I (.ite rIsSz compactFront fallbackFront)
        (semXIR I checkFallbackSize (semXIR I (parseIR packedBytes) S))))) := by
  rw [layered_run_split,if_neg kind,if_neg selected]
  exact sem_four_parts I _ (.ite rIsSz compactFront fallbackFront) layeredFill D layeredOut

end Multiproof.SmallCaps
