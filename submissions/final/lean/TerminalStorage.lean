import SparsePack001
import PackedBundle0266
import Lvm6VTwBReg

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm.QLink Lvm.Replay
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary.Ty2 Lvm6.PhB
set_option autoImplicit false

namespace Placement
/-- Virtual y offsets after packing the non-committed inputs by lane width.
    The public inputs are supplied by the BEEP header. -/
def trY := 2^20
def sigY := trY + 65536
def pubY := sigY + 2048
def xsY := pubY + 1024
def ysY := xsY + 17*512
def mdY := ysY + 4*512
def oneY := mdY + 4

def regions : List Lvm.Typed.YReg :=
  [⟨0,20,.com⟩, ⟨trY,16,.sflat⟩, ⟨sigY,11,.sigma⟩, ⟨pubY,10,.pub⟩] ++
    (List.range 21).map (fun i => ⟨xsY + 512*i,9,.ks⟩) ++
    (List.range 4).map (fun i => ⟨mdY+i,0,.ks⟩) ++ [⟨oneY,0,.one⟩]

open Lvm6.Node.Dep in
def inputs : List Lvm.Typed.DReg :=
  [⟨.K, sbC, 65536, [trY], 1, []⟩,
   ⟨.K, pbC, 1024, [pubY], 1, []⟩,
   ⟨.K, sgC, 2048, [sigY], 1, []⟩,
   ⟨.K, xsC, 17*512, [xsY], 17, (List.range 17).map (fun i => xsY+512*i)⟩,
   ⟨.K, ysC, 4*512, [ysY], 4, (List.range 4).map (fun i => ysY+512*i)⟩,
   ⟨.K, mdC, 4, [mdY], 4, (List.range 4).map (fun i => mdY+i)⟩]

def aligned (lay : Lvm.Typed.Lay) : Bool :=
  lay.yregs == regions && lay.one == oneY && lay.inp.take 6 == inputs

/-- The selected 449 active rows start at position 60 of each lane.
    The unused entries in the windows do not alias neighbouring rows. -/
def window (z : Nat) (f : Nat → Nat → K) : K :=
  if 60 ≤ z % 512 ∧ z % 512 < 509 then f (z % 512 - 60) (z / 512) else 0

def view (q : Stack) (pub : Nat → K) (y : Nat) : K :=
  if y < trY then committed q y
  else if y < sigY then stream q (y-trY)
  else if y < pubY then signature q (y-sigY)
  else if y < xsY then pub (y-pubY)
  else if y < ysY then window (y-xsY) fun r l => msg q (2052+r) l
  else if y < mdY then window (y-ysY) fun r l => unpackStack32 q (yAddr (2052+r) l)
  else if y < oneY then unpackStack32 q (yAddr 2051 (y-mdY))
  else if y = oneY then 1 else 0

end Placement

open Placement
def words (q : Stack) (pub : Nat → K) (y : Nat) : FK := FK.ofBF64 (Placement.view q pub y)

/-- The 105-word public BEEP header, followed by zeroes in the 1024-word
    virtual public region. The final 90 words carry the outgoing accumulator. -/
def publicWords (x : Lvm6.Hdr) (i : Nat) : K :=
  if i = 0 then (w64 0x030000366D766C53).toBF64
  else if i = 1 then 1
  else if i = 2 then (w64 (2^17)).toBF64
  else if i < 7 then (digWordK x.h (i-3)).toBF64
  else if i < 11 then (digWordK x.c' (i-7)).toBF64
  else if i < 15 then (digWordK x.vk (i-11)).toBF64
  else ((accWordsOf44 x.accIn).getD (i-15) 0).toBF64

end Packed674.Unified.Terminal
