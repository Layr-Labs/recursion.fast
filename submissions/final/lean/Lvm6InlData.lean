import Lvm6DataInl0
import Lvm6DataInl1
import Lvm6LayP

-- Lvm6DataInl.lean
section
namespace Lvm6.Data
def inlHex:String:=String.join [inlHex0,inlHex1]
end Lvm6.Data
end

-- Lvm6InlData.lean
section
-- New for v4c R2 round 1 (2026-12-17): the inline set decoded at start-up from its packed string (the exporter's
-- `tools/inlpack.py` codec, LEB128 as `LayP`).


set_option autoImplicit false
namespace Lvm6.LayData
def unzz (u:ℕ):ℤ:=if u % 2=0 then ((u / 2:ℕ):ℤ) else -(((u + 1) / 2:ℕ):ℤ)
def rInl (bs:ByteArray):R (List (ℕ × ℕ × Bool)):=do
  let n ← rNat bs
  let mut out:Array (ℕ × ℕ × Bool):=Array.mkEmpty n
  let mut px:ℤ:=0
  let mut pw:ℤ:=0
  for _ in [0:n] do
    let dx ← rNat bs
    let u ← rNat bs
    px:=px + unzz dx
    pw:=pw + unzz (u / 2)
    if px < 0∨pw < 0 then throw "negative"
    out:=out.push (px.toNat,pw.toNat,u % 2 == 1)
  let i ← get
  if i != bs.size then throw "trailing"
  return out.toList
def inlOfHex (s:String):Option (List (ℕ × ℕ × Bool)) :=
  match ofHexStr s with
  | some bs => match (rInl bs).run' 0 with
    | .ok l => some l
    | .error _ => none
  | none => none
def inlOfHexD (s:String):List (ℕ × ℕ × Bool):=(inlOfHex s).getD [(0,0,false),(0,0,false)]
theorem inlOfHexD_none {s:String} (h:inlOfHex s=none):inlOfHexD s=[(0,0,false),(0,0,false)]:=by
  unfold inlOfHexD
  rw [h]
  rfl
def inl6:List (ℕ × ℕ × Bool):=inlOfHexD Lvm6.Data.inlHex
end Lvm6.LayData
end
