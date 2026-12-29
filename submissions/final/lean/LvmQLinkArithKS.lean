import LvmQLinkArith
import LvmQLinkArithRead
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
@[simp] theorem val_loc (xv:Src→FE) (V:List FE) (k:Nat):(Src.loc k).val xv V=V.getD k 0:=rfl
def mulChainIns (zero:Src):Nat→Src→List Src→List Ins
  | _,_,[] => []
  | n,s,c :: cs => mulI s c zero :: mulChainIns zero (n + 1) (.loc n) cs
def shiftRecE (n:Nat):List Src→List Src→Src→Src
  | _ :: x,_ :: _,_ => .loc (n + 8 * x.length + 1)
  | _,_,E0 => E0
def shiftRecS (n:Nat):List Src→List Src→Src→Src
  | _ :: x,_ :: _,_ => .loc (n + 8 * x.length + 7)
  | _,_,S0 => S0
def preLevel (zero:Src) (m:Nat) (h:Bool) (x0 y0 P E Pt:Src):List Ins :=
  [linI 0 1 y0 y0,linI 0 1 x0 x0,
    mulI (.loc m) x0 zero,mulI y0 (.loc (m + 1)) zero,mulI (.loc m) (.loc (m + 1)) zero,mulI y0 x0 zero,
    addI E (if h then Pt else zero),
    mulI (.loc (m + 3)) P zero,mulI (.loc (m + 2)) (.loc (m + 6)) (.loc (m + 7)),
    mulI (.loc (m + 5)) E zero,mulI (.loc (m + 4)) (.loc (m + 6)) (.loc (m + 9)),
    mulI (if h then .loc (m + 5) else .loc (m + 4)) Pt zero]
def preRecOut (n:Nat):List Src→List Src→Src × Src × Src→Src × Src × Src
  | _ :: x,_ :: _,_ => (.loc (n + 12 * x.length + 8),.loc (n + 12 * x.length + 10),.loc (n + 12 * x.length + 11))
  | _,_,base => base
def preRecIns (zero:Src) (n:Nat):List Src→List Src→Nat→Src × Src × Src→List Ins
  | x0 :: x,y0 :: y,H,base => preRecIns zero n x y (H / 2) base ++
      preLevel zero (n + 12 * x.length) (H % 2=1) x0 y0 (preRecOut n x y base).1 (preRecOut n x y base).2.1
        (preRecOut n x y base).2.2
  | _,_,_,_ => []
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build
def cellSrc (c:Cell):Src := .ext c.addr
def loadsAt (q s N:Nat):List Ins:=(List.range N).map fun i => loadI (q + s * i) []
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build
def rho'C (sh:LoopOut) (n:Nat):List Cell:=(List.range n).map fun i => sh.cell 2 i
end Lvm.Q1
end
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build
def preP (a n:Nat):Src := .loc (a + 12 * (n - 1) + 8)
def ksGlueE (n QR QV H1 H2 H3:Nat) (rho':List Cell) (xr f gate:Cell):List Ins :=
  let z:Src := .loc (n + 4)
  let base:Src × Src × Src:=(z,z,.loc (n + 5))
  let rS:List Src:=(List.range n).map Src.loc
  let r'S:List Src:=rho'.map cellSrc
  let g:=39 * n + 8
  loadsAt QR 9 n ++ (loadsAt QV 3 4 ++ ([linI 1 0 (.loc 0) (.loc 0),linI 1 1 (.loc 0) (.loc 0)] ++
    (preRecIns z (n + 6) rS r'S H1 base ++ (preRecIns z (13 * n + 6) rS r'S H2 base ++
    (preRecIns z (25 * n + 6) rS r'S H3 base ++
    ([addI (preP (n + 6) n) (preP (13 * n + 6) n),addI (.loc (37 * n + 6)) (preP (25 * n + 6) n)] ++
    (((List.range n).map fun i => linI 1 1 (.loc i) (r'S.getD i default)) ++
    (mulChainIns z (38 * n + 8) (.loc (n + 5)) ((List.range n).map fun i => .loc (37 * n + 8 + i)) ++
    [linI 0 1 (cellSrc xr) (cellSrc xr),mulI (.loc g) (.loc (n + 2)) (.loc (n + 1)),
      mulI (cellSrc xr) (.loc (n + 3)) (.loc (g + 1)),mulI (.loc (39 * n + 7)) (.loc (g + 2)) z,
      mulI (.loc (37 * n + 7)) (.loc n) (.loc (g + 3)),addI (cellSrc f) (.loc (g + 4)),
      ⟨.assert0,.K,[.loc (g + 5),cellSrc gate]⟩]))))))))
def ksGlueE14 (n QR QV H1 H2 H3:Nat) (rho' sel:List Cell) (f gate:Cell):List Ins :=
  let z:Src := .loc (n + 4)
  let base:Src × Src × Src:=(z,z,.loc (n + 5))
  let rS:List Src:=(List.range n).map Src.loc
  let r'S:List Src:=rho'.map cellSrc
  let sS:List Src:=sel.map cellSrc
  let g:=39 * n + 8 + sel.length
  loadsAt QR 9 n ++ (loadsAt QV 3 4 ++ ([linI 1 0 (.loc 0) (.loc 0),linI 1 1 (.loc 0) (.loc 0)] ++
    (preRecIns z (n + 6) rS r'S H1 base ++ (preRecIns z (13 * n + 6) rS r'S H2 base ++
    (preRecIns z (25 * n + 6) rS r'S H3 base ++
    ([addI (preP (n + 6) n) (preP (13 * n + 6) n),addI (.loc (37 * n + 6)) (preP (25 * n + 6) n)] ++
    (((List.range n).map fun i => linI 1 1 (.loc i) (r'S.getD i default)) ++
    (mulChainIns z (38 * n + 8) (.loc (n + 5)) ((List.range n).map fun i => .loc (37 * n + 8 + i)) ++
    (mulChainIns z (39 * n + 8) (.loc (n + 5)) sS ++
    [addI (.loc (n + 1)) (.loc (n + 2)),mulI (sumSrc (39 * n + 8) (.loc (n + 5)) sS) (.loc (n + 3)) (.loc g),
      mulI (.loc (39 * n + 7)) (.loc (g + 1)) z,mulI (.loc (37 * n + 7)) (.loc n) (.loc (g + 2)),
      addI (cellSrc f) (.loc (g + 3)),⟨.assert0,.K,[.loc (g + 4),cellSrc gate]⟩])))))))))
def ksQ1 (n Q:Nat):Nat:=Q + 9 * (n + laneBits)
def ksQV (n Q:Nat):Nat:=ksQ1 n Q + 15 * n
def ksSelC (p:Params) (sh:LoopOut):List Cell:=(rho'C sh p.ksLog).drop (ksXLog p)
def ksBlockE (p:Params) (Q:Nat) (sh:LoopOut) (gate:Cell):List Ins :=
  if p.ksLog≤p.recRowsLog then
    ksGlueE14 p.ksLog Q (ksQV p.ksLog Q) (spongeBlocks p - 1) (ksSplit p + 399 + 31) (ksSplit p + 399)
      (rho'C sh p.ksLog) (ksSelC p sh) (sh.cell 5 (p.ksLog - 1)) gate
  else
    ksGlueE p.ksLog Q (ksQV p.ksLog Q) (spongeBlocks p - 1) (ksSplit p + 399 + 31) (ksSplit p + 399)
      (rho'C sh p.ksLog) (sh.cell 2 p.recRowsLog) (sh.cell 5 (p.ksLog - 1)) gate
def ksLinkGadget (p:Params) (D Q:Nat) (gate:Cell):BM Unit:=do
  let oD ← loop [] (tplOf [linI 1 0 (.ext ⟨.K,Q,[]⟩) (.ext ⟨.K,Q,[]⟩)])
  let sh ← scGadget D 2 (ksQ1 p.ksLog Q) .plain (oD.cell 0 0)
  let _ ← loop [] (tplOf (ksBlockE p Q sh gate))
  pure ()
end Lvm.Q1
