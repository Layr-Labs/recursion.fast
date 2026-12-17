import Lvm6VGuard6
open Lvm6.V Lvm.Loop.Ty
def main : IO Unit := do
  let B := base6
  IO.println s!"1. okBX: {Lvm6.Gsp.okBX B.Ti.lay B.Ti.Q}"
  IO.println s!"2. regsOkBH: {Lvm6.Gsp.regsOkBH B.Ti}"
  IO.println s!"3. phiChkG: {phiChkG B.Ti.Q B.Ti.lay B.P}"
  IO.println s!"4. tyLayOkRB: {tyLayOkRB B.Ti B.bs B.bg}"
  IO.println s!"5. oneB: {oneB B.Ti}"
  IO.println s!"6. mapsFitRB: {mapsFitRB B.Ti Lvm.Loop.Ty.L6}"
  IO.println s!"7. nodeLayB3C: {Lvm6.Node.Dep.nodeLayB3C Lvm6.Node.LayQ.layR6 Lvm6.Node.LayQ.pS0 B.Ti}"
  IO.println s!"8. grdBX: {Lvm6.Gsp.grdBX B.Ti (Lvm6.Node.Dep.cellPar6 B.bs B.bg)}"
  IO.println s!"9. ksAliasBH: {Lvm6.Gsp.ksAliasBH B.Ti}"
  IO.println s!"10. asmB6H: {Lvm6.Gsp.asmB6H B.Ti}"
  IO.println s!"ALL guard6: {guard6}"
