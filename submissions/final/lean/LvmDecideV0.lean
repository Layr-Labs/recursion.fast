import LvmSchedule
import LvmLayout
import LvmKS14Layout
import LvmDecideKeccak
import LvmDecideWhir
section
/-!
# The decision `F`: the interface to the M3 instance (bus, tables, links, layout, LoopIR)
`F` (`LvmDecide`) runs the protocol pieces whose shape BLUEPRINT §4 fixes and leanVM implements
(sumchecks, the two Keccak GKRs, ring switching, the bus GKR, the table sumcheck, the WHIR
openings). What the arithmetisation decides is behind this interface, `M3`, filled by the
packages that own it:
* `chBlock`, `ksBlock`: where the two Keccak tables' 64-slot blocks sit in `C_main` (BLUEPRINT
  §11 A7; WP-14's layout);
* `busFinal`: the bus leaf decomposition (WP-9): from the bus challenges, the GKR point and the
  three trees' values there, and the leaf-decomposition scalars, the check, the column claims,
  each table's form per side and the three sides' totals (leanVM `verifyBusBalance`'s pure part,
  `LeanVmVerifier.lean:1237-1305`);
* `tables`, `tableClaims`: the tables of the table sumcheck and the column claims their
  evaluations make on the commitments (WP-9: every column, fixed ones too, is an evaluation the
  prover sends, leanVM's derived columns; the committed ones become claims);
* `fixVals`, `fixSent`, `pubCheck` (A23, BLUEPRINT §12): the fixed columns `fixCols` (every fixed
  column but `PUB`'s value column) are not checked one by one: their sent evaluations are batched
  into the accumulator (`fixSent`, `κ`), whose folded claim `V` checks with one sweep of their
  closed forms (`fixVals`, `PhiC`); `PUB`'s value column is checked against the header
  (`pubCheck`);
* `chShiftTarget`, `chSc2Target`, `chLink`, `ksShiftTarget`, `ksLink`: the `CH` and `KS` links
  (WP-8, BLUEPRINT §11 A17);
* `ksOutputClaims`: the openings of `KS`'s 25 output lanes (A6, A7).
**The instance** (INT-2, frozen): `M3.real p tabs` (`LvmDecideM3Real`), WP-9's bus and tables on
the layout and links of `M3.ofParts` (`LvmDecideV0`). `V_S` is `VS p (M3.real p tabs)`
(`LvmVerifierS`). The concrete parts of `F` (Keccak GKRs, ring switching, WHIR, the `CH` boundary
claims) are not behind the interface.
-/
set_option autoImplicit false
namespace Lvm
structure Acc where
  pt:List FE
  y:FE
  deriving Inhabited
structure Pub where
  vk:List FK
  c:List FK
  b:Nat
  cL:List FK
  s:List FK
  n:Nat
  h:List FK
  sigLeaf:List FK
  accIn:Acc
  deriving Inhabited
def pubLanes:Nat:=615 + 3 * (accVars + 1)
theorem pubLanes_eq:pubLanes=747:=by decide
def FE.lanes (e:FE):List FK:=[e.c₀,e.c₁,e.c₂]
def Pub.hdrLanes (P:Pub):List FK :=
  [⟨P.b.toUInt64⟩] ++ P.vk ++ P.cL ++ P.s ++ [⟨P.n.toUInt64⟩] ++ P.h ++ P.sigLeaf ++
    (P.accIn.pt ++ [P.accIn.y]).flatMap FE.lanes
structure BusIn where
  alphas:List FE
  beta:FE
  countRoot:FE
  point:List FE
  values:List FE
  leafdec:List FE
  pub:Pub
/-- What the leaf decomposition gives (leanVM `BusResult`). -/
structure BusOut where
  ok:Bool
  claims:List (Com × BlockClaim)
  forms:List (List Form)
  totals:List FE
structure ChLinkIn where
  chal:List FE
  shift:List FE × FE
  inSlices:List FE
  ringIn:FE × List FE
  sc2:List FE × FE
  ySlices:List FE
  ringY:FE × List FE
  constLanes:List FE
  inst:List FE
  lanesOut:List FE
  pub:Pub
structure KsLinkIn where
  chal:List FE
  shift:List FE × FE
  vals:List FE
  inst:List FE
  pub:Pub
structure M3 where
  chBlock:Placement
  ksBlock:Placement
  chYSlot:Nat
  busFinal:BusIn→BusOut
  tables:Pub→List TableSpec
  tableClaims:Pub→List (List FE × List FE)→List (Com × BlockClaim)
  fixVals:Pub→List FE→List FE
  fixSent:Pub→List (List FE × List FE)→List FE
  pubCheck:Pub→List (List FE × List FE)→Bool
  chShiftTarget:List FE→FE
  chSc2Target:List FE→List FE × FE→List FE→FE
  chLink:ChLinkIn→Bool × List (Com × BlockClaim)
  ksOutputClaims:List FE→List FE→List (Com × BlockClaim)
  ksShiftTarget:List FE→FE
  ksLink:KsLinkIn→Bool × List (Com × BlockClaim)
end Lvm
end
set_option autoImplicit false
namespace Lvm
structure Layout0 where
  ch:Nat
  ks:Nat
  ksY2:Nat
  x:Nat
  freeLo:Nat
  t:Nat
  s:Nat
  deriving DecidableEq,Repr
def layoutLogs (p:Params):List Nat :=
  [p.logN + 2,p.ksLog + slotLog,p.ksLog + 4,if p.ksLog≤p.recRowsLog then p.ksLog + 1 else p.recRowsLog + 5]
abbrev tLog:Nat:=20
def layoutOff (logs:List Nat) (i:Nat):Nat :=
  let s:=logs.getD i 0
  ((List.range logs.length).filter fun j =>
    decide (s < logs.getD j 0) || (logs.getD j 0 == s && decide (j < i))).foldl
    (fun acc j => acc + 2 ^ logs.getD j 0) 0
def upperLogs (p:Params):List Nat:=tLog :: (layoutLogs p).tail
def layoutM (p:Params):Layout0 :=
  let ks:=2 ^ 22 + 2 ^ tLog
  let s:=(ks + 2 ^ (p.ksLog + slotLog) + 2 ^ p.nuRec - 1) / 2 ^ p.nuRec * 2 ^ p.nuRec
  let y2:=(s + recStreamCols * 2 ^ p.recRowsLog + 2 ^ 10 + 2 ^ p.ksLog - 1) / 2 ^ p.ksLog * 2 ^ p.ksLog
  ⟨0,ks,y2,s + ksSplit p,y2 + 11 * 2 ^ p.ksLog,2 ^ 22,s⟩
def layoutU (p:Params):Layout0 :=
  let s:=2 ^ 22 + 2 ^ tLog
  let y:=s + 2 ^ p.nuRec
  ⟨0,y,y + 14 * 2 ^ p.ksLog,s + ksSplit p,y + lanes * 2 ^ p.ksLog,2 ^ 22,s⟩
def layout0 (p:Params):Layout0:=if p.stage=3 then layoutU p else layoutM p
def sCol (p:Params) (c:Nat):Nat:=(layout0 p).s + c * 2 ^ p.recRowsLog
def xCol (p:Params) (l:Nat):Nat:=(layout0 p).x + l * 2 ^ p.recRowsLog
theorem layout0_P20:layout0 P20 =
    ⟨CMain.dOff20,CMain.ksOff20,CMain.ksY2Off20,CMain.xOff20,CMain.freeLo20,CMain.tOff20,CMain.sOff20⟩:=by
  decide +kernel
theorem layout0_P8 :
    layout0 P8 =
      ⟨CMain.dOff8,CMain.ksOff8,CMain.ksY2Off8,CMain.xOff8,CMain.freeLo8,CMain.tOff8,CMain.sOff8⟩:=by
  decide +kernel
def dBlock (p:Params):Placement:=⟨p.logN + 2,(layout0 p).ch⟩
def eqOnes (x:List FE):FE:=prodE x
def shiftEval (x y:List FE):FE :=
  let n:=x.length
  sumE ((List.range n).map fun j =>
    prodE ((List.range j).map fun t => x.getD t 0 * (1 + y.getD t 0)) *
      ((1 + x.getD j 0) * y.getD j 0) *
      prodE ((List.range (n - j - 1)).map fun u =>
        1 + x.getD (j + 1 + u) 0 + y.getD (j + 1 + u) 0))
def eqMasked (x y:List FE):FE:=eqEval x y + eqOnes x * eqOnes y
def sumClaim (nu:Nat) (parts:List (FE × Placement × List FE)) (value:FE):BlockClaim :=
  ⟨⟨nu,0⟩,fun x => sumE (parts.map fun (c,blk,z) =>
    c * blk.eqAbove x * eqEval z (x.take blk.variableCount)),value⟩
def chSplit (p:Params) (chal:List FE):List FE × List FE × List FE :=
  (chal.take p.logN,(chal.drop p.logN).take 3,chal.drop (p.logN + 3))
def omegaCH (lam zeta:List FE):Array (Array FE) :=
  let eL:=eqKernelA lam
  let eZ:=eqKernelA zeta
  eL.map fun a => eZ.map (a * ·)
def padWeight (om:Array (Array FE)) (m q:Nat):FE :=
  if q≤55 then (om.getD m #[]).getD (q + 8) 0 else (om.getD (m + 1) #[]).getD (q - 56) 0
def padConst (om:Array (Array FE)):FE :=
  sumE ((List.range 8).filterMap fun p =>
    if (0x43:Nat).testBit p then some ((om.getD 0 #[]).getD p 0) else none) +
    (om.getD 4 #[]).getD 8 0
def chShiftTarget0 (p:Params) (chal:List FE):FE :=
  let (rho,lam,zeta):=chSplit p chal
  padConst (omegaCH lam zeta) * (1 + eqOnes rho)
def chSc2Target0 (p:Params) (chal:List FE) (shift:List FE × FE) (inS:List FE):FE :=
  let (rho,_,zeta):=chSplit p chal
  shift.2 + shiftEval rho shift.1 * dot (eqKernel zeta) inS
def chLink0 (p:Params) (blk:Placement) (ySlot:Nat) (i:ChLinkIn):Bool × List (Com × BlockClaim) :=
  let (rho,lam,zeta):=chSplit p i.chal
  let om:=omegaCH lam zeta
  let rho':=i.shift.1
  let mu:=i.sc2.1
  let eMu:=eqKernel mu
  let wt (q:Nat):FE:=sumE ((List.range 4).map fun m => eMu.getD m 0 * padWeight om m q)
  let ok:=i.sc2.2 == eqMasked rho rho' * sumE ((List.range 64).map fun q => wt q * i.ySlices.getD q 0)
  let inPt:=rho' ++ lam ++ [0,0,0]
  let yPt:=rho' ++ mu ++ selectorPoint (ySlot >>> 2) (slotLog - 2)
  let ring (pt:List FE) (r:FE × List FE):BlockClaim:=⟨blk,fun x => ringWeight pt x r.2,r.1⟩
  let consts:=(List.range 17).map fun j =>
    let l:=8 + j
    BlockClaim.point blk (rho' ++ selectorPoint l slotLog)
      (FE.ofK (if l=16 then ⟨(0x80:UInt64) <<< 56⟩ else 0))
  (ok,([ring inPt i.ringIn,ring yPt i.ringY] ++ consts).map (.main,·))
def ksYPart (p:Params) (L:Layout0) (l:Nat) (pt:List FE):Placement × List FE :=
  if l < 14 then (⟨p.ksLog + slotLog,L.ks⟩,pt ++ selectorPoint (50 + l) slotLog)
  else (⟨p.ksLog,L.ksY2 + (l - 14) * 2 ^ p.ksLog⟩,pt)
def contRows (p:Params):List Nat :=
  (List.range (spongeBlocks p - 1)).map (· + 1) ++
    (List.range 31).map (ksSplit p + 399 + 1 + ·)
def contShift (p:Params) (rho rho':List FE):FE :=
  let e:=eqKernelA rho
  let e':=eqKernelA rho'
  (contRows p).foldl (fun acc i => acc + e.getD i 0 * e'.getD (i - 1) 0) 0
def ksLinkV1 (p:Params) (i:KsLinkIn):Bool × List (Com × BlockClaim) :=
  let L:=layout0 p
  let rho:=i.chal.take p.ksLog
  let om:=eqKernel (i.chal.drop p.ksLog)
  let rho':=i.shift.1
  let lo:=rho'.take p.recRowsLog
  let xr:=rho'.getD p.recRowsLog 0
  let y:=i.vals.getD 0 0
  let inv:=i.vals.getD 1 0
  let mv:=i.vals.getD 2 0
  let xv:=i.vals.getD 3 0
  let ok:=i.shift.2 == contShift p rho rho' * y + eqEval rho rho' * (inv + (1 + xr) * mv + xr * xv)
  let lanes25:=List.range 25
  let lanes17:=List.range 17
  let yC:=sumClaim p.nuMain (lanes25.map fun l =>
    let (b,z):=ksYPart p L l rho'
    (om.getD l 0,b,z)) y
  let inC:=sumClaim p.nuMain (lanes25.map fun l =>
    (om.getD l 0,(⟨p.ksLog + slotLog,L.ks⟩:Placement),rho' ++ selectorPoint l slotLog)) inv
  let mC:=sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0,(⟨p.recRowsLog,L.s + l * 2 ^ p.recRowsLog⟩:Placement),lo)) mv
  let xC:=sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0,(⟨p.recRowsLog,L.x + l * 2 ^ p.recRowsLog⟩:Placement),lo)) xv
  (ok,[(.main,yC),(.main,inC),(.main,mC),(.main,xC)])
def ksLink14 (p:Params) (i:KsLinkIn):Bool × List (Com × BlockClaim) :=
  let L:=layout0 p
  let xl:=ksXLog p
  let R:=2 ^ p.recRowsLog
  let rho:=i.chal.take p.ksLog
  let om:=eqKernel (i.chal.drop p.ksLog)
  let rho':=i.shift.1
  let xlo:=rho'.take xl
  let sel:=prodE (rho'.drop xl)
  let y:=i.vals.getD 0 0
  let inv:=i.vals.getD 1 0
  let mv:=i.vals.getD 2 0
  let xv:=i.vals.getD 3 0
  let ok:=i.shift.2 == contShift p rho rho' * y + eqEval rho rho' * (inv + mv + sel * xv)
  let lanes25:=List.range 25
  let lanes17:=List.range 17
  let yC:=sumClaim p.nuMain (lanes25.map fun l =>
    let (b,z):=ksYPart p L l rho'
    (om.getD l 0,b,z)) y
  let inC:=sumClaim p.nuMain (lanes25.map fun l =>
    (om.getD l 0,(⟨p.ksLog + slotLog,L.ks⟩:Placement),rho' ++ selectorPoint l slotLog)) inv
  let mC:=sumClaim p.nuMain (lanes17.map (fun l => (om.getD l 0,(⟨p.ksLog,L.s + l * R⟩:Placement),rho')) ++
    lanes17.map fun l => (om.getD l 0 * sel,(⟨xl,L.s + l * R + ksSplit p⟩:Placement),xlo)) mv
  let xC:=sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0,(⟨xl,L.x + l * R⟩:Placement),xlo)) xv
  (ok,[(.main,yC),(.main,inC),(.main,mC),(.main,xC)])
def ksLink0 (p:Params) (i:KsLinkIn):Bool × List (Com × BlockClaim) :=
  if p.ksLog≤p.recRowsLog then ksLink14 p i else ksLinkV1 p i
def ksOutputClaims0 (p:Params) (rk v:List FE):List (Com × BlockClaim) :=
  (List.range 25).map fun l =>
    let (b,z):=ksYPart p (layout0 p) l rk
    (.main,BlockClaim.point b z (v.getD l 0))
def chYSlotV1:Nat:=52
def M3.ofParts (p:Params) (busFinal:BusIn→BusOut) (tables:Pub→List TableSpec)
    (tableClaims:Pub→List (List FE × List FE)→List (Com × BlockClaim))
    (fixVals:Pub→List FE→List FE) (fixSent:Pub→List (List FE × List FE)→List FE)
    (pubCheck:Pub→List (List FE × List FE)→Bool):M3 :=
  let L:=layout0 p
  let ch:Placement:=dBlock p
  { chBlock:=ch
    ksBlock:=⟨p.ksLog + slotLog,L.ks⟩
    chYSlot:=Lvm.chYSlotV1
    busFinal:=busFinal
    tables:=tables
    tableClaims:=tableClaims
    fixVals:=fixVals
    fixSent:=fixSent
    pubCheck:=pubCheck
    chShiftTarget:=chShiftTarget0 p
    chSc2Target:=chSc2Target0 p
    chLink:=chLink0 p ch Lvm.chYSlotV1
    ksOutputClaims:=ksOutputClaims0 p
    ksShiftTarget:=fun _ => 0
    ksLink:=ksLink0 p }
end Lvm
