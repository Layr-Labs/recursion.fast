set_option autoImplicit false
namespace Lvm
structure Level where
  level:Nat
  fold:Nat
  kappa:Nat
  rate:Nat
  height:Nat
  cap:Nat
  path:Nat
  t:Nat
  row:Nat
  deriving Repr,DecidableEq,Inhabited
def udOk (sec R t:Nat):Bool:=decide ((2 ^ R + 1) ^ t * 2 ^ sec≤2 ^ ((R + 1) * t))
def udSearch:Nat→Nat→Nat→Nat→Nat
  | 0,_,_,t => t
  | fuel + 1,sec,R,t => if udOk sec R t then t else udSearch fuel sec R (t + 1)
def udQueries (sec R:Nat):Nat:=udSearch (4 * sec + 1) sec R 1
def mkLevels (sec:Nat):Nat→Nat→List (Nat × Nat × Nat)→List Level
  | _,_,[] => []
  | i,k,(l,R,c) :: rest =>
    let k':=k - l
    let h:=k' + R
    { level:=i,fold:=l,kappa:=k',rate:=R,height:=h,cap:=c,path:=h - c,
      t:=udQueries sec R,row:=if i=0 then 8 * 2 ^ l else 24 * 2 ^ l } ::
      mkLevels sec (i + 1) k' rest
/-! ## Constants of the protocol (`params.py`, `make`; leanVM) -/
/-- Keccak GKR depth: rounds per segment (leanVM `KECCAK_DEPTH`). -/
def gkrDepth:Nat:=12
def gkrSegments:Nat:=2
/-- `⌈log₂ gkrSegments⌉` (leanVM `KECCAK_SEGMENT_BITS`). -/
def segmentBits:Nat:=1
def tapeDepth:Nat:=24
def dLanes:Nat:=4
/-- Slots per `CH` row, as a log: 64 (leanVM `q_keccak` slot bits). -/
def slotLog:Nat:=6
def chSlotsUsed:Nat:=54
def recStreamCols:Nat:=17
def recCols:Nat:=32
def positionsPerAnswer:Nat:=8
/-- The bus's tuple width as a log (leanVM `BUS_BITS`). -/
def busBits:Nat:=4
/-- Ring-switching stages (leanVM `RING_MAP_SHIFTS`, six challenges). -/
def ringStages:Nat:=6
def kBits:Nat:=64
def lanes:Nat:=25
def laneBits:Nat:=5
def packBits:Nat:=4
/-- Coefficients of the RMFE product polynomial (leanVM `PRODUCT_BITS = 47`). -/
def productBits:Nat:=47
def localBits:Nat:=11
def eBytes:Nat:=24
def nodeBytes:Nat:=32
def sigBytes:Nat:=8 + 133 * 32 + 16 * 32
def accVars:Nat:=43
def headerBytes:Nat:=8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes + eBytes * (accVars + 1)
def offAcc:Nat:=8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes
def q0Bytes:List UInt8:=[0x6c,0x76,0x6d,0x2f,0x31,0x00,0x00]
structure Params where
  name:String
  logN:Nat
  ksLog:Nat
  bitsLog:Nat
  nuMain:Nat
  recRowsLog:Nat
  secBits:Nat
  mainLevels:List Level
  recLevels:List Level
  busDepth:Nat
  leafdecReads:Nat
  tableRounds:Nat
  tableEvals:Nat
  pubTab:Nat
  grind:Nat
  mainOod:Bool:=false
  recOod:Bool:=false
  stage:Nat:=0
  accV:Nat:=accVars
  mbLin:Bool:=false
  leafOut:Bool:=false
  deriving Repr,Inhabited
namespace Params
def nuRec (p:Params):Nat:=p.recRowsLog + 5
def mainFinalLog (p:Params):Nat:=(p.mainLevels.getLastD default).kappa
def recFinalLog (p:Params):Nat:=(p.recLevels.getLastD default).kappa
def accLog (p:Params):Nat:=accVars - p.tableRounds
end Params
def hdrFix:Nat:=8 + 8 + 32 + 32 + 32 + 8 + 32 + sigBytes
def hdrFixS:Nat:=8 + 8 + 32 + 32 + 32 + 8 + 32
def headerBytesP (p:Params):Nat :=
  if 2≤p.stage then (if p.leafOut then hdrFixS else hdrFix) + 16 * (p.accV + 1)
  else headerBytes + eBytes * (p.accV - accVars)
def seedLenP (p:Params):Nat:=32 + headerBytesP p - 8
theorem headerBytesP_ne2 {p:Params} (hS:p.stage < 2):headerBytesP p=headerBytes + eBytes * (p.accV - accVars) :=
  ite_eq_right (Nat.not_le.mpr hS)
theorem hdrFixS_le_P (p:Params):hdrFixS≤headerBytesP p:=by
  unfold headerBytesP
  split
  · split
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
  · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
theorem hdrFix_le_P (p:Params) (hl:p.leafOut=false:=by rfl):hdrFix≤headerBytesP p:=by
  unfold headerBytesP
  rw [hl,if_neg Bool.false_ne_true]
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
theorem eight_le_hdrP (p:Params):8≤headerBytesP p:=Nat.le_trans (by decide) (hdrFixS_le_P p)
theorem seedLenP_eq (p:Params):seedLenP p=32 + (headerBytesP p - 8):=by
  have:=eight_le_hdrP p
  unfold seedLenP; omega
def withT (ls:List Level) (ts:List Nat):List Level :=
  if ts=[] then ls else List.zipWith (fun L t => { L with t:=t }) ls ts
def withRow0 (ls:List Level) (occ:Nat):List Level :=
  match ls with
  | L :: rest => (if occ=0 then L else { L with row:=8 * occ }) :: rest
  | [] => []
def mkParams (name:String) (logN secBits recRowsLog nuMain:Nat)
    (mainFolds mainRates mainCaps recFolds recRates recCaps:List Nat) (ksLog bitsLog:Nat)
    (busDepth leafdecReads tableRounds tableEvals pubTab:Nat) (grind:Nat:=0)
    (mainT:List Nat:=[]) (mainOod:Bool:=false) (recT:List Nat:=[]) (recOod:Bool:=false)
    (mainOcc recOcc:Nat:=0):Params where
  name:=name
  logN:=logN
  ksLog:=ksLog
  bitsLog:=bitsLog
  nuMain:=nuMain
  recRowsLog:=recRowsLog
  secBits:=secBits
  mainLevels :=
    withRow0 (withT (mkLevels (secBits - grind) 0 nuMain (mainFolds.zip (mainRates.zip mainCaps))) mainT) mainOcc
  recLevels :=
    withRow0 (withT (mkLevels (secBits - grind) 0 (recRowsLog + 5) (recFolds.zip (recRates.zip recCaps))) recT) recOcc
  busDepth:=busDepth
  leafdecReads:=leafdecReads
  tableRounds:=tableRounds
  tableEvals:=tableEvals
  pubTab:=pubTab
  grind:=grind
  mainOod:=mainOod
  recOod:=recOod
def P20:Params :=
  mkParams "P20" 20 129 14 23 [6,4,4] [2,3,4] [8,7,7] [] [] [] 13 13
    12 1 6 633 0 14 [115,77,58] true [] false (mainOcc:=47) (recOcc:=0)
/-- **The test set** (lvm2 JB-VQP, J1 at P8: Johnson counts `33, 17, 11` at 20-bit security, `g = 4`,
smallest `η` with `ηn ≥ 1`; JB-DES's model) (lvm2 FRZ-0, `S2P8`): the tape has `2^9` rows (leanVM's minimum Keccak batch),
20-bit query security, `C_main` `2^23` with three levels (caps `2^4`, final `2^9`), and, since the
depth-24 tape overflows v1's stream, `C_rec` 32 × 2^13 (`ν = 18`, final `2^12`) and `KS` `2^14`
(FRZ-0 "P8 deviation"). The feedback values are FRZ-1's (stage S4 with EV-DIET (R5): `21, 1, 16, 2522`, `PUB` 108).
`C_main`'s root leaves carry 39 words (312 B), the lanes its tables occupy; `C_rec`'s carry 35 (280 B). -/
def P8:Params :=
  mkParams "P8" 9 20 14 23 [6,4,4] [1,2,3] [4,4,4] [] [] [] 14 12
    11 1 5 378 0 4 [33,17,11] true [] false (mainOcc:=52) (recOcc:=0)
def P20G:Params :=
  mkParams "P20G" 20 129 14 23 [6,4,4] [2,3,4] [8,7,7] [] [] [] 13 13
    12 1 6 633 0 14 (mainOcc:=47) (recOcc:=0)
def P8G:Params :=
  mkParams "P8G" 9 20 14 23 [6,4,4] [1,2,3] [4,4,4] [] [] [] 14 12
    11 1 5 378 0 4 (mainOcc:=52) (recOcc:=0)
theorem headerBytes_eq:headerBytes=5984:=by decide
theorem acc_P20_P8:accVars=43∧offAcc=4928∧P20.pubTab=0∧P8.pubTab=0:=by decide
theorem t_P20:P20.mainLevels.map Level.t=[115,77,58] ∧
    P20.recLevels=[]∧P20.recOod=false:=by decide +kernel
theorem t_P8:P8.mainLevels.map Level.t=[33,17,11] ∧
    P8.recLevels=[]∧P8.recOod=false:=by decide +kernel
def Level.shape (L:Level):List Nat:=[L.fold,L.kappa,L.rate,L.height,L.cap,L.path,L.row]
theorem levels_P20 :
    P20.mainLevels.map Level.shape =
      [[6,17,2,19,8,11,376],[4,13,3,16,7,9,384],[4,9,4,13,7,6,384]] ∧
    P20.recLevels=[]∧P20.mainFinalLog=9∧P20.nuRec=19:=by decide +kernel
theorem levels_P8 :
    P8.mainLevels.map Level.shape =
      [[6,17,1,18,4,14,416],[4,13,2,15,4,11,384],[4,9,3,12,4,8,384]] ∧
    P8.recLevels=[]∧P8.mainFinalLog=9∧P8.nuRec=19:=by decide +kernel
theorem shapes_G:P20G.mainLevels.map Level.shape=P20.mainLevels.map Level.shape ∧
    P20G.recLevels.map Level.shape=P20.recLevels.map Level.shape ∧
    P8G.mainLevels.map Level.shape=P8.mainLevels.map Level.shape ∧
    P8G.recLevels.map Level.shape=P8.recLevels.map Level.shape ∧
    [P20G.logN,P20G.ksLog,P20G.bitsLog,P20G.nuMain,P20G.recRowsLog,P20G.secBits,P20G.busDepth,
      P20G.leafdecReads,P20G.tableRounds,P20G.tableEvals,P20G.pubTab] =
    [P20.logN,P20.ksLog,P20.bitsLog,P20.nuMain,P20.recRowsLog,P20.secBits,P20.busDepth,
      P20.leafdecReads,P20.tableRounds,P20.tableEvals,P20.pubTab] ∧
    [P8G.logN,P8G.ksLog,P8G.bitsLog,P8G.nuMain,P8G.recRowsLog,P8G.secBits,P8G.busDepth,
      P8G.leafdecReads,P8G.tableRounds,P8G.tableEvals,P8G.pubTab] =
    [P8.logN,P8.ksLog,P8.bitsLog,P8.nuMain,P8.recRowsLog,P8.secBits,P8.busDepth,
      P8.leafdecReads,P8.tableRounds,P8.tableEvals,P8.pubTab]:=by
  decide +kernel
theorem grind_P20_P8:P20.grind=14∧P8.grind=4:=⟨rfl,rfl⟩
theorem t_P20G_P8G:P20G.mainLevels.map Level.t=[170,139,127] ∧
    P20G.recLevels=[]∧P20G.grind=14 ∧
    P8G.mainLevels.map Level.t=[39,24,20]∧P8G.recLevels=[]∧P8G.grind=4:=by
  decide +kernel
theorem positions_fit :
    (P20.mainLevels ++ P20.recLevels ++ P8.mainLevels ++ P8.recLevels ++ P20G.mainLevels ++
      P20G.recLevels ++ P8G.mainLevels ++ P8G.recLevels).all
      (fun L => decide (positionsPerAnswer * L.height≤192))=true:=by decide +kernel
end Lvm
