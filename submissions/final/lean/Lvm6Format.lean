import Lvm6LeafBlock
import Lvm6VSpec
import Lvm6Params
import LvmFieldE2
import LvmE2Grind
import LvmCompileCodec
import RecursionFast.Library.Fast
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
abbrev Bytes:Type:=List UInt8
def le64 (w:UInt64):Bytes:=(List.range 8).map (byteOf w)
def eBytes (y:E2):Bytes:=le64 (K.lane y.re) ++ le64 (K.lane y.im)
def rdU64 (p:Bytes) (o:ℕ):UInt64:=K.lane (Lvm.FS.kOfBytes (p.drop o))
def rdE (p:Bytes) (o:ℕ):E2:=⟨Lvm.FS.kOfBytes (p.drop o),Lvm.FS.kOfBytes (p.drop (o + 8))⟩
def rdD (p:Bytes) (o:ℕ):Digest:=Lvm.FS.dg (p.drop o)
def zeroD:Digest:=Vector.replicate 32 0
structure Hdr where
  b:UInt64
  n:UInt64
  h:Digest
  c':Digest
  vk:Digest
  accIn:List E2 × E2
def hdrBytes (x:Hdr):Bytes :=
  V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList ++ x.c'.toList ++ x.vk.toList ++
    x.accIn.1.flatMap eBytes ++
    eBytes x.accIn.2
def stmtOf (x:Hdr):Digest :=
  if x.b=0 then leafStmtF x.h x.n.toNat else nodeStmtF x.c' (leafStmtF x.h x.n.toNat)
def stmtOk (c:Digest) (x:Hdr):Bool:=decide (c=stmtOf x)
def chal6 (a:Digest):E2:=⟨Lvm.FS.kOfBytes a.toList,Lvm.FS.kOfBytes (a.toList.drop 8)⟩
def powLane (a:Digest):UInt64:=rdU64 a.toList 16
def powOK6 (g:ℕ) (a:Digest):Bool:=decide ((powLane a).toNat < 2 ^ (64 - g))
def posOf (ht:ℕ) (a:Digest):List ℕ :=
  let N:=(rdU64 a.toList 0).toNat + 2 ^ 64 * (rdU64 a.toList 8).toNat
  (List.range (128 / ht)).map fun j => N / 2 ^ (j * ht) % 2 ^ ht
structure Level where
  ht:ℕ
  lv:ℕ
  leafB:ℕ
  nOpen:ℕ
  fold:ℕ
  gFold:ℕ
  gOod:ℕ
  gQuery:ℕ
deriving Inhabited,DecidableEq,Repr
structure Grinds where
  rho:ℕ
  u:ℕ
  seg:ℕ
  layer:ℕ
  eqR:ℕ
  posR:ℕ
  beta:ℕ
  outR:ℕ
  inR:ℕ
  tail:ℕ
deriving Inhabited,DecidableEq,Repr
abbrev Item:Type:=V.Item
structure SubT where
  spCaller:List Item
  spLink:List Item
  typed:List Item
  bus:List Item
structure Shape where
  logN:ℕ
  κ:ℕ
  κs:ℕ
  M:ℕ
  lanes:ℕ
  phiVars:ℕ
  layers:ℕ
  prodLen:ℕ
  posRounds:ℕ
  levels:List Level
  finalLen:ℕ
  tail:ℕ
  gRing:ℕ
  J₀:ℕ
  L₀:ℕ
  gr:Grinds
  subT:SubT
  qS:ℕ
  piLen:ℕ
  spMulti:Bool:=false
  treeTape:Bool:=false
def rep (n:ℕ) (l:List Item):List Item:=(List.replicate n l).flatten
def rnd (n g:ℕ):List Item:=[.E n,.G g]
namespace Shape
variable (sh:Shape)
def lvl (i:ℕ):Level:=sh.levels.getD i default
def nu (i:ℕ):ℕ:=sh.M - ((sh.levels.take i).map (·.fold)).sum
def rowW (i:ℕ):ℕ:=if i=0 then 2 ^ (sh.lvl 0).fold else 2 * 2 ^ (sh.lvl i).fold
def lev (i:ℕ):V.Lev :=
  ⟨(sh.lvl i).ht,(sh.lvl i).lv,sh.rowW i,if i=0 then sh.lanes else sh.rowW i,(sh.lvl i).nOpen⟩
def levs:List V.Lev:=(List.range sh.levels.length).map sh.lev
def layer (κ:ℕ):List Item :=
  [.E sh.prodLen,.G sh.gr.layer] ++ rep (κ - 3) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3,.G sh.gr.beta]
def keccakCore (κ:ℕ) (top:Bool):List Item :=
  [.G sh.gr.seg,.D 5,.E 1] ++ rep sh.layers (sh.layer κ) ++ rep 6 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep (if top then 11 else 10) (rnd 2 sh.gr.inR) ++ [.E 64]
def spLayerMulti (κ:ℕ):List Item :=
  rep (κ + 3) (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3,.G sh.gr.beta]
def spongeCoreMulti (κ:ℕ):List Item :=
  [.G 4,.D 7,.E 1] ++ rep 3 (sh.spLayerMulti κ) ++ rep 8 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep 8 (rnd 2 sh.gr.inR) ++ [.E 64]
def layerTape (κ:ℕ):List Item :=
  [.E sh.prodLen,.G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3,.G sh.gr.beta]
def keccakCoreTape (κ:ℕ) (top:Bool):List Item :=
  [.G sh.gr.seg,.D 4] ++ rep sh.layers (sh.layerTape κ) ++
    rep (if top then 8 else 7) (rnd 2 sh.gr.inR) ++ [.E 64]
def spongeCore:List Item :=
  if sh.spMulti then sh.spongeCoreMulti sh.κs else sh.keccakCore sh.κs false
def commitPart:List Item:=[.cap 0,.B,.G (sh.lvl 0).gOod,.D (sh.M - 1),.E 1]
def treePart:List Item :=
  [.K 4,.G sh.gr.rho,.D (sh.logN - 1),.E 8,.G sh.gr.u,.E 21] ++
    if sh.treeTape then sh.keccakCoreTape sh.κ true else sh.keccakCore sh.κ true
def spongePart:List Item:=sh.subT.spCaller ++ sh.spongeCore ++ sh.subT.spLink
def ringPart:List Item:=[.B,.G sh.gRing,.D 32]
def levelPart (i:ℕ):List Item :=
  rep (sh.lvl i).fold [.E 4,.G (sh.lvl i).gFold,.D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold,.B,.cap (i + 1),.B,.G (sh.lvl (i + 1)).gOod,.D (sh.nu (i + 1) - 1),.E 1,
        .pos i (sh.lvl i).gQuery,.D 1,.open i]
    else
      [.E sh.finalLen,.B,.pos i (sh.lvl i).gQuery,.open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)
def openPart:List Item:=(List.range sh.levels.length).flatMap sh.levelPart
end Shape
def sched6 (sh:Shape):List Item :=
  sh.commitPart ++ sh.treePart ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart
def qSOf (sh:Shape):ℕ:=2 + V.queriesOf sh.levs (sched6 sh)
def bodyLen (sh:Shape):ℕ:=V.bytesOf sh.levs (sched6 sh)
def hdrLen (sh:Shape):ℕ:=136 + 16 * sh.phiVars
def seedLen (sh:Shape):ℕ:=32 + hdrLen sh
def piLenOf (sh:Shape):ℕ:=hdrLen sh + bodyLen sh
def fsLenOK (sh:Shape):Bool:=V.fsLenOK sh.levs (sched6 sh)
def toV (sh:Shape):V.VShape:=⟨2 ^ sh.logN,sh.phiVars,sh.levs,sched6 sh⟩
def shapeOK (sh:Shape):Bool :=
  !sh.levels.isEmpty && decide ((sh.lvl 0).fold=5∨(sh.lvl 0).fold=6) &&
    decide (sh.lanes≤2 ^ (sh.lvl 0).fold) &&
    decide ((sh.lvl 0).leafB=8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB=16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv≤lv.ht) && decide (lv.ht≤128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + sh.tail=sh.M) &&
    decide (sh.finalLen=2 ^ sh.tail + (sh.lvl (sh.levels.length - 1)).fold) &&
    V.levsOK sh.levs
def stackOK (sh:Shape):Bool :=
  decide (sh.κ=sh.logN + 1) && decide (sh.M=sh.κ + (if sh.treeTape then 4 else 6)) &&
    decide (4≤sh.κs) && decide (sh.κs≤sh.κ)
/-- The sub-schedules of `P18`, all frozen: the sponge caller and link of CB's §T freeze
(`Lvm6QKStmt.spCallerItems 13`, `linkItems 13`, copied here since that module imports this one:
13 draws and 25 scalars; 31 draws and 30 scalars), the typed phases and the mini-bus of FORMAT6
v2.3 §6.4a, §6.4b (84 draws and 176 scalars; 53 draws, 43 nonces, 194 scalars). -/
def subT18:SubT where
  spCaller:=rep 13 [.G 1] ++ [.E 25]
  spLink:=rep 18 [.G 1] ++ rep 13 (rnd 2 2) ++ [.E 4]
  typed:=rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4,.E 4] ++
    rep 19 (rnd 2 2) ++ [.E 1] ++ rep 2 [.G 1] ++ rnd 44 6
  bus:=[.G 16,.D 4,.E 2] ++ (List.range 6).flatMap fun k =>
    [.G 2] ++ rep (2 * k) (rnd 4 3) ++ [.E 4,.E 4,.E 4,.G (if k=5 then 3 else 2),.D 1]
def grinds18:Grinds:=⟨5,1,3,6,2,2,2,2,2,2⟩
def P18:Shape where
  logN:=18
  κ:=19
  κs:=13
  M:=25
  lanes:=46
  phiVars:=43
  layers:=12
  prodLen:=47
  posRounds:=11
  levels:=[⟨21,7,368,110,6,10,18,19⟩,⟨20,6,256,45,4,10,18,17⟩,
    ⟨19,5,256,28,4,10,18,18⟩,⟨18,5,256,21,4,10,18,17⟩,
    ⟨17,5,256,18,4,10,18,13⟩]
  finalLen:=12
  tail:=3
  gRing:=17
  J₀:=1024
  L₀:=111
  gr:=grinds18
  subT:=subT18
  qS:=4349
  piLen:=238152
def T15:Shape where
  logN:=18
  κ:=19
  κs:=13
  M:=17
  lanes:=46
  phiVars:=44
  layers:=12
  prodLen:=47
  posRounds:=11
  levels:=[⟨11,3,368,13,6,8,9,10⟩,⟨11,2,256,7,4,8,9,10⟩,⟨10,2,256,14,4,8,9,10⟩]
  finalLen:=12
  tail:=3
  gRing:=9
  J₀:=1024
  L₀:=111
  gr:={ grinds18 with tail:=8 }
  subT:=⟨[],[],[],[]⟩
  qS:=1116
  piLen:=72832
def hdrView (sh:Shape) (p:Bytes):Hdr :=
  ⟨rdU64 p 8,rdU64 p 16,rdD p 24,rdD p 56,rdD p 88,
    ((List.range sh.phiVars).map fun i => rdE p (120 + 16 * i),rdE p (120 + 16 * sh.phiVars))⟩
def parseHdr (sh:Shape) (π:Proof):Option (Hdr × Bytes) :=
  let p:=π.data.toList
  let x:=hdrView sh p
  if hdrLen sh≤p.length∧p.take 8=V.magic6∧(x.b=0∨x.b=1) ∧
      x.n.toNat=2 ^ sh.logN∧(x.b=0→x.c'=zeroD) then
    some (x,p.drop (hdrLen sh))
  else none
structure HdrWF (sh:Shape) (x:Hdr):Prop where
  b_le:x.b=0∨x.b=1
  n_eq:x.n.toNat=2 ^ sh.logN
  c'_zero:x.b=0→x.c'=zeroD
  pt_len:x.accIn.1.length=sh.phiVars
theorem parseHdr_wf {sh:Shape} {π:Proof} {x:Hdr} {body:Bytes}
    (h:parseHdr sh π=some (x,body)):HdrWF sh x:=by
  simp only [parseHdr] at h
  split_ifs at h with hc
  obtain ⟨_,_,hb,hn,hc'⟩:=hc
  cases h
  exact ⟨hb,hn,hc',by simp [hdrView]⟩
theorem qS_T15:qSOf T15=T15.qS:=by decide +kernel
theorem piLen_T15:piLenOf T15=T15.piLen:=by decide +kernel
theorem fsLenOK_T15:fsLenOK T15=true:=by decide +kernel
theorem shapeOK_T15:shapeOK T15=true:=by decide +kernel
def ans0:Digest:=Vector.ofFn fun i => (i.val:ℕ).toUInt8
theorem ans0_chal :
    K.lane (chal6 ans0).re=0x0706050403020100∧K.lane (chal6 ans0).im=0x0f0e0d0c0b0a0908 ∧
    powLane ans0=0x1716151413121110∧powOK6 3 ans0=true∧powOK6 4 ans0=false:=by
  decide +kernel
theorem ans0_pos:posOf 21 ans0=[131328,532504,115073,1315344,1097904,493318]:=by
  decide +kernel
theorem chalOf_limb (a:Digest) (j:Fin 3) :
    (Lvm.FS.chalOf a).limb j=Lvm.FS.kOfBytes (a.toList.drop (8 * j)):=by
  simp only [Lvm.FS.chalOf,Lvm.FS.eOfBytes,E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j
theorem e2OfE_chalOf (a:Digest):e2OfE (Lvm.FS.chalOf a)=chal6 a:=by
  ext
  · simp [e2OfE,chal6,chalOf_limb]
  · simp [e2OfE,chal6,chalOf_limb]
theorem lane2_chalOf (a:Digest):K.lane ((Lvm.FS.chalOf a).limb 2)=powLane a:=by
  simp [powLane,rdU64,chalOf_limb]
theorem powOK6_iff {g:ℕ} (hg:g≤64) (a:Digest) :
    powOK6 g a=true↔LeanVM.Protocol.Verifier.powOK g (Lvm.FS.chalOf a):=by
  rw [powOK_iff_lane2 hg,powOK6,decide_eq_true_iff,← lane2_chalOf]
  rfl
def hdrEx:Hdr:=⟨0,262144,zeroD,zeroD,zeroD,(List.replicate 44 0,0)⟩
theorem parseHdr_ex:(parseHdr T15 ⟨(hdrBytes hdrEx).toArray⟩).isSome=true:=by decide +kernel
end Lvm6
