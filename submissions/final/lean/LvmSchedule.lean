section BroadPackedBundle0006
section ScopeLvmParams
set_option autoImplicit false
namespace Lvm
structure Level where
  level : Nat
  fold : Nat
  kappa : Nat
  rate : Nat
  height : Nat
  cap : Nat
  path : Nat
  t : Nat
  row : Nat
  deriving Repr, DecidableEq, Inhabited
def gkrDepth : Nat := 12
def segmentBits : Nat := 1
def tapeDepth : Nat := 24
def slotLog : Nat := 6
def busBits : Nat := 4
def ringStages : Nat := 6
def kBits : Nat := 64
def lanes : Nat := 25
def laneBits : Nat := 5
def packBits : Nat := 4
def productBits : Nat := 47
def localBits : Nat := 11
def accVars : Nat := 43
structure Params where
  name : String
  logN : Nat
  ksLog : Nat
  bitsLog : Nat
  nuMain : Nat
  recRowsLog : Nat
  secBits : Nat
  mainLevels : List Level
  recLevels : List Level
  busDepth : Nat
  leafdecReads : Nat
  tableRounds : Nat
  tableEvals : Nat
  pubTab : Nat
  grind : Nat
  mainOod : Bool := false
  recOod : Bool := false
  stage : Nat := 0
  accV : Nat := accVars
  mbLin : Bool := false
  leafOut : Bool := false
  deriving Repr, Inhabited
namespace Params
def mainFinalLog (p : Params) : Nat := (p.mainLevels.getLastD default).kappa
end Params
end Lvm
end ScopeLvmParams
section ScopeLvmFieldK
namespace Lvm
structure FK where
  val : UInt64
  deriving DecidableEq, Inhabited, Hashable
namespace FK
instance : BEq FK := ⟨fun a b => a.val == b.val⟩
instance : LawfulBEq FK where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg FK.mk (eq_of_beq (α := UInt64) h)
  rfl {a} := beq_self_eq_true (α := UInt64) a.val
instance : Repr FK := ⟨fun a _ => repr a.val⟩
instance : Zero FK := ⟨⟨0⟩⟩
instance : One FK := ⟨⟨1⟩⟩
@[inline] def add (a b : FK) : FK := ⟨a.val ^^^ b.val⟩
instance : Add FK := ⟨add⟩
instance : Sub FK := ⟨add⟩
instance : Neg FK := ⟨fun a => a⟩
@[inline] def reduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)
@[inline] def clmul32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x11111111
  let x1 := x &&& 0x22222222
  let x2 := x &&& 0x44444444
  let x3 := x &&& 0x88888888
  let y0 := y &&& 0x11111111
  let y1 := y &&& 0x22222222
  let y2 := y &&& 0x44444444
  let y3 := y &&& 0x88888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)
structure U128 where
  lo : UInt64
  hi : UInt64
@[inline] def clmul64 (a b : UInt64) : U128 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p0 := clmul32 a0 b0
  let p2 := clmul32 a1 b1
  let pm := clmul32 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ p0 ^^^ p2
  ⟨p0 ^^^ (pm <<< 32), p2 ^^^ (pm >>> 32)⟩
def mul (a b : FK) : FK :=
  let p := clmul64 a.val b.val
  ⟨reduce p.lo p.hi⟩
instance : Mul FK := ⟨mul⟩
@[inline] def spread (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555
@[inline] def sq (a : FK) : FK := ⟨reduce (spread a.val) (spread (a.val >>> 32))⟩
def frob : Nat → FK → FK
  | 0, a => a
  | k + 1, a => frob k (sq a)
def inv (a : FK) : FK :=
  if a.val = 0 then 0 else
    let u1 := a
    let u2 := frob 1 u1 * u1
    let u3 := frob 1 u2 * u1
    let u6 := frob 3 u3 * u3
    let u7 := frob 1 u6 * u1
    let u14 := frob 7 u7 * u7
    let u15 := frob 1 u14 * u1
    let u30 := frob 15 u15 * u15
    let u31 := frob 1 u30 * u1
    let u62 := frob 31 u31 * u31
    let u63 := frob 1 u62 * u1
    sq u63
instance : Inv FK := ⟨inv⟩
def powGo : Nat → FK → Nat → FK → FK
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)
instance : Pow FK Nat := ⟨fun a n => powGo n a n 1⟩
def x : FK := ⟨2⟩
def toBytes (a : FK) : Vector UInt8 8 :=
  #v[a.val.toUInt8, (a.val >>> 8).toUInt8, (a.val >>> 16).toUInt8, (a.val >>> 24).toUInt8,
    (a.val >>> 32).toUInt8, (a.val >>> 40).toUInt8, (a.val >>> 48).toUInt8,
    (a.val >>> 56).toUInt8]
def ofBytes (v : Vector UInt8 8) : FK :=
  ⟨v[0].toUInt64 + (v[1].toUInt64 <<< 8) + (v[2].toUInt64 <<< 16) + (v[3].toUInt64 <<< 24) +
    (v[4].toUInt64 <<< 32) + (v[5].toUInt64 <<< 40) + (v[6].toUInt64 <<< 48) +
    (v[7].toUInt64 <<< 56)⟩
end FK
end Lvm
end ScopeLvmFieldK
end BroadPackedBundle0006
section BroadLvmSchedule
set_option autoImplicit false
namespace Lvm
inductive Com where
  | main
  | crec
  deriving DecidableEq, Repr, Inhabited
structure Ref where
  com : Com
  lv : Nat
  deriving DecidableEq, Repr, Inhabited
inductive Item where
  | read (m : Nat)
  | cap (c : Nat) (r : Ref)
  | sample
  | positions (r : Ref)
  | opening (r : Ref)
  | readW (m w : Nat)
  deriving DecidableEq, Repr, Inhabited
inductive Phase where
  | commit | bus | tables | tape | wire | ks | ksLink | openRec | openMain
  deriving DecidableEq, Repr, Inhabited
def Params.levels (p : Params) : Com → List Level
  | .main => p.mainLevels
  | .crec => p.recLevels
def Params.level (p : Params) (r : Ref) : Level := (p.levels r.com).getD r.lv default
def rd (m : Nat) : List Item := if m = 0 then [] else [.read m]
def smp (n : Nat) : List Item := List.replicate n .sample
def sumcheckI (rounds d : Nat) : List Item := (List.replicate rounds (rd d ++ [.sample])).flatten
def keccakLayerI (point : Nat) : List Item :=
  List.flatten [rd productBits, smp 1, sumcheckI point 2, sumcheckI localBits 3, rd 3, smp 1]
def keccakI (logSteps : Nat) : List Item :=
  List.flatten [smp (segmentBits + laneBits), rd 1,
    (List.replicate gkrDepth (keccakLayerI (logSteps - packBits + segmentBits))).flatten,
    sumcheckI slotLog 2, rd 1, sumcheckI packBits 2, sumcheckI slotLog 2, rd kBits]
def tapeLayersI (logSteps : Nat) : List Item :=
  smp laneBits ++ (List.replicate tapeDepth (keccakLayerI (logSteps - packBits))).flatten
def gpLayersI : (fuel layer point : Nat) → List Item
  | 0, _, _ => []
  | fuel + 1, layer, point =>
    if layer = 0 then [] else
      let step := if layer % 2 = 1 then 1 else 2
      List.flatten [smp 1, (List.replicate point (rd (2 ^ step) ++ smp 1)).flatten,
        rd (3 * 2 ^ step), smp step] ++ gpLayersI fuel (layer - step) (point + step)
def gpI (depth : Nat) : List Item := rd 2 ++ gpLayersI depth depth 0
def tailI : Nat → List Item
  | 0 => []
  | 1 => [.sample]
  | n + 2 => .sample :: .read 2 :: tailI (n + 1)
def grindI (g : Nat) : List Item := if g = 0 then [] else [.sample, .read 1, .sample]
def levelI (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩]),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]
def whirLevelsI (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelI com finalLog g L none
  | L :: N :: rest => levelI com finalLog g L (some N) ++ whirLevelsI com finalLog g (N :: rest)
def levelIJ (com : Com) (finalLog g : Nat) (L : Level) (next : Option Level) : List Item :=
  List.flatten [(List.replicate L.fold (smp 1 ++ rd 2)).flatten,
    (match next with
      | none => rd (2 ^ finalLog)
      | some N => [.cap N.cap ⟨com, L.level + 1⟩] ++ smp L.kappa ++ rd 1 ++ rd 2),
    grindI g,
    [.positions ⟨com, L.level⟩], smp 1, [.opening ⟨com, L.level⟩], rd 2,
    (match next with
      | none => tailI finalLog
      | some _ => [])]
def whirLevelsIJ (com : Com) (finalLog g : Nat) : List Level → List Item
  | [] => []
  | [L] => levelIJ com finalLog g L none
  | L :: N :: rest => levelIJ com finalLog g L (some N) ++ whirLevelsIJ com finalLog g (N :: rest)
def whirIJ (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsIJ com finalLog g levels
def whirI (com : Com) (levels : List Level) (finalLog g : Nat) : List Item :=
  rd 2 ++ whirLevelsI com finalLog g levels
def e2Bytes : Nat := 16
def nonceBytes : Nat := 8
def rdE2 (m : Nat) : List Item := if m = 0 then [] else [.readW m e2Bytes]
def gsmp : List Item := [.readW 1 nonceBytes, .sample]
def gsmpN (n : Nat) : List Item := (List.replicate n gsmp).flatten
def sepI : List Item := [.sample]
def sumcheckE2I (rounds d : Nat) : List Item := (List.replicate rounds (rdE2 d ++ gsmp)).flatten
def keccakLayerE2I (point : Nat) : List Item :=
  List.flatten [rdE2 productBits, sepI, gsmp, sumcheckE2I point 2, sumcheckE2I localBits 3, rdE2 3, gsmp]
def tapeLayersE2I (logSteps : Nat) : List Item :=
  gsmpN laneBits ++ (List.replicate tapeDepth (keccakLayerE2I (logSteps - packBits))).flatten
def keccakE2I (logSteps : Nat) : List Item :=
  List.flatten [gsmpN (segmentBits + laneBits), rdE2 1,
    (List.replicate gkrDepth (keccakLayerE2I (logSteps - packBits + segmentBits))).flatten,
    sumcheckE2I slotLog 2, rdE2 1, sumcheckE2I packBits 2, sumcheckE2I slotLog 2, rdE2 kBits]
def rowSwitchStages : Nat := 7
def phasesS2GF (p : Params) : List (Phase × List Item) :=
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩] ++ smp p.nuMain ++ rd 1),
   (.bus, List.flatten [smp 20, smp 1, sumcheckI 20 2, rd 6, smp 1, sumcheckI 21 2, rd 8, rd 4,
     sumcheckI 19 2, rd 1, smp 3, rd (p.accV + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth,
     rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [sepI, gsmpN p.logN, rdE2 lanes, tapeLayersE2I p.logN]),
   (.wire, List.flatten [sumcheckE2I p.logN 2, rdE2 1, sumcheckE2I 2 2, rdE2 kBits, smp rowSwitchStages]),
   (.ks, List.flatten [gsmpN p.ksLog, rdE2 lanes, keccakE2I p.ksLog, smp rowSwitchStages]),
   (.ksLink, List.flatten [gsmpN (p.ksLog + laneBits), sumcheckE2I p.ksLog 2, rdE2 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]
def busT (p : Params) : List Item :=
  List.flatten [sepI, gsmpN 20, gsmp, sumcheckE2I 20 2, rdE2 9, gsmp, sumcheckE2I 21 2, rdE2 12, rdE2 4,
    sumcheckE2I 19 2, rdE2 1, gsmpN 4, rdE2 (p.accV + 1), gsmp, rdE2 1,
    smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]
def phasesS2GT (p : Params) : List (Phase × List Item) := (phasesS2GF p).set 1 (.bus, busT p)
def tapeU (p : Params) : List Item :=
  List.flatten [sepI, gsmpN p.logN, rdE2 (2 * lanes), gsmp, tapeLayersE2I (p.logN + 1)]
def slotRedI (rounds : Nat) : List Item := List.flatten [sumcheckE2I rounds 2, rdE2 kBits, smp rowSwitchStages]
def wireU (p : Params) : List Item :=
  List.flatten [sumcheckE2I p.logN 2, rdE2 3, slotRedI 2, slotRedI laneBits, slotRedI laneBits]
def phasesS2GU (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 3 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7
def phasesS2GL (p : Params) : List (Phase × List Item) :=
  (phasesS2GT p).take 2 ++ [(.tape, tapeU p), (.wire, wireU p)] ++ (phasesS2GT p).drop 7
def phases (p : Params) : List (Phase × List Item) :=
  if p.stage = 1 then phasesS2GF p else if p.stage = 2 then phasesS2GT p else
  if p.stage = 3 then (if p.mbLin then phasesS2GL p else phasesS2GU p) else
  [(.commit, [.cap (p.level ⟨.main, 0⟩).cap ⟨.main, 0⟩]),
   (.bus, List.flatten [smp 20, sumcheckI 20 2, rd 3, smp 1, sumcheckI 21 2, rd 4, rd 4, sumcheckI 19 2, rd 1,
     smp 2, rd (accVars + 1), smp 1, rd 1, smp (busBits + 1), gpI p.busDepth, rd p.leafdecReads]),
   (.tables, List.flatten [smp 1, sumcheckI p.tableRounds 3, rd p.tableEvals]),
   (.tape, List.flatten [smp p.logN, rd lanes, tapeLayersI p.logN]),
   (.wire, List.flatten [sumcheckI p.logN 2, rd 1, sumcheckI 2 2, rd kBits, smp ringStages]),
   (.ks, List.flatten [smp p.ksLog, rd lanes, keccakI p.ksLog, smp ringStages]),
   (.ksLink, List.flatten [smp (p.ksLog + laneBits), sumcheckI p.ksLog 2, rd 4]),
   (.openMain, smp 1 ++ (if p.mainOod then whirIJ else whirI) .main p.mainLevels p.mainFinalLog p.grind)]
def schedule (p : Params) : List Item := (phases p).flatMap (·.2)
end Lvm
end BroadLvmSchedule
