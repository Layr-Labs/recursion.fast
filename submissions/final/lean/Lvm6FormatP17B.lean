import Lvm6FormatP17
import Lvm6Params17BS
-- Shape B (`P17B`, EV544-C5): `M = 22`, 60 occupied `2^16`-word lanes, no tree batch,
-- `κ_s = 13` unpacked `D = 3, S = 8` sponge (`b1-mid`), typed over `Q2` without Hotwire or mini-bus,
-- `rf7`: the typed zerocheck and wiring sumchecks ride the sponge core's rounds (layer 1, layer 2, the slot rounds),
-- `rf8`: the two accumulator points are committed stream words; one sumcheck of 43 rounds for both `Φ_Q` evaluations
-- rides layer 0 and layer 1, a product tree over 128 leaves rides layer 1, layer 2 and two slot rounds,
-- the logarithmic Frobenius switch `rf6` on the bus (`G(1)`, six `E(1) G(1)`), §6.5 the batch draw alone
-- (`ringPartB`), 3-level WHIR `fold = [6, 4, 4]`, `ht = [23, 22, 22]`, `q = [30, 21, 16]`,
-- `tail = 0`, `finalLen = 260`, `J₀ = 7`, `L₀ = 944`; H-PQ2 (FORMAT-HPQ2 §1): level 1's tail is the short sample
-- `G(0) D(231) E(116) B` and level 2 is the projected-quotient test, `q = [30, 21, 9]`, `qS = 2080`, `piLen = 72360`.


set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
def subTB:SubT where
  spCaller:=rep 13 [.G 1] ++ [.G 4,.D 7]
  spLink:=rep 18 [.G 1]
  typed:=[.E 1]
  bus:=[.G 1] ++ rep 6 [.E 1,.G 1]
/-- **The pure-node final shape `P17B`** (`M = 22`, `κ_s = 13`, 43 lanes, 3-level WHIR `[6, 4, 4]`,
`R = [7, 10, 14]`, `ht = [23, 22, 22]`, `queries = [30, 21, 9]`, `tail = 0`, `finalLen = 260` (unused by H-PQ2's
schedule), `J₀ = 7`, `L₀ = 944`, `qS = 2080`, `piLen = 72360`, `no-fold`; FORMAT-HPQ2 §4.1: tree 2's leaf is
`256 B`, all sent, and it is opened at `t = 9` positions from 2 position draws). Threshold groups have schedule grind `0`
(the threshold check `lane < T` is in the verifier program `grp6T`). -/
def P17B:Shape :=
  { P17 with
    κs:=13
    M:=22
    lanes:=43
    levels:=[⟨23,0,344,30,6,0,0,0⟩,⟨22,0,256,21,4,0,0,0⟩,
      ⟨22,0,256,9,4,0,0,0⟩]
    tail:=0
    finalLen:=260
    subT:=subTB
    gRing:=0
    J₀:=7
    qS:=1972
    L₀:=944
    piLen:=71784 }
def spongeLayerB0 (κ:ℕ):List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 4,.G 3]
def legacyLayer1 (κ:ℕ):List Item :=
  rep 5 [.G 1] ++ [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 3 2) ++ [.E 3,.G 2,.G 1] ++
    rep 4 (rnd 3 2) ++ [.E 5,.G 3]
def legacyLayer2 (κ:ℕ):List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 5,.G 3]
def spongeSlotR:List Item :=
  [.G 1] ++ rep 8 (rnd 2 2) ++ [.E 1]
def legacyCoreB (sh:Shape):List Item :=
  [.E 1] ++ spongeLayerB0 sh.κs ++ legacyLayer1 sh.κs ++ legacyLayer2 sh.κs ++ spongeSlotR
def legacyPartB (sh:Shape):List Item :=
  (rep sh.κs [.G 1] ++ [.G 4,.D 8]) ++ legacyCoreB sh ++ sh.subT.spLink
def spongeLayerR0 (κ:ℕ):List Item :=
  [.G 1,.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 7,.G 3]
def spongeLayerR1 (κ:ℕ):List Item :=
  rep 5 [.G 1] ++ [.G 1,.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 2 (rnd 2 2) ++
    [.E 8,.G 2,.D 2,.G 1] ++ rep 3 (rnd 2 2) ++ [.E 3,.G 2,.G 1] ++ [.E 2,.G 1,.G 1] ++ rep 4 (rnd 2 2) ++
    [.E 5,.G 3] ++ [.E 2,.G 1,.G 1]
def spongeLayerR2 (κ:ℕ):List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 2 2) ++ [.E 2,.G 1,.G 1] ++
    rep 4 (rnd 2 2) ++ [.E 7,.G 3]
def fourthLayerB (κ:ℕ):List Item :=
  [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 2 (rnd 2 2) ++ [.E 2,.G 1] ++
    rep 6 (rnd 2 2) ++ [.E 1] ++ rnd 2 2 ++ [.E 4,.G 3]
def spongeCoreB (sh:Shape):List Item :=
  spongeLayerR0 sh.κs ++ spongeLayerR1 sh.κs ++ spongeLayerR2 sh.κs ++ fourthLayerB sh.κs
def spongePartB (sh:Shape):List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink
def commitPartB (sh:Shape):List Item:=[.cap 0,.B,.G (sh.lvl 0).gOod,.D (2 * sh.M - 1),.E 2]
def ringPartB (sh:Shape):List Item:=[.G sh.gRing]
def pqSmp:ℕ:=80
def pqRounds:ℕ:=12
def pqKg:ℕ:=95
def pqNr:ℕ:=128
def levelPartB (sh:Shape) (i:ℕ):List Item :=
  if i + 2 < sh.levels.length then
    rep (sh.lvl i).fold [.E 4,.G (sh.lvl i).gFold,.D 1] ++
      [.E (sh.lvl i).fold,.cap (i + 1),.B,.G (sh.lvl (i + 1)).gOod,.D (2 * sh.nu (i + 1) - 1),.E 2,
        .pos i (sh.lvl i).gQuery,.D 1,.open i,.E 1]
  else if i + 1 < sh.levels.length then
    rep (sh.lvl i).fold [.E 4,.G (sh.lvl i).gFold,.D 1] ++
      [.E (sh.lvl i).fold,.cap (i + 1),.B,.G (sh.lvl (i + 1)).gOod,.D (2 * pqSmp - 1),.E pqSmp,.B,
        .pos i (sh.lvl i).gQuery,.D 1,.open i,.E 1]
  else
    rep pqRounds [.E 2,.G 0] ++
      [.E 16,.G 0,.E 15,.G 0,.D pqKg,.K pqNr,.B,.pos i (sh.lvl i).gQuery,.open i]
def openPartB (sh:Shape):List Item:=(List.range sh.levels.length).flatMap (levelPartB sh)
def sched6B (sh:Shape):List Item :=
  [.E 1] ++ commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++
    openPartB sh
def levB (sh:Shape) (i:ℕ):V.Lev :=
  if i=0 then ⟨(sh.lvl 0).ht,(sh.lvl 0).lv,64,sh.lanes,(sh.lvl 0).nOpen⟩ else sh.lev i
def levsB (sh:Shape):List V.Lev:=(List.range sh.levels.length).map (levB sh)
def toVB (sh:Shape):V.VShape:=⟨2 ^ sh.logN,sh.phiVars,levsB sh,sched6B sh⟩
def qSOfB (sh:Shape):ℕ:=2 + V.queriesOf (levsB sh) (sched6B sh)
def bodyLenB (sh:Shape):ℕ:=V.bytesOf (levsB sh) (sched6B sh)
def piLenOfB (sh:Shape):ℕ:=hdrLen sh + bodyLenB sh
def fsLenOKB (sh:Shape):Bool:=V.fsLenOK (levsB sh) (sched6B sh)
def shapeOKB (sh:Shape):Bool :=
  decide (sh.lanes≤2 ^ (sh.lvl 0).fold) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold=6) &&
    decide ((sh.lvl 0).leafB=8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB=16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv≤lv.ht) && decide (lv.ht≤128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + Params17B.residualLog=sh.M) &&
    decide (sh.finalLen=2 ^ Params17B.residualLog + (sh.lvl (sh.levels.length - 1)).fold) &&
    (levsB sh).all (fun l => V.capOfL (levsB sh) l.ht l.wd == l.lv && V.occL (levsB sh) l.ht l.wd == l.oc)
theorem qS_P17B:qSOfB P17B=P17B.qS:=by decide +kernel
theorem piLen_P17B:piLenOfB P17B=P17B.piLen:=by decide +kernel
theorem fsLenOK_P17B:fsLenOKB P17B=true:=by decide +kernel
theorem shapeOKB_P17B:shapeOKB P17B=true:=by decide +kernel
theorem seedLen_P17B:seedLen P17B=856∧hdrLen P17B=824:=by decide
theorem qS_eq_params17B:qSOfB P17B=Params17B.qS:=by decide +kernel
theorem qV_ok_P17B:Params17B.qV≤2 ^ 16∧qSOfB P17B * 3 / 2≤Params17B.qV:=by decide +kernel
theorem caps_agree_P17B :
    (levsB P17B).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc)=true:=by
  decide +kernel
theorem P17B_params :
    P17B.M=Params17B.stackLog∧P17B.lanes=Params17B.leaf0Lanes∧P17B.tail=0 ∧
    P17B.J₀=Params17BS.stackedClaims ∧
    P17B.L₀=Params17B.listOf (Params17BS.levels.getD 0 (0,0,0,0,[])) ∧
    P17B.levels.map (fun l => (l.ht,l.fold)) =
      Params17BS.levels.map (fun l => (l.1 + l.2.1,l.2.2.1)) ∧
    P17B.levels.map (·.nOpen)=Params17BS.mchgWT∧P17B.levels.map (·.lv)=Params17B.logCaps ∧
    P17B.levels.map (·.gFold)=[0,0,0]∧P17B.levels.map (·.gOod)=[0,0,0] ∧
    P17B.levels.map (·.gQuery)=[0,0,0]∧P17B.gRing=0∧Params17BS.oodT=[2 ^ 64,2 ^ 64,2 ^ 64] ∧
    P17B.gr.tail=(Params17B.groups.getD 12 (0,0)).2:=by
  decide +kernel
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B)=112 + 4896 + 144∧V.bytesOf (levsB P17B) subTB.typed=16 ∧
      V.bytesOf (levsB P17B) subTB.bus=152∧V.queriesOf (levsB P17B) subTB.typed=0 ∧
      V.queriesOf (levsB P17B) (spongePartB P17B)=21 + 128 + 18 ∧
      V.queriesOf (levsB P17B) subTB.bus=7∧V.noncesOf subTB.typed=0∧V.noncesOf subTB.bus=7 ∧
      V.noncesOf (spongePartB P17B)=14 + 126 + 18 ∧
      V.bytesOf (levsB P17B) (openPartB P17B)=33024 + 21856 + 10664 ∧
      V.queriesOf (levsB P17B) (openPartB P17B)=772 + 659 + 319:=by
  decide +kernel
theorem widths_P17B :
    (V.widths (sched6B P17B)).length=766∧(V.widths (sched6B P17B)).count 16=442 ∧
      (V.widths (sched6B P17B)).count 8=324:=by
  decide +kernel
theorem levsB_P17B:levsB P17B =
    [⟨23,0,64,43,30⟩,⟨22,0,32,32,21⟩,⟨22,0,32,32,9⟩]:=by decide +kernel
end Lvm6
