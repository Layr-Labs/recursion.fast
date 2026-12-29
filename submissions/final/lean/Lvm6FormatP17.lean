import Lvm6VQueries
import Lvm6Format
import Lvm6Params17

-- Lvm6VSched17.lean
section
/-!
# The lvm6 schedule at `P17` (FORMAT6 v2.6 §5, §6) as data
`P17` has `N★ = 2^17` blocks, the tree batch `κ = 18` and the stack `M = 24`. The building blocks are `P18`'s
(`layer`, `R`, `foldR`, `lvl`, `s63core`, `s65`, `Lvm6VSched`); what `n` moves is written out here, transcribed
from FORMAT6 v2.6 (P17-freeze §2.2), not derived from `P18`'s:
* `levs17`: §5's levels `ht = 20, 19, 18, 17, 16`, caps `2^7, 2^6, 2^5, 2^5, 2^5`, the same openings;
* `s61P17`: §6.1 with `z₀ ∈ E^24` (`D(23)`);
* `s62P17`: §6.2 with `ρ ∈ E^17` (`D(16)`) and 15 eq-mode rounds a layer;
* `s66P17`: §6.6 with `ν = 18, 14, 10, 6`, level 4's final polynomial of 8 scalars, its position group at grind 18
  (no bind, freeze §2.3) and two tail rounds;
* `sched17 mid`: `s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17`.
The counts are FORMAT6 v2.6's table (P17-freeze §1.3), checked by `decide +kernel` (`counts_*_17`), with the
draws (`draws_17`), the level lookup (`levsOK_17`), the length rule (`fsLenOK_17`) and the static query count of
the fixed part with §6.3's core (`qOf_17`: 3,924).
-/
namespace Lvm6.V
def levs17:List Lev :=
  [⟨20,5,32,27,74⟩,⟨18,4,32,32,45⟩,⟨17,3,32,32,29⟩]
def s61P17:List Item:=[.cap 0,.B,.G 17,.D 21,.E 1]
def spLayerNoRmfe (eq:Nat):List Item:=rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3,.G 2]
def treeLayerTape (eq:Nat):List Item :=
  [.E 47,.G 6] ++ rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3,.G 2]
def s62P17:List Item :=
  [.K 4,.G 5,.D 16,.E 8,.G 1,.E 21,.G 3,.D 4] ++ rep 24 (treeLayerTape 14) ++
    rep 8 (R 2 2) ++ [.E 64]
def firstLevel17:List Item :=
  rep 5 [.E 4,.G 9,.D 1] ++
    [.E 5,.B,.cap 1,.B,.G 16,.D 16,.E 1,.pos 0 19,.D 1,.open 0]
def s65P17:List Item:=[.B,.G 13,.D 32]
def s66P17:List Item :=
  firstLevel17 ++ rep 4 [.E 4,.G 9,.D 1] ++
    [.E 4,.B,.cap 2,.B,.G 16,.D 12,.E 1,.pos 1 18,.D 1,.open 1] ++
    rep 4 [.E 4,.G 9,.D 1] ++ [.E 516,.B,.pos 2 16,.open 2] ++ rep 9 (R 2 2)
def sched17 (mid:List Item):List Item:=s61P17 ++ s62P17 ++ mid ++ s65P17 ++ s66P17
def s63coreMulti:List Item :=
  [.G 4,.D 7,.E 1] ++ rep 3 (spLayerNoRmfe 15) ++ rep 8 (R 2 2) ++ [.E 1] ++ rep 8 (R 2 2) ++ [.E 64]
theorem levsOK_17:levsOK levs17=true:=by decide +kernel
theorem counts_61_17 :
    bytesOf levs17 s61P17=1048∧queriesOf levs17 s61P17=23∧noncesOf s61P17=1:=by decide +kernel
theorem counts_62_17 :
    bytesOf levs17 s62P17=49672∧queriesOf levs17 s62P17=679∧noncesOf s62P17=659:=by decide +kernel
theorem counts_63core_17 :
    bytesOf levs17 s63coreMulti=5520∧queriesOf levs17 s63coreMulti=105∧noncesOf s63coreMulti=98:=by decide +kernel
theorem counts_65_17:bytesOf levs17 s65P17=8∧queriesOf levs17 s65P17=34∧noncesOf s65P17=1:=by decide +kernel
theorem counts_66_level0_17 :
    bytesOf levs17 firstLevel17=52488∧queriesOf levs17 firstLevel17=1227:=by decide +kernel
theorem counts_66_17 :
    bytesOf levs17 s66P17=114136∧queriesOf levs17 s66P17=2391∧noncesOf s66P17=27:=by decide +kernel
theorem counts_fixed_17:bytesOf levs17 (sched17 [])=164864∧queriesOf levs17 (sched17 [])=3127 ∧
    noncesOf (sched17 [])=688:=by decide +kernel
theorem draws_17:levs17.map Lev.draws=[13,7,5]:=by decide +kernel
theorem fsLenOK_17:fsLenOK levs17 (sched17 s63coreMulti)=true:=by decide +kernel
theorem qOf_17:qOf levs17 (sched17 s63coreMulti)=3232:=by decide +kernel
end Lvm6.V
end

-- Lvm6FormatP17.lean
section
/-!
# The shape `P17` (FORMAT6 v2.6)
`P17` is the port's shape (P17-freeze §0, §1.1): `N★ = 2^17`, `κ = 18`, `κs = 13`, `M = 24`, 46 lanes,
`phiVars = 43`, the five WHIR levels `ht = 20, 19, 18, 17, 16` with `P18`'s caps, openings, folds and grinds
except level 4's query grind (18), the final polynomial of `2^2 + 4` scalars, two tail rounds; `qS = 4,106`,
`|π| = 230,424`. Its sub-schedules `subT17` are `subT18` with 18 relayout rounds (`C_rec = ⟨18, 33·2^18⟩`).
`P18` stays as it is until the port's rename (C1).
Every statement has the form of its `P18` counterpart in `Lvm6Format` (and `Lvm6FSCert` for the two ties to
`qS`/`qV`), with `P17`, `subT17`, `V.sched17`, `V.levs17` and PARAM's row at `M = 24` (`Lvm6.Params17`).
-/
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
def subT17:SubT where
  spCaller:=rep 12 [.G 1] ++ [.E 25]
  spLink:=rep 17 [.G 1] ++ rep 12 (rnd 2 2) ++ [.E 4]
  typed:=rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4,.E 4] ++
    rep 2 [.G 1] ++ rnd 44 6
  bus:=[]
def P17:Shape where
  logN:=17
  κ:=18
  κs:=12
  M:=22
  lanes:=27
  phiVars:=43
  layers:=24
  prodLen:=47
  posRounds:=11
  levels:=[⟨20,5,216,74,5,9,17,19⟩,⟨18,4,256,45,4,9,16,18⟩,
    ⟨17,3,256,29,4,9,16,16⟩]
  finalLen:=516
  tail:=9
  gRing:=13
  J₀:=64
  L₀:=95
  gr:=grinds18
  subT:=subT17
  qS:=3340
  piLen:=175096
  spMulti:=true
  treeTape:=true
private theorem shape_sizes:qSOf P17=P17.qS∧piLenOf P17=P17.piLen:=by
  let tally (L:List V.Lev) : List V.Item → ℕ × ℕ :=
    List.rec (motive:=fun _ => ℕ × ℕ) (0,0)
      (fun x _ r => (V.queriesI L x+r.1,V.bytesI L x+r.2))
  have count (L:List V.Lev) (xs:List V.Item) :
      (V.queriesOf L xs,V.bytesOf L xs)=tally L xs:=by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change _=(V.queriesI L x+(tally L xs).1,V.bytesI L x+(tally L xs).2)
      rw [← ih]
      simp only [V.queriesOf,V.bytesOf,List.map_cons,List.sum_cons]
  have sizes (sh:Shape)
      (h:2+(tally sh.levs (sched6 sh)).1=sh.qS ∧
        hdrLen sh+(tally sh.levs (sched6 sh)).2=sh.piLen) :
      qSOf sh=sh.qS∧piLenOf sh=sh.piLen:=by
    rw [← count] at h
    exact h
  apply sizes
  unfold tally
  decide +kernel
theorem qS_P17:qSOf P17=P17.qS:=shape_sizes.1
theorem piLen_P17:piLenOf P17=P17.piLen:=shape_sizes.2
theorem fsLenOK_P17:fsLenOK P17=true:=by decide +kernel
theorem shapeOK_P17:shapeOK P17=true:=by decide +kernel
theorem stackOK_P17:stackOK P17=true:=by decide +kernel
theorem seedLen_P17:seedLen P17=856∧hdrLen P17=824:=by decide
theorem qS_le_qV_P17:P17.qS≤Params17.qV:=by decide
theorem sched6_P17 :
    sched6 P17=V.sched17 (P17.spongePart ++ subT17.typed ++ subT17.bus)∧P17.levs=V.levs17:=by
  decide +kernel
theorem qS_split_P17 :
    qSOf P17=3234 + V.queriesOf P17.levs (subT17.spCaller ++ subT17.spLink) +
      V.queriesOf P17.levs subT17.typed + V.queriesOf P17.levs subT17.bus:=by
  decide +kernel
theorem P17_params :
    P17.M=Params17.stackLog∧P17.lanes=Params17.leaf0Lanes∧P17.tail=Params17.residualLog ∧
    P17.gRing=Params17.batchGrind∧P17.J₀=Params17.stackedClaims ∧
    P17.L₀=Params17.listOf (Params17.levels.getD 0 (0,0,0,0,[])) ∧
    P17.levels.map (fun l => (l.ht,l.fold)) =
      Params17.levels.map (fun l => (l.1 + l.2.1,l.2.2.1)) ∧
    P17.levels.map (·.nOpen)=Params17.queries∧P17.levels.map (·.lv)=Params17.logCaps ∧
    P17.levels.map (·.gFold)=Params17.foldGrind∧P17.levels.map (·.gOod)=Params17.oodGrind ∧
    P17.levels.map (·.gQuery)=Params17.queryGrind ∧
    [P17.gr.rho,P17.gr.u,P17.gr.seg,P17.gr.layer,P17.gr.eqR,P17.gr.posR,P17.gr.beta,
      P17.gr.outR,P17.gr.inR]=(Params17.groups.take 9).map (·.2) ∧
    [4,P17.gr.layer,P17.gr.eqR,P17.gr.posR,P17.gr.beta,P17.gr.outR,P17.gr.inR] =
      ((Params17.groups.drop 10).take 7).map (·.2) ∧
    P17.gr.tail=(Params17.groups.getD 34 (0,0)).2:=by
  decide +kernel
theorem qS_eq_params17:qSOf P17=Params17.qS:=by decide +kernel
theorem qV_ok_P17:Params17.qV≤2 ^ 16∧qSOf P17 * 3 / 2≤Params17.qV:=by decide +kernel
theorem ans0_pos_P17:posOf 20 ans0=[131328,16432,460293,36992,789258,57552]:=by
  decide +kernel
theorem ans0_pos4_P17:posOf 16 ans0=[256,770,1284,1798,2312,2826,3340,3854]:=by
  decide +kernel
end Lvm6
end
