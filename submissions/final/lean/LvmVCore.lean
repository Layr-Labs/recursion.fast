import LvmDsl
import LvmFields
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), the generic part
-- of Part 3 (the verifier), as `LvmVCore` for lvm (WP-2). Kept: verifier arithmetic, constants,
-- placements, forms, flushes (lines 402-708), the table and bus-layout structures (919-940,
-- 972-1056), and the generic phases: sumcheck rounds, the grand-product GKR and bus balance, the
-- table sumcheck, the WHIR opening, Keccak by GKR, ring switching (1126-1902). Cut (leanISA): the
-- instruction tables (710-918), `tables` and what reads it (942-970, 1057-1125), and the leanVM
-- verifier proper with its seed (1903-2089). See docs/lvm/stages/WP-2.md.


section
-- Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (formal rev 40f877dc), Part 1 (lines 27-162), as `LvmVParams` for lvm (WP-2).
/-!
# The WHIR parameters of leanVM's verifier (Part 1 of `Statement/LeanVmVerifier.lean`)
Split out of the verifier transcription: the level ladder and the query table of the deployed
(Johnson-regime) WHIR. lvm's unique-decoding parameters replace `queryTable` (WP-7); `Level` and
`ladder` are what the WHIR soundness modules read.
-/
section
/-! # Part 1: the constants
### The WHIR parameters
The constants are transcribed from `crates/pcs/src/whir_config.rs:38-86`, the ladder geometry from
its `derive_ladder` and `derive_ladder_shape` (`:252-301`), the stacking window from
`crates/leanvm_core/src/pcs.rs:49-51`, and the query counts from the Rust verifier's
`WHIR_QUERIES` and `derive_config` (`crates/verifier/src/whir.rs:10-63`), which carry them
verbatim. The specification describes the protocol these
parameters instantiate (Annex B, Protocol B.1, `doc/leanvm/body/b-polynomial-commitment-scheme.tex`)
and gives no numbers.
An opening of a stack of `2^μ` elements of `K` at rate `2^-R` runs a *ladder* of levels. Level 0
folds `initialFold = 6` variables; every later level folds `subsequentFold = 4`, or what remains,
until at most `residualMaxLog = 5` variables remain, which are sent in the clear. The rate
exponent of a level is the previous one plus the previous fold minus a domain reduction,
`initialReduction = 3` after level 0 and `subsequentReduction = 1` after every later level. Each
level opens `queries` positions after `queryGrindingBits = 17` bits of grinding; from level 1 on,
one out-of-domain sample binds the level's commitment (`whir_config.rs:106-114`;
`whir.rs:177-185`).
The query counts are the Rust's *output*, not its derivation: `optimize_johnson_level`
(`whir_config.rs:602-670`) minimises the queries of each level subject to the 128-bit
round-by-round targets of Annex B's Theorem B.2 under a floating-point MCA formula
(`paper_thm_ca_johnson_log_a`, `whir_config.rs:429-442`), and this module does not restate that
search. The table is the Rust verifier's `WHIR_QUERIES` (`whir.rs:17-23`), indexed by rate
exponent `1..4` and stack size `15..28`; outside that window `ladder` is `none`, as the verifier
rejects (`whir_queries`, `whir.rs:31-38`; the prover's `validate_log_inv_rate`,
`whir_config.rs:48-55`). `ladder` takes the stack size `μ`, as the verifier's `derive_config`
does (the PCS crate's API takes `m = μ + LOG_PACKING`, `crates/pcs/src/pack.rs:5`), and the rate
exponent is announced with the sizes.
-/
namespace LeanVM.Parameters.Whir
def initialFold:ℕ:=6
def subsequentFold:ℕ:=4
def initialReduction:ℕ:=3
def subsequentReduction:ℕ:=1
def residualMaxLog:ℕ:=5
def queryGrindingBits:ℕ:=17
def minLogStack:ℕ:=15
def maxLogStack:ℕ:=28
structure Level where
  fold:ℕ
  logInvRate:ℕ
  queries:ℕ
  deriving DecidableEq
def levelsFrom:(fuel remaining prevFold prevRate reduction:ℕ)→List (ℕ × ℕ)
  | 0,_,_,_,_ => []
  | fuel + 1,remaining,prevFold,prevRate,reduction =>
    if remaining≤residualMaxLog then []
    else
      let rate:=prevRate + prevFold - reduction
      let fold:=min subsequentFold remaining
      (fold,rate) :: levelsFrom fuel (remaining - fold) fold rate subsequentReduction
def ladderShape (μ logInvRate:ℕ):List (ℕ × ℕ) :=
  (initialFold,logInvRate) ::
    levelsFrom μ (μ - initialFold) initialFold logInvRate initialReduction
def queryTable:List (List (List ℕ)):=[
  [[222,55],[223,56,30],[223,56,31],[223,56,32],[223,56,32],[223,56,32,22],
   [223,56,32,22],[224,56,32,23],[224,56,32,23],[224,56,32,23,17],
   [224,56,32,23,17],[224,56,32,23,18],[225,56,32,23,18],[225,56,32,23,18,14]],
  [[111,45],[112,45,27],[112,45,28],[112,45,28],[112,45,28],[112,45,28,20],
   [112,45,28,20],[112,45,28,21],[112,45,28,21],[112,45,28,21,16],
   [112,45,28,21,16],[112,45,28,21,16],[112,45,28,21,16],[112,45,28,21,16,13]],
  [[75,37],[75,37,24],[75,37,25],[75,38,25],[75,38,25],[75,38,25,18],
   [75,38,25,19],[75,38,25,19],[75,38,25,19],[75,38,25,19,15],
   [75,38,25,19,15],[75,38,25,19,15],[75,38,25,19,15],[75,38,25,19,15,13]],
  [[56,32],[56,32,22],[56,32,22],[56,32,23],[56,32,23],[56,32,23,17],
   [56,32,23,17],[56,32,23,18],[56,32,23,18],[56,32,23,18,14],
   [56,32,23,18,14],[56,32,23,18,14],[56,32,23,18,15],[56,32,23,18,15,12]]]
def Admissible (μ logInvRate:ℕ):Prop :=
  minLogStack≤μ∧μ≤maxLogStack∧1≤logInvRate∧logInvRate≤4
instance {μ logInvRate:ℕ}:Decidable (Admissible μ logInvRate) :=
  inferInstanceAs (Decidable (_∧_∧_∧_))
def ladder (μ logInvRate:ℕ):Option (List Level) :=
  if Admissible μ logInvRate then
    let geometry:=ladderShape μ logInvRate
    let queries:=(queryTable.getD (logInvRate - 1) []).getD (μ - minLogStack) []
    if geometry.length=queries.length then
      some (List.zipWith (fun (g:ℕ × ℕ) q ↦ ⟨g.1,g.2,q⟩) geometry queries)
    else none
  else none
end LeanVM.Parameters.Whir
end
end
section
namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics
def kToNat (a:K):ℕ:=a.toBitVec.toNat
def eToNat (e:E):ℕ :=
  kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1) + 2 ^ 128 * kToNat (e.limb 2)
def gpow (index:ℕ):E:=gen ^ index
def sumE (values:List E):E:=values.foldl (· + ·) 0
def prodE (values:List E):E:=values.foldl (· * ·) 1
def powersFrom (acc base:E):ℕ→List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count
def powers (base:E) (count:ℕ):List E:=powersFrom 1 base count
def eqKernel (point:List E):List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]
def foldPairs (r:E):List E→List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []
def multilinearEval (mle point:List E):E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0
def bitLength (n:ℕ):ℕ:=if n=0 then 0 else Nat.log2 n + 1
def log2Ceil (value:ℕ):ℕ:=bitLength (value - 1)
def log2Strict (value:ℕ):Option ℕ :=
  if 0 < value∧value &&& (value - 1)=0 then some (bitLength value - 1) else none
def eqEval (left right:List E):E :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1
def dot (left right:List E):E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0
/-- `padding_weight(point, n)`: `pad_n(point)`, the multilinear extension of `[z ≥ n]` for
`n ≤ 2^|point|`, unrolled from the low bit (`multilinear.rs:88-96`; `doc/leanvm`, Lemma
`lem:suffix`). -/
def paddingWeight (point:List E) (n:ℕ):E :=
  (1 + eOfNat ((n >>> point.length) % 2)) *
    point.zipIdx.foldl (fun pad (r,k) ↦
      let b:=eOfNat ((n >>> k) % 2)
      (1 + b) * r + (1 + b + r) * pad) 1
def indexMleFrom (generatorPower:E):List E→E→E
  | [],acc => acc
  | r :: rs,acc => indexMleFrom (generatorPower ^ 2) rs (acc * (1 + r * (1 + generatorPower)))
def indexMle (point:List E):E:=indexMleFrom gen point 1
def polyEval (coefficients:List E) (point:E):E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0
def selectorPoint (selector length:ℕ):List E :=
  (List.range length).map fun bit ↦ eOfNat ((selector >>> bit) % 2)
/-! ## The verifier's layout
lvm (WP-2): the leanISA instruction tables (`tables`, `layout.rs:186-490`) and `build_layout` are not
ported; the bus balance and the table sumcheck take the table list as their first argument
(`accumulateSide`, `verifyBusBalance`, `tableSumcheck`), so that an instance other than leanISA's
supplies its own. -/
/-! ## The verifier's layout (leanVM's heading) (`multilinear.rs:114-148`, `layout.rs`, `bus.rs:53-93`) -/
def busBits:ℕ:=4
def globalColumnCount:ℕ:=6
def memory0:ℕ:=0
def memory1:ℕ:=1
def memory2:ℕ:=2
def memoryFinalCounters:ℕ:=3
def bytecodeFinalCounters:ℕ:=4
def qkeccak:ℕ:=5
def kBits:ℕ:=64
def keccakDepth:ℕ:=12
def keccakSegments:ℕ:=24 / keccakDepth
def keccakSegmentBits:ℕ:=log2Ceil keccakSegments
def qkeccakSlotBits:ℕ:=log2Ceil (25 * keccakSegments)
def keccakMinStepsLog:ℕ:=9
def keccakBits:ℕ:=1600
def keccakLocalBits:ℕ:=11
def keccakLaneBits:ℕ:=5
def sepState:E:=1
def sepMem:E:=gen
def sepBytecode:E:=gen ^ 2
def opXor:ℕ:=0
def opMul:ℕ:=1
def opSet:ℕ:=2
def opDeref:ℕ:=3
def opJump:ℕ:=4
def opKeccak:ℕ:=5
structure Placement where
  variableCount:ℕ
  index:ℕ
  deriving Inhabited,DecidableEq
def Placement.stackPoint (p:Placement) (point:List E) (stackLog:ℕ):List E :=
  point ++ selectorPoint (p.index >>> p.variableCount) (stackLog - p.variableCount)
def Placement.eqAbove (p:Placement) (point:List E):E :=
  eqEval (selectorPoint (p.index >>> p.variableCount) (point.length - p.variableCount))
    (point.drop p.variableCount)
def stackOffsets (sizes:List ℕ):List ℕ × ℕ :=
  let size:=fun i ↦ sizes.getD i 0
  let order:=(List.range sizes.length).mergeSort fun i j ↦
    decide (size j < size i) || (decide (size i=size j) && decide (i≤j))
  let placed:=order.foldl (fun (acc:List ℕ × ℕ) i ↦
    (acc.1.set i acc.2,acc.2 + 2 ^ size i)) (List.replicate sizes.length 0,0)
  (placed.1,log2Ceil placed.2)
structure Form where
  terms:List (List ℕ × E):=[]
  deriving Inhabited
def addTerm:List (List ℕ × E)→List ℕ→E→List (List ℕ × E)
  | [],m,c => [(m,0 + c)]
  | (m',c') :: rest,m,c =>
    if m'=m then (m',c' + c) :: rest else (m',c') :: addTerm rest m c
def Form.addScaled (f other:Form) (weight:E):Form :=
  ⟨other.terms.foldl (fun acc t ↦ addTerm acc t.1 (weight * t.2)) f.terms⟩
def Form.add (f g:Form):Form:=f.addScaled g 1
def Form.sum (forms:List Form):Form:=forms.foldl Form.add {}
def Form.evaluate (f:Form) (column:ℕ→E):E :=
  sumE (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)
def Form.const (value:E):Form:=⟨[([],value)]⟩
def Form.col (index:ℕ) (exponent:ℕ:=0):Form:=⟨[([index],gpow exponent)]⟩
def Form.prod (a b:ℕ) (exponent:ℕ:=0):Form:=⟨[([min a b,max a b],gpow exponent)]⟩
structure Flushes where
  push:List (List Form):=[]
  pull:List (List Form):=[]
  deriving Inhabited
namespace Flushes
def pair (f:Flushes) (push pull:List Form):Flushes:=⟨f.push ++ [push],f.pull ++ [pull]⟩
def stateDerived (f:Flushes) (pc fp:ℕ) (npc nfp:Form):Flushes :=
  f.pair [Form.const sepState,npc,nfp] [Form.const sepState,Form.col pc,Form.col fp]
def stateStep (f:Flushes) (pc fp:ℕ):Flushes :=
  f.stateDerived pc fp (Form.col pc 1) (Form.col fp)
def counted (f:Flushes) (pre:List Form) (counter:Form) (count:ℕ) (suffix:List Form) :
    Flushes :=
  f.pair (pre ++ [counter] ++ suffix) (pre ++ [Form.col count] ++ suffix)
def bytecode (f:Flushes) (pc count opcode:ℕ) (operands:List Form):Flushes :=
  f.counted [Form.const sepBytecode,Form.col pc] (Form.col count 1) count
    (Form.const (gpow opcode) :: operands)
def memory (f:Flushes) (address:Form) (count:ℕ) (values:List Form):Flushes :=
  f.counted [Form.const sepMem,address] (Form.col count 1) count values
def memoryIf (f:Flushes) (flag:ℕ) (address:Form) (count:ℕ) (values:List Form) :
    Flushes :=
  f.counted [Form.const sepMem,address]
    (Form.sum [Form.col count,Form.prod flag count 1,Form.prod flag count]) count values
def memoryCols (f:Flushes) (address:Form) (count:ℕ) (columns:List ℕ):Flushes :=
  f.memory address count
    (columns.map (Form.col ·) ++ List.replicate (3 - columns.length) (Form.const 0))
end Flushes
structure Table where
  opcode:ℕ
  columns:List String
  flushes:Flushes
  constraints:List E→List E:=fun _ ↦ []
  /-- The row a padding row holds (lvm: a field; leanVM's `Table::padding`, `layout.rs:448,
  455-460`, is a function of the leanISA tables, zero but for `KECCAK`'s output lanes). -/
  padding:List E:=List.replicate columns.length 0
  deriving Inhabited
def Table.width (t:Table):ℕ:=t.columns.length
def Table.nConstraints (t:Table):ℕ:=(t.constraints (List.replicate t.width 0)).length
def Table.countColumns (t:Table):List ℕ :=
  (t.columns.zipIdx.filter fun (name,_) ↦ name.startsWith "cnt").map (·.2)
structure BusBlock where
  logRows:ℕ
  rows:ℕ
  coordinates:List Form
  owner:ℕ
  deriving Inhabited
structure BusLayout where
  depth:ℕ
  framework:List Placement
  tables:List Placement
def busLayout (frameworkLogRows:List ℕ) (blocks:List BusBlock):BusLayout :=
  let sizes:=frameworkLogRows ++ blocks.map (·.logRows)
  let (offsets,depth):=stackOffsets sizes
  let placements:=List.zipWith (fun size offset ↦ ({ variableCount:=size,index:=offset } :
    Placement)) sizes offsets
  ⟨depth,placements.take frameworkLogRows.length,placements.drop frameworkLogRows.length⟩
structure ColumnClaim where
  column:ℕ
  point:List E
  value:E
  deriving Inhabited
abbrev StackClaim:Type:=(List E→E) × E
/-- The layout the verifier derives from the bytecode and the announced sizes. -/
structure Layout where
  logMemory:ℕ
  logBytecode:ℕ
  bytecode:List K
  push:List BusBlock
  pull:List BusBlock
  count:List BusBlock
  placements:List (Option Placement)
  stackLog:ℕ
  tableLogHeights:List ℕ
def Layout.placement (layout:Layout) (column:ℕ):Placement :=
  (layout.placements.getD column none).getD default
def ColumnClaim.onStack (c:ColumnClaim) (layout:Layout):Option StackClaim :=
  (layout.placements.getD c.column none).map fun placement ↦
    (fun x ↦ eqEval (placement.stackPoint c.point layout.stackLog) x,c.value)
open LeanVM.Protocol.Compile
/-!
## Sumcheck rounds (`transcript.rs:188-233`)
A round polynomial of `count` coefficients is sent with one coefficient left out, which the
verifier derives from the running claim: in plain mode (`eq_factor = None`) `q(0) + q(1) = claim`
fixes `c1`; in equality mode (`eq_factor = r`) `(1 + r)·q(0) + r·q(1) = claim` fixes `c0`
(characteristic two).
-/
def liftOption {α:Type}:Option α→VerifierProgram α
  | none => VerifierProgram.fail
  | some a => VerifierProgram.ret a
def sumcheckRoundPoly (count:ℕ) (claim:E):Option E→VerifierProgram (List E)
  | none => do
    let constant ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count - 2)
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← VerifierProgram.readScalars (count - 1)
    return (claim + eqFactor * sumE tail) :: tail
def sumcheck (claim:E) (count:ℕ):List (Option E)→VerifierProgram (List E × E)
  | [] => return ([],claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← VerifierProgram.sampleChallenge
    let (point,final) ← sumcheck (polyEval message challenge) count equalities
    return (challenge :: point,final)
structure GkrState where
  values:List E
  point:List E
def gkrStep (step:ℕ) (state:GkrState):VerifierProgram GkrState:=do
  let combiner ← VerifierProgram.sampleChallenge
  let claim:=polyEval state.values combiner
  let (x,claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let child2 ← VerifierProgram.readScalars (2 ^ step)
  let children:=[child0,child1,child2]
  let products:=children.map prodE
  VerifierProgram.require (claim=polyEval products combiner)
  let y ← VerifierProgram.sampleChallenges step
  let values:=children.map (multilinearEval · y)
  return ⟨values,y ++ x⟩
def gkrLayers:ℕ→GkrState→VerifierProgram GkrState
  | 0,s => return s
  | 1,s => do
    let s ← gkrStep 1 s
    gkrLayers 0 s
  | n + 2,s =>
    if n % 2=1 then do
      let s ← gkrStep 1 s
      gkrLayers (n + 1) s
    else do
      let s ← gkrStep 2 s
      gkrLayers n s
def verifyGkrGrandProducts (depth:ℕ):VerifierProgram (E × List E × List E):=do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let s ← gkrLayers depth ⟨[shared,shared,count],[]⟩
  return (count,s.point,s.values)
structure BusResult where
  claims:List ColumnClaim
  point:List E
  forms:List (List Form)
  totals:List E
  deriving Inhabited
def fingerprints (weights memory memoryLow bytecodeLow:List E) (bytecodeValue:E)
    (pc memoryCount bytecodeCount:E):List E :=
  [dot (weights.take 3) [sepState,pc,gpow 0],
    dot (weights.take 6) ([sepMem,indexMle memoryLow,memoryCount] ++ memory),
    dot (weights.take 3) [sepBytecode,indexMle bytecodeLow,bytecodeCount] + bytecodeValue]
def blockForm (block:BusBlock) (sideWeights:List E) (sideBeta:E):Form :=
  block.coordinates.zipIdx.foldl
    (fun form (coordinate,slot) ↦ form.addScaled coordinate (sideWeights.getD slot 0))
    (Form.const sideBeta)
def accumulateSide (tables:List Table) (forms:List (List Form)) (side:ℕ) (blocks:List BusBlock)
    (sideLayout:BusLayout) (frameworkFingerprints sideWeights:List E) (sideBeta:E)
    (point:List E) (treeValue:E):List (List Form) × E :=
  let frameworkSelectors:=sideLayout.framework.map (·.eqAbove point)
  let tableSelectors:=sideLayout.tables.map (·.eqAbove point)
  let known:=dot frameworkSelectors (frameworkFingerprints.map (sideBeta + ·))
  let (forms,paddingRows):=(List.zip tableSelectors blocks).foldl
    (fun (forms,paddingRows) (selector,block) ↦
      let form:=blockForm block sideWeights sideBeta
      let padding:=(tables.getD block.owner default).padding
      (forms.modify block.owner fun row ↦ row.modify side fun f ↦ f.addScaled form selector,
        paddingRows + selector * paddingWeight (point.take block.logRows) block.rows *
          (form.evaluate (padding.getD · 0) + 1))) (forms,0)
  let onesPadding:=sumE (frameworkSelectors ++ tableSelectors) + 1
  (forms,treeValue + known + onesPadding + paddingRows)
def verifyBusBalance (tables:List Table) (bytecodeValue:List K→List E→VerifierProgram E) (layout:Layout) :
    VerifierProgram BusResult:=do
  let frameworkLogRows:=[0,layout.logMemory,layout.logBytecode]
  let pushLayout:=busLayout frameworkLogRows layout.push
  let pullLayout:=busLayout frameworkLogRows layout.pull
  let countLayout:=busLayout [] layout.count
  let alphas ← VerifierProgram.sampleChallenges busBits
  let weights:=eqKernel alphas
  let beta ← VerifierProgram.sampleChallenge
  let (countRoot,point,treeValues) ← verifyGkrGrandProducts pushLayout.depth
  VerifierProgram.require (countRoot≠0)
  let memoryLow:=point.take layout.logMemory
  let bytecodeLow:=point.take layout.logBytecode
  let memory ← VerifierProgram.readScalars 3
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let claims:List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column,memoryLow,value⟩) [memory0,memory1,memory2]
      memory) ++
    [⟨memoryFinalCounters,memoryLow,memoryFinal⟩,⟨bytecodeFinalCounters,bytecodeLow,
      bytecodeFinal⟩]
  let bytecodeValue ← bytecodeValue layout.bytecode (bytecodeLow ++ alphas)
  let fp:=fingerprints weights memory memoryLow bytecodeLow bytecodeValue
  let pcFinal:=gpow (2 ^ layout.logBytecode - 1)
  let forms0:List (List Form):=tables.map fun _ ↦ [{},{},{}]
  let (forms1,total0):=accumulateSide tables forms0 0 layout.push pushLayout (fp (gpow 0) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2,total1):=accumulateSide tables forms1 1 layout.pull pullLayout
    (fp pcFinal memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3,total2):=accumulateSide tables forms2 2 layout.count countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  return ⟨claims,point,forms3,[total0,total1,total2]⟩
def tableWeights (heights:List ℕ) (equalityPoint point:List E):List E :=
  point.zipIdx.foldl (fun weights (challenge,coord) ↦
    let equality:=1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)
def tableTerms (constraintPowers formPowers point:List E) :
    List (Table × ℕ × List Form × E)→ℕ→E→VerifierProgram (E × List (List E × List E))
  | [],_,final => return (final,[])
  | (table,height,forms,weight) :: rest,cursor,final => do
    let evaluations ← VerifierProgram.readScalars table.width
    let summand:=dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints evaluations)
    let final:=final +
      weight * (summand + dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))
    let (final,rows) ← tableTerms constraintPowers formPowers point rest
      (cursor + table.nConstraints) final
    return (final,(point.take height,evaluations) :: rows)
def tableSumcheck (tables:List Table) (heights:List ℕ) (busForms:List (List Form))
    (constraintPowers formPowers equalityPoint:List E) (target:E):VerifierProgram
    (List (List E × List E)):=do
  let nRounds:=heights.foldl max 0
  let (challenges,claim) ← sumcheck target 4 (List.replicate nRounds none)
  let point:=challenges.reverse
  let weights:=tableWeights heights equalityPoint point
  let rows:=List.zip tables (List.zip heights (List.zip busForms weights))
  let (final,evaluations) ← tableTerms constraintPowers formPowers point rows 0 0
  VerifierProgram.require (final=claim)
  return evaluations
/-!
## The WHIR opening (`whir.rs`, `lib.rs:122-139`)
**Commitments.** The Rust reads a Merkle root as two scalars (`Digest::from_halves` of
`next_scalars(2)`, `whir.rs:177-178`) and opens it a level later with
`transcript.merkle(current_root, block_length, &queries, leaf_words)` (`whir.rs:196`). The
language's `commit height width` fixes the matrix shape when the root is read, so the shape is
computed from the ladder there:
* the stack's root (commitment `0`, read by `verify_execution` before the bus phase, `commitStack`)
  is opened at level `0`: `2^(log_n − folds[0] + rate_0)` leaves of `2^folds[0]` words;
* the root read at level `ℓ` (commitment `ℓ + 1`) is opened at level `ℓ + 1`:
  `2^(message_log_ℓ − folds[ℓ+1] + rate_{ℓ+1})` leaves of `3 · 2^folds[ℓ+1]` words.
Level `ℓ` therefore opens commitment `ℓ` (`VerifierProgram.queryOpenings ℓ`). The rows come back as
raw words; the level-0 reversal and the regrouping of deeper rows into `E` (`ext_row`) are the
program's.
`derive_config` is `LeanVM.Parameters.Whir.ladder`. `induced_weight` requires
`point.len() == message_log` (`whir.rs:112`); every glued claim is evaluated at
`point[fold_start..]`, the fold challenges from `fold_start` on and then the tail's, of length
`log_n − fold_start = message_log`, so the check always holds and is not repeated. The error after
the level loop (`WhirNoTerminalLevel`, `whir.rs:264`) is `VerifierProgram.fail` on an empty ladder,
which `derive_config` never returns.
-/
def sampleQueriesAux (depth:ℕ):ℕ→ℕ→VerifierProgram (List ℕ)
  | 0,_ => return []
  | fuel + 1,remaining =>
    if remaining=0 then return []
    else do
      let bits:=eToNat (← VerifierProgram.sampleChallenge)
      let n:=min (192 / depth) remaining
      let chunk:=(List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest ← sampleQueriesAux depth fuel (remaining - n)
      return chunk ++ rest
def sampleQueries (depth count:ℕ):VerifierProgram (List ℕ):=sampleQueriesAux depth count count
def extRow:List K→List E
  | c0 :: c1 :: c2 :: rest => E.ofLimbs c0 c1 c2 :: extRow rest
  | [c0,c1] => [E.ofLimbs c0 c1 0]
  | [c0] => [E.ofLimbs c0 0 0]
  | [] => []
def enforcedSum (rows:List (List E)) (folds queryWeights:List E):E :=
  let laneWeights:=eqKernel folds
  (List.zip queryWeights rows).foldl (fun total (w,row) ↦ total + w * dot row laneWeights) 0
def subspaceRootsAux:ℕ→E→List E→List E
  | 0,_,_ => []
  | n + 1,last,layer =>
    match layer.map fun value ↦ value ^ 2 + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAux n root rest
def subspaceRoots (logN:ℕ):List E :=
  1 :: subspaceRootsAux logN 1 ((List.range logN).map fun i ↦ eOfNat (2 ^ (i + 1)))
def inducedWeight (messageLog:ℕ) (queries:List ℕ) (queryWeights point:List E):E :=
  let roots:=subspaceRoots messageLog
  let inverses:=roots.map fun value ↦ if value=0 then 0 else value⁻¹
  (List.zip queryWeights queries).foldl (fun total (weight,query) ↦
    let product:=point.zipIdx.foldl (fun (acc:E × E) (challenge,coordinate) ↦
      (acc.1 * (1 + challenge * (1 + acc.2 * inverses.getD coordinate 0)),
        acc.2 ^ 2 + roots.getD coordinate 0 * acc.2)) (weight,eOfNat query)
    total + product.1) 0
structure GluedClaim where
  scalar:E
  foldStart:ℕ
  weightAt:List E→E
structure WhirState where
  runningQuad:List E
  folds:List E
  glued:List GluedClaim
def foldRounds:ℕ→WhirState→List E→VerifierProgram (WhirState × List E)
  | 0,s,levelFolds => return (s,levelFolds)
  | n + 1,s,levelFolds => do
    let challenge ← VerifierProgram.sampleChallenge
    let quad ← sumcheckRoundPoly 3 (polyEval s.runningQuad challenge) none
    foldRounds n { s with runningQuad:=quad,folds:=s.folds ++ [challenge] } (levelFolds ++
        [challenge])
def tailRounds:ℕ→List E→VerifierProgram (List E × E)
  | 0,_ => VerifierProgram.fail
  | n + 1,quad => do
    let challenge ← VerifierProgram.sampleChallenge
    let target:=polyEval quad challenge
    if n=0 then return ([challenge],target)
    else do
      let quad ← sumcheckRoundPoly 3 target none
      let (rest,target) ← tailRounds n quad
      return (challenge :: rest,target)
def glue (lam:E) (state:WhirState) (pending:List (List E × (List E→E))):WhirState :=
  (pending.foldl (fun (acc:WhirState × E) (intro,weightAt) ↦
    let scalar:=acc.2 * lam
    let state:=acc.1
    ({ state with
        runningQuad:=List.zipWith (fun q i ↦ q + scalar * i) state.runningQuad intro,
        glued:=state.glued ++ [⟨scalar,state.folds.length,weightAt⟩] },scalar)) (state,1)).1
def levelShape (messageLogBefore:ℕ) (level:Whir.Level) (width:ℕ):ℕ × ℕ :=
  (messageLogBefore - level.fold + level.logInvRate,width)
def whirLevels (logN laneFolds:ℕ) (evaluateBasis:List E→E) :
    ℕ→List Whir.Level→WhirState→VerifierProgram Unit
  | _,[],_ => VerifierProgram.fail
  | index,level :: rest,s => do
    let (s,levelFolds) ← foldRounds level.fold s []
    let messageLog:=logN - s.folds.length
    let (residual,pending) ← match rest with
      | [] => do
        let residual ← VerifierProgram.readScalars (2 ^ messageLog)
        pure (residual,([]:List (List E × (List E→E))))
      | next :: _ => do
        let (height,width):=levelShape messageLog next (3 * 2 ^ next.fold)
        VerifierProgram.readCommitment height width
        let oodPoint ← VerifierProgram.sampleChallenges messageLog
        let oodValue ← VerifierProgram.readScalar
        let intro ← sumcheckRoundPoly 3 oodValue none
        pure ([],[(intro,fun x ↦ eqEval oodPoint x)])
    VerifierProgram.grindProofOfWork Whir.queryGrindingBits
    let queries ← sampleQueries (messageLog + level.logInvRate) level.queries
    let lam ← VerifierProgram.sampleChallenge
    let queryWeights:=powers lam queries.length
    let words ← VerifierProgram.queryOpenings index queries
    let rows:List (List E) :=
      if index=0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced:=enforcedSum rows levelFolds queryWeights
    let intro ← sumcheckRoundPoly 3 enforced none
    let pending:=pending ++ [(intro,fun x ↦ inducedWeight messageLog queries queryWeights x)]
    let s:=glue lam s pending
    match rest with
    | [] => do
      let (tailFolds,target) ← tailRounds messageLog s.runningQuad
      let point:=s.folds ++ tailFolds
      let weight:=s.glued.foldl
        (fun weight claim ↦
          weight + claim.scalar * claim.weightAt (s.folds.drop claim.foldStart ++ tailFolds))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      let terminal:=weight * multilinearEval residual tailFolds
      VerifierProgram.require (terminal=target)
    | _ :: _ => whirLevels logN laneFolds evaluateBasis (index + 1) rest s
def verifyWhir (logN logInvRate:ℕ) (target:E) (evaluateBasis:List E→E):VerifierProgram
    Unit:=do
  let config ← liftOption (Whir.ladder logN logInvRate)
  let quad ← sumcheckRoundPoly 3 target none
  whirLevels logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨quad,[],[]⟩
def commitStack (logN logInvRate:ℕ):VerifierProgram Unit:=do
  let config ← liftOption (Whir.ladder logN logInvRate)
  match config with
  | [] => VerifierProgram.fail
  | level :: _ =>
    let (height,width):=levelShape logN level (2 ^ level.fold)
    VerifierProgram.readCommitment height width
def verifyStackedOpening (stackLog logInvRate:ℕ) (claims:List StackClaim):VerifierProgram
    Unit:=do
  let scales:=powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.2)))
    fun point ↦ dot scales (claims.map fun c ↦ c.1 point)
/-!
## Keccak, by GKR over its rounds (`keccak.rs`)
The protocol is `doc/leanvm/body/c-keccak-gkr.tex`; `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`
(`crates/verifier/src/hash.rs:11-49`) are `keccakRC`, `keccakRho`, `keccakPi` of `Keccak.lean`.
A claim is a weighted sum of the bits of one state per segment, the weight of bit `j` of instance
`i` of pack `y` (sixteen consecutive steps) in segment `m` being
`eq(point, (y, m)) · weights[j] · mu[i]`; each layer turns a claim on the states after a round into
one on the states before it.
**Representation.**
* The Rust tabulates the embedding, `RMFE_EMBED` and `RMFE_PROJECT` (`keccak.rs:22-46`); it is
  derived here (`rmfe`), from integer polynomials over `GF(2)` as natural numbers, bit `i` the
  coefficient of `x^i`. Their loops are bounded by fuel: `carryless a b` by `b` (each step halves
  `b`), `carrylessDivmod a f` by the bit length of `a` plus one (each step lowers the bit length of
  the remainder when `f ≠ 0`; `f = 0` is never passed).
* A factor's inverse is the first `g` in `1 .. 2^degree - 1` that inverts the cofactor modulo the
  factor, by `List.find?`, `0` if none (every factor of `rmfeFactors` is irreducible, so one is
  found).
* The weight array `g` of `linear_transpose` is an array here, set where the Rust sets it.
-/
def embedBits:ℕ:=24
def productBits:ℕ:=2 * embedBits - 1
def rmfeFactors:List (ℕ × ℕ) :=
  [(0b10,1),(0b11,1),(0b1011,2),(0b1101,2),(0b100101,3),(0b101001,3),(0b101111,3)]
def carrylessAux:(fuel a b out:ℕ)→ℕ
  | 0,_,_,out => out
  | fuel + 1,a,b,out =>
    if b=0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2=1 then out ^^^ a else out)
def carryless (a b:ℕ):ℕ:=carrylessAux b a b 0
def carrylessDivmodAux:(fuel f quotient a:ℕ)→ℕ × ℕ
  | 0,_,quotient,a => (quotient,a)
  | fuel + 1,f,quotient,a =>
    if a≠0∧bitLength f≤bitLength a then
      let shift:=bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient,a)
def carrylessDivmod (a f:ℕ):ℕ × ℕ:=carrylessDivmodAux (bitLength a + 1) f 0 a
def bitParity (n:ℕ):ℕ:=((List.range (bitLength n)).countP fun i ↦ n.testBit i) % 2
def rmfeModulus:ℕ :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f
def rmfeFactor (modulus f bits:ℕ):List ℕ × List ℕ :=
  let cofactor:=(carrylessDivmod modulus f).1
  let degree:=bitLength f - 1
  let inverse:=(((List.range (2 ^ degree)).drop 1).find? fun g ↦
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2=1).getD 0
  let lift:=(carrylessDivmod (carryless cofactor inverse) modulus).2
  let residues:List ℕ:=if bits=1 then [1] else if bits=2 then [0b11,0b10]
    else [0b011,0b010,0b110]
  let embed:=residues.map fun r ↦ (carrylessDivmod (carryless lift r) modulus).2
  let masks:=(List.range productBits).foldl (fun masks c ↦
    let g:=(carrylessDivmod (1 <<< c) f).2
    let atZero:=g % 2
    let atOne:=bitParity g
    let values:List ℕ:=if bits=1 then [if f=0b10 then atZero else atOne]
      else if bits=2 then [atZero,atOne] else [atZero,atOne,g >>> 4]
    List.zipWith (fun mask value ↦ mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed,masks)
def rmfe:List ℕ × List ℕ :=
  let (embed,project):=rmfeFactors.foldl (fun (acc:List ℕ × List ℕ) (f,bits) ↦
    let (e,p):=rmfeFactor rmfeModulus f bits
    (acc.1 ++ e,acc.2 ++ p)) ([],[])
  (embed ++ [rmfeModulus],project ++ [1 <<< (productBits - 1)])
def rmfeEmbed:List ℕ:=rmfe.1
def rmfeProject:List ℕ:=rmfe.2
structure KeccakClaim where
  value:E
  mu:List E
  point:List E
  weights:List E
  deriving Inhabited
def keccakAlong (j k:ℕ):ℕ :=
  let lane:=j / 64
  let z:=j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
def keccakLinearTranspose (w:List E):List E :=
  let w:=w.toArray
  let g:Array E:=(List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns:Array E:=((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0
def keccakInstanceWeights (s:E):List E :=
  let sPowers:=powers s embedBits
  rmfeEmbed.map fun e ↦
    sumE ((List.range embedBits).filterMap fun b ↦
      if e.testBit b then some (sPowers.getD b 0) else none)
def keccakPackRounds:List E→E→E→VerifierProgram (E × E × List E)
  | [],value,scale => return (value,scale,[])
  | r :: rs,value,scale => do
    let message ← sumcheckRoundPoly 3 value (some r)
    let challenge ← VerifierProgram.sampleChallenge
    let (value,scale,point) ← keccakPackRounds rs
      ((1 + r + challenge) * polyEval message challenge) (scale * (1 + r + challenge))
    return (value,scale,challenge :: point)
def verifyKeccakLayer (logSteps step:ℕ) (claim:KeccakClaim):VerifierProgram KeccakClaim:=do
  let packBits:=logSteps - 4
  let product ← VerifierProgram.readScalars productBits
  let projected:=sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m,mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments:=eqKernel (claim.point.drop packBits)
  let iota:=sumE ((List.range keccakSegments).map fun segment ↦
    let constant:=keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  VerifierProgram.require (projected + iota * sumE claim.mu=claim.value)
  let s ← VerifierProgram.sampleChallenge
  let mu:=keccakInstanceWeights s
  let kappa:=sumE mu
  let (value,scale,point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint,value) ← sumcheck value 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let eq:=eqKernel localPoint
  let t0:=t.getD 0 0
  let t1:=t.getD 1 0
  let t2:=t.getD 2 0
  VerifierProgram.require
    (scale * dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2)=value)
  let beta ← VerifierProgram.sampleChallenge
  let weights:=(List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2),mu,point,keccakLinearTranspose weights⟩
def keccakLayers (logSteps:ℕ):List ℕ→KeccakClaim→VerifierProgram KeccakClaim
  | [],claim => return claim
  | step :: steps,claim => do
    let claim ← verifyKeccakLayer logSteps step claim
    keccakLayers logSteps steps claim
def keccakSlotWeights (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ):List (List E) :=
  let segments:=eqKernel (claim.point.drop (logSteps - 4))
  let weights:=claim.weights.toArray
  let rows:Array (Array E):=(List.range count).foldl (fun rows segment ↦
    (List.range keccakBits).foldl (fun rows j ↦
      rows.modify (25 * (first + segment) + j / 64) fun row ↦
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ qkeccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList
def keccakOpen (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ) (value:E) :
    VerifierProgram (List E × List E × E):=do
  let (slot,value) ← sumcheck value 3 (List.replicate qkeccakSlotBits none)
  let rows:=slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) (keccakSlotWeights logSteps claim first count)
  return (slot,rows.headD [],value)
def keccakFirstClaim (inst segment lanePoint output:List E) (committed:E):KeccakClaim :=
  let lanes:=eqKernel lanePoint
  let weights:=(List.range keccakBits).map fun j ↦ lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
  let last:=(eqKernel segment).getD (keccakSegments - 1) 0 * dot (lanes.take 25) output
  ⟨committed + last,eqKernel (inst.take 4),inst.drop 4 ++ segment,weights⟩
def verifyKeccak (logSteps:ℕ) (inst output:List E):VerifierProgram
    (List ColumnClaim × List E × List E):=do
  let packBits:=logSteps - 4
  let rLow:=inst.take 4
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanePoint ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← if 1 < keccakSegments then VerifierProgram.readScalar else pure 0
  let first:=keccakFirstClaim inst segment lanePoint output committed
  let claim ← keccakLayers logSteps (List.range keccakDepth) first
  let outputs ← if 1 < keccakSegments then do
      let (slot,weights,value) ← keccakOpen logSteps first 1 (keccakSegments - 1) committed
      let word ← VerifierProgram.readScalar
      VerifierProgram.require (weights.headD 0 * word=value)
      pure [(⟨qkeccak,rLow ++ inst.drop 4 ++ slot,word⟩:ColumnClaim)]
    else pure []
  let (low,value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot,weights,value) ← keccakOpen logSteps claim 0 keccakSegments value
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (multilinearEval claim.mu low * dot weights slices=value)
  return (outputs,low ++ claim.point.take packBits ++ slot,slices)
def ringMapShifts:List ℕ:=[32,16,8,4,2,1]
def phiMap (value:E) (challenges:List E):E :=
  (List.zip challenges ringMapShifts).foldl
    (fun value (challenge,shift) ↦ value + challenge * value ^ (2 ^ shift)) value
def ringWeight (r rPrime coefficients:List E):E :=
  (coefficients.foldl (fun (acc:E × List E) c ↦
    let product:=(List.zip acc.2 rPrime).foldl
      (fun product (value,challenge) ↦ product * (1 + value + challenge)) c
    (acc.1 + product,acc.2.map (· ^ 2))) (0,r)).1
def ringCoefficients (challenges:List E):List E :=
  (List.range kBits).map fun k ↦
    ((List.zip challenges ringMapShifts).filter fun (_,s) ↦ k &&& s≠0).foldl
      (fun acc (f,s) ↦ acc * f ^ (2 ^ (k % s))) 1
def ringSwitch (point s:List E):VerifierProgram (E × (List E→E)):=do
  let challenges ← VerifierProgram.sampleChallenges ringMapShifts.length
  let coefficients:=ringCoefficients challenges
  let target:=polyEval (s.map (phiMap · challenges)) gen
  return (target,fun rPrime ↦ ringWeight point rPrime coefficients)
open LeanVM.Semantics LeanVM.Protocol.KeccakHash
/-! ## From `LeanVM.Facts.Verifier`
Ported from leanVM `formal/lean_vm/LeanVM/Facts/Verifier.lean` (lines 36-63): the selector-point
facts, `yE`, `packBits`, `pack`. Its `KECCAK` slot facts (leanISA layout), `seed` and `verify` (the
deployed duplex verifier) are not ported. -/
theorem selectorPoint_drop (selector length v:ℕ) :
    (selectorPoint selector length).drop v=selectorPoint (selector >>> v) (length - v):=by
  apply List.ext_getElem (by simp [selectorPoint])
  intro i _ _
  simp [selectorPoint,Nat.shiftRight_add]
theorem Placement.stackPoint_eq_drop (p:Placement) (point:List E) (stackLog:ℕ) :
    p.stackPoint point stackLog =
      point ++ (selectorPoint p.index stackLog).drop p.variableCount:=by
  rw [selectorPoint_drop,Placement.stackPoint]
def yE:E:=E.ofLimbs 0 1 0
def packBits:ℕ:=4
def pack:ℕ:=16
theorem pack_eq:pack=2 ^ packBits:=rfl
end LeanVM.Protocol.Verifier
end
