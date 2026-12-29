import LvmFieldE
import LvmParams
/-!
# The decision `F`: verifier arithmetic and the stream reader
Two parts.
**Verifier arithmetic** (ported from leanVM `formal/Statement/LeanVmVerifier.lean`, Part 3,
"Verifier arithmetic", `:427-516`, itself a transcription of `crates/verifier/src/field.rs` and
`multilinear.rs`): the same functions with the same names, over `Lvm.FE` (= `E`, WP-1) instead of
leanVM's `E`. leanVM's `ofK` is `FE.ofK`, its `eOfNat n` (the Rust's `E::new(n, 0, 0)`, `n < 2^64`)
is `eOfNat`, its generator `gen = x` is `gen`. leanVM's helper tests
(`lean_vm/tests/LeanVMTests/Protocol/Verifier/Helpers.lean`, values of the Rust verifier at its
pin) are replayed on this port by the compiled test in `logs/` (WP-11a report).
**The stream reader** (`DM`). `F` reads the stream `Σ = tagTrace ‖ traceBytes tr` (LvmDriver) in
schedule order through a cursor: `ent` is the byte offset of the next trace entry, `msg` the
message bytes of that entry (an FS query) read so far. An FS entry is
`enc64 |q| (8) ‖ st (32) ‖ msg ‖ answer (32)`, a leaf entry `enc64 |q| ‖ row ‖ answer`, a node
entry 104 B. `readE` takes the next 24 message bytes; `sampleE` takes the answer that follows
the message (lanes 0–2 as an `E` element) and moves to the next entry; `positionsR` takes `⌈t/8⌉`
answers' bit fields (after `grindPreR`, `powCheckR`: a level's proof of
work, PI-GRIND); `openingR` returns the rows' offsets and skips the paths. The cursor never
reads a length lane: every offset is fixed by `F`'s own sequence of reads, which is the
schedule's (`LvmSchedule`). Checks do not stop the reading: `require` clears a flag, so `F`'s
reading is the same on every stream (a static shape, as the circuit's).
-/
set_option autoImplicit false
namespace Lvm
/-- The generator `x` of `K^×` in `E` (leanVM `gen`, `layout.rs:114`). -/
def gen:FE:=FE.ofK FK.x
def eOfNat (n:Nat):FE:=FE.ofK ⟨n.toUInt64⟩
def kToNat (a:FK):Nat:=a.val.toNat
def eToNat (e:FE):Nat:=kToNat e.c₀ + 2 ^ 64 * kToNat e.c₁ + 2 ^ 128 * kToNat e.c₂
def gpow (index:Nat):FE:=gen ^ index
def sumE (values:List FE):FE:=values.foldl (· + ·) 0
def prodE (values:List FE):FE:=values.foldl (· * ·) 1
def powersFrom (acc base:FE):Nat→List FE
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count
def powers (base:FE) (count:Nat):List FE:=powersFrom 1 base count
def eqKernel (point:List FE):List FE :=
  point.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) [1]
def eqKernelA (point:List FE):Array FE :=
  point.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) #[1]
def foldPairs (r:FE):List FE→List FE
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []
def multilinearEval (mle point:List FE):FE :=
  (point.foldl (fun cur r => foldPairs r cur) mle).headD 0
def bitLength (n:Nat):Nat:=if n=0 then 0 else Nat.log2 n + 1
def log2Ceil (value:Nat):Nat:=bitLength (value - 1)
def eqEval (left right:List FE):FE :=
  (List.zipWith (fun x z => 1 + x + z) left right).foldl (· * ·) 1
def dot (left right:List FE):FE :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0
def paddingWeight (point:List FE) (n:Nat):FE :=
  (1 + eOfNat ((n >>> point.length) % 2)) *
    point.zipIdx.foldl (fun pad (r,k) =>
      let b:=eOfNat ((n >>> k) % 2)
      (1 + b) * r + (1 + b + r) * pad) 1
def indexMleFrom (generatorPower:FE):List FE→FE→FE
  | [],acc => acc
  | r :: rs,acc => indexMleFrom (generatorPower ^ 2) rs (acc * (1 + r * (1 + generatorPower)))
def indexMle (point:List FE):FE:=indexMleFrom gen point 1
def polyEval (coefficients:List FE) (point:FE):FE :=
  coefficients.foldr (fun c acc => acc * point + c) 0
def selectorPoint (selector length:Nat):List FE :=
  (List.range length).map fun bit => eOfNat ((selector >>> bit) % 2)
structure Placement where
  variableCount:Nat
  index:Nat
  deriving Inhabited,DecidableEq,Repr
def Placement.stackPoint (p:Placement) (point:List FE) (stackLog:Nat):List FE :=
  point ++ selectorPoint (p.index >>> p.variableCount) (stackLog - p.variableCount)
def Placement.eqAbove (p:Placement) (point:List FE):FE :=
  eqEval (selectorPoint (p.index >>> p.variableCount) (point.length - p.variableCount))
    (point.drop p.variableCount)
abbrev StackClaim:Type:=(List FE→FE) × FE
structure BlockClaim where
  block:Placement
  weight:List FE→FE
  value:FE
def BlockClaim.point (block:Placement) (z:List FE) (v:FE):BlockClaim :=
  ⟨block,eqEval z,v⟩
/-- The claim on the stack (leanVM `ColumnClaim.onStack`, `ringSwitchClaim`): the block's weight
times the selector of the coordinates above it. -/
def BlockClaim.onStack (c:BlockClaim):StackClaim :=
  (fun x => c.block.eqAbove x * c.weight (x.take c.block.variableCount),c.value)
structure Form where
  terms:List (List Nat × FE):=[]
  deriving Inhabited
def addTerm:List (List Nat × FE)→List Nat→FE→List (List Nat × FE)
  | [],m,c => [(m,0 + c)]
  | (m',c') :: rest,m,c => if m'=m then (m',c' + c) :: rest else (m',c') :: addTerm rest m c
def Form.addScaled (f other:Form) (weight:FE):Form :=
  ⟨other.terms.foldl (fun acc t => addTerm acc t.1 (weight * t.2)) f.terms⟩
def Form.value (f:Form) (column:Nat→FE):FE :=
  sumE (f.terms.map fun t => t.1.foldl (fun acc i => acc * column i) t.2)
def Form.const (value:FE):Form:=⟨[([],value)]⟩
def Form.col (index:Nat) (exponent:Nat:=0):Form:=⟨[([index],gpow exponent)]⟩
structure RS where
  ent:Nat
  msg:Nat
  ok:Bool
  deriving Inhabited,Repr
abbrev DM:=ReaderT ByteArray (StateM RS)
def laneAt (b:ByteArray) (o:Nat):UInt64 :=
  let g (i:Nat):UInt64:=(b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7
@[inline] def kAt (b:ByteArray) (o:Nat):FK:=⟨laneAt b o⟩
@[inline] def feAt (b:ByteArray) (o:Nat):FE:=⟨kAt b o,kAt b (o + 8),kAt b (o + 16)⟩
def RS.start:RS:=⟨1 + 47 + (8 + (32 + headerBytes - 8) + 32),0,true⟩
def headerAt (j:Nat):Nat:=1 + 47 + 8 + 32 + (j - 8)
namespace DM
@[inline] def require (c:Bool):DM Unit:=modify fun s => { s with ok:=c && s.ok }
@[inline] def readE:DM FE:=fun b s => (feAt b (s.ent + 40 + s.msg),{ s with msg:=s.msg + 24 })
def readEs:Nat→DM (List FE)
  | 0 => pure []
  | n + 1 => do
    let x ← readE
    let xs ← readEs n
    pure (x :: xs)
@[inline] def skip (n:Nat):DM Unit:=modify fun s => { s with msg:=s.msg + n }
@[inline] def answerAt:DM Nat:=fun _ s => (s.ent + 40 + s.msg,{ s with ent:=s.ent + 72 + s.msg,msg:=0 })
@[inline] def sampleE:DM FE:=do
  let o ← answerAt
  let b ← read
  pure (feAt b o)
def samples:Nat→DM (List FE)
  | 0 => pure []
  | n + 1 => do
    let x ← sampleE
    let xs ← samples n
    pure (x :: xs)
/-- The positions of an oracle: `⌈t/8⌉` answers, 8 bit fields of `height` bits each, low first
(BLUEPRINT §2.2; leanVM `sample_queries` draws `192 / depth` per sample instead). -/
def positionsAux (h:Nat):(n rem:Nat)→DM (List Nat)
  | 0,_ => pure []
  | n + 1,rem => do
    let x ← sampleE
    let bits:=eToNat x
    let cnt:=min positionsPerAnswer rem
    let ps:=(List.range cnt).map fun j => (bits >>> (j * h)) % 2 ^ h
    let rest ← positionsAux h n (rem - cnt)
    pure (ps ++ rest)
def positionsR (L:Level):DM (List Nat) :=
  positionsAux L.height ((L.t + positionsPerAnswer - 1) / positionsPerAnswer) L.t
def powOKR (g:Nat) (c:FE):Bool:=decide (eToNat c < 2 ^ (192 - g))
def grindPreR (g:Nat):DM Unit :=
  if g=0 then pure () else do
    let _ ← sampleE
    let _ ← readE
    pure ()
def powCheckR (g:Nat):DM Unit :=
  if g=0 then pure () else do
    let c ← sampleE
    require (powOKR g c)
def openingAux (L:Level):Nat→DM (List Nat)
  | 0 => pure []
  | n + 1 => do
    let o ← fun _ s => (s.ent + 8,{ s with ent:=s.ent + 40 + L.row + 104 * L.path })
    let rest ← openingAux L n
    pure (o :: rest)
def openingR (L:Level):DM (List Nat):=do
  modify fun s => { s with ok:=s.ok && s.msg == 0 }
  openingAux L L.t
end DM
def DM.runOn {α:Type} (m:DM α) (sig:ByteArray):α × RS:=(m sig).run RS.start
end Lvm
