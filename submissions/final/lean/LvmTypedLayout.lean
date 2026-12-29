import LvmLoopInterp
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
abbrev xVars:ℕ:=20
abbrev yVars:ℕ:=21
inductive YSrc where
  | com
  | sflat
  | pub
  | sigma
  | ks
  | qlt
  | one
  deriving DecidableEq,Repr,Inhabited
structure YReg where
  base:ℕ
  log:ℕ
  src:YSrc
  deriving DecidableEq,Repr,Inhabited
inductive CSrc where
  | slot (s:ℕ)
  | load (args:List Addr)
  | alias (tgt:List ℕ)
  deriving DecidableEq,Repr,Inhabited
structure RChunk where
  s0:ℕ
  n:ℕ
  bases:List ℕ
  deriving DecidableEq,Repr,Inhabited
structure DReg where
  ty:Ty
  lo:ℕ
  n:ℕ
  bases:List ℕ
  lanes:ℕ:=1
  laneBases:List ℕ:=[]
  deriving DecidableEq,Repr,Inhabited
def DReg.word (d:DReg) (n m:ℕ):ℕ :=
  if d.lanes≤1 then d.bases.getD m 0 + (n - d.lo)
  else d.laneBases.getD ((n - d.lo) % d.lanes) 0 + (n - d.lo) / d.lanes
structure BLay where
  dims:List ℕ
  stK:ℕ
  stE:ℕ
  twK:ℕ
  twE:ℕ
  srcK:List CSrc
  srcE:List CSrc
  chK:List RChunk
  chE:List RChunk
  cr:List (Option ℕ)
  deriving DecidableEq,Repr,Inhabited
namespace BLay
variable (B:BLay)
def l:ℕ:=B.dims.sum
def st:Ty→ℕ
  | .K => B.stK
  | .E => B.stE
def tw:Ty→ℕ
  | .K => B.twK
  | .E => B.twE
def src:Ty→List CSrc
  | .K => B.srcK
  | .E => B.srcE
def ch:Ty→List RChunk
  | .K => B.chK
  | .E => B.chE
def slotWord (τ:Ty) (s jf m:ℕ):ℕ :=
  match (B.ch τ).find? fun c ↦ decide (c.s0≤s∧s < c.s0 + c.n) with
  | some c => c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0
end BLay
inductive AOp where
  | word (base stride:ℕ)
  | cell (a:Addr)
  | one
  deriving DecidableEq,Repr,Inhabited
structure ARow where
  ops:List (ℕ × AOp × FE)
  deriving Inhabited
structure ABlk where
  l:ℕ
  rows:List ARow
  deriving Inhabited
structure XChunk where
  blk:ℕ
  l:ℕ
  r0:ℕ
  n:ℕ
  base:ℕ
  deriving DecidableEq,Repr,Inhabited
def XChunk.top (c:XChunk):ℕ:=c.base + c.n * 2 ^ c.l
structure Lay where
  nInK:ℕ
  nInE:ℕ
  inp:List DReg
  dense:List DReg
  blocks:List BLay
  aux:List ABlk
  xs:List XChunk
  one:ℕ
  yregs:List YReg
  cst:List (ℕ × List FK):=[]
  inl:List (ℕ × ℕ × Bool):=[]
  deriving Inhabited
namespace Lay
variable (lay:Lay)
def cst? (n:ℕ):Option FK :=
  (lay.cst.find? fun r ↦ decide (r.1≤n∧n < r.1 + r.2.length)).map fun r ↦ r.2.getD (n - r.1) 0
def dreg? (τ:Ty) (n:ℕ):Option DReg :=
  (lay.dense ++ lay.inp).find? fun d ↦ d.ty == τ && decide (d.lo≤n∧n < d.lo + d.n)
def wordD (τ:Ty) (n m:ℕ):ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => 0
def owner? (τ:Ty) (n:ℕ):Option ℕ :=
  (List.range lay.blocks.length).find? fun b ↦
    let B:=lay.blocks.getD b default
    decide (B.st τ≤n∧n < B.st τ + B.tw τ * 2 ^ B.l)
def wordC (B:BLay) (τ:Ty) (n s jf m:ℕ):ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => B.slotWord τ s jf m
def wordK (n:ℕ):ℕ :=
  match lay.owner? .K n with
  | some b =>
    let B:=lay.blocks.getD b default
    let off:=n - B.stK
    match B.srcK.getD (off % B.twK) default with
    | .slot s => lay.wordC B .K n s (off / B.twK) 0
    | .alias tgt => lay.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => lay.wordD .K n 0
def wordE (n m:ℕ):ℕ :=
  match lay.owner? .E n with
  | some b =>
    let B:=lay.blocks.getD b default
    let off:=n - B.stE
    match B.srcE.getD (off % B.twE) default with
    | .slot s => lay.wordC B .E n s (off / B.twE) m
    | .load args => lay.wordK ((args.getD m default).at (unflat B.dims (off / B.twE)))
    | .alias _ => 0
  | none => lay.wordD .E n m
def word:Ty→ℕ→ℕ→ℕ
  | .K,n,_ => lay.wordK n
  | .E,n,m => lay.wordE n m
def xchunk? (b r:ℕ):Option XChunk :=
  lay.xs.find? fun c ↦ c.blk == b && decide (c.r0≤r∧r < c.r0 + c.n)
def slotR (b r jf:ℕ):ℕ :=
  match lay.xchunk? b r with
  | some c => c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0
def slot (b t jf:ℕ):ℕ :=
  match (lay.blocks.getD b default).cr.getD t none with
  | some r => lay.slotR b r jf
  | none => 0
def auxSlot (k r j:ℕ):ℕ:=lay.slotR (lay.blocks.length + k) r j
end Lay
def memOf (lay:Lay) (z:ℕ→FK):Mem :=
  ⟨fun n ↦ (lay.cst? n).getD (z (lay.wordK n)),fun n ↦
    FE.ofK (z (lay.wordE n 0)) + FE.y * FE.ofK (z (lay.wordE n 1)) +
      FE.y * FE.y * FE.ofK (z (lay.wordE n 2))⟩
def Row.isCon (r:Row):Bool :=
  match r.op with
  | .muladd => true
  | .lin .. => true
  | .assert0 => true
  | .fixmul => true
  | .e2 _ false => true
  | _ => false
def srcOk (r:Row) (size nInK:ℕ):CSrc→Bool
  | .slot _ => r.op.kind != .loadE
  | .load args => r.op.kind == .loadE && r.ty == .E && args == r.args && args.all (·.ty == .K)
  | .alias tgt => r.op.kind == .readd && r.ty == .K && tgt.length == size && tgt.all (· < nInK)
def tplOk (size nInK:ℕ):List Row→List (Option ℕ)→List CSrc→List CSrc→ℕ→Bool
  | [],cr,sK,sE,_ => cr.isEmpty && sK.isEmpty && sE.isEmpty
  | _ :: _,[],_,_,_ => false
  | r :: rs,c :: cr,sK,sE,rC =>
    let okC:=c == (if Row.isCon r then some rC else none)
    let rC':=if Row.isCon r then rC + 1 else rC
    match r.writes,sK,sE with
    | some .K,s :: sK',_ => okC && srcOk r size nInK s && tplOk size nInK rs cr sK' sE rC'
    | some .E,_,s :: sE' => okC && srcOk r size nInK s && tplOk size nInK rs cr sK sE' rC'
    | none,_,_ => okC && tplOk size nInK rs cr sK sE rC'
    | _,_,_ => false
def nCon (B:Block):ℕ:=(B.tpl.filter Row.isCon).length
def chunksCover (l:ℕ):List XChunk→ℕ→ℕ→Bool
  | [],r,n => r == n
  | c :: cs,r,n => c.l == l && c.r0 == r && 0 < c.n && chunksCover l cs (r + c.n) n
def xsSorted:List XChunk→Bool
  | [] => true
  | [c] => decide (c.top≤2 ^ xVars)
  | c :: c' :: cs => decide (c.top≤c'.base) && xsSorted (c' :: cs)
def yregsSorted:List YReg→Bool
  | [] => true
  | [r] => decide (r.base % 2 ^ r.log=0∧r.base + 2 ^ r.log≤2 ^ yVars)
  | r :: r' :: rs => decide (r.base % 2 ^ r.log=0∧r.base + 2 ^ r.log≤r'.base) && yregsSorted (r' :: rs)
def dregFits (d:DReg):Bool :=
  if d.lanes≤1 then d.bases.length == d.ty.limbs && d.bases.all fun b ↦ decide (b + d.n≤2 ^ yVars)
  else d.ty == .K && d.n % d.lanes == 0 && d.laneBases.length == d.lanes &&
    d.laneBases.all fun b ↦ decide (b + d.n / d.lanes≤2 ^ yVars)
def chFits (l:ℕ) (τ:Ty) (c:RChunk):Bool :=
  c.bases.length == τ.limbs && c.bases.all fun b ↦ decide (b + c.n * 2 ^ l≤2 ^ yVars)
def blocksOk (nInK:ℕ) (xs:List XChunk):ℕ→ℕ→ℕ→List BLay→List Block→Bool
  | _,_,_,[],[] => true
  | b,sK,sE,B :: Bs,Bq :: Bqs =>
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == Bq.tw .K && B.twE == Bq.tw .E &&
      tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (xs.filter (·.blk == b)) 0 (nCon Bq) &&
      blocksOk nInK xs (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _,_,_,_,_ => false
def aopFits (l:ℕ):AOp→Bool
  | .word base stride => decide (base + stride * (2 ^ l - 1) < 2 ^ yVars)
  | _ => true
def auxOk (xs:List XChunk):ℕ→List ABlk→Bool
  | _,[] => true
  | k,A :: As =>
    A.rows.all (fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFits A.l e.2.1) &&
      chunksCover A.l (xs.filter (·.blk == k)) 0 A.rows.length && auxOk xs (k + 1) As
def cstMiss (cst:List (ℕ × List FK)) (lo hi:ℕ):Bool:=cst.all fun r ↦ hi < r.1 || r.1 + r.2.length≤lo
def cstOk (cst:List (ℕ × List FK)) (nInK:ℕ) (blocks:List BLay) (Qb:List Block):Bool :=
  cst.all (fun r ↦ decide (r.1 + r.2.length≤nInK)) &&
    (Qb.all fun B ↦ B.tpl.all fun r ↦ r.op.kind != .loadE || r.args.all fun a ↦
      cstMiss cst a.base (a.base + dot a.strides (B.dims.map fun d ↦ 2 ^ d - 1))) &&
    blocks.all fun B ↦ B.srcK.all fun s ↦ match s with
      | .alias tgt => tgt.all fun n ↦ cstMiss cst n n
      | _ => true
namespace Lay
variable (lay:Lay)
def okB (Q:Program):Bool :=
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOk lay.nInK lay.xs 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOk lay.xs lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOk lay.cst lay.nInK lay.blocks Q.blocks
def Ok (Q:Program):Prop:=lay.okB Q=true
instance (Q:Program):Decidable (lay.Ok Q):=inferInstanceAs (Decidable (lay.okB Q=true))
end Lay
end Lvm.Typed
