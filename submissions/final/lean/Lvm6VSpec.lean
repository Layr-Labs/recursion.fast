import RecursionFast.Contract.Relation
import LvmCompileCodec
import LvmVCore
import LvmDriver

-- Lvm6VSched.lean
section
namespace Lvm6.V
structure Lev where
  ht:Nat
  lv:Nat
  wd:Nat
  oc:Nat
  t:Nat
deriving Inhabited,DecidableEq,Repr
namespace Lev
def per (l:Lev):Nat:=128 / l.ht
def draws (l:Lev):Nat:=max 1 ((l.t + l.per - 1) / l.per)
def path (l:Lev):Nat:=l.ht - l.lv
def lb (l:Lev):Nat:=8 * min l.oc l.wd
def cnts (l:Lev):List Nat:=(List.range l.draws).map fun j => min l.per (l.t - j * l.per)
end Lev
inductive Item
  | E (k:Nat)
  | K (k:Nat)
  | cap (i:Nat)
  | G (g:Nat)
  | D (k:Nat)
  | B
  | pos (i g:Nat)
  | «open» (i:Nat)
deriving Inhabited,DecidableEq,Repr
def rep (m:Nat) (xs:List Item):List Item:=(List.replicate m xs).flatten
def R (n g:Nat):List Item:=[.E n,.G g]
def s61:List Item:=[.cap 0,.B,.G 18,.D 24,.E 1]
def layer (eq:Nat):List Item:=[.E 47,.G 6] ++ rep eq (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3,.G 2]
def s62:List Item :=
  [.K 4,.G 5,.D 17,.E 8,.G 1,.E 21,.G 3,.D 5,.E 1] ++ rep 12 (layer 16) ++
    rep 6 (R 2 2) ++ [.E 1] ++ rep 11 (R 2 2) ++ [.E 64]
def s63core:List Item :=
  [.G 3,.D 5,.E 1] ++ rep 12 (layer 10) ++ rep 6 (R 2 2) ++ [.E 1] ++ rep 10 (R 2 2) ++ [.E 64]
def s65:List Item:=[.B,.G 17,.D 32]
def foldR:List Item:=[.E 4,.G 10,.D 1]
def lvlG (i fold nu gOod gq:Nat):List Item :=
  rep fold foldR ++ [.E fold,.cap (i + 1),.B,.G gOod,.D (nu - 1),.E 1,.pos i gq,.D 1,.open i]
def lvl (i fold nu gq:Nat):List Item:=lvlG i fold nu 18 gq
def s66:List Item :=
  lvl 0 6 19 19 ++ lvl 1 4 15 17 ++ lvl 2 4 11 18 ++ lvl 3 4 7 17 ++
    rep 4 foldR ++ [.E 12,.pos 4 13,.open 4] ++ rep 3 (R 2 2)
def levOf (L:List Lev) (ht w:Nat):Option Lev:=L.find? fun l => l.ht == ht && l.wd == w
def capOfL (L:List Lev) (ht w:Nat):Nat:=((levOf L ht w).map Lev.lv).getD 0
def occL (L:List Lev) (ht w:Nat):Nat:=((levOf L ht w).map Lev.oc).getD w
def widthsI:Item→List Nat
  | .E k => (List.replicate k [16]).flatten
  | .K k => (List.replicate k [8]).flatten
  | .G _ => [8]
  | .pos _ _ => [8]
  | _ => []
def widths:List Item→List Nat
  | [] => []
  | it :: r => widthsI it ++ widths r
def rwOf (s:List Item) (n:Nat):Nat:=(widths s).getD n 8
theorem mem_widths {s:List Item} {x:Nat} (h:x∈widths s):x=8∨x=16:=by
  induction s with
  | nil => simp [widths] at h
  | cons it r ih =>
    simp only [widths,List.mem_append] at h
    rcases h with h | h
    · cases it <;> simp [widthsI] at h <;> omega
    · exact ih h
theorem rwOf_pos (s:List Item) (n:Nat):0 < rwOf s n:=by
  unfold rwOf
  rw [List.getD_eq_getElem?_getD]
  cases h:(widths s)[n]? with
  | none => simp
  | some x =>
    have:=mem_widths (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega
def levsOK (L:List Lev):Bool:=L.all fun l => levOf L l.ht l.wd == some l
section Counts
variable (L:List Lev)
def bytesI:Item→Nat
  | .E k => 16 * k
  | .K k => 8 * k
  | .cap i => 32 * 2 ^ (L.getD i default).lv
  | .G _ => 8
  | .D _ => 0
  | .B => 0
  | .pos _ _ => 8
  | .open i => (L.getD i default).t * ((L.getD i default).lb + 32 * (L.getD i default).path)
def queriesI:Item→Nat
  | .E _ => 0
  | .K _ => 0
  | .cap _ => 0
  | .G _ => 1
  | .D k => k
  | .B => 1
  | .pos i _ => (L.getD i default).draws
  | .open i => (L.getD i default).t * (1 + (L.getD i default).path)
def noncesI:Item→Nat
  | .G _ => 1
  | .pos _ _ => 1
  | _ => 0
def bytesOf (s:List Item):Nat:=(s.map (bytesI L)).sum
def queriesOf (s:List Item):Nat:=(s.map (queriesI L)).sum
def noncesOf (s:List Item):Nat:=(s.map noncesI).sum
def fsLensAux:List Item→Nat→List Nat
  | [],_ => []
  | .E k :: r,b => fsLensAux r (b + 16 * k)
  | .K k :: r,b => fsLensAux r (b + 8 * k)
  | .cap i :: r,b => fsLensAux r (b + 32 * 2 ^ (L.getD i default).lv)
  | .G _ :: r,b => (32 + b + 8) :: fsLensAux r 0
  | .D 0 :: r,b => fsLensAux r b
  | .D (k + 1) :: r,b => (32 + b) :: List.replicate k 32 ++ fsLensAux r 0
  | .B :: r,b => (32 + b) :: fsLensAux r 0
  | .pos i _ :: r,b => (32 + b + 8) :: List.replicate ((L.getD i default).draws - 1) 32 ++ fsLensAux r 0
  | .open _ :: r,b => fsLensAux r b
def fsLens (s:List Item):List Nat:=fsLensAux L s 0
def fsLenOK (s:List Item):Bool :=
  (fsLens L s).all (fun n => n != 64 && L.all (fun l => n != l.lb) && decide (n≤RecursionFast.queryCap)) &&
    L.all fun l => l.lb != 64
end Counts
end Lvm6.V
end

-- Lvm6VSpec.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def pw (g N:Nat):Bool:=decide (N < 2 ^ (192 - g))
def posList (ht cnt N:Nat):List Nat:=(List.range cnt).map fun j => (N >>> (j * ht)) % 2 ^ ht
def tt:Nat→Bool:=fun _ => true
def keepPs:List Nat→Nat→List Nat:=fun ps _ => ps
def addPs (ht cnt:Nat):List Nat→Nat→List Nat:=fun ps N => ps ++ posList ht cnt (N % 2 ^ 128)
structure Prims (σ:Type) where
  skip:σ
  seq:σ→σ→σ
  rd:Nat→σ
  draw:(Nat→Bool)→(List Nat→Nat→List Nat)→σ
  cap:Nat→Nat→σ
  reset:σ
  opn:Nat→σ
namespace Prims
variable {σ:Type} (P:Prims σ) (L:List Lev)
def rep (f:σ):Nat→σ
  | 0 => P.skip
  | m + 1 => P.seq f (rep f m)
def posRest (ht:Nat):List Nat→σ
  | [] => P.skip
  | c :: cs => P.seq (P.draw tt (addPs ht c)) (posRest ht cs)
def item:Item→σ
  | .E k => P.rep (P.rd 16) k
  | .K k => P.rep (P.rd 8) k
  | .cap i => P.cap (L.getD i default).ht (L.getD i default).wd
  | .G g => P.seq (P.rd 8) (P.draw (pw g) keepPs)
  | .D k => P.rep (P.draw tt keepPs) k
  | .B => P.draw tt keepPs
  | .pos i g =>
    P.seq P.reset (P.seq (P.rd 8) (P.seq (P.draw (pw g) (addPs (L.getD i default).ht ((L.getD i default).cnts.headD 0)))
      (P.posRest (L.getD i default).ht (L.getD i default).cnts.tail)))
  | .open i => P.opn i
def walk:List Item→σ
  | [] => P.skip
  | it :: r => P.seq (P.item L it) (walk r)
end Prims
inductive Val
  | e (x:E)
  | c (x:E)
  | cap (ht w:Nat)
  | rows (i:Nat) (ps:List Nat) (r:List (List K))
abbrev Kt:Type:=List Nat→List Val→VerifierProgram Bool
abbrev St:Type:=List Nat→List Val→Kt→VerifierProgram Bool
def PS:Prims St where
  skip:=fun ps acc k => k ps acc
  seq:=fun f g ps acc k => f ps acc fun ps' acc' => g ps' acc' k
  rd:=fun _ ps acc k => .read fun x => k ps (.e x :: acc)
  draw:=fun chk upd ps acc k => .sample fun c =>
    if chk (LeanVM.Protocol.Verifier.eToNat c) then k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc)
    else .fail
  cap:=fun ht w ps acc k => .commit ht w (k ps (.cap ht w :: acc))
  reset:=fun _ acc k => k [] acc
  opn:=fun i ps acc k => .query i ps fun rows => k ps (.rows i ps rows :: acc)
structure VShape where
  nStar:Nat
  phiVars:Nat
  levs:List Lev
  sched:List Item
def hdrLen (sh:VShape):Nat:=136 + 16 * sh.phiVars
def magic6:List UInt8:=[0x53,0x6C,0x76,0x6D,0x36,0x00,0x00,0x01]
def q06:List UInt8:=[0x6C,0x76,0x6D,0x36,0x2F,0x31,0x00]
theorem q06_length:q06.length=7:=rfl
def stmtWith (leafS:Digest→Nat→Digest) (nodeS:Digest→Digest→Digest) (x:ByteArray):Digest :=
  if Lvm.u64At x 8=0 then leafS (Lvm.digestAt x 24) (Lvm.u64At x 16)
  else nodeS (Lvm.digestAt x 56) (leafS (Lvm.digestAt x 24) (Lvm.u64At x 16))
def hdrOkWith (leafS:Digest→Nat→Digest) (nodeS:Digest→Digest→Digest) (nStar:Nat) (vk c:Digest)
    (x:ByteArray):Bool :=
  (List.range 8).all (fun i => x.get! i == magic6.getD i 0) && decide (Lvm.digestAt x 88=vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56=Lvm.zeroDigest)) &&
    decide (c=stmtWith leafS nodeS x)
def stmtOf (x:List UInt8):Digest:=stmtWith leafStmt nodeStmt ⟨x.toArray⟩
def enc6 (x:List UInt8):List UInt8:=x
theorem enc6_injective:Function.Injective enc6:=fun _ _ h => h
def hdr6 (sh:VShape) (π:Proof):Option (List UInt8 × List UInt8) :=
  if hdrLen sh≤π.size then some (π.data.toList.take (hdrLen sh),π.data.toList.drop (hdrLen sh)) else none
def scheme6V (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool):Scheme where
  Stmt:=List UInt8
  P:=fun x => PS.walk sh.levs sh.sched [] [] fun _ acc => .ret (dec x acc)
  enc:=enc6
  enc_inj:=enc6_injective
  hdr:=hdr6 sh
  ok:=fun c x => hdrOkWith leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩
  capOf:=capOfL sh.levs
  q0:=q06
  q0_short:=by decide
  decE:=eOfBytes
  decK:=kOfBytes
  chal:=chalOf
  chal_sum:=chalOf_sum
  occ:=occL sh.levs
  rw:=rwOf sh.sched
  rw_pos:=rwOf_pos sh.sched
theorem scheme6V_atS (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool) (x:List UInt8) :
    (scheme6V sh vk dec).atS x=scheme6V sh vk dec :=
  Scheme.atS_eq _ rfl x
end Lvm6.V
end
