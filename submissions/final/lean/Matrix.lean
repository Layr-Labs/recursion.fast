import SparsePack001
import Lvm6VMulB
import Lvm6VHdr
import RecursionFast.Library.Oracle
import RecursionFast.Library.KeccakFast
section
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxRecDepth 30000
namespace Trial
structure Config where
  h : Nat
  a : Nat
  b : Nat
  ga : Nat
  gb : Nat
  specialize : Bool
  h0 : Nat
  r : Nat
def Config.low (c : Config) := 15 - c.r
def Config.nf (c : Config) := 2^c.low + c.r
def Config.shape (c : Config) : Shape4 := { Packed674.Unified.shape with
  lanes := 97, finalLen := c.nf,
  levels := [⟨c.h0,6-c.h0%2,776,c.a,7,16,0,c.ga⟩, ⟨c.h,6-c.h%2,16*2^c.r,c.b,c.r,16,0,c.gb⟩] }
def items (s : Shape4) := s.commitPart2 ++ s.treePart ++ spongePartD8 12 ++
  typedPart2 ++ s.ringPart true ++ s.openPart2
def pack (ga gb a b : Nat) :=
  let strip := fun g x => x % 2^(192-g) + (x / 2^192) * 2^(192-g)
  strip ga a + strip gb b * 2^(256-ga)
def unpack (ga gb v : Nat) :=
  let restore := fun g x => x % 2^(192-g) + x / 2^(192-g) * 2^192
  (restore ga (v % 2^(256-ga)), restore gb (v / 2^(256-ga)))
def bytes (n x : Nat) : ByteArray :=
  ⟨(Array.range n).map fun i => (x >>> (8*i)).toUInt8⟩
def number (b : ByteArray) := b.data.foldr (fun x n => x.toNat + 256*n) 0
def chain : Nat → Nat → OProg (List Nat)
  | 0, x => .ret [x]
  | n+1, x => .query (bytes 32 x) fun d =>
    (chain n (number ⟨d.toArray⟩)).bind fun xs => .ret (x :: xs)
def reveal (ga gb na nb : Nat) (wire : ByteArray) : OProg (Option (Array Nat × Array Nat)) :=
  if wire.size != (512-ga-gb+7)/8 || number wire ≥ 2^(512-ga-gb) then .ret none
  else
    let (a,b) := unpack ga gb (number wire)
    (chain (na-1) a).bind fun da =>
      (chain (nb-1) b).bind fun db => .ret (some (da.toArray,db.toArray))
def positions (o : Open4Q) (ds : Array Nat) := (Array.range o.t).map fun i =>
  (ds[i/o.per]! >>> (i%o.per*o.h)) % 2^o.h
open Lvm6.V in
@[inline] def fastMul (a b : FK) : FK :=
  ⟨FK.reduce (bmul64 a.val b.val)
    (rev64 (bmul64 (rev64 a.val) (rev64 b.val)) >>> 1)⟩
theorem fastMul_eq (a b : FK) : fastMul a b = a*b := by
  unfold fastMul
  rw [V.bmul64_eq_lo, ← V.clmul64_hi_eq]
  rfl
def constants := (Array.range 16).map fun i =>
  (FK.ofBF64 (cW i), FK.ofBF64 (cW i)⁻¹)
def factors (x : Nat) : Array FK := Id.run do
  let mut w := kOf x
  let mut out := #[]
  for (c,d) in constants do
    out := out.push (fastMul w d)
    w := fastMul w (w+c)
  return out
def basis (ws : Array FK) (n : Nat) : Array FK := Id.run do
  let mut v := #[1]
  for i in [0:n] do
    for j in [0:v.size] do v := v.push (fastMul v[j]! ws[i]!)
  return v
def lanes (z : C2) (r : List (Option Nat)) := (List.range 128).map fun s =>
  if s < 49 then laneCN 97 z.re r s
  else if s < 64 then z
  else if s < 96 then laneCN 48 z.re r (s-64)
  else if s%8 < 4 then laneCN 16 z.re r ((s-96)/8*4+s%8)
  else z
def fold (pub : Option FK) (z x : C2) : Nat → List RndC → List C2 → BM C2
  | 0, _, ls => pure (ls.headD z)
  | j+1, rc, ls => do
    let r := rc.headD (zR z)
    let w ← match pub with
      | none => g2Mul r.β x r.α
      | some a => g2Lin a 0 r.α r.β
    let next ← mapB (fun i =>
      let l := ls.getD (2*i) z
      let h := ls.getD (2*i+1) z
      if l == z then pure h else g2Mul w l h) (List.range (2^j))
    fold pub z x j rc.tail next
def publicVals (ps : Array Nat) (rc : List RndC) (_hi : List C2) (_ : List Cell)
    (rows : List (List (Option Nat))) (g : Cell) : BM (List C2 × List (List C2)) := do
  let z ← g2Zero ⟨g,g⟩
  let vs ← mapB (fun i => do
    let v ← fold (some (kOf ps[i]!)) z z 7 rc (lanes z (rows.getD i []))
    let hiVal := ld2 (pbC+200+2*i)
    g2Add v hiVal) (List.range ps.size)
  pure (vs, [])
def privateVals (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option Nat))) (g : Cell) : BM (List C2 × List (List C2)) := do
  let (z,one,k) ← valsPre 15 7 g
  let vs ← mapB (fun i => do
    let x : C2 := ⟨ps.getD i g,z.re⟩
    let ws ← vChain z k.1 15 0 x
    let ns ← mapB (fun j => nStep z (k.2.getD j z) (ws.getD j z)) (List.range 16)
    let ns' ← mapB (novG z one ns) (List.range 7)
    let d ← g2Dot z (hi.zip ns')
    let fv ← fold none z x 7 rc (lanes z (rows.getD i []))
    let v ← g2Mul (ns.getD 15 z) d fv
    pure (v,ns)) (List.range ps.length)
  pure (vs.map Prod.fst,vs.map Prod.snd)
def privateFP (sc : List C2) (ps : List Cell) (g : Cell) : BM (List C2) := do
  let (z,one,k) ← valsPre 9 6 g
  mapB (fun p => do
    let ws ← vChain z k.1 9 0 ⟨p,z.re⟩
    let ns ← mapB (fun j => nStep z (k.2.getD j z) (ws.getD j z)) (List.range 10)
    let lo ← novelFoldG z ns sc 9 0
    let novs ← mapB (novG z one ns) (List.range 6)
    let hi ← g2Dot z ((sc.drop 512).zip novs)
    g2Mul (ns.getD 9 z) hi lo) ps
def publicCols (ps : Array Nat) (z one lam : C2) (y : List C2) (pw acc : C2) : BM C2 := do
  let r ← ps.toList.foldlM (fun (u,v) i => do
    let ws := V.nwF (kOf i)
    let w ← g2Mul u lam z
    let c ← prodFG z one (fun j x => g2Lin (1+ws.getD j 0) 0 one x) 15 y
    let t ← g2Mul w c v
    pure (w,t)) (pw,acc)
  pure r.2
def glue (ps : Array Nat) (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC) (oc : TailOut2C)
    (_wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) : BM C2 := do
  let y := rc.map (·.α) ++ τ
  let pv ← wGp rcP y gate
  let z ← g2Zero oc.lam
  let one ← g2Const 1 z
  let ev ← prodFG z one (eqFac z one oc.z) oc.z.length y
  let acc1 ← g2Mul oc.lam ev pv
  let lam2 ← g2Mul oc.lam oc.lam z
  let ev' ← prodFG z one (eqFac z one oc.z') oc.z'.length y
  let acc2 ← g2Mul lam2 ev' acc1
  publicCols ps z one oc.lam y lam2 acc2
def batch (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (pa pb : Array Nat) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell)
    (z one : C2) (rp : RingPhC) : BM Unit := do
  let z0All := geo.drawsIn 1 2
  let z0 := z0All.take 22
  let z0' := z0All.drop 22
  let o0 := os.getD 0 default
  let o1 := os.getD 1 default
  let i0Rnd := iopen
  let i0Hi  := i0Rnd + 21
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 3*c.r
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0, c0, p0) ← levelGenW4_2 (kq := (c.a+o0.per-1)/o0.per-1) 7 14 o0.t
    (if c.specialize then fun _ _ => pure [] else posGen (bOf4 B 0) 22 5 _ o0.t)
    (if c.specialize then publicVals pa else privateVals)
    (geo.laneAt i0Rnd) (geo.laneAt i0Hi) (geo.laneAt i0Ood)
    (geo.laneAt i0Y) (geo.laneAt i0Pos) (geo.laneAt i0Lam)
    o0 (eLane6 plan o0.i0) 97 gate
  let s1 ← claimGlue2G rp.val r0 c0
  let rS := o.sp.r
  let rhoP := o.link.shift
  let lamL := o.link.kchal.drop 12
  let rY := o.ty.ry.take 21
  let tY := o.ty.ry.getD 21 z
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 z]
  let rhoXLo64 := rhoP.take 6 ++ [z, z, z, rhoP.getD 11 z]
  let rhoX60_63 := rhoP.take 2 ++ [one, one, one, one, z, z, z, rhoP.getD 11 z]
  let nodeGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqBitsClaimG (rS ++ o.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY o.isB2 (sflatBgOf layL) (sflatBgOf layP)),
     wSingle (sig2ClaimG rY tY o.isB2 (sigBgOf layL) (sigBgOf layP)),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .com)) (regQs (regsOf4 0 true layP .com))
       (regQs (regsOf4 1 false layL .com))),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .ks)) (regQs (regsOf4 0 true layP .ks))
       (regQs (regsOf4 1 false layL .ks)))]
  let w0 := fun (rc : List RndC) (τ : List C2) (g : Cell) => do
    let x := τ ++ rc.map (·.α)
    let top := x.getD 21 z
    let bot ← g2Add one top
    let y ← eqClaimG z0 x g
    let y' ← eqClaimG z0' x g
    let rt ← ringClaimG 22 (t.pt.take 21 ++ [one]) rp.ft rp.gt x g
    let rs ← ringClaimG 22 (((o.sp.pt ++ bitC z one 0 2).take 21) ++ [z]) rp.fs rp.gs x g
    let tree ← restrictHalf top [eqBitsEvenFanG t.ρ 3, fun u _ => do
      let e0 ← eqAtG z one (u.take 18) 0
      let eTop ← g2Mul e0 (u.getD 20 z) z
      eqTreeScaledG z eTop ((u.drop 18).take 2)] x g
    let node ← restrictHalf bot nodeGs x g
    QC.hornerG z rp.lam (placeC rt rs ([y,y'] ++ tree ++ node))
  let w1 := (if c.specialize then glue pa else glueGW2) w0 r0 c0 p0
  let _ ← finGen4 (kq := (c.b+o1.per-1)/o1.per-1) c.nf c.low c.r
    (if c.specialize then fun _ _ => pure [] else posGen (bOf4 B 1) c.h o1.per _ o1.t)
    (if c.specialize then fun rc _ rows g => do
      let zz ← g2Zero ⟨g,g⟩
      mapB (fun i => fold (some (kOf pb[i]!)) zz zz c.r rc
        (lanesC false zz.re c.r (rows.getD i []))) (List.range pb.size)
     else fvGen c.h 6 9)
    (if c.specialize then fun _ _ _ => pure ((List.range pb.size).map fun i => ld2 (pbC+400+2*i))
     else privateFP) w1
    (geo.laneAt i1Rnd) (geo.laneAt i1Sc) (geo.laneAt i1Pos)
    (geo.laneAt i1Sum) o1 (eLane6 plan o1.i0) (2^c.r.succ) s1 gate
  pure ()
def finish (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (pa pb : Array Nat) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell) : BM Unit := do
  let (z, one, tv) ← ccPreL t
  let y0 := geo.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← ringPhaseGen 17 t.s o.sp.s vs (geo.laneAt iring) gate
  batch c geo plan os pa pb t o layL layP B gate z one rp
def route (plan : List PE6) (o : Open4Q) (ds : Array Nat) : BM Unit := do
  let base := eLane6 plan o.i0
  let cap := eLane6 plan o.ce + 5
  let pos := positions o ds
  let _ ← forN ds.size fun j => do
    let a := ansLane6 plan (o.pd0+j)
    forN 4 fun l => assertEqK (kc (a+l)) (kOf (ds[j]! >>> (64*l))) gateC
  let _ ← forN o.t fun i => do
    let leaf := base + i * posStride4 o
    let first := leaf + 5 + o.row/8
    let x := pos[i]!
    assertEqK (kc leaf) (kOf o.row) gateC
    let _ ← forN o.path4 fun j => do
      let n := first + j*21
      let slot := (x >>> (2*j)) % 4
      assertEqK (kc n) (kOf 128) gateC
      forN 4 fun l => assertEq (kc (n-4+l)) (kc (n+1+4*slot+l)) gateC
    let root := cap + capChunkOffset4 (x >>> (2*o.path4))
    forN 4 fun l => assertEq (kc (first+21*o.path4-4+l)) (kc (root+l)) gateC
  pure ()
def publicLinks (plan : List PE6) (a b : Open4Q) (da db : Array Nat) : BM Unit := do
  let _ ← directTable plan layout
  route plan a da
  route plan b db
  seedChk plan layout
def push (b : ByteArray) (x : UInt64) := (List.range 8).foldl
  (fun a i => a.push (x >>> (8*i).toUInt64).toUInt8) b
def coefficients (x d n : Nat) : List FK :=
  let w := V.nwF (kOf x)
  let low := if d == 15 then [] else (List.range (2^d)).map fun j => V.novN w j d
  let high := if d == 15 then n else n - 2^d
  low ++ (List.range high).map fun j =>
    fastMul (w.getD d 0) (V.novN w j (if d == 15 then 3 else d))
def expand (cfg : Config) (es : Array (FE2 × Nat)) (ly : Lay) (geo : Geo4) (pa pb : Array Nat) := Id.run do
  let mut forms : Std.HashMap Nat (Nat × Array FK) := {}
  for (ps,slot,start,d,n) in [(pa,200,iopen+21,15,7),(pb,400,iopen+21+8+3*cfg.r,cfg.low,cfg.nf)] do
    for i in [0:ps.size] do
      let coeff := (coefficients ps[i]! d n).toArray
      for l in [0:2] do forms := forms.insert (ly.wordK (pbC+slot+2*i+l)) (geo.laneAt start+l,coeff)
  let mut out := #[]
  let mut hits := 0
  for (c,k) in es do
    match forms[k >>> 22]? with
    | none => out := out.push (c,k)
    | some (a,cs) =>
      hits := hits+1
      for i in [0:cs.size] do
        let y := ly.wordK (a+2*i)
        out := out.push (⟨fastMul c.re cs[i]!,fastMul c.im cs[i]!⟩, (y <<< 22) + k%2^22)
  return (out,hits)
def header (c : Config) (I : SigIn) : BM SigOut := do
  let params := [3,17,22,97,7,c.r,c.h0,c.h,6-c.h0%2,6-c.h%2,c.a,c.b,c.ga,c.gb,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]
  let parameters := (List.range 4).map fun i =>
    (number ⟨(((params.drop (8*i)).take 8).map Nat.toUInt8).toArray⟩).toUInt64
  let pre ← gPre I
  let so ← qsigW I pre
  let g := kc I.flag
  assertEqK (hdrLaneC 0) (w64 tagWord) g
  let _ ← forN 4 fun l => do
    assertEqK (hdrLaneC (115+l)) (w64 (parameters.getD l 0)) g
    assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) g
    assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) g
    assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) g
  assertEqK (kc I.bn) (w64 (2^25)) g
  assertEqK (kc (I.bn+1)) 0 g
  let p ← getPtr
  let _ ← loop [] (twoLanes pre.1.n 0x4E I.bcl I.bls 0)
  let _ ← loop [] (leafStmtLanes I pre.1.n)
  let _ ← forN 34 fun l => assertEq (kc (p.k+l)) (kc (I.xs + 17*447+l)) g
  let _ ← forN 8 fun l => assertEq (hdrLaneC (1+l)) (kc (I.ys + 4*447+l)) g
  pure so
def run (path : String) (c : Config) (baseline : Bool) : IO Unit := do
  unless (c.specialize || (c.h0 == 22 && c.r == 6)) && c.r ≥ 4 && c.r ≤ 7 && c.h0 ≥ 18 && c.h0 ≤ 26 do
    throw <| IO.userError "unsupported shape"
  let s := if baseline then Packed674.Unified.shape else c.shape
  let sched := items s
  let plan := planOnly4 s.levels headerBytes sched
  let os := opensOnly4 s.levels sched
  let geo := mkGeo4 s.levels plan sched
  let a := os[0]!
  let b := os[1]!
  let ask := fun x => number ⟨(Keccak.digestB (bytes 64 (x*2^256+42))).toArray⟩
  let seed := fun x g => ask x % 2^(192-g) + ask x / 2^192 * 2^192
  let packed := pack c.ga c.gb (seed 1 c.ga) (seed 2 c.gb)
  let actual ← IO.getEnv "WHIR_REVEAL"
  let key := if actual.isSome then (List.range 32).foldl (fun x _ => 256*x+7) 0 else 42
  let wire ← match actual with
    | none => pure (bytes ((512-c.ga-c.gb+7)/8) packed)
    | some file => IO.FS.readBinFile file
  let recorded ← match ← IO.getEnv "WHIR_CHAINS" with
    | none => pure ByteArray.empty
    | some file => IO.FS.readBinFile file
  unless recorded.isEmpty || recorded.size == 352 do throw <| IO.userError "bad chains"
  let atDigest := fun i => recorded.extract (32*i) (32*i+32)
  let oracle := fun q =>
    if recorded.isEmpty then Keccak.digestB (bytes 32 key ++ q)
    else match [0,1,2,3,4,5,7,8,9].find? (fun i => atDigest i == q) with
      | some i => Keccak.digestB ByteArray.empty |>.mapIdx fun j _ => (atDigest (i+1))[j]!
      | none => Keccak.digestB ByteArray.empty
  let draws := reveal c.ga c.gb ((a.t+a.per-1)/a.per) ((b.t+b.per-1)/b.per) wire
  let some (da,db) := draws.run oracle | throw <| IO.userError "bad reveal"
  unless (actual.isSome || (da[0]! == seed 1 c.ga && db[0]! == seed 2 c.gb)) &&
      (draws.queries oracle).length+2 == da.size+db.size do throw <| IO.userError "round trip"
  if recorded.isEmpty then
    for ds in [da,db] do
      for j in [1:ds.size] do
        unless ds[j]! == number ⟨(Keccak.digestB (bytes 64 (ds[j-1]!*2^256+key))).toArray⟩ do throw <| IO.userError "oracle mismatch"
  else
    unless da.size == 7 && db.size == 4 do throw <| IO.userError "chain lengths"
    for (d,i) in (da ++ db).toList.zipIdx do
      unless bytes 32 d == atDigest i do throw <| IO.userError "inconsistent chain"
  let pa := positions a da
  let pb := positions b db
  let links : BM Unit :=
    if c.specialize then publicLinks plan a b da db
    else do
      let _ ← directTable plan layout
      discard <| forN os.length fun i => openingLoops4 (eLane6 plan) layout
        (bitBase4 os layout i) (os.getD i default)
      seedChk plan layout
  let pre : BM (TreeOutC × PureOutE × SigOut) := do
    let (t,o) ← reduce
    links
    let so ← header c sigI4
    pure (t,o,so)
  let m : BM Unit := do
    let (t,o,_) ← pre
    finish c geo plan os pa pb t o layLeaf4 layPure4 ccbC gateC
  let q := if baseline then program else Lvm.VF.toProgramF nK 0 m
  let so := ((if baseline then beforeOpening else pre) ⟨nK,0⟩).1.2.2
  let sp := sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4] ++
    (if c.specialize then [] else posSpecs4 plan os layout)
  let powers := powAnsOf plan
  let spec : LSpec := { specification with
    auxWords := auxWordsOfInner4 powers sp, auxOf := auxOfInner4 powers sp,
    cst := [(zC,[0]),(qtC,qltData6F plan layout)] }
  let .ok l := Matrix.solve q spec | throw <| IO.userError "layout"
  let ly := l.lay
  if let some file ← IO.getEnv "WHIR_AUX" then
    let aux := ly.aux.toArray
    let auxBase := fun (b : ABlk) => match b.rows.head?.bind (fun r => r.ops.head?) with
      | some (_, .word w _, _) => w
      | _ => 0
    let mut blob := ByteArray.empty
    for ((a,g),i) in powers.zipIdx do
      for v in [ly.wordK (a+2), auxBase aux[i]!, 64-g] do
        blob := push blob v.toUInt64
    for ((s,x),i) in (bitsRowsOf sp).zipIdx do
      let src := if s.rd then ly.wordK (s.wc x) else 2^21
      for v in [src, auxBase aux[powers.length+2*i]!, 64] do
        blob := push blob v.toUInt64
    IO.FS.writeBinFile file blob
  unless Gsp.okBX ly q do throw <| IO.userError "invalid layout"
  let es := V.rowsKG q ly
  let (out,hits) := if c.specialize then expand c es ly geo pa pb else (es,0)
  unless hits == (if c.specialize then 2*(a.t+b.t) else 0) do throw <| IO.userError "form sites"
  let pi := 166408 + 32*c.r + 16*c.nf - (32*6+16*518) - 27*(1552+96*8) - 20*(512+96*7) + a.t*(a.row+96*a.path4) + b.t*(b.row+96*b.path4)
  IO.println s!"{path} {hashedLen6 plan} {plan.length} {pi} {out.size} {hits} {ly.wordK 0} {ly.wordK (pbC+1)}"
  (← IO.getStdout).flush
  let mut blob := ByteArray.empty
  for (v,k) in out do blob := push (push (push blob k.toUInt64) v.re.val) v.im.val
  IO.FS.writeBinFile path blob
end Trial
end
section
namespace Trial
open RecursionFast
def expanded (x : Nat) (ds : List Digest) : List Nat :=
  x :: ds.map (fun d => number ⟨d.toArray⟩)
def links : Nat → List Digest → Trace
  | _, [] => []
  | x, d :: ds => (bytes 32 x, d) :: links (number ⟨d.toArray⟩) ds
theorem links_length (x : Nat) (ds : List Digest) : (links x ds).length = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [links, List.length_cons, ih]
theorem chain_seq {α : Type} (x : Nat) (ds : List Digest) (tail : Trace)
    (k : List Nat → OProg α) :
    ((chain ds.length x).bind k).runSeq (links x ds ++ tail) =
      (k (expanded x ds)).runSeq tail := by
  induction ds generalizing x k with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons, chain, OProg.bind, links, List.cons_append,
      OProg.runSeq, ite_true]
    rw [OProg.bind_assoc]
    exact ih _ (fun ys => k (x :: ys))
theorem reveal_seq {α : Type} (wire : ByteArray) (size : wire.size = 59)
    (fit : number wire < 2^472) (a b : List Digest) (ha : a.length = 6)
    (hb : b.length = 3) (tail : Trace) (k : Option (Array Nat × Array Nat) → OProg α) :
    let p := unpack 20 20 (number wire)
    ((reveal 20 20 7 4 wire).bind k).runSeq (links p.1 a ++ links p.2 b ++ tail) =
      (k (some ((expanded p.1 a).toArray, (expanded p.2 b).toArray))).runSeq tail := by
  dsimp only
  unfold reveal
  simp only [size, show (512-20-20+7)/8 = 59 by decide,
    show 512-20-20 = 472 by decide, ge_iff_le,
    Nat.not_le.mpr fit, List.append_assoc]
  rw [ite_eq_right (by decide : ¬ ((59 != (59:Nat)) || decide False) = true)]
  rw [OProg.bind_assoc, show 7-1 = a.length by omega, chain_seq]
  rw [OProg.bind_assoc, show 4-1 = b.length by omega, chain_seq]
  rfl
theorem chain_accepted {α : Type} (x n : Nat) (k : List Nat → OProg α)
    (tr : Trace) (v : α) (h : ((chain n x).bind k).runSeq tr = some v) :
    ∃ ds tail, ds.length = n ∧ tr = links x ds ++ tail ∧
      (k (expanded x ds)).runSeq tail = some v := by
  induction n generalizing x k tr with
  | zero => exact ⟨[], tr, rfl, rfl, h⟩
  | succ n ih =>
    cases tr with
    | nil => simp [chain, OProg.bind, OProg.runSeq] at h
    | cons entry tr =>
      obtain ⟨q,d⟩ := entry
      simp only [chain, OProg.bind, OProg.runSeq] at h
      split at h
      next he =>
        subst q
        rw [OProg.bind_assoc] at h
        obtain ⟨ds, tail, hn, ht, hv⟩ := ih _ _ _ h
        exact ⟨d :: ds, tail, by simp [hn], by simp [links, ht], hv⟩
      next => contradiction
theorem reveal_iff {α : Type} (wire : ByteArray) (size : wire.size = 59)
    (fit : number wire < 2^472) (tr : Trace) (k : Option (Array Nat × Array Nat) → OProg α)
    (v : α) :
    let p := unpack 20 20 (number wire)
    ((reveal 20 20 7 4 wire).bind k).runSeq tr = some v ↔
      ∃ (a b : List Digest) (tail : Trace), a.length = 6 ∧ b.length = 3 ∧
        tr = links p.1 a ++ links p.2 b ++ tail ∧
        (k (some ((expanded p.1 a).toArray,(expanded p.2 b).toArray))).runSeq tail = some v := by
  dsimp only
  constructor
  · intro h
    unfold reveal at h
    simp only [size, show (512-20-20+7)/8 = 59 by decide,
      show 512-20-20 = 472 by decide, ge_iff_le, Nat.not_le.mpr fit] at h
    rw [ite_eq_right (by decide : ¬ ((59 != (59:Nat)) || decide False) = true),
      OProg.bind_assoc] at h
    obtain ⟨a, rest, ha, hr, hrest⟩ := chain_accepted _ _ _ _ _ h
    rw [OProg.bind_assoc] at hrest
    obtain ⟨b, tail, hb, ht, hv⟩ := chain_accepted _ _ _ _ _ hrest
    exact ⟨a,b,tail,ha,hb,by rw [hr,ht,List.append_assoc],hv⟩
  · rintro ⟨a,b,tail,ha,hb,rfl,h⟩
    rw [reveal_seq wire size fit a b ha hb tail k]
    exact h
theorem chain_consistent (H : ByteArray → Digest) (x : Nat) (ds : List Digest)
    (ok : ∀ e ∈ links x ds, H e.1 = e.2) :
    (chain ds.length x).run H = expanded x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    have hd : H (bytes 32 x) = d := ok _ (List.mem_cons_self ..)
    simp only [List.length_cons, chain, OProg.run, OProg.run_bind, hd]
    rw [ih _ (fun e h => ok e (List.mem_cons_of_mem _ h))]
    rfl
theorem chainQueries (H : ByteArray → Digest) (x n : Nat) :
    ((chain n x).queries H).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [chain,OProg.queries,OProg.queries_bind,List.append_nil,List.length_cons,ih]
theorem limit {α : Type} (H : ByteArray → Digest) (wire : ByteArray)
    (k : Option (Array Nat × Array Nat) → OProg α)
    (budget : ∀ v, ((k v).queries H).length ≤ 16375) :
    (((reveal 20 20 7 4 wire).bind k).queries H).length ≤ 16384 := by
  rw [OProg.queries_bind, List.length_append]
  have cost : ((reveal 20 20 7 4 wire).queries H).length ≤ 9 := by
    unfold reveal
    split
    · simp [OProg.queries]
    · simp only [OProg.queries_bind, OProg.queries, List.append_nil, List.length_append,
        chainQueries]
      decide
  exact Nat.add_le_add cost (budget _)
end Trial
end
