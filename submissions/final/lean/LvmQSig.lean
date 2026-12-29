import LvmBits
import LvmQBuildLemmas
section
set_option autoImplicit false
namespace Lvm.QSig
open Lvm Lvm.Loop Lvm.Loop.Build
abbrev oA (n:Nat):Opd := .abs ⟨.K,n,[]⟩
abbrev oS (n s:Nat):Opd := .abs ⟨.K,n,[s]⟩
abbrev lr (k k':FK) (a b:Opd):LRow:=⟨.lin k k',.K,[a,b]⟩
abbrev mr (a b d:Opd):LRow:=⟨.muladd,.K,[a,b,d]⟩
abbrev ar (a gate:Opd):LRow:=⟨.assert0,.K,[a,gate]⟩
def ov (M:Mem) (o:LoopOut) (jf:Nat) (x:Opd):FK :=
  M.k ((x.resolve o.p o.dims o.tpl).at (unflat o.dims jf))
def OpdK (o:LoopOut) (x:Opd):Prop:=(x.resolve o.p o.dims o.tpl).ty = .K
theorem opd_val_K {M:Mem} {o:LoopOut} {jf:Nat} {x:Opd} (h:OpdK o x) :
    x.val M o jf=FE.ofK (ov M o jf x):=by
  unfold Opd.val ov; rw [h]; rfl
theorem ov_abs (M:Mem) (o:LoopOut) (jf n:Nat) (s:List Nat) :
    ov M o jf (.abs ⟨.K,n,s⟩)=M.k (n + dot s (unflat o.dims jf)):=rfl
theorem ov_oA (M:Mem) (o:LoopOut) (jf n:Nat):ov M o jf (oA n)=M.k n:=by
  simp [ov,Opd.resolve,Addr.at,dot]
theorem ov_oS (M:Mem) (o:LoopOut) {d jf:Nat} (hd:o.dims=[d]) (hjf:jf < 2 ^ d)
    (n s:Nat):ov M o jf (oS n s)=M.k (n + s * jf):=by
  simp [ov,Opd.resolve,Addr.at,dot,hd,Nat.mod_eq_of_lt hjf,unflat]
theorem ov_cur (M:Mem) (o:LoopOut) {jf:Nat} (hjf:jf < 2 ^ o.dims.sum) (t:Nat)
    (hK:(o.tpl.getD t default).ty = .K):ov M o jf (.cur t)=M.k (o.cell t jf).n:=by
  have:=Opd.val_cur M o hjf t
  have hc:(o.cell t jf).ty = .K:=hK
  have h2:OpdK o (.cur t):=hK
  rw [opd_val_K h2,Cell.val,hc] at this
  exact ofK_inj this
theorem cell_K {M:Mem} {o:LoopOut} {t jf:Nat} (hK:(o.tpl.getD t default).ty = .K) :
    (o.cell t jf).val M=FE.ofK (M.k (o.cell t jf).n):=by
  simp only [Cell.val,LoopOut.cell,hK]; rfl
theorem loopK_lin {c:Ctx} {M:Mem} {dims:List Nat} {tpl:List LRow} {p:Ptr}
    (h:SegsHold c M p (loop dims tpl p).2) {jf t:Nat} (hjf:jf < 2 ^ dims.sum)
    (ht:t < tpl.length) {k k':FK} {a b:Opd} (hr:tpl.getD t default=lr k k' a b)
    (ha:OpdK (loop dims tpl p).1 a) (hb:OpdK (loop dims tpl p).1 b) :
    M.k ((loop dims tpl p).1.cell t jf).n =
      ov M (loop dims tpl p).1 jf a + k * ov M (loop dims tpl p).1 jf b + k':=by
  have hl:=loop_rel h hjf ht
  have hK:((loop dims tpl p).1.tpl.getD t default).ty = .K:=by
    show (tpl.getD t default).ty = .K; rw [hr]
  unfold LRel LoopOut.arg at hl
  simp only [loop_apply] at hl hK ha hb ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero,List.getD_cons_succ] at hl
  rw [cell_K (o:=⟨p,dims,tpl⟩) hK,opd_val_K ha,opd_val_K hb,← ofK_mul,← ofK_add,
    ← ofK_add] at hl
  exact ofK_inj hl
theorem loopK_mad {c:Ctx} {M:Mem} {dims:List Nat} {tpl:List LRow} {p:Ptr}
    (h:SegsHold c M p (loop dims tpl p).2) {jf t:Nat} (hjf:jf < 2 ^ dims.sum)
    (ht:t < tpl.length) {a b d:Opd} (hr:tpl.getD t default=mr a b d)
    (ha:OpdK (loop dims tpl p).1 a) (hb:OpdK (loop dims tpl p).1 b)
    (hd:OpdK (loop dims tpl p).1 d) :
    M.k ((loop dims tpl p).1.cell t jf).n =
      ov M (loop dims tpl p).1 jf a * ov M (loop dims tpl p).1 jf b + ov M (loop dims tpl p).1 jf d:=by
  have hl:=loop_rel h hjf ht
  have hK:((loop dims tpl p).1.tpl.getD t default).ty = .K:=by
    show (tpl.getD t default).ty = .K; rw [hr]
  unfold LRel LoopOut.arg at hl
  simp only [loop_apply] at hl hK ha hb hd ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero,List.getD_cons_succ] at hl
  rw [cell_K (o:=⟨p,dims,tpl⟩) hK,opd_val_K ha,opd_val_K hb,opd_val_K hd,← ofK_mul,
    ← ofK_add] at hl
  exact ofK_inj hl
theorem loopK_as0 {M:Mem} {dims:List Nat} {tpl:List LRow} {p:Ptr}
    (h:SegsAssert M p (loop dims tpl p).2) {jf t:Nat} (hjf:jf < 2 ^ dims.sum)
    (ht:t < tpl.length) {a g:Opd} (hr:tpl.getD t default=ar a g)
    (ha:OpdK (loop dims tpl p).1 a) (hg:OpdK (loop dims tpl p).1 g) :
    ov M (loop dims tpl p).1 jf g * ov M (loop dims tpl p).1 jf a=0:=by
  have hl:=loop_assert h hjf ht
  unfold LAssert LoopOut.arg at hl
  simp only [loop_apply] at hl ha hg ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero,List.getD_cons_succ] at hl
  rw [opd_val_K ha,opd_val_K hg,← ofK_mul] at hl
  exact ofK_inj hl
end Lvm.QSig
end
set_option autoImplicit false
namespace Lvm.QSig
open Lvm Lvm.Loop Lvm.Loop.Build
structure SigIn where
  flag:Nat
  vk:Nat
  cL:Nat
  sl:Nat
  hd:Nat
  sg:Nat
  md:Nat
  ys:Nat
  yc:Nat
  yls:Nat
  yns:Nat
  bi:Nat
  bd:Nat
  bc:Nat
  bx:Nat
  be:Nat
  bp:Nat
  bn:Nat
  bh:Nat
  bcl:Nat
  bls:Nat
  xs:Nat
  ln:Nat
abbrev w64 (u:UInt64):FK:=⟨u⟩
def chainTpl (d0 d1 Z O:Opd) (ots o1 o2 o3:Nat→Opd):List LRow :=
  [lr 0 1 d0 d0,lr 0 1 d1 d1,mr (.cur 0) (.cur 1) Z,mr d0 d1 O] ++
  (List.range 4).map (fun l => lr 1 0 (o1 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 2) (.cur (4 + l)) (ots l)) ++
  (List.range 4).map (fun l => lr 1 0 (o2 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 1) (.cur (12 + l)) (ots l)) ++
  (List.range 4).map (fun l => lr 1 0 (o3 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 3) (.cur (20 + l)) (ots l))
def chainM (I:SigIn) (Zn On:Nat):List LRow :=
  chainTpl (oS I.bd 2) (oS (I.bd + 1) 2) (oA Zn) (oA On) (fun l => oS (I.sg + 1 + l) 4)
    (fun l => oS (I.ys + l) 12) (fun l => oS (I.ys + 4 + l) 12) (fun l => oS (I.ys + 8 + l) 12)
def chainC (I:SigIn) (Zn On u:Nat):List LRow :=
  chainTpl (oA (I.bc + 2 * u)) (oA (I.bc + 2 * u + 1)) (oA Zn) (oA On)
    (fun l => oA (I.sg + 1 + 4 * (128 + u) + l))
    (fun l => oA (I.ys + 4 * (3 * (128 + u)) + l)) (fun l => oA (I.ys + 4 * (3 * (128 + u) + 1) + l))
    (fun l => oA (I.ys + 4 * (3 * (128 + u) + 2) + l))
def csfTpl (I:SigIn) (Zn:Nat):List LRow :=
  [lr (FK.x + 1) FK.x (oA Zn) (oS I.bd 2),lr (FK.x ^ 2 + 1) (FK.x ^ 2) (oA Zn) (oS (I.bd + 1) 2),
    mr (.cur 0) (.cur 1) (oA Zn)]
def ptTpl (src st Zn:Nat):List LRow:=[mr (oS src (2 * st)) (oS (src + st) (2 * st)) (oA Zn)]
def tTpl (d:Nat) (src:Opd) (Zn:Nat):List LRow :=
  [lr 0 0 src (oA Zn),lr 0 (w64 ((1:UInt64) <<< (14 - d:Nat).toUInt64)) src (oA Zn)]
def pathTpl (I:SigIn):List LRow :=
  (List.range 4).map (fun l => lr 1 0 (oS (I.yc + l) 4) (oS (I.sg + 533 + l) 4)) ++
  (List.range 4).map (fun l => mr (oS (I.bi + 1) 1) (.cur l) (oS (I.yc + l) 4)) ++
  (List.range 4).map (fun l => mr (oS (I.bi + 1) 1) (.cur l) (oS (I.sg + 533 + l) 4))
def slTpl (I:SigIn) (off:Nat):List LRow :=
  [mr (oA I.hd) (oS (I.sl + off) 1) (oS (I.hd + 18 + off) 1),ar (.cur 0) (oA I.flag)]
def zeroLanes (Zn n:Nat):List LRow:=(List.range n).map fun _ => lr 0 0 (oA Zn) (oA Zn)
def padLane (Zn:Nat):LRow:=lr 0 (w64 0x8000000000000000) (oA Zn) (oA Zn)
def stepLanes (I:SigIn) (Zn:Nat) (T:Opd) (c1:UInt64) (xb st:Nat):List LRow :=
  [lr 0 (w64 0x57) (oA I.bi) (oA I.bi),lr 1 (w64 c1) T (oS xb st),
    lr 1 0 (oS (xb + 1) st) (oS (xb + 2) st),lr 1 0 (oS (xb + 3) st) (oS (xb + 4) st),
    lr 1 0 (oS (xb + 5) st) (oS (xb + 6) st),lr 0 (w64 0x1000000) (oS (xb + 7) st) (oS (xb + 7) st)] ++
  zeroLanes Zn 10 ++ [padLane Zn]
def stepsTpl (I:SigIn) (Zn:Nat) (T:Opd) (c1:Nat→UInt64) (xb st:Nat):List LRow :=
  stepLanes I Zn T (c1 0) xb st ++ stepLanes I Zn T (c1 1) (xb + 8) st ++
    stepLanes I Zn T (c1 2) (xb + 16) st
def twoLanes (Zn:Nat) (tag:UInt64) (aB bB st:Nat):List LRow :=
  [lr 0 (w64 tag) (oS aB st) (oS aB st)] ++
  (List.range 3).map (fun k => lr 1 0 (oS (aB + 2 * k + 1) st) (oS (aB + 2 * k + 2) st)) ++
  [lr 1 0 (oS (aB + 7) st) (oS bB st)] ++
  (List.range 3).map (fun k => lr 1 0 (oS (bB + 2 * k + 1) st) (oS (bB + 2 * k + 2) st)) ++
  [lr 0 (w64 0x100) (oS (bB + 7) st) (oS (bB + 7) st)] ++ zeroLanes Zn 7 ++ [padLane Zn]
def leafStmtLanes (I:SigIn) (Zn:Nat):List LRow :=
  [lr 0 (w64 0x4C) (oA I.bh) (oA I.bh)] ++
  (List.range 3).map (fun k => lr 1 0 (oA (I.bh + 2 * k + 1)) (oA (I.bh + 2 * k + 2))) ++
  [lr 1 0 (oA (I.bh + 7)) (oA I.bn),lr 0 (w64 0x100) (oA (I.bn + 1)) (oA (I.bn + 1))] ++
  zeroLanes Zn 10 ++ [padLane Zn]
def leafA (I:SigIn):List LRow :=
  [lr 0 (w64 0x4B) (oA I.bi) (oA I.bi),lr 0 0 (oA I.be) (oA I.be)]
def leafB (I:SigIn):List LRow:=[lr 1 0 (oS (I.be + 1) 2) (oS (I.be + 2) 2)]
def leafC (I:SigIn) (Zn:Nat):List LRow :=
  (List.range 19).map (fun k => lr 1 0 (oA (I.be + 2 * (512 + k) + 1)) (oA (I.be + 2 * (513 + k)))) ++
  [lr 0 (w64 0x100) (oA (I.be + 2 * 531 + 1)) (oA (I.be + 2 * 531 + 1))] ++
  zeroLanes Zn 9 ++ [padLane Zn]
def xeqTpl (I:SigIn) (x0 off:Nat):List LRow :=
  [lr 1 0 (oS (x0 + off) 1) (oS (I.xs + off) 1),ar (.cur 0) (oA I.flag)]
def prodChain (Z:Cell):Cell→List Cell→BM Cell
  | acc,[] => pure acc
  | acc,q :: qs => do
    let a ← mad acc q Z
    prodChain Z a qs
def cbitsGo (I:SigIn) (Z:Cell):Nat→Nat→Cell→BM Cell
  | _,0,acc => pure acc
  | k,n + 1,acc => do
    let g ← lin .K (FK.x ^ (2 ^ k) + 1) 1 Z (kc (I.bc + k))
    let a ← mad acc g Z
    cbitsGo I Z (k + 1) n a
def cbits (I:SigIn) (Z O:Cell):BM Cell:=cbitsGo I Z 0 10 O
def header (I:SigIn) (Z:Cell) (O:Cell):BM Unit:=do
  let g:=kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.hd + 1 + l)) (kc (I.vk + l)) g
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  let bb ← mad (kc I.hd) (kc I.hd) (kc I.hd)
  assert0 bb g
  let nb ← addK (kc I.hd) 1
  let g0 ← mad nb g Z
  let _ ← forN 4 fun l => assert0 (kc (I.hd + 5 + l)) g0
  assert0 (kc (I.bn + 2 + I.ln + 1)) g
  let p ← mad (kc (I.bn + 2 + I.ln)) (kc (I.bn + 2 + I.ln + 2)) Z
  assert0 p g
  let qs ← forN (I.ln + 1) fun z => addK (kc (I.bn + 2 + z)) 1
  let acc ← match qs with
    | [] => pure O
    | q :: rest => prodChain Z q rest
  assert0 acc g
  let _ ← forN 4 fun l => do
    let dl ← add (kc (I.yns + l)) (kc (I.yls + l))
    let sel ← mad (kc I.hd) dl (kc (I.yls + l))
    assertEq sel (kc (I.cL + l)) g
  pure ()
def gPre (I:SigIn):BM (Cell × Cell × List LoopOut):=do
  let Z ← const .K 0 (kc I.flag)
  let O ← const .K 1 (kc I.flag)
  let t0 ← loop [0] (tTpl 0 (oA Z.n) Z.n)
  let t1 ← loop [1] (tTpl 1 (oS t0.p.k 1) Z.n)
  let t2 ← loop [2] (tTpl 2 (oS t1.p.k 1) Z.n)
  let t3 ← loop [3] (tTpl 3 (oS t2.p.k 1) Z.n)
  let t4 ← loop [4] (tTpl 4 (oS t3.p.k 1) Z.n)
  let t5 ← loop [5] (tTpl 5 (oS t4.p.k 1) Z.n)
  let t6 ← loop [6] (tTpl 6 (oS t5.p.k 1) Z.n)
  pure (Z,O,[t0,t1,t2,t3,t4,t5,t6])
def gCheck (I:SigIn) (Z O:Cell):BM (LoopOut × List LoopOut × Cell):=do
  let cs ← loop [7] (csfTpl I Z.n)
  let p6 ← loop [6] (ptTpl (cs.p.k + 2) 3 Z.n)
  let p5 ← loop [5] (ptTpl p6.p.k 1 Z.n)
  let p4 ← loop [4] (ptTpl p5.p.k 1 Z.n)
  let p3 ← loop [3] (ptTpl p4.p.k 1 Z.n)
  let p2 ← loop [2] (ptTpl p3.p.k 1 Z.n)
  let p1 ← loop [1] (ptTpl p2.p.k 1 Z.n)
  let p0 ← loop [0] (ptTpl p1.p.k 1 Z.n)
  let cq ← cbits I Z O
  assertEq (p0.cell 0 0) cq (kc I.flag)
  pure (cs,[p6,p5,p4,p3,p2,p1,p0],cq)
def gSl (I:SigIn):BM Unit:=do
  let _ ← loop [9] (slTpl I 0)
  let _ ← loop [6] (slTpl I 512)
  let _ ← loop [4] (slTpl I 576)
  let _ ← loop [2] (slTpl I 592)
  let _ ← loop [0] (slTpl I 596)
  pure ()
/-- **The message lanes are the `KS` inputs** (A19): `x[x0 + j] = xs[j]`, gated, for `j < 7633`
(`7633 = 4096 + 2048 + 1024 + 256 + 128 + 64 + 16 + 1`). -/
def gXeq (I:SigIn) (x0:Nat):BM Unit:=do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [6] (xeqTpl I x0 7552)
  let _ ← loop [4] (xeqTpl I x0 7616)
  let _ ← loop [0] (xeqTpl I x0 7632)
  pure ()
structure MsgOut where
  xm:LoopOut
  xc:List LoopOut
  la:LoopOut
  lb:LoopOut
  lc:LoopOut
  xp:LoopOut
  xls:LoopOut
  xns:LoopOut
def gMsg (I:SigIn) (Zn Tb:Nat):BM MsgOut:=do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16:Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8:Nat).toUInt64) ^^^ (s.toUInt64 <<< (16:Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  let xls ← loop [] (leafStmtLanes I Zn)
  let xns ← loop [] (twoLanes Zn 0x4E I.bcl I.bls 0)
  pure ⟨xm,xc,la,lb,lc,xp,xls,xns⟩
structure SigOut where
  pre:Cell × Cell × List LoopOut
  cm:LoopOut
  cc:List LoopOut
  ck:LoopOut × List LoopOut × Cell
  pa:LoopOut
  msg:MsgOut
  x0:Nat
def Tbase (pre:Cell × Cell × List LoopOut):Nat:=(pre.2.2.getD 6 ⟨⟨0,0⟩,[],[]⟩).p.k
def qsig (I:SigIn):BM SigOut:=do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  gSl I
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre,cm,cc,ck,pa,msg,px.k⟩
end Lvm.QSig
