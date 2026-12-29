import Lvm6NodeAsmChk
import Lvm6NodeTi
import LvmE2TWiring
import Lvm6NodeCells
import Lvm6NodeBitsSound
import Lvm6TyStmt

-- Lvm6NodeAsmR.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Asm
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE0_iff)
def NonReaddHolds (Q:Program) (M:Mem):Prop :=
  ∀ i∈Q.insts,(∀ lo m,i.row.op ≠ .readd lo m)→Q.RowDef M i
theorem all_zipIdx6 {α:Type} {l:List α} {f:α × ℕ→Bool} (h:l.zipIdx.all f=true) {i:ℕ}
    (hi:i < l.length):f (l[i],i)=true :=
  List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
theorem memOf_k6 (lay:Lay) (z:ℕ→FK) (n:ℕ):(memOf lay z).k n=(lay.cst? n).getD (z (lay.wordK n)):=rfl
theorem memOf_cst6 (lay:Lay) (z:ℕ→FK) {n:ℕ} {v:FK} (h:lay.cst? n=some v):(memOf lay z).k n=v:=by
  rw [memOf_k6,h,Option.getD_some]
theorem cells_ge_nInK6 (Q:Program):Q.nInK≤Q.cells .K:=by
  simp only [Program.cells,Program.start,Program.nIn]; omega
section
variable (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (qm:Column L.nuMain) (qr:Column L.nuRec)
theorem readdOk_of_chk6 (hchk:readdChk6B Ti=true)
    (hlin:NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zX L pw qm qr))) :
    ReaddOk Ti.Q (memOf Ti.lay (Ti.zX L pw qm qr)):=by
  intro i hi lo m hop
  obtain ⟨b,hb,jf,hjf,t,ht,rfl⟩:=(Ti.Q.mem_insts i).mp hi
  set M:=memOf Ti.lay (Ti.zX L pw qm qr) with hMdef
  have hB:Ti.Q.blk b=Ti.Q.blocks[b]:=by simp [Program.blk,List.getD_eq_getElem?_getD,hb]
  have hrow:(Ti.Q.blk b).tpl.getD t default=(Ti.Q.blk b).tpl[t]:=by
    simp [List.getD_eq_getElem?_getD,ht]
  have h1:=all_zipIdx6 hchk hb
  rw [← hB] at h1
  have h2:=all_zipIdx6 h1 ht
  have hop':((Ti.Q.blk b).tpl[t]).op = .readd lo m:=by rw [← hrow]; exact hop
  simp only [rdRowB,hop'] at h2
  simp only [Bool.and_eq_true,beq_iff_eq] at h2
  obtain ⟨⟨hty,haty⟩,hj⟩:=h2
  set A:=((Ti.Q.blk b).tpl[t]).args.getD 0 default with hA
  have harg:(M.arg (Ti.Q.inst b jf t) 0).c₀=M.k (A.at (unflat (Ti.Q.blk b).dims jf)):=by
    simp only [Mem.arg,Inst.arg,Program.inst,hrow,← hA,haty,Mem.rd]; rfl
  have hres:M.res (Ti.Q.inst b jf t)=FE.ofK (M.k (Ti.Q.start .K b + (Ti.Q.blk b).tw .K * jf + (Ti.Q.blk b).rank .K t)):=by
    simp only [Mem.res,Program.inst,hrow,hty,Inst.clock,Mem.rd]
  unfold Program.RowDef
  simp only [Program.inst,hrow,hop',hty]
  simp only [Program.inst,hrow] at harg hres
  revert hj
  split
  ·
    rename_i tgt _
    intro hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨hlen,hall⟩:=hj
    have hjt:jf < tgt.length:=by rw [hlen]; exact hjf
    have hx:=all_zipIdx6 hall hjt
    simp only [aliasInstB,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hx
    obtain ⟨⟨⟨⟨he,hce⟩,hcc⟩,hw⟩,hadr⟩:=hx
    refine ⟨tgt[jf],he,?_,?_⟩
    · rw [harg]
      rcases hadr with hc | hl
      · rw [memOf_cst6 _ _ hc]; rfl
      ·
        simp only [linOk6B,List.any_eq_true] at hl
        obtain ⟨⟨r',t'⟩,hmem,hx⟩:=hl
        have hr':=List.mk_mem_zipIdx_iff_getElem?.mp hmem
        have ht':t' < (Ti.Q.blk b).tpl.length:=(List.getElem?_eq_some_iff.mp hr').1
        have hrw:(Ti.Q.blk b).tpl.getD t' default=r':=by
          simp [List.getD_eq_getElem?_getD,hr']
        rcases hop1:r'.op with _ | ⟨k,k'⟩ | _ | _ | _ | ⟨lo',m'⟩ <;>
          simp only [hop1,Bool.false_eq_true] at hx
        rcases hargs:r'.args with _ | ⟨α₀,_ | ⟨α₁,_ | ⟨_,_⟩⟩⟩ <;>
          simp only [hargs,Bool.false_eq_true] at hx
        simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_cons,List.mem_nil_iff,
          or_false,decide_eq_true_eq] at hx
        obtain ⟨⟨⟨⟨⟨⟨hty',hk'⟩,h0⟩,h1⟩,hα⟩,hck⟩,l,-,⟨hle,hkl⟩,hcα⟩:=hx
        have hi':Ti.Q.inst b jf t'∈Ti.Q.insts:=(Ti.Q.mem_insts _).mpr ⟨b,hb,jf,hjf,t',ht',rfl⟩
        have hop2 : ∀ lo m,(Ti.Q.inst b jf t').row.op ≠ .readd lo m:=by
          intro lo m h; simp only [Program.inst,hrw,hop1] at h; cases h
        have hR:=hlin _ hi' hop2
        unfold Program.RowDef at hR
        simp only [Program.inst,hrw,hop1,Mem.res,Mem.arg,Inst.arg,hargs,hty',Inst.clock,hck,
          List.getD_cons_zero,List.getD_cons_succ,h0,h1,Mem.rd,hα,hk'] at hR
        have hg:M.k (α₁.at (unflat (Ti.Q.blk b).dims jf))=Build.gpow (tgt[jf] - l):=by
          rw [← hα]; exact memOf_cst6 _ _ hcα
        have hg0:M.k (α₀.at (unflat (Ti.Q.blk b).dims jf))=Build.gpow (tgt[jf] - l):=memOf_cst6 _ _ hcα
        rw [hg,hkl,← Build.ofK_mul,← Build.ofK_add,← Build.ofK_add] at hR
        have hv:=Build.ofK_inj hR
        try rw [hg0] at hv
        rw [gpow_scale l (tgt[jf] - l),Nat.sub_add_cancel hle] at hv
        exact hv.symm
    · rw [hres]
      show FE.ofK (M.k _)=FE.ofK (M.k _)
      rw [memOf_k6,memOf_k6,hcc,hce,hw]
  ·
    intro hj
    simp at hj
end
theorem nonReadd_of_tgoodE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (p:Column L.nuMain × Column L.nuRec) (hwf:Ti.Q.wf=true) (htw:Ti.Q.twinsOk=true)
    (hE3:NoE3 Ti.Q Ti.lay) (hok:Ti.Ok) (hg:TGoodE Ti L pw p) :
    NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zX L pw p.1 p.2)):=by
  have hone:=Ti.zX_one L pw p.1 p.2 hok
  have hX:=(wiringRelT_iff Ti.Q Ti.lay hok.1 _).mp ((wiringRelE0_iff hok.1 hE3).mp (Ti.wiringRelE0_zX L pw p hg))
  intro i hi hnr
  exact (rowDef_of_wiringX Ti.Q Ti.lay _ hwf htw hok.1 hone hX hi fun lo m h ↦ absurd h (hnr lo m)).1
end Lvm6.Node.Asm
end

-- Lvm6NodeAsmG.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Asm
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6 colOf)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Dep
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 tyLayOkRB)
open LeanVM.Parameters
def stW (q:Stack) (j:ℕ):FK:=FK.ofBF64 (q (QD.streamIdx j))
def wsS (q:Stack):List Word:=(List.range (2 ^ 16)).map fun j ↦ (stW q j).val.toBitVec
def sigV (q:Stack) (n:ℕ):FK:=stW q (QD.sB + (n - sgC))
def trOfS (q:Stack):Trace:=decode6 physicalPlan (wsS q)
def σOfS (q:Stack):Sig:=sigAt' (sigV q) sgC
def σlOfS (q:Stack):Sig:=sigAt' (sigV q) (sgC + 597)
theorem wsOf_getD (M:Mem) {n:ℕ} (hn:n < 2 ^ 16):(wsOf M).getD n 0=(M.k (sbC + n)).val.toBitVec:=by
  simp only [wsOf,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hn,Option.map_some,
    Option.getD_some]
theorem comCell_rec6 (q:Stack) {n:ℕ} (hn:n < 2 ^ 16) :
    comCell L6 (toPair q).1 (toPair q).2 true n=q (QD.streamIdx n):=by
  simp only [comCell,toPair,colOf,if_true,dif_pos hn,Vector.getElem_ofFn]
  congr 1
  simp only [QD.streamIdx,QD.recSlot,Ty.recOff]
  omega
theorem comCell_main6 (q:Stack) {n:ℕ} (hn:n < 2 ^ 22) :
    comCell L6 (toPair q).1 (toPair q).2 false n=q n:=by
  simp only [comCell,toPair,colOf,Bool.false_eq_true,if_false,dif_pos hn,Vector.getElem_ofFn]
theorem ksTgt_lt {f:Lvm6.KSP.KSFam} (hf:f∈ksP.fams) {r l:ℕ} (hr:r < f.rows) (hl:l < f.w) :
    f.tgt r l < 2 ^ 22:=by
  have hfit : ∀ g∈ksP.fams,g.tb + (g.w - 1) * g.ts + g.rows≤2 ^ 22:=by decide
  have:=hfit f hf
  have hm:l * f.ts≤(f.w - 1) * f.ts:=Nat.mul_le_mul_right _ (by omega)
  unfold Lvm6.KSP.KSFam.tgt
  omega
section Static
variable {B:TyBase6} (h:staticOk6 B=true)
include h
theorem regs_of_static :
    yDisjB B.Ti.lay.yregs=true∧(⟨B.bs,Ty.relayRounds,.sflat⟩:YReg)∈B.Ti.lay.yregs ∧
      (⟨B.bg,QD.sigLog,.sigma⟩:YReg)∈B.Ti.lay.yregs :=
  ⟨(staticOk6_ok h).streamRegs.disj,(staticOk6_ok h).streamRegs.sflat,(staticOk6_ok h).streamRegs.sigma⟩
variable (pw:ℕ→FK) (q:Stack)
theorem stream_cell6 {j:ℕ} (hj:j < 2 ^ 16):(memTi B.Ti L6 pw (toPair q)).k (sbC + j)=stW q j:=by
  have hc:=(cells6 (staticOk6_ok h).node.grd).1 j hj
  rw [memTi_cell hc.1 hc.2]
  obtain ⟨hd,hr1,-⟩:=regs_of_static h
  have hsrc:B.Ti.src? (B.bs + j)=some .sflat :=
    src?_of_mem hd hr1 ⟨Nat.le_add_right _ _,by simpa [Ty.relayRounds] using hj⟩
  have hw:B.Ti.sflatW (B.bs + j)=j:=by
    rw [B.mapsReg.2.1]
    exact (regW6_affine _ hd hr1 rfl hj).trans (Nat.zero_add j)
  rw [B.Ti.zX_eq_zOf L6 pw _ _ (by rw [hsrc]; simp)]
  simp only [TInst6.zOf,hsrc,hw,comCell_rec6 q hj,stW]
theorem sig_cell6 {i:ℕ} (hi:i < 2 * 597) :
    (memTi B.Ti L6 pw (toPair q)).k (sgC + i)=stW q (QD.sB + i):=by
  have hc:=(cells6 (staticOk6_ok h).node.grd).2 i hi
  rw [memTi_cell hc.1 hc.2]
  obtain ⟨hd,-,hr2⟩:=regs_of_static h
  have hi':i < 2 ^ QD.sigLog:=by simp only [QD.sigLog]; omega
  have hsrc:B.Ti.src? (B.bg + i)=some .sigma :=
    src?_of_mem hd hr2 (y:=B.bg + i) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi' _⟩
  have hw:B.Ti.sigmaW (B.bg + i)=QD.sB + i:=by
    rw [B.mapsReg.2.2]
    exact regW6_affine _ hd hr2 rfl hi'
  have hn:QD.sB + i < 2 ^ 16:=by simp only [QD.sB]; omega
  rw [B.Ti.zX_eq_zOf L6 pw _ _ (by rw [hsrc]; simp)]
  simp only [TInst6.zOf,hsrc,hw,comCell_rec6 q hn,stW]
theorem wsOf_eq6:wsOf (memTi B.Ti L6 pw (toPair q))=wsS q :=
  List.map_congr_left fun j hj ↦ by rw [stream_cell6 h pw q (List.mem_range.mp hj)]
theorem wsS_getD (q:Stack) {k:ℕ} (hk:k < 2 ^ 16):(wsS q).getD k 0=(stW q k).val.toBitVec:=by
  simp only [wsS,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk,Option.map_some,
    Option.getD_some]
theorem readers6 :
    trOfS q=decode6 physicalPlan (wsOf (memTi B.Ti L6 pw (toPair q))) ∧
      σOfS q=sigAt' (memTi B.Ti L6 pw (toPair q)).k sigI.sg ∧
      σlOfS q=sigAt' (memTi B.Ti L6 pw (toPair q)).k (sgC + 597):=by
  refine ⟨by rw [wsOf_eq6 h pw q]; rfl,?_,?_⟩
  · show sigAt' (sigV q) sgC=sigAt' _ sgC
    refine sigAt'_congr fun i hi ↦ ?_
    rw [sig_cell6 h pw q (by omega),sigV,Nat.add_sub_cancel_left]
  · refine sigAt'_congr fun i hi ↦ ?_
    rw [show sgC + 597 + i=sgC + (597 + i) by omega,sig_cell6 h pw q (by omega),sigV,
      Nat.add_sub_cancel_left]
theorem hM6 : ∀ i < 3072,∀ l < 17,
    (SP.mOf q i l).toBitVec.toNat=lw (wsOf (memTi B.Ti L6 pw (toPair q))) (17 * i + l):=by
  intro i hi l hl
  rw [wsOf_eq6 h pw q,lw,wsS_getD h q (by omega)]
  rfl
theorem ksAlias6:KSAlias (memTi B.Ti L6 pw (toPair q)).k (SP.xOf q) (SP.yOf q) :=
  (staticOk6_ok h).node.ks L6 pw (toPair q) q fun _ hf _ hr _ hl ↦ (comCell_main6 q (ksTgt_lt hf hr hl)).symm
end Static
theorem outRel6 {q:Stack} (hS:SP.SGood6 q):Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q):=hS.2.1
theorem spongeLink6 {q:Stack} (hS:SP.SGood6 q) :
    Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) (SP.spOf q) (fun i l ↦ SP.yOf q l i)
      (Lvm.KG.ksMsg 3072 (SP.mOf q) (SP.xOf q)):=by
  have hl:=hS.2.2
  unfold SP.LinkRel at hl
  rw [SP.ksSplit_eq,contRows6_eq] at hl
  exact hl
section Bits
open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits
variable {lay:Typed.Lay} {z:ℕ→FK}
  (hb : ∀ S∈bitsSpecs6 lay,∀ x < S.n,∃ w,boolBlk6 S w x∈lay.aux∧outBlk6 S w x∈lay.aux)
  (hrow : ∀ blk∈lay.aux,∀ r∈blk.rows,ARowHolds lay z 0 r)
include hb hrow
theorem bitsOuts6P :
    ∀ S∈bitsSpecs6 lay,∀ x < S.n,∃ wv:FK,(S.rd=true→(memOf lay z).k (S.wc x)=wv) ∧
      ∀ i < S.outs.length,(S.out i).Valid→(memOf lay z).k (S.oc i x)=⟨(S.out i).word wv.val⟩:=by
  intro S hS x hx
  obtain ⟨w,hbo,hou⟩:=hb S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hbo) (hrow _ hou)
theorem sigBits6P:SigBits sigI (qsig6 sigI sigIl sbC (pS lay ⟨nK,0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6,sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)))
    ⟨by decide,by decide⟩ (bitsOuts6P hb hrow)
theorem sigBitsC6P:SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay ⟨nK,0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6,sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)))
    (bitsOuts6P hb hrow)
theorem posOut6P {k:ℕ} (hk:k < opensP17.length) {l:ℕ} (hl:l < 2) {q:ℕ} (hq:q < nDraws k)
    {zz:ℕ} (hzz:zz < 64) :
    (memOf lay z).k (posOut k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l)).val⟩:=by
  have hS:posSpec6 k l∈bitsSpecs6 lay:=by
    simp only [bitsSpecs6]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,?_⟩))
    rcases (by omega:l=0∨l=1) with rfl | rfl <;> simp
  obtain ⟨wv,h1,h2⟩:=bitsOuts6P hb hrow _ hS q hq
  have hout:(posSpec6 k l).out zz = .bit zz:=getD_bit hzz
  have:=h2 zz (by simp [posSpec6,hzz]) (by rw [hout]; exact hzz)
  rw [hout,posSpec6_oc] at this
  have e:=h1 (by simp only [posSpec6])
  rw [posSpec6_wc] at e
  rw [e]
  exact this
open Multiproof.Plan in
theorem projectedLinks6P :
    ProjectedLinks Multiproof.SmallCaps.physicalPlan lay6 opensP17 (memOf lay z):=by
  apply projectedLinks_of_bits
  intro o ho x hx
  let S:=projectionSpec Multiproof.SmallCaps.physicalPlan lay6 o
  have hS:S∈bitsSpecs6 lay:=List.mem_append_right _ (List.mem_map_of_mem ho)
  obtain ⟨wv,read,output⟩:=bitsOuts6P hb hrow S hS x hx
  have first:0 < S.outs.length:=by change 0 < 1; decide
  have valid:(S.out 0).Valid:=by change (BOut.fld Multiproof.TruncatedMerkle.trimBits (64 - Multiproof.TruncatedMerkle.trimBits)
    Multiproof.TruncatedMerkle.trimBits).Valid; norm_num [BOut.Valid,Multiproof.TruncatedMerkle.trimBits]
  have row:=output 0 first valid
  rw [← read rfl] at row
  exact row
end Bits
theorem opens_per:opensP17.all (fun o ↦ decide (0 < o.per))=true :=
  ((Bool.and_eq_true _ _).mp Dep.nodeStaticB_true).1
theorem getD_of_drop_take {P pl:List PE6} {i0 n m:ℕ} (hplan:(P.drop i0).take n=pl) (hm:m < n) :
    P.getD (i0 + m) default=pl.getD m default:=by
  rw [← hplan,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hm,
    List.getElem?_drop]
private theorem draw_facts_of_checks (P:List PE6) (os:List Open6Q)
    (hOK:opensOK P os=true) (hq:qOkS6 P os 16 6 11=true) (hs:streamOkL6 P=true)
    {k:ℕ} (hk:k < os.length) {j:ℕ} (hj:j < (os.getD k default).t) :
    (os.getD k default).pd0 + j / (os.getD k default).per < P.length ∧
      j % (os.getD k default).per * (os.getD k default).h + (os.getD k default).h≤128:=by
  set o:=os.getD k default with ho
  have hmem:o∈os:=by
    rw [ho,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    exact List.getElem_mem hk
  simp only [opensOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hOK
  obtain ⟨⟨-,hlen⟩,hplan⟩:=hOK.1 o hmem
  simp only [qOkS6,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hpath,-⟩,-⟩,-⟩,-⟩:=hq.2 o hmem
  have hy:1 < 1 + o.path:=by omega
  have hjt:j * (1 + o.path) + 1 < o.t * (1 + o.path):=by
    have:(j + 1) * (1 + o.path)≤o.t * (1 + o.path):=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  have hiP:o.i0 + (j * (1 + o.path) + 1) < P.length :=
    lt_of_lt_of_le (Nat.add_lt_add_left hjt _) hlen
  have hent:=getD_of_drop_take hplan hjt
  rw [Open6Q.plan_getD o hj hy,if_neg (by omega)] at hent
  have he:=streamOk6_entry hs hiP
  rw [hent] at he
  simp only [entryOk6,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨-,-⟩,-⟩,hsh⟩,hpd⟩,-⟩,-⟩:=he
  exact ⟨lt_trans hpd hiP,hsh⟩

theorem draw_facts {k:ℕ} (hk:k < opensP17.length) {j:ℕ} (hj:j < (opensP17.getD k default).t) :
    (opensP17.getD k default).pd0 + j / (opensP17.getD k default).per < P6.length ∧
      j % (opensP17.getD k default).per * (opensP17.getD k default).h + (opensP17.getD k default).h≤128:=by
  exact draw_facts_of_checks _ _ opensOKP17 qOkSP17 streamOkP17 hk hj
theorem posBits6_of {lay:Typed.Lay} {z:ℕ→FK}
    (hb : ∀ S∈bitsSpecs6 lay,∀ x < S.n,∃ w,boolBlk6 S w x∈lay.aux∧outBlk6 S w x∈lay.aux)
    (hrow : ∀ blk∈lay.aux,∀ r∈blk.rows,ARowHolds lay z 0 r) :
    PosBits6 (wsOf (memOf lay z)) (memOf lay z):=by
  intro k hk j hj zb hzb
  obtain ⟨hdraw,hsh⟩:=draw_facts hk hj
  have hmem:opensP17.getD k default∈opensP17:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    exact List.getElem_mem hk
  have hper:0 < (opensP17.getD k default).per:=by
    simpa using List.all_eq_true.mp opens_per _ hmem
  generalize hO:opensP17.getD k default=o at hdraw hsh hper hj hzb ⊢
  have hh:0 < o.h:=by omega
  have hn128:j % o.per * o.h + zb < 128:=by omega
  have hq:j / o.per < nDraws k:=by
    have h1:(j / o.per + 1) * o.per≤o.t + o.per - 1:=by
      have:=Nat.div_mul_le_self j o.per
      rw [Nat.add_mul,Nat.one_mul]; omega
    have h2:=(Nat.le_div_iff_mul_le hper).mpr h1
    unfold nDraws; rw [hO]; omega
  have hl2:(j % o.per * o.h + zb) / 64 < 2:=by omega
  have hz64:(j % o.per * o.h + zb) % 64 < 64:=Nat.mod_lt _ (by norm_num)
  have hP:=posOut6P hb hrow hk hl2 hq hz64
  rw [show 64 * ((j % o.per * o.h + zb) / 64) + (j % o.per * o.h + zb) % 64=j % o.per * o.h + zb by omega,
    hO] at hP
  have hpos:Dep.posOut k (j / o.per) (j % o.per * o.h + zb)=bitBase6 opensP17 lay6 k + o.h * j + zb:=by
    have hnu:j % o.per * o.h + zb < usedBits k:=by
      unfold usedBits; rw [hO]
      have h3:(j % o.per + 1) * o.h≤o.per * o.h:=Nat.mul_le_mul_right _ (Nat.mod_lt _ hper)
      rw [Nat.add_mul,Nat.one_mul] at h3; omega
    have hdiv:(j % o.per * o.h + zb) / o.h=j % o.per:=by
      rw [Nat.mul_comm,Nat.mul_add_div hh,Nat.div_eq_of_lt hzb,Nat.add_zero]
    have hmod:(j % o.per * o.h + zb) % o.h=zb:=by
      rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hzb]
    have hjq:j / o.per * o.per + j % o.per=j:=by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j o.per
    unfold Dep.posOut; rw [hO,if_pos ⟨hnu,by rw [hdiv,hjq]; exact hj⟩,hdiv,hmod,hjq]
  rw [← hpos,hP]
  have hidx:ansLane6 P6 (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 16:=by
    have hw:hashedLen6 P6≤8 * (wsOf (memOf lay z)).length:=by
      rw [wsOf_length,W.blocks_P17.1]; norm_num
    have h4:ansLane6 P6 (o.pd0 + j / o.per) + 4≤2 ^ 16:=by
      have:=ansLane6_bound streamOkP17 hw hdraw
      rw [wsOf_length] at this; exact this
    omega
  unfold ansBit6
  rw [lw,wsOf_getD _ hidx,← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ hz64
end Lvm6.Node.Asm
end
