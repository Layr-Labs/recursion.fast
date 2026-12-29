import Lvm6NodeV
import Lvm6NodeAsmG
set_option autoImplicit false
namespace Lvm6.Node.Asm
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6)
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tyBaseOf tiOfL)
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 inst6)
open LeanVM.Parameters
def rest6 (B:TyBase6) (h:staticOk6 B=true) (x:Hdr) (q:Stack):Prop :=
  SP.SGood6 q∧Ty.TGood6 (inst6 B h x) q
def restIO (B:TyBase6) (h:staticOk6 B=true) (x:Hdr) (q:Stack):Prop :=
  (Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q)∧SP.LinkRel q)∧Ty.TGood6 (inst6 B h x) q
theorem restIO_of_rest {B:TyBase6} {h:staticOk6 B=true} {x:Hdr} {q:Stack}
    (hr:rest6 B h x q):restIO B h x q:=⟨⟨hr.1.2.1,hr.1.2.2⟩,hr.2⟩
noncomputable def memAt (B:TyBase6) (x:Hdr) (q:Stack):Mem :=
  memTi B.Ti L6 (pwOf B.Ti (hdrBytes x)) (toPair q)
def DecAt (Φ:Phases) (B:TyBase6) (x:Hdr) (q:Stack):Prop :=
  F6 Φ P17 (digAt (memAt B x q).k sigI.vk) (reassemble6 P6 (semanticTrace (wsOf (memAt B x q))))
    (accOf P17 (reassemble6 P6 (semanticTrace (wsOf (memAt B x q)))) (semanticTrace (wsOf (memAt B x q))))=true
theorem decAt_iff {B:TyBase6} (h:staticOk6 B=true) (Φ:Phases) (x:Hdr) (q:Stack) :
    DecAt Φ B x q↔F6 Φ P17 x.vk (reassemble6 P6 (semanticTrace (wsS q)))
      (accOf P17 (reassemble6 P6 (semanticTrace (wsS q))) (semanticTrace (wsS q)))=true:=by
  unfold DecAt memAt
  rw [wsOf_eq6 h _ q,show sigI.vk=pbC + 11 from rfl,
    key_cells (staticOk6_ok h).node.pub L6 x (toPair q)]
theorem ginj6 {Ti:TInst6} (hA:AsmOk6 Ti):GInj (max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16)):=by
  intro a b ha hb hab
  have hm:max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16)≤2 ^ 64 - 1 :=
    max_le hA.cellsLt.le (by simp only [sbC]; norm_num)
  exact Lvm.FK.FKx_pow_inj (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) hab
theorem pow_inj1024 : ∀ a b,a < 1024→b < 1024→FK.x ^ a=FK.x ^ b→a=b :=
  fun _ _ ha hb h ↦ Lvm.FK.FKx_pow_inj (by omega) (by omega) h
section Deployed
variable (lay:Lay) (P:Lvm6.V.PT) (h:staticOk6 (tyBaseOf lay P)=true)
include h
theorem readdOk6 (hA:AsmOk6 (tiOfL lay)) (pw:ℕ→FK) (q:Stack)
    (hg:TGoodE (tiOfL lay) L6 pw (toPair q)) :
    ReaddOk (tiOfL lay).Q (memTi (tiOfL lay) L6 pw (toPair q)):=by
  have hS:=staticOk6_ok h
  have hok:(tiOfL lay).Ok:=⟨hS.lay,hS.one⟩
  exact readdOk_of_chk6 (tiOfL lay) L6 pw (toPair q).1 (toPair q).2 hA.readd
    (nonReadd_of_tgoodE (tiOfL lay) L6 pw (toPair q) hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hg)
theorem nodeFacts6_deployed (hA:AsmOk6 (tiOfL lay)) (Φ:Phases) (x:Hdr) (q:Stack) (hb:x.b=1)
    (_ht:TreeOk q x.h) (hr:rest6 (tyBaseOf lay P) h x q) (hdec:DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q:=by
  have hS:=staticOk6_ok h
  have hok:(tiOfL lay).Ok:=⟨hS.lay,hS.one⟩
  have hg:TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q):=hr.2.1
  have hrow : ∀ blk∈(tiOfL lay).lay.aux,∀ r∈blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zX L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd:=readdOk6 lay P h hA _ q hg
  have hfl:=flag_cell hS.node.pub L6 x (toPair q) hb
  obtain ⟨htr,hσ,hσl⟩:=readers6 h (pwOf (tiOfL lay) (hdrBytes x)) q
  have hσl':=hσl.trans (sigLeaf_of_tgoodE (tiOfL lay) L6 _ (toPair q) rfl hS.node.grd.wf
    hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg hfl).symm
  exact nodeFacts6_of_cells Φ trOfS σOfS σlOfS x q hb (tiOfL lay) L6 (toPair q)
    (max ((ctxOf (tiOfL lay).Q).cells .K) (sbC + 2 ^ 16)) (SP.spOf q) (SP.yOf q) (SP.mOf q) (SP.xOf q)
    rfl hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg (ginj6 hA) (le_max_left _ _)
    (le_max_right _ _) pow_inj1024 hS.node.pow hS.node.cst hS.node.pub (ksAlias6 h _ q)
    (posBits6_of hS.node.bits hrow) (sigBits6P hS.node.bits hrow) (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow) (outRel6 hr.1) (spongeLink6 hr.1) (hM6 h _ q) hdec (key_cells hS.node.pub L6 x (toPair q))
    (cp_cells hS.node.pub L6 x (toPair q)) (by rw [physicalTrace,← physicalPlan_eq]; exact htr) hσ hσl'
theorem nodeFacts6_io (Φ:Phases) (x:Hdr) (q:Stack) (hb:x.b=1)
    (hr:restIO (tyBaseOf lay P) h x q) (hdec:DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q:=by
  have hS:=staticOk6_ok h
  have hok:(tiOfL lay).Ok:=⟨hS.lay,hS.one⟩
  have hA:=hS.asm
  have hg:TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q):=hr.2.1
  have hrow : ∀ blk∈(tiOfL lay).lay.aux,∀ r∈blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zX L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd:=readdOk6 lay P h hA _ q hg
  have hfl:=flag_cell hS.node.pub L6 x (toPair q) hb
  obtain ⟨htr,hσ,hσl⟩:=readers6 h (pwOf (tiOfL lay) (hdrBytes x)) q
  have hσl':=hσl.trans (sigLeaf_of_tgoodE (tiOfL lay) L6 _ (toPair q) rfl hS.node.grd.wf
    hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg hfl).symm
  exact nodeFacts6_of_cells Φ trOfS σOfS σlOfS x q hb (tiOfL lay) L6 (toPair q)
    (max ((ctxOf (tiOfL lay).Q).cells .K) (sbC + 2 ^ 16)) (SP.spOf q) (SP.yOf q) (SP.mOf q) (SP.xOf q)
    rfl hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg (ginj6 hA) (le_max_left _ _)
    (le_max_right _ _) pow_inj1024 hS.node.pow hS.node.cst hS.node.pub (ksAlias6 h _ q)
    (posBits6_of hS.node.bits hrow) (sigBits6P hS.node.bits hrow) (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow) hr.1.1 hr.1.2 (hM6 h _ q) hdec (key_cells hS.node.pub L6 x (toPair q))
    (cp_cells hS.node.pub L6 x (toPair q)) (by rw [physicalTrace,← physicalPlan_eq]; exact htr) hσ hσl'
theorem nodeFacts6_noTree (Φ:Phases) (x:Hdr) (q:Stack) (hb:x.b=1)
    (hr:rest6 (tyBaseOf lay P) h x q) (hdec:DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q :=
  nodeFacts6_io lay P h Φ x q hb (restIO_of_rest hr) hdec
theorem nodeFacts6_static (Φ:Phases) (x:Hdr) (q:Stack) (hb:x.b=1) (ht:TreeOk q x.h)
    (hr:rest6 (tyBaseOf lay P) h x q) (hdec:DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q :=
  nodeFacts6_deployed lay P h (staticOk6_ok h).asm Φ x q hb ht hr hdec
theorem node6V_deployed (hA:AsmOk6 (tiOfL lay)) (Φ:Phases)
    (hdec : ∀ x q,x.b=1→TreeOk q x.h→ rest6 (tyBaseOf lay P) h x q→DecAt Φ (tyBaseOf lay P) x q) :
    Stmt.node6V (fun _ => layeredVS Φ) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_Q Φ _ trOfS σOfS σlOfS fun x q hb ht hr ↦
    nodeFacts6_deployed lay P h hA Φ x q hb ht hr (hdec x q hb ht hr)
end Deployed
end Lvm6.Node.Asm
