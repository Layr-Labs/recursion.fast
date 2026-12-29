import LvmDecide
import LvmQRingG
import LvmQLinkSigma
import LvmQSumcheckCore
import LvmLoopMleFast
import LvmQSigHdr

-- LvmQAsmHarRun.lean
section
set_option autoImplicit false
namespace Lvm.Har
open Lvm DM
def pos (s:RS):Nat:=s.ent + s.msg
def busPh (p:Params):DM (List FE × FE × FE × List FE × List FE × List FE):=do
  let alphas ← samples busBits
  let beta ← sampleE
  let (countRoot,point,values) ← verifyGkrGrandProducts p.busDepth
  require (countRoot != 0)
  let leafdec ← readEs p.leafdecReads
  pure (alphas,beta,countRoot,point,values,leafdec)
def tabPh (p:Params) (m:M3) (pub:Pub) (bus:BusOut) (point:List FE) :
    DM (List (List FE × List FE)):=do
  let xi ← sampleE
  let tables:=m.tables pub
  let nC:=(tables.map (·.nConstraints)).sum
  let xiPowers:=powers xi (nC + 3)
  let formPowers:=xiPowers.drop nC
  tableSumcheck p.tableRounds tables bus.forms (xiPowers.take nC) formPowers
    point (dot formPowers bus.totals)
def tapePh (p:Params):DM TapeRes:=dTape p.logN
def wirePhC (p:Params) (pub:Pub) (claim:KeccakClaim):DM (WireOut × List FE):=do
  dRange p pub
  Shape.dWireC p pub claim
def ksPh (p:Params):DM (List FE × List FE × KeccakOut × (FE × (List FE→FE))):=do
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccak p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  pure (rk,vks,kko,kring)
def ksLinkPh (p:Params) (m:M3) (rk:List FE) (pub:Pub):DM (Bool × List (Com × BlockClaim)):=do
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  pure (m.ksLink ⟨kchal,kshift,kvals,rk,pub⟩)
def claimsOfZ (p:Params) (m:M3) (pub:Pub) (bus:BusOut) (evals:List (List FE × List FE))
    (tp:TapeRes) (wo:WireOut × List FE) (rk vks:List FE) (kko:KeccakOut)
    (kring:FE × (List FE→FE)) (kLinkClaims:List (Com × BlockClaim)):List (Com × BlockClaim × FE) :=
  Shape.dClaimsZ m p pub bus.claims evals tp wo.1 wo.2 rk vks (keccakClaims m.ksBlock kko kring) kLinkClaims
def openPhZ (p:Params) (pub:Pub) (claims:List (Com × BlockClaim × FE)):DM Unit :=
  Shape.dOpenZ p (Shape.smallP p pub) claims
def decideProgH (p:Params) (m:M3) (vk c:Vector UInt8 32):DM Acc:=do
  let sig ← read
  let pub:=pubOf vk c sig
  skip (nodeBytes * 2 ^ (p.level ⟨.main,0⟩).cap)
  skip (nodeBytes * 2 ^ (p.level ⟨.crec,0⟩).cap)
  let (alphas,beta,countRoot,point,values,leafdec) ← busPh p
  let bus:=m.busFinal ⟨alphas,beta,countRoot,point,values,leafdec,pub⟩
  require bus.ok
  let evals ← tabPh p m pub bus point
  let accOut ← accFold p m pub evals
  let tp ← tapePh p
  let wo ← wirePhC p pub tp.claim
  let (rk,vks,kko,kring) ← ksPh p
  let (okK,kLinkClaims) ← ksLinkPh p m rk pub
  require okK
  openPhZ p pub (claimsOfZ p m pub bus evals tp wo rk vks kko kring kLinkClaims)
  pure accOut
set_option maxHeartbeats 4000000 in
theorem decideProg_eq (p:Params) (m:M3) (vk c:Vector UInt8 32) :
    decideProg p m vk c=decideProgH p m vk c:=by
  funext sig s
  simp only [decideProg,decideProgH,busPh,tabPh,tapePh,wirePhC,ksPh,ksLinkPh,openPhZ,claimsOfZ,
    bind_assoc,pure_bind]
end Lvm.Har
end

-- LvmQAsmHarBase.lean
section
set_option autoImplicit false
namespace Lvm.Har
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.M3 Lvm.Replay Lvm.Q1 DM
def Replays {α β:Type} (c:Ctx) (M:Mem) (sig:ByteArray) (F:DM α) (g:BM β) (p:Ptr)
    (P P':Nat) (R:α→β→Prop):Prop :=
  Lvm.QSig.Ok c M g p → ∀ s:RS,pos s=P→s.ok=true →
    (F sig s).2.ok=true∧pos (F sig s).2=P'∧R (F sig s).1 (g p).1
inductive CW where
  | point (blk:Placement) (z:List Cell)
  | ring (blk:Placement) (pt cs:List Cell)
  | sum (nu:Nat) (parts:List (Cell × Placement × List Cell))
structure CClaim where
  com:Com
  cw:CW
  value:Cell
def CClaim.val (M:Mem) (cc:CClaim):Com × BlockClaim :=
  (cc.com,match cc.cw with
    | .point blk z => BlockClaim.point blk (vs M z) (cc.value.val M)
    | .ring blk pt cs => ⟨blk,fun x => ringWeight (vs M pt) x (vs M cs),cc.value.val M⟩
    | .sum nu parts => sumClaim nu (parts.map fun (k,blk,z) => (k.val M,blk,vs M z)) (cc.value.val M))
structure TShape where
  τ:Nat
  cols:List (Option (Bool × Nat))
  cons:List CPoly
  reads:List (Key × Nat)
  seeds:List (Key × Nat)
def colKind:ColSrc→Option (Bool × Nat)
  | .com rec off => some (rec,off)
  | .fix _ _ => none
def _root_.Lvm.M3.Tab.shape (t:Tab):TShape:=⟨t.τ,t.cols.map colKind,t.cons,t.reads,t.seeds⟩
theorem kAt_sigma (p:Params) (ws:List Word) (j:Nat) (hj:8 * j + 8≤hashedLen p)
    (hl:j < ws.length):kAt (sigma p ws) (8 * j)=laneK ws j:=by
  have hb : ∀ i < 8,(sigma p ws).get! (8 * j + i)=(wordsBytes ws).getD (8 * j + i) 0:=by
    intro i hi
    rw [get!_bl,sigma,bl_mk,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_take,if_pos (by (clear * - hj hi; omega))]
  have e:(List.range 8).map (fun i => (sigma p ws).get! (8 * j + i))=wordBytes (ws.getD j 0):=by
    have hwb:=wordsBytes_slice ws j 1
    rw [List.take_one,show (ws.drop j).head? = some (ws.getD j 0) by
      simp [List.getD_eq_getElem?_getD,List.head?_drop,List.getElem?_eq_getElem hl]] at hwb
    simp only [Option.toList_some] at hwb
    rw [show wordsBytes [ws.getD j 0]=wordBytes (ws.getD j 0) by simp [wordsBytes]] at hwb
    rw [← hwb]
    refine List.ext_getElem (by simp [wordsBytes_length]; (clear * - hl; omega)) fun i h1 h2 => ?_
    simp only [List.length_map,List.length_range] at h1
    rw [List.getElem_map,List.getElem_range,hb i h1,List.getElem_take,List.getElem_drop,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem]
    · rfl
  have hu:(laneAt (sigma p ws) (8 * j)).toNat=(ws.getD j 0).toNat:=by
    show u64At (sigma p ws) (8 * j)=_
    rw [u64At_eq,e,ofLE_wordBytes]
  unfold kAt laneK
  congr 1
  apply UInt64.toNat.inj
  rw [hu]
  rfl
theorem streamed_sigma {M:Mem} (p:Params) (ws:List Word) {N T:Nat}
    (hst : ∀ j < N,M.k j=laneK ws j) (hTN:T≤N) (hT:8 * T≤hashedLen p) (hl:T≤ws.length) :
    Streamed M (sigma p ws) T:=fun j hj =>
  (hst j (by (clear * - hTN hj; omega))).trans (kAt_sigma p ws j (by (clear * - hT hj; omega)) (by (clear * - hl hj; omega))).symm
end Lvm.Har
end
