import LogDepth
import BipartiteRead
namespace Lvm6.ProjectedTerminalRun
open RecursionFast Lvm.X Lvm.Bip
open ProjectedRow.LogTree (pos Ptr pos_le)
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
def indexBase:=2^34
def index:XIR:=idxIR4TDyn indexBase 256
def mark:XIR := .seq (.input 238 255)
  (.blk [.const 239 (toWord (indexBase-1)),.op .add 239 239 238,
    .op .add 239 239 238,.op .or 256 255 255])
def probe:XIR := .seq mark (.seq (.store 239 cOne) (.load 238 239))
theorem probe_wf:WF probe:=by
  simp +decide [probe,mark,WF]
theorem probe_fixed:NoLoopT probe:=by simp [probe,mark,NoLoopT]
theorem probe_checks (t:ℕ) :
    cost probe t≤24∧sizeIR probe≤24∧outs probe t=0:=by
  simp +decide [probe,mark,cost,outs,blkSteps]
variable {s:St} {c:Digest} {π:Proof} {L:Log}
attribute [local irreducible] semXIR rd storeM runPrims
theorem probe_sem (hd:RdDom (pos π) c π L) (hp:Ptr (pos π) s)
    (hp64:pos π≤2^60) :
    let u:=semXIR (crTape c π L) probe s
    (rd u.M 238≠0↔indexBase+L.length+L.length≤s.M.size) ∧
    (indexBase+L.length+L.length≤s.M.size →
      rd u.M 256=toWord (pos π) ∧
      ∀ y,256 < y→y < indexBase-1→ rd u.M y=rd s.M y):=by
  let I:=crTape c π L
  let a:=indexBase-1+L.length+L.length
  have huge:256 < a:=by unfold a indexBase;omega
  have h64:a < 2^64:=by have:=hd.small; unfold a indexBase;omega
  let u:=semXIR I mark s
  have hu:Inv u.M:=inv_sem I probe_wf.1 hp.1
  have hz:u.M.size=s.M.size:=size_sem ..
  have size:=hp.1.1
  simp only [regs] at size
  have hn:I.getD (rd s.M 255).toNat 0=toWord L.length:=by
    rw [hp.2,toNat_toWord (by omega)]
    exact cr_tp_posL hd
  have ha:rd u.M 239=toWord a:=by
    simp only [u,mark,semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [rd_set_self,rd_set_ne,hn,add_toWord]
    rfl
  let N:=storeM u.M 239 cOne
  have hz':N.size=s.M.size:=(size_storeM ..).trans hz
  have haddr:rd N 239=toWord a :=
    (storeM_frame hu (by decide) (by decide) (by decide)).trans ha
  have hres:(semXIR I probe s).M=N.setIfInBounds 238 (rd N a):=by
    rw [probe,semXIR_seq,semXIR_seq]
    change (semXIR I (.load 238 239) (semXIR I (.store 239 cOne) u)).M=_
    simp only [semXIR]
    change N.setIfInBounds 238 (rd N (rd N 239).toNat)=_
    rw [haddr,toNat_toWord h64]
  have hstore (h:indexBase+L.length+L.length≤s.M.size) (i:ℕ) (hi:256≤ i) :
      rd N i=if i=a then rd u.M cOne else rd u.M i :=
    rd_storeM hu ha (by unfold regs;omega) h64
      (by rw [hz]; unfold a indexBase at *;omega) (by decide) (by decide)
      (by unfold cTmp;omega)
  dsimp only
  rw [hres]
  constructor
  · rw [rd_set_self (by omega)]
    constructor
    · intro hne
      by_contra hn
      have hbound : ¬a < N.size:=by rw [hz']; unfold a indexBase at *;omega
      apply hne
      simp [rd,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_lt hbound)]
    · intro h
      rw [hstore h a huge.le,ite_eq_left rfl,show rd u.M cOne=1 from hu.2 0 (by decide)]
      decide
  · intro h
    have hm:256 < s.M.size:=by unfold indexBase at h;omega
    constructor
    · rw [rd_set_ne (by decide),hstore h _ le_rfl,ite_eq_right (by omega)]
      simp only [u,mark,semXIR,runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | ((try simp only [size_set]);omega))
        only [rd_set_self,rd_set_ne,hp.2,XOp.eval,BitVec.or_self]
    · intro y hy hl
      rw [rd_set_ne (by omega),hstore h _ hy.le,ite_eq_right (by unfold a;omega)]
      simp only [u,mark,semXIR,runPrims,List.foldl,Prim.run]
      simp (disch:=omega) only [rd_set_ne]
theorem probe_index (hd:RdDom (pos π) c π L) (hp:Ptr (pos π) s)
    (hp64:pos π≤2^60) (hr:indexBase+L.length+L.length≤s.M.size) :
    let u:=semXIR (crTape c π L) probe s
    semXIR (crTape c π L) index u=semXIR (crTape c π L) (idxIR4T indexBase (pos π)) u ∧
    BoundsOk (crTape c π L) (extractorInput c π L).length index u :=
  idxIR4TDyn_eq_and_bounds (bX:=indexBase) (pLAddr:=256) (by decide) (by decide) (by decide) hp64 c π L rfl hd.hq hd.ht _
    (inv_sem _ probe_wf hp.1) (by rw [size_sem]; exact hr) ((probe_sem hd hp hp64).2 hr).1
end Lvm6.ProjectedTerminalRun
