import ProjectedFrontSeek
import ProjectedFrontRecords
import ProjectedFrontTickets

-- ProjectedFrontCoin.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedRow.LogTree (targetWords)
variable {w:ℕ}
def arg (I:Array Word) (a:Word) (j:ℕ):=I.getD (a+toWord j).toNat 0
def coinGuard:=XIR.seq (.input 140 rP)
  (.seq (.blk [.const 145 5,.op .add 146 rP 145])
  (.seq (.input 141 146)
  (.seq (.blk [.const 145 6,.op .add 146 rP 145])
  (.seq (.input 142 146)
    (.blk [.const 145 41,.op .eq 190 140 145,
           .op .eq 146 141 249,.op .and 190 190 146,
           .const 145 65,.op .eq 146 142 145,.op .and 190 190 146])))))
def coinFirst:=XIR.seq (.blk [.op .add crTA rP cOne]) crLd4
def matchesCoin:=XIR.seq coinGuard (.ite 190 (.seq coinFirst compare) (.blk []))
theorem coinGuard_small:Small coinGuard:=by
  constructor
  · simp +decide [coinGuard,WF]
  · simp +decide [coinGuard,Lo]
  · intro k hk
    simp [coinGuard,Writes,Prim.dst]
    unfold rP rCW at hk
    omega
theorem coinFirst_small:Small coinFirst:=by
  apply Small.seq _ small_read
  constructor
  · simp +decide [WF]
  · simp +decide [Lo]
  · intro k hk
    simp [Writes,Prim.dst,crTA]
    unfold rP rCW at hk
    omega
theorem coin_small:Small matchesCoin:=by
  have h:=coinFirst_small.seq small_compare
  refine coinGuard_small.seq ⟨⟨h.wf,by simp [WF]⟩,⟨h.lo,by simp [Lo]⟩,?_⟩
  exact fun k hk => not_or.mpr ⟨h.slim _ hk,by simp [Writes]⟩
theorem guard_raw (h:Inv s.M) :
    rd (semXIR I coinGuard s).M 190≠0 ↔
      I.getD (rd s.M rP).toNat 0=41∧arg I (rd s.M rP) 5=rd s.M 249 ∧
      arg I (rd s.M rP) 6=65:=by
  have hm:=h.1
  have hb (x:Bool):bW x≠0↔x=true:=by cases x <;> decide
  simp only [coinGuard,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,rP] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,eq_bW,bW_and,hb,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl
theorem guard_spec (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) (hw:rd s.M 249=toWord w) :
    rd (semXIR (crTape x π L) coinGuard s).M 190≠0 ↔
      L[i].1.size=41∧(packBytes L[i].1.data.toList).getD 4 0=toWord w ∧
      (packBytes L[i].1.data.toList).getD 5 0=65:=by
  have hl:=h.posE_lt hi
  have hs:=h.hq _ (List.getElem_mem hi)
  have ht:toWord L[i].1.size=41↔L[i].1.size=41:=by
    rw [←BitVec.toNat_inj,toNat_toWord hs];rfl
  rw [guard_raw hv,hp,hw,toNat_toWord (by omega),cr_tp_len h hi,ht]
  by_cases hz:L[i].1.size=41
  · have he (j:ℕ) (hj:j < 6) :
        arg (crTape x π L) (toWord (posE4 (pos π) L i)) (j+1) =
        (packBytes L[i].1.data.toList).getD j 0:=by
      rw [arg,toWord_add,toNat_toWord (by omega),show posE4 (pos π) L i+(j+1) =
        posE4 (pos π) L i+1+j by omega]
      exact cr_tp_q h hi (by omega)
    rw [show (5:ℕ)=4+1 by rfl,he 4 (by decide),he 5 (by decide)]
  simp [hz]
theorem coin_first (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) (hl:L[i].1.size=41)
    (hd:Hot s.M d) :
    rd (semXIR (crTape x π L) (.seq coinFirst compare) s).M 190≠0↔win L[i].1 0=d:=by
  have hm:=hv.1
  have h1:rd s.M cOne=1:=hv.2 _ (by decide)
  have hh:keyAt π L i + 3 < 2^64:=by unfold keyAt;have:=h.posE_lt hi;omega
  have hw:WF (.blk [.op .add crTA rP cOne]):=by simp +decide [WF]
  have ha:rd (semXIR (crTape x π L) (.blk [.op .add crTA rP cOne]) s).M crTA =
      toWord (keyAt π L i):=by
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_self ((by decide:crTA < regs).trans_le hm),hp,h1,XOp.eval,toWord_add_one]
  have ht:targetWords (semXIR (crTape x π L) coinFirst s)=packBytes (win L[i].1 0).toList:=by
    rw [coinFirst,semXIR_seq,targetWords,cr_ld4_sem _ _ (inv_sem _ hw hv) hh ha]
    have hw' (j:ℕ) (hj:j < 4) :
        (crTape x π L).getD (keyAt π L i+j) 0=(packBytes (win L[i].1 0).toList).getD j 0 :=
      (cr_tp_q h hi (by omega:j < (L[i].1.size+7)/8)).trans
        (by
          have hw:=cr_win_getD L[i].1 (a:=0) (by omega) hj
          rw [Nat.zero_add] at hw
          exact hw.symm)
    rw [show (crTape x π L).getD (keyAt π L i) 0=_ from hw' 0 (by decide),
      hw' 1 (by decide),hw' 2 (by decide),hw' 3 (by decide)]
    exact (cr_pk_digest_eq4 _).symm
  have hk:=coinFirst_small
  have hd':=cr_pk_digest_eq4 d
  rw [←hd 0 (by decide),←hd 1 (by decide),←hd 2 (by decide),←hd 3 (by decide)] at hd'
  rw [semXIR_seq,cmp_eq (inv_sem _ hk.wf hv),ht,
    hk.preserve hv 240 (by decide),hk.preserve hv 241 (by decide),
    hk.preserve hv 242 (by decide),hk.preserve hv 243 (by decide)]
  change [rd s.M (240+0),rd s.M (240+1),rd s.M (240+2),rd s.M (240+3)]=_↔_
  rw [←hd']
  exact ⟨fun e => (packBytes_digest_inj e).symm,fun e => by rw [e]⟩
theorem coin_det {a b:ByteArray} (hs:a.size=41) (ht:b.size=41)
    (he : ∀ j < 6,(packBytes a.data.toList).getD j 0=(packBytes b.data.toList).getD j 0) :
    a=b:=by
  have hv (l:List UInt8) (j:ℕ) :
      ((packBytes l).getD j 0).toNat=ofLE ((l.drop (8*j)).take 8):=by
    rw [cr_pk_getD',toNat_toWord]
    exact (ofLE_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp):_≤256^8)
  suffices h:a.data.toList=b.data.toList by
    have ht:=congrArg Lvm.FS.toQ h
    exact (Lvm.FS.toQ_qb a).symm.trans (ht.trans (Lvm.FS.toQ_qb b))
  apply List.ext_getElem
  · rw [cr_size_toList,cr_size_toList,hs,ht]
  intro i hi hi'
  rw [cr_size_toList,hs] at hi
  have e:=congrArg BitVec.toNat (he (i/8) (by omega))
  rw [hv,hv] at e
  have hx:=ofLE_div_mod ((a.data.toList.drop (8*(i/8))).take 8) (i%8)
  rw [e,ofLE_div_mod] at hx
  have hz (l:List UInt8) :
      ((l.drop (8*(i/8))).take 8).getD (i%8) 0=l.getD i 0:=by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,
      ite_eq_left (show i%8 < 8 by omega),show 8*(i/8)+i%8=i by omega]
  rw [hz,hz] at hx
  have ha:i < a.data.toList.length:=by rw [cr_size_toList,hs];exact hi
  apply UInt8.toNat_inj.mp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hi',Option.getD_some] using hx.symm
theorem coin_eq {q:ByteArray} (hw:w < 2^64) :
    ((q.size=41∧(packBytes q.data.toList).getD 4 0=toWord w ∧
      (packBytes q.data.toList).getD 5 0=65)∧win q 0=d)↔q=coinKey d w:=by
  have ha:(packBytes (coinKey d w).data.toList).getD 4 0=toWord w ∧
      (packBytes (coinKey d w).data.toList).getD 5 0=65:=by
    simp only [coinKey,Lvm.FS.toQ,List.toList_toArray,List.append_assoc]
    rw [packBytes_appendK d.toList _ (k:=4) (by simp),packBytes_appendK d.toList _ (k:=4) (by simp),
      packBytes_append8 _ (enc64_length _),ofLE_enc64,Nat.mod_eq_of_lt hw]
    exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨⟨hs,h₄,h₅⟩,he⟩
    apply coin_det hs (coin_size ..)
    intro j hj
    by_cases h4:j < 4
    · have hl:8*0+32≤(coinKey d w).size:=by rw [coin_size];decide
      have hw':win q 0=win (coinKey d w) 0:=he.trans (coin_parent ..).symm
      have hw'':xWin q (8*0)=xWin (coinKey d w) (8*0):=hw'
      have hz:=congrArg (fun y:Digest => (packBytes y.toList).getD j 0) hw''
      rw [cr_win_getD q (a:=0) (by omega) h4,cr_win_getD _ hl h4,Nat.zero_add] at hz
      exact hz
    rcases (by omega:j=4∨j=5) with rfl|rfl
    · exact h₄.trans ha.1.symm
    exact h₅.trans ha.2.symm
  · rintro rfl
    exact ⟨⟨coin_size ..,ha⟩,coin_parent ..⟩
theorem noop (I:Array Word) (s:St):semXIR I (.blk []) s=s:=rfl
attribute [local irreducible] semXIR Lvm.X.rd
theorem coin_spec (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) (hw:rd s.M 249=toWord w)
    (hh:w < 2^64) (hd:Hot s.M d) :
    rd (semXIR (crTape x π L) matchesCoin s).M 190≠0↔L[i].1=coinKey d w:=by
  have he:=guard_spec h hi hv hp hw
  rw [←coin_eq hh,←he,matchesCoin,semXIR_seq,semXIR_ite]
  by_cases hz:rd (semXIR (crTape x π L) coinGuard s).M 190=0
  · rw [ite_eq_left hz,noop,hz]
    simp
  have hk:=coinGuard_small
  have hf:Keep s.M (semXIR (crTape x π L) coinGuard s).M :=
    fun k h' _ => hk.preserve hv k (.inl h')
  rw [ite_eq_right hz,and_iff_right hz]
  exact coin_first h hi (inv_sem (crTape x π L) hk.wf hv)
    ((hk.preserve hv _ (.inr (.inl rfl))).trans hp) (he.mp hz).1 (hf.hot hd)
theorem seek_coin (h:ProjectedRow.Compiled.Admissible x π L) (hs:Ready π L s)
    (hb : ¬ProjectedTranscript.Bad L) (hi:i < L.length) (he:L[i].1=coinKey d w)
    (hd:Hot s.M d) (hw:rd s.M 249=toWord w) (hh:w < 2^64) :
    let t:=semXIR (crTape x π L) (seek matchesCoin) s
    Ready π L t∧Keep s.M t.M∧rd t.M 254=toWord (keyAt π L i):=by
  apply seek_spec h hs hi coin_small
  intro j hj t ht hk hr
  rw [coin_spec (toDomain h) hj ht hr ((hk 249 (by decide) (by decide)).trans hw) hh (hk.hot hd),←he]
  have hn:(L.map Prod.fst).Nodup:=by by_contra hn;exact hb (.inl hn)
  exact ⟨fun e => (hn.getElem_inj_iff (hi:=by simpa using hj) (hj:=by simpa using hi)).mp
    (by simpa only [List.getElem_map] using e),fun e => by subst j;rfl⟩
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontRoots.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open Lvm.Replay
variable {n off r:ℕ} {q:ByteArray} {t:Parsed}
attribute [local irreducible] semXIR Lvm.X.rd
def rootLoad (n off r:ℕ):=XIR.seq (fill 254 (addr n) 1) (takeWindow off r)
theorem root_spec (h:RdDom (pos π) x π L) (hs:Ready π L s)
    {f:Digest} (he:Record π L s.M n (q,f)) (hn:n < 400)
    (hr:r=244∨r=249)
    (hl:8*off + 32≤q.size) (hd:win q (8*off)=d) :
    let v:=semXIR (crTape x π L) (rootLoad n off r) s
    Ready π L v∧(∀ k,240≤k→k≠254→k < r∨r+4≤k→ rd v.M k=rd s.M k) ∧
    [rd v.M r,rd v.M (r+1),rd v.M (r+2),rd v.M (r+3)]=packBytes d.toList:=by
  obtain ⟨j,hj,heq,hk,_⟩:=he
  obtain ⟨_,hp,hf⟩:=fill_spec (crTape x π L) s hs.inv.1 254 (addr n) 1
    (by unfold addr regs;omega) (by unfold addr;omega) (by decide) (by decide)
  have hu:=hs.step (I:=crTape x π L) (p:=fill 254 (addr n) 1) (wf_fill (by decide))
    (by intro k hk;simp [fill,loadAt,Writes,Prim.dst,rA];omega)
  have ha:rd (semXIR (crTape x π L) (fill 254 (addr n) 1) s).M 254=toWord (keyAt π L j) :=
    (hp 0 (by decide)).trans hk
  obtain ⟨hv,hg,hh⟩:=window_spec (off:=off) (d:=d) h hu hj ha (.inr hr)
    (by rw [heq];exact hl) (by rw [heq] <;> exact hd)
  rw [rootLoad,semXIR_seq]
  exact ⟨hv,fun k hk hne h' => (hg _ hk h').trans
    (hf _ (by unfold rA;omega) (by omega)),hh⟩
theorem middle_window (lo hi tag:ℕ) (prev:Digest) {bs:Bytes} (hs:bs.length=32) :
    win (seedKey lo hi tag prev bs) (8*10)=dg bs:=by
  rw [win,seedKey,qb_toQ,List.drop_left'
    (show (ProjectedTranscript.header lo hi tag bs.length ++ prev.toList).length=8*10 by simp)]
  apply Vector.ext
  intro i hi'
  simp only [dg,Vector.getElem_ofFn,pad,List.append_assoc,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < bs.length by omega)]
theorem outer_window (prev:Digest) (π:Proof) :
    win (frontKey prev (logicalFront π)) (8*109)=digestAt (expanded π) 840:=by
  apply Vector.ext
  intro i hi
  simp only [win,frontKey,qb_toQ,dg,digestAt,Vector.getElem_ofFn,
    get!_bl,expanded,V.bl_toQ,List.getD_eq_getElem?_getD,List.getElem?_drop]
  rw [List.append_assoc,List.getElem?_append_right (by rw [Vector.length_toList];omega),
    Vector.length_toList,show 8*109+i-32=840+i by omega,
    List.getElem?_append_left (by rw [logicalFront_length];omega)]
def roots:=XIR.seq (rootLoad 303 10 244) (rootLoad 326 109 249)
def LeftRoot (π:Proof) (M:Mem) :=
  [rd M 249,rd M 250,rd M 251,rd M 252] =
    packBytes (digestAt (expanded (restoreMagic π)) 840).toList
def RightRoot (t:Parsed) (M:Mem) :=
  [rd M 244,rd M 245,rd M 246,rd M 247]=packBytes (dg t.switch.payload).toList
theorem roots_spec (h:RdDom (pos π) x π L) (hs:Ready π L s)
    (he:Draws π L s.M t) (hl:t.switch.payload.length=32) :
    let v:=semXIR (crTape x π L) roots s
    Ready π L v∧(∀ k,regs≤k→ rd v.M k=rd s.M k)∧LeftRoot π v.M∧RightRoot t v.M:=by
  obtain ⟨lo,hi,tag,prev,hm⟩:=he.binding.seed
  obtain ⟨hu,hf,h₁⟩:=root_spec h hs hm (by decide) (r:=244) (.inl rfl) (off:=10)
    (by rw [seed_size,hl];decide) (middle_window _ _ _ _ hl)
  obtain ⟨prev',d,ho⟩:=he.top
  have ho':=ho.frame (N:=(semXIR (crTape x π L) (rootLoad 303 10 244) s).M)
    (fun k hk _ => hf k (by unfold addr at hk;omega) (by unfold addr at hk;omega)
      (by unfold addr at hk;omega))
  obtain ⟨hv,hg,h₂⟩:=root_spec h hu ho' (by decide) (r:=249) (.inr rfl) (off:=109)
    (by simp [frontKey,logicalFront_length]) (outer_window ..)
  rw [roots,semXIR_seq]
  refine ⟨hv,?_,h₂,?_⟩
  · intro k hk
    unfold regs at hk
    exact (hg k (by omega) (by omega) (by omega)).trans (hf k (by omega) (by omega) (by omega))
  rw [RightRoot,hg 244 (by decide) (by decide) (by decide),hg 245 (by decide) (by decide) (by decide),
    hg 246 (by decide) (by decide) (by decide),hg 247 (by decide) (by decide) (by decide)]
  exact h₁
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontExpansion.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedLedger
variable {a b c j n w:ℕ} {e:Event} {u v:St}
def PairAt (M:Mem) (a:ℕ) (d:Digest) (l:ℕ) :=
  rd M a=toWord (limb64 d l)∧rd M (a+1)=toWord (limb64 d (l+1))
def Frame (m n:Mem) (a b:ℕ):Prop :=
  ∀ k,regs≤k→k < a∨b≤k→ rd n k=rd m k
theorem Frame.join {m y z:Mem} (hy:Frame m y a b) (hz:Frame y z b c)
    (hl:a≤b) (hr:b≤c):Frame m z a c :=
  fun k hk hh => (hz k hk (by omega)).trans (hy k hk (by omega))
theorem PairAt.move {m y:Mem} (hp:PairAt m a d j)
    (hf : ∀ k,a≤k→k < a+2→ rd y k=rd m k):PairAt y a d j :=
  ⟨(hf a le_rfl (by omega)).trans hp.1,(hf (a+1) (by omega) (by omega)).trans hp.2⟩
theorem PairAt.after {m y:Mem} (hp:PairAt m a d j) (hf:Frame m y b c)
    (ha:regs≤a) (hb:a+2≤b):PairAt y a d j :=
  hp.move (fun k hk hk' => hf k (by omega) (.inl (by omega)))
def prep (n a w:ℕ):XIR := .seq (fill 240 (addr n+1) 4)
  (.blk [.const 253 (toWord a),.const 249 (toWord w)])
def bump:XIR := .blk [.op .add 249 249 cOne]
structure Active (π:Proof) (L:Log) (s:St) (a w:ℕ) (d:Digest):Prop extends Ready π L s where
  hot:Hot s.M d
  address:rd s.M 253=toWord a
  count:rd s.M 249=toWord w
theorem Active.change (hs:Active π L s a w d) (hv:Inv u.M) (hz:u.M.size=s.M.size)
    (hf : ∀ k,240≤k→ rd u.M k=rd s.M k):Active π L u a w d :=
  ⟨hs.toReady.move hv hz (fun _ hk => hf _ (by omega)),fun j hj =>
    (hf _ (by omega)).trans (hs.hot _ hj),(hf _ (by decide)).trans hs.address,
    (hf _ (by decide)).trans hs.count⟩
theorem Active.dec (hs:Active π L s a w d):Active π L (decS 239 s) a w d :=
  hs.change (inv_decS hs.inv (by decide)) (size_decS ..) fun _ hk => rd_decS (by omega) _
theorem prep_spec (hs:Ready π L s) (he:Held π L s.M n e) (hn:n < 400) :
    let t:=semXIR I (prep n a w) s
    Active π L t a w e.draw ∧ ∀ k,regs≤k→ rd t.M k=rd s.M k:=by
  obtain ⟨_,_,_,_,hr⟩:=he.nonce
  obtain ⟨_,hh,hf⟩:=fill_spec I s hs.inv.1 240 (addr n+1) 4
    (by unfold addr regs;omega) (by unfold addr;omega) (by decide) (by decide)
  have hu:=hs.step (I:=I) (p:=fill 240 (addr n+1) 4) (wf_fill (by decide))
    (by intro k hk;simp [fill,loadAt,Writes,Prim.dst,rA];omega)
  have hw:WF (.blk [.const 253 (toWord a),.const 249 (toWord w)]):=by simp [WF,Prim.dst]
  have hv:=hu.step (I:=I) hw (by intro k hk;simp [Writes,Prim.dst];omega)
  have hm:=hu.inv.1
  rw [prep,semXIR_seq]
  refine ⟨⟨hv,?_,?_,?_⟩,?_⟩
  · intro j hj
    exact (Lvm.X.frame _ _ _ hw hu.inv _ (by unfold regs;omega) (by simp [Writes,Prim.dst];omega)).trans
      ((hh j hj).trans (hr j hj))
  · simp only [semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide:249≠253),rd_set_self (by unfold regs at hm;omega)]
  · simp only [semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [size_set];unfold regs at hm;omega)]
  intro k hk
  exact (hframe _ _ _ (by simp +decide [Lo,Prim.dst]) k hk).trans
    (hf _ (by unfold regs rA at *;omega) (by unfold regs at hk;omega))
theorem bump_spec (hs:Ready π L s) (hc:rd s.M 249=toWord w) :
    let t:=semXIR I bump s
    Ready π L t∧rd t.M 249=toWord (w+1) ∧ ∀ k,k≠249→ rd t.M k=rd s.M k:=by
  have h1:rd s.M cOne=1:=hs.inv.2 _ (by decide)
  refine ⟨hs.step (by simp +decide [bump,WF]) (by simp +decide [bump,Writes]),?_,?_⟩
  · simp only [bump,semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_self ((by decide:249 < regs).trans_le hs.inv.1),hc,h1,XOp.eval,toWord_add_one]
  intro k hk
  exact rd_set_ne (Ne.symm hk)
def expansionStep:=XIR.seq (seek matchesCoin) (.seq (fetch 6) (.seq (copyOut [rQ0,rQ1]) bump))
attribute [local irreducible] semXIR Lvm.X.rd
theorem expansion_step (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hs:Active π L s a w d)
    (ha:regs≤a) (hz:a+2≤2^34) (hw:w < 2^64) {r:Digest}
    (he:(coinKey d w,r)∈L) :
    let t:=semXIR (crTape x π L) expansionStep s
    Active π L t (a+2) (w+1) d∧Frame s.M t.M a (a+2)∧PairAt t.M a r 0:=by
  obtain ⟨j,hj,hek⟩:=List.getElem_of_mem he
  obtain ⟨hu,hf,heq⟩:=seek_coin h hs.toReady hb hj (congrArg Prod.fst hek) hs.hot hs.count hw
  have hx:L[j].1.size=41:=by rw [hek];exact coin_size ..
  have hl:keyAt π L j+6+3 < 2^64:=by unfold keyAt;have:=(toDomain h).posE_lt hj;omega
  obtain ⟨hv,hg,ht⟩:=fetch_spec (I:=crTape x π L) hu 6 _ heq hl
  have hc (m:ℕ) (hm:m < 4) :
      (crTape x π L).getD (keyAt π L j+6+m) 0=toWord (limb64 r m):=by
    rw [←digest_pack _ _ hm,←show L[j].2=r from congrArg Prod.snd hek,
      show 6=(L[j].1.size+7)/8 by omega,crTape,getD_toArray]
    exact tape_answer4 x π L rfl hj hm
  have hp:=(hg 253 (by decide)).trans ((hf 253 (by decide) (by decide)).trans hs.address)
  obtain ⟨hy,hy',hyv,hyk⟩:=copy_spec (I:=crTape x π L) [rQ0,rQ1] hv hp (by simp +decide) ha hz
  have hc':=(hyk 249 (by decide) (by decide) (.inl (by unfold regs at ha;omega))).trans
      ((hg _ (by decide)).trans ((hf _ (by decide) (by decide)).trans hs.count))
  obtain ⟨hz',hw',hk⟩:=bump_spec (I:=crTape x π L) hy hc'
  simp only [expansionStep,semXIR_seq]
  refine ⟨⟨hz',?_,(hk _ (by decide)).trans hy',hw'⟩,?_,?_⟩
  · intro m hm
    rw [hk _ (by omega),hyk _ (by omega) (by omega) (.inl (by unfold regs at ha;omega)),
      hg _ (by omega),hf _ (by omega) (by omega),hs.hot _ hm]
  · intro k hk' hbound
    unfold regs at hk'
    rw [hk _ (by omega),hyk _ (by omega) (by omega) hbound,hg _ (by omega),hf _ (by omega) (by omega)]
  simp only [ProjectedRow.LogTree.targetWords,List.cons.injEq] at ht
  unfold regs at ha
  exact ⟨(hk _ (by omega)).trans ((hyv 0 (by decide)).trans (ht.1.trans (hc 0 (by decide)))),
    (hk _ (by omega)).trans ((hyv 1 (by decide)).trans (ht.2.1.trans (hc 1 (by decide))))⟩
theorem expansion_iter (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hs:Active π L s a w d)
    (ha:regs≤a) (hz:a+2*n≤2^34) (hw:w+n < 2^64)
    {g:ℕ→Digest} (he : ∀ j < n,(coinKey d (w+j),g j)∈L) :
    let t:=iterL (semXIR (crTape x π L) expansionStep) 239 n s
    Active π L t (a+2*n) (w+n) d∧Frame s.M t.M a (a+2*n) ∧
      ∀ j < n,PairAt t.M (a+2*j) (g j) 0:=by
  induction n with
  | zero => exact ⟨hs,fun _ _ _ => rfl,by omega⟩
  | succ n ih =>
    obtain ⟨hu,hf,hp⟩:=ih (by omega) (by omega) (fun j hj => he _ (by omega))
    obtain ⟨hv,hg,hr⟩:=expansion_step h hb hu (by omega) (by omega) (by omega) (he n (by omega))
    rw [iterL_succ',show a+2*(n+1)=a+2*n+2 by omega]
    have hfg:=hf.join hg (by omega) (by omega)
    refine ⟨hv.dec,fun k hk hk' =>
      (rd_decS (by unfold regs at hk;omega:239≠k) _).trans (hfg _ hk hk'),?_⟩
    intro j hj
    have ht:PairAt (semXIR (crTape x π L) expansionStep
        (iterL (semXIR (crTape x π L) expansionStep) 239 n s)).M (a+2*j) (g j) 0:=by
      by_cases hn:j=n
      · subst j; exact hr
      exact (hp _ (by omega)).after hg (by omega) (by omega)
    exact ht.move (fun k hk _ => rd_decS (by unfold regs at ha;omega) _)
def expansion (n a w len:ℕ):=XIR.seq (prep n a w) (countLoop len expansionStep)
theorem expansion_spec (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hs:Ready π L s)
    (he:Held π L s.M n e) (hn:n < 400)
    (ha:regs≤a) {len off:ℕ} (hz:a+2*len≤2^34)
    (hw:w=counterBase e.ticket + off) (hw':w+len < 2^64)
    (hc:off+len≤(layout e.ticket).2) :
    let t:=semXIR (crTape x π L) (expansion n a w len) s
    Ready π L t∧Frame s.M t.M a (a+2*len) ∧
      ∀ j < len,PairAt t.M (a+2*j) (e.extensions.getD (off+j) default) 0:=by
  have hq (j:ℕ) (hj:j < len) :
      (coinKey e.draw (w+j),e.extensions.getD (off+j) default)∈L:=by
    have hk:off+j < (keys e.ticket e.draw).length:=by rw [keys_length];omega
    have hi:off+j < e.extensions.length:=he.exts.length_eq ▸ hk
    have hx:=he.exts.get hk hi
    rw [List.getD_eq_getElem _ _ hi,hw,Nat.add_assoc]
    simp only [List.get_eq_getElem,keys,List.getElem_map,List.getElem_range] at hx
    exact hx
  obtain ⟨hu,hf⟩:=prep_spec (I:=crTape x π L) (a:=a) (w:=w) hs he hn
  obtain ⟨heq,hi,hz',hg⟩:=loop_spec (I:=crTape x π L) (p:=expansionStep) hu.toReady
    (by omega:len < 2^64)
  obtain ⟨hv,hk,hp⟩:=expansion_iter h hb (hu.change hi hz' hg) ha hz hw' hq
  rw [expansion,semXIR_seq,heq]
  exact ⟨hv.toReady,fun k hk' hbound =>
    (hk k hk' hbound).trans ((hg _ (by unfold regs at hk';omega)).trans (hf k hk')),hp⟩
def direct (n a:ℕ):=XIR.seq (prep n a 0) (copyOut [241,242])
theorem direct_spec (hs:Ready π L s)
    (he:Held π L s.M n e) (hn:n < 400)
    (ha:regs≤a) (hz:a+2≤2^34) :
    let t:=semXIR I (direct n a) s
    Ready π L t∧Frame s.M t.M a (a+2)∧PairAt t.M a e.draw 1:=by
  obtain ⟨hu,hf⟩:=prep_spec (I:=I) (a:=a) (w:=0) hs he hn
  obtain ⟨hv,_,hp,hg⟩:=copy_spec (I:=I) [241,242] hu.toReady hu.address (by simp +decide) ha hz
  rw [direct,semXIR_seq]
  refine ⟨hv,fun k hk hk' => (hg k (by unfold regs at hk;omega)
      (by unfold regs at hk;omega) hk').trans (hf _ hk),?_,?_⟩
  · exact (hp 0 (by decide)).trans ((hu.hot 1 (by decide)).trans (digest_pack _ _ (by decide)))
  · exact (hp 1 (by decide)).trans ((hu.hot 2 (by decide)).trans (digest_pack _ _ (by decide)))
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontChallenge.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedLedger
variable {a b c j n w:ℕ} {e:Event} {es:List Event}
attribute [local irreducible] semXIR Lvm.X.rd
def TicketsAt (count:ℕ) (es:List Event) :=
  es.length=10 ∧
  counterBase (eventAt es 0).ticket=2^62∧(layout (eventAt es 0).ticket).2=count
theorem shape_aux {ts:List Ticket} (he:es.map Event.ticket=ts) (i:ℕ) :
    (eventAt es i).ticket=ts.getD i .packing:=by
  rw [←he,eventAt,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases es[i]? <;> rfl
theorem shape {q:Parsed} {pub:Public} {front:Bytes} (hq:CoreLog L pub d front q) :
    TicketsAt 154 q.outer.tail∧TicketsAt 74 q.middle:=by
  obtain ⟨_,_,he⟩:=hq.start
  obtain ⟨_,_,hm,_⟩:=hq.stage
  have ho:=congrArg List.tail he.path.2
  rw [←List.map_tail] at ho
  constructor
  · rw [TicketsAt,List.length_tail,fixed_len he,shape_aux ho]
    exact ⟨rfl,rfl,rfl⟩
  · rw [TicketsAt,fixed_len hm,shape_aux hm.path.2]
    exact ⟨rfl,rfl,rfl⟩
theorem Captured.next {m y:Mem} (he:Captured π L m n es)
    (hf:Frame m y a b) (hn:n < 400) (ha:2^32≤a):Captured π L y n es :=
  he.move fun k hk hk' => hf k (by unfold regs addr at *;omega) (.inl (by unfold addr at *;omega))
def challenges (high a:ℕ):=XIR.seq (direct (high-2) a)
    (.seq (direct (high-6) (a+2)) (.seq (direct (high-12) (a+4)) (direct (high-16) (a+6))))
theorem challenges_spec (hs:Ready π L s)
    {count:ℕ} (ht:TicketsAt count es) (he:Captured π L s.M n es)
    (hn:n < 400) (ha:2^32≤a) (hz:a+8≤2^34) :
    let t:=semXIR I (challenges n a) s
    Ready π L t∧Frame s.M t.M a (a+8) ∧
      ∀ j:Fin 4,PairAt t.M (a+2*j.val) (foldDigest es j.val) (rawStart j):=by
  have hlen:=ht.1
  have hlo:regs≤a:=(by decide:regs≤2^32).trans ha
  obtain ⟨u₀,f₀,p₀⟩:=direct_spec (I:=I) (a:=a) hs
    (he 1 (by omega)) (by omega) (by omega) (by omega)
  have e₀:=he.next f₀ hn (by omega)
  obtain ⟨u₁,f₁,p₁⟩:=direct_spec (I:=I) (a:=a+2) u₀
    (e₀ 3 (by omega)) (by omega) (by omega) (by omega)
  have e₁:=e₀.next f₁ hn (by omega)
  obtain ⟨u₂,f₂,p₂⟩:=direct_spec (I:=I) (a:=a+4) u₁
    (e₁ 6 (by omega)) (by omega) (by omega) (by omega)
  have e₂:=e₁.next f₂ hn (by omega)
  obtain ⟨u₃,f₃,p₃⟩:=direct_spec (I:=I) (a:=a+6) u₂
    (e₂ 8 (by omega)) (by omega) (by omega) (by omega)
  have g₂:=f₂.join f₃ (by omega) (by omega)
  have g₁:=f₁.join g₂ (by omega) (by omega)
  have g₀:=f₀.join g₁ (by omega) (by omega)
  simp only [challenges,semXIR_seq]
  refine ⟨u₃,g₀,?_⟩
  intro j
  unfold rawStart foldDigest
  rcases show j.val=0∨j.val=1∨j.val=2∨j.val=3 by omega with hj|hj|hj|hj <;> rw [hj]
  · exact p₀.after g₁ (by omega) (by omega)
  · exact p₁.after g₂ (by omega) (by omega)
  · exact p₂.after f₃ (by omega) (by omega)
  · exact p₃
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontLoad.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedLedger
attribute [local irreducible] semXIR Lvm.X.rd
variable {m y:Mem} {q:Parsed} {a b:ℕ}
def probeBase:=2^33+886
def ProbeSlots (q:Parsed) (M:Mem) :=
  ∀ i:Fin 60,PairAt M (probeBase+2*i.val)
    ((eventAt q.outer.tail 0).extensions.getD i.val default) 0
def fetchAll:=XIR.seq (challenges 322 (rawBase .outer))
  (.seq (challenges 296 (rawBase .middle)) (expansion 322 probeBase (2^62) 60))
theorem Draws.after (he:Draws π L m q) (hf:Frame m y a b) (ha:2^32≤a) :
    Draws π L y q :=
  he.move (fun k hk hk' => hf k (by unfold regs addr at *;omega) (.inl (by unfold addr at *;omega)))
def clear (m y:Mem) := ∀ k,regs≤k→k < 2^32→ rd y k=rd m k
theorem fetchAll_spec {pub:Public} {prev:Digest} {front:Bytes}
    (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    (hq:CoreLog L pub prev front q) (hs:Ready π L s) (he:Draws π L s.M q) :
    let t:=semXIR (crTape x π L) fetchAll s
    Ready π L t∧clear s.M t.M∧(∀ a,RawSlots q a t.M)∧ProbeSlots q t.M:=by
  obtain ⟨ho,hm⟩:=shape hq
  obtain ⟨hu,hf,h₁⟩:=challenges_spec (I:=crTape x π L) hs ho he.outer (by decide)
    (a:=rawBase .outer) (by decide) (by decide)
  have he':=he.after hf (by decide)
  obtain ⟨hv,hg,h₂⟩:=challenges_spec (I:=crTape x π L) hu hm he'.mid (by decide)
    (a:=rawBase .middle) (by decide) (by decide)
  have he'':=he'.after hg (by decide)
  have hc:=he''.outer 0 (by rw [ho.1];decide)
  obtain ⟨hw,hk,h₃⟩:=expansion_spec h hb hv hc (by decide) (a:=probeBase) (by decide)
    (len:=60) (off:=0) (w:=2^62) (by decide) (by rw [ho.2.1,Nat.add_zero])
    (by decide) (by rw [ho.2.2];decide)
  simp only [fetchAll,semXIR_seq]
  refine ⟨hw,?_,?_,?_⟩
  · intro k hl hu
    exact (hk k hl (.inl (hu.trans_le (by decide)))).trans
      ((hg k hl (.inl (hu.trans_le (by decide)))).trans (hf k hl (.inl (hu.trans_le (by decide)))))
  · intro a i
    cases a with
    | outer =>
      exact ((h₁ i).after hg (by simp only [regs,rawBase];omega) (by simp only [rawBase];omega)).after hk
        (by simp only [regs,rawBase];omega) (by simp only [rawBase,probeBase];omega)
    | middle =>
      exact (h₂ i).after hk (by simp only [regs,rawBase];omega) (by simp only [rawBase,probeBase];omega)
  intro i
  have hp:=h₃ i.val i.isLt
  rw [Nat.zero_add] at hp
  exact hp
def readTape:=XIR.seq records (.seq fetchAll roots)
structure Loaded (π:Proof) (L:Log) (s t:St) (z:Input):Prop where
  ready:Ready π L t
  frame : ∀ k,2^27≤k→k < 2^32→ rd t.M k=rd s.M k
  terminal:Terminal π L t.M z.opening
  raw : ∀ a,RawSlots z.opening.core a t.M
  probes:ProbeSlots z.opening.core t.M
  left:LeftRoot π t.M
  right:RightRoot z.opening.core t.M
theorem readTape_spec {z:Input} {vk:Digest} (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hv:Verified L vk x (restoreMagic π) z)
    (hl:location π z=true) (hs:Ready π L s) :
    let t:=semXIR (crTape x π L) readTape s
    Loaded π L s t z:=by
  obtain ⟨hu,hf,ht,he⟩:=records_spec h hb hv hl hs
  obtain ⟨hw,hg,hr,hp⟩:=fetchAll_spec h hb hv.opening.core hu he
  have he':=he.move (n:=(semXIR (crTape x π L) fetchAll (semXIR (crTape x π L) records s)).M)
    (fun k hk hk' => hg k (by unfold addr regs at *;omega) (by unfold addr at *;omega))
  obtain ⟨hy,hk,h₁,h₂⟩:=roots_spec (toDomain h) hw he' hv.opening.core.middleRoot
  simp only [readTape,semXIR_seq]
  refine ⟨hy,?_,?_,?_,?_,h₁,h₂⟩
  · intro k hl hu
    have hm:regs≤k:=(by decide:regs≤2^27).trans hl
    exact (hk _ hm).trans ((hg _ hm hu).trans (hf _ hm (.inr (by unfold addr;omega))))
  · exact ht.frame (fun k h₃ h₄ => (hk k (by unfold addr regs at *;omega)).trans
      (hg k (by unfold addr regs at *;omega) (by unfold addr at *;omega)))
  · intro a i
    refine ⟨(hk _ ?_).trans (hr a i).1,(hk _ ?_).trans (hr a i).2⟩ <;>
      cases a <;> simp only [rawBase,rawAddr,regs] <;> omega
  intro i
  exact (hp i).move fun _ hh _ => hk _ (by unfold regs probeBase at *;omega)
end Lvm6.ProjectedFront.Tape
end
