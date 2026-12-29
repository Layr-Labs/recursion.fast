import ProjectedMagic
import ProjectedFrontRaw
import ProjectedFrontRecord

-- ProjectedTapeAnchor.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
def Hot (M:Mem) (d:Digest) :=
  ∀ j < 4,rd M (240+j)=(packBytes d.toList).getD j 0
def atShift (i:ℕ):XIR :=
  .seq (.blk [.const 201 (toWord (8*i)),.op .add 201 rE 201,.const 203 8,
    .op .mul 201 201 203,.const 203 64,.op .divu 204 201 203,
    .op .remu 205 201 203,.const 206 5,.op .add 204 204 206,
    .op .add 206 204 cOne,.op .sub 203 203 205])
    (.seq (.input (240+i) 204)
      (.ite 205
        (.seq (.input 207 206)
          (.blk [.op .shr (240+i) (240+i) 205,.op .shl 207 207 203,
                 .op .add (240+i) (240+i) 207])) (.blk [])))
theorem atShift_wf (i:ℕ):WF (atShift i):=by
  simp [atShift,WF,Prim.dst]
  omega
theorem atShift_no (i:ℕ) (hi:i < 4) (k:ℕ)
    (hk:k=rE∨240≤k∧k≠240+i) : ¬Writes (atShift i) k:=by
  simp [atShift,Writes,Prim.dst,cOne]
  unfold rE at hk
  omega
def initialise:XIR :=
  .seq (recoverWord 64 16 rE)
    (.seq (atShift 0) (.seq (atShift 1) (.seq (atShift 2) (atShift 3))))
theorem initialise_wf:WF initialise :=
  ⟨recoverWord_wf _ _ _ (by decide),atShift_wf _,atShift_wf _,atShift_wf _,atShift_wf _⟩
theorem initialise_no {k:ℕ} (hk:244≤k) : ¬ Writes initialise k:=by
  have hm : ¬Writes (recoverWord 64 16 rE) k:=by
    simp +decide [recoverWord,joinedWord,readAt,maskWord,Writes,Prim.dst,rE,rDenseTmp,rA]
    omega
  exact not_or.mpr ⟨hm,not_or.mpr ⟨atShift_no _ (by decide) k (.inr (by omega)),
    not_or.mpr ⟨atShift_no _ (by decide) k (.inr (by omega)),
      not_or.mpr ⟨atShift_no _ (by decide) k (.inr (by omega)),atShift_no _ (by decide) k (.inr (by omega))⟩⟩⟩⟩
set_option maxHeartbeats 1600000 in
theorem atShift_sem (a i:ℕ) (ha:a < 2^16) (hi:i < 4)
    (hv:Inv s.M) (hs:rd s.M rE=toWord a) :
    rd (semXIR I (atShift i) s).M (240+i)=restoredValue I (8*(a+8*i)) 64:=by
  let b:=8*(a+8*i)
  have hb:b < 2^24:=by unfold b; omega
  have hm:=hv.1
  have h1:rd s.M cOne=1:=hv.2 _ (by decide)
  have h₀:toWord a + toWord (8*i)=toWord (a+8*i):=toWord_add ..
  have h₂:toWord (a+8*i) * 8=toWord b:=by
    change toWord (a+8*i) * toWord 8=_
    unfold b toWord
    rw [BitVec.ofNat_mul_ofNat,Nat.mul_comm]
  have h₃:toWord b / 64=toWord (b/64):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,toNat_toWord (by omega),toNat_toWord (by omega)]
    rfl
  have h₄:toWord b % 64=toWord (b%64):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,toNat_toWord (by omega),toNat_toWord (by omega)]
    rfl
  have h₅:toWord (b/64) + 5=toWord (5+b/64):=by
    rw [Nat.add_comm]; exact toWord_add ..
  have h₆:toWord (5+b/64) + 1=toWord (5+b/64+1):=toWord_add ..
  have h₇:(64:Word) - toWord (b%64)=toWord (64-b%64):=sub_toWord (a:=64) (b:=b%64) (by decide) (by omega)
  simp only [atShift,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,cOne,regs,rE] at hm ⊢; omega))
    only [rd_set_self,rd_set_ne,h1,hs,XOp.eval,h₀,h₂,h₃,h₄,h₅,h₆,h₇]
  simp only [restoredValue,show 8*(a+8*i)=b by rfl,show (64:ℕ)≠65 by decide,
    show (64:ℕ)≠0 by decide,ite_false,mask_word_64]
  rw [toNat_toWord (by omega:5+b/64 < 2^64),toNat_toWord (by omega:5+b/64+1 < 2^64)]
  by_cases hz:b%64=0
  · simp [hz,toWord]
    simp (disch:=(simp only [size_set,regs] at hm ⊢;omega)) only [rd_set_self]
  · have hx:toWord (b%64)≠0:=fun e => hz ((toNat_toWord (by omega:b%64 < 2^64)).symm.trans
        (congrArg BitVec.toNat e))
    rw [ite_eq_right hx,ite_eq_right hz,toNat_toWord (by omega:b%64 < 2^64),
      toNat_toWord (by omega:64-b%64 < 2^64),
      Nat.mod_eq_of_lt (by omega:64-b%64 < 64),Nat.mod_eq_of_lt (by omega:b%64 < 64)]
    simp (disch:=(simp only [size_set,regs] at hm ⊢;omega)) only [rd_set_self]
theorem read64 (c:Digest) (π:Proof) (L:Log) (b a w:ℕ) (hw:w≤64)
    (ha:a+w≤8*b) (hsz:b+16≤π.size) :
    restoredValue (crTape c π L) a w=toWord (extractBitsNat π a w):=by
  rw [crTape,restored_word b c π L hsz a w (.inr ⟨hw,ha⟩)]
  simp only [inflateWord,ite_eq_right (show w≠65 by omega),ofLE_putLE64]
  have hl:extractBitsNat π a w < 2^64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity:0 < 2^w)) (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.mod_eq_of_lt hl]
theorem digest_pack (d:Digest) (i:ℕ) (hi:i < 4) :
    (packBytes d.toList).getD i 0=toWord (limb64 d i):=by
  have hb:i < (packBytes d.toList).length:=by
    rw [packBytes_length,Vector.length_toList]; omega
  rw [List.getD_eq_getElem _ _ hb]
  simp only [packBytes,List.getElem_map,List.getElem_range,limb64]
theorem initialise_sem {z:Input} (hv:Inv s.M) (hlen:4242≤π.size)
    (hl:location π z=true) :
    Hot (semXIR (crTape x π L) initialise s).M (z.opening.terminalDraws.getD 111 default):=by
  let J:=crTape x π L
  let a:=anchorPos π
  let d:=z.opening.terminalDraws.getD 111 default
  obtain ⟨_,hb,hc⟩:=location_spec hl
  let s₀:=semXIR J (recoverWord 64 16 rE) s
  have h₀:Inv s₀.M:=inv_sem _ (recoverWord_wf _ _ _ (by decide)) hv
  have g₀:rd s₀.M rE=toWord a :=
    (recoverWord_reads J s 64 16 hv (by decide)).trans
      (read64 x π L 10 64 16 (by decide) (by decide) (by omega))
  have step (s:St) (i:ℕ) (hi:i < 4) (hs:Inv s.M) (he:rd s.M rE=toWord a) :
      let u:=semXIR J (atShift i) s
      Inv u.M∧rd u.M rE=toWord a ∧
      rd u.M (240+i)=(packBytes d.toList).getD i 0 ∧
      ∀ j < i,rd u.M (240+j)=rd s.M (240+j):=by
    have hw:=atShift_wf i
    refine ⟨inv_sem _ hw hs,(Lvm.X.frame _ _ s hw hs _ (by decide)
        (atShift_no i hi _ (.inl rfl))).trans he,?_,fun j hj => ?_⟩
    · rw [atShift_sem a i (anchorPos_lt _) hi hs he,digest_pack _ i hi,
        read64 x π L (a+32) _ _ (by decide) (by omega) (by unfold a;omega),hc i hi]
    · exact Lvm.X.frame _ _ _ hw hs _ (by unfold regs;omega) (atShift_no i hi _ (.inr (by omega)))
  obtain ⟨h₁,g₁,v₁,_⟩:=step s₀ 0 (by decide) h₀ g₀
  obtain ⟨h₂,g₂,v₂,f₂⟩:=step _ 1 (by decide) h₁ g₁
  obtain ⟨h₃,g₃,v₃,f₃⟩:=step _ 2 (by decide) h₂ g₂
  obtain ⟨_,_,v₄,f₄⟩:=step _ 3 (by decide) h₃ g₃
  intro i hi
  simp only [initialise,semXIR_seq]
  rcases (by omega:i=0∨i=1∨i=2∨i=3) with rfl|rfl|rfl|rfl
  · exact (f₄ 0 (by decide)).trans ((f₃ 0 (by decide)).trans ((f₂ 0 (by decide)).trans v₁))
  · exact (f₄ 1 (by decide)).trans ((f₃ 1 (by decide)).trans v₂)
  · exact (f₄ 2 (by decide)).trans v₃
  · exact v₄
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontScan.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
set_option maxRecDepth 2800
set_option maxHeartbeats 350000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
open ProjectedRow.LogTree (targetWords)
open ProjectedRow.LogTree.Depth (visit limitReg)
variable {d:Digest} {i:ℕ}
structure Small (p:XIR):Prop where
  wf:WF p
  lo:Lo p
  slim : ∀ k,240≤k∨k=rP∨k=rCW → ¬Writes p k
theorem Small.preserve {p:XIR} (h:Small p) (hv:Inv s.M) (k:ℕ)
    (hk:240≤k∨k=rP∨k=rCW):rd (semXIR I p s).M k=rd s.M k:=by
  rcases lt_or_ge k regs with hb|hb
  · exact Lvm.X.frame I _ _ h.wf hv _ hb (h.slim _ hk)
  · exact hframe _ _ _ h.lo k hb
theorem Small.seq {p q:XIR} (hp:Small p) (hq:Small q):Small (.seq p q) :=
  ⟨⟨hp.wf,hq.wf⟩,⟨hp.lo,hq.lo⟩,fun k hk => not_or.mpr ⟨hp.slim _ hk,hq.slim _ hk⟩⟩
theorem small_read:Small crLd4:=by
  refine ⟨cr_wf_ld4,cr_lo_ld4,?_⟩
  intro k hk
  simp [crLd4,Writes,Prim.dst,rQ0,rQ1,rQ2,rQ3,crTA]
  unfold rCW rP at hk
  omega
def locateReply:XIR :=
  .seq (.input rQL rP)
    (.blk (ceil8Ps rT1 rQL ++ [.op .add crTA rP rT1,.op .add crTA crTA cOne]))
theorem small_locate:Small locateReply:=by
  constructor
  · simp +decide [locateReply,ceil8Ps,WF,Prim.dst]
  · simp +decide [locateReply,ceil8Ps,Lo,Prim.dst]
  · intro k hk
    simp [locateReply,ceil8Ps,Writes,Prim.dst,rQL,rT1,rT2,rKc,crTA]
    unfold rCW rP at hk
    omega
abbrev keyAt (π:Proof) (L:Log) (i:ℕ):=posE4 (pos π) L i + 1
def repAt (π:Proof) (L:Log) (i:ℕ) (hi:i < L.length) :=
  keyAt π L i + (L[i].1.size + 7)/8
theorem reply_ptr (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) :
    rd (semXIR (crTape x π L) locateReply s).M crTA=toWord (repAt π L i hi):=by
  have hm:=hv.1
  have h1:rd s.M cOne=1:=hv.2 _ (by decide)
  have ht:posE4 (pos π) L i < 2^64:=by have:=h.posE_lt hi;omega
  have hs:=h.hq _ (List.getElem_mem hi)
  simp only [locateReply,ceil8Ps,semXIR,runPrims,List.cons_append,List.nil_append,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rP,rQL,rT1,rT2,rKc,crTA,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,hp,toNat_toWord ht,XOp.eval,h1]
  change toWord _ + ceil8 _ + 1=toWord _
  rw [cr_tp_len h hi,show (1:Word)=toWord 1 by rfl]
  have hh:ceil8 (toWord L[i].1.size)=toWord ((L[i].1.size+7)/8):=by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ceil8 hs,toNat_toWord (by omega)]
  rw [hh,toWord_add,toWord_add]
  unfold repAt keyAt
  congr 1
  omega
theorem reply_load (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) :
    targetWords (semXIR (crTape x π L) (.seq locateReply crLd4) s)=packBytes L[i].2.toList:=by
  have hh:repAt π L i hi + 3 < 2^64:=by unfold repAt keyAt; have:=h.posE_lt hi;omega
  have hr:=reply_ptr h hi hv hp
  have ht:=cr_ld4_sem (crTape x π L) _ (inv_sem _ small_locate.wf hv) hh hr
  rw [semXIR_seq,targetWords,ht]
  have ha (j:ℕ) (hj:j < 4) :
      (crTape x π L).getD (repAt π L i hi + j) 0=(packBytes L[i].2.toList).getD j 0:=by
    rw [crTape,getD_toArray]
    exact tape_answer4 x π L rfl hi hj
  rw [show (crTape x π L).getD (repAt π L i hi) 0=_ from ha 0 (by decide),
    ha 1 (by decide),ha 2 (by decide),ha 3 (by decide)]
  exact (cr_pk_digest_eq4 _).symm
def compare:XIR := .blk [
  .op .eq 190 240 rQ0,.op .eq 191 241 rQ1,.op .and 190 190 191,
  .op .eq 191 242 rQ2,.op .and 190 190 191,.op .eq 191 243 rQ3,.op .and 190 190 191]
theorem small_compare:Small compare:=by
  constructor
  · simp +decide [compare,WF,Prim.dst]
  · simp +decide [compare,Lo,Prim.dst]
  · intro k hk
    simp [compare,Writes,Prim.dst]
    unfold rCW rP at hk
    omega
theorem cmp_eq (hv:Inv s.M) :
    rd (semXIR I compare s).M 190≠0 ↔
      [rd s.M 240,rd s.M 241,rd s.M 242,rd s.M 243]=targetWords s:=by
  have hm:=hv.1
  simp only [compare,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs] at hm ⊢; omega))
    only [rd_set_self,rd_set_ne,eq_bW,bW_and]
  have hb (x:Bool):bW x≠0↔x=true:=by cases x <;> decide
  rw [hb]
  simp [targetWords,and_assoc]
def matchesReply:=XIR.seq (.seq locateReply crLd4) compare
theorem small_matches:Small matchesReply:=(small_locate.seq small_read).seq small_compare
theorem matches_spec (h:RdDom (pos π) x π L) (hi:i < L.length) (hv:Inv s.M)
    (hp:rd s.M rP=toWord (posE4 (pos π) L i)) (hh:Hot s.M d) :
    rd (semXIR (crTape x π L) matchesReply s).M 190≠0↔L[i].2=d:=by
  have he:=small_locate.seq small_read
  have ha:[rd s.M 240,rd s.M 241,rd s.M 242,rd s.M 243]=packBytes d.toList:=by
    have hx:=cr_pk_digest_eq4 d
    rw [←hh 0 (by decide),←hh 1 (by decide),←hh 2 (by decide),←hh 3 (by decide)] at hx
    exact hx.symm
  rw [matchesReply,semXIR_seq,cmp_eq (inv_sem _ he.wf hv),reply_load h hi hv hp,
    he.preserve hv 240 (by decide),he.preserve hv 241 (by decide),
    he.preserve hv 242 (by decide),he.preserve hv 243 (by decide),ha]
  exact ⟨fun h => (packBytes_digest_inj h).symm,fun h => by rw [h]⟩
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontSeek.lean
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
structure Ready (π:Proof) (L:Log) (s:St):Prop where
  ptr:Ptr (pos π) s
  len:rd s.M limitReg=toWord L.length
  room:2^34≤s.M.size
theorem Ready.inv (h:Ready π L s):Inv s.M:=h.ptr.1
theorem Ready.move {u:St} (h:Ready π L s) (hv:Inv u.M) (hs:u.M.size=s.M.size)
    (hf : ∀ k,k=255∨k=248→ rd u.M k=rd s.M k):Ready π L u :=
  ⟨⟨hv,(hf 255 (.inl rfl)).trans h.ptr.2⟩,(hf 248 (.inr rfl)).trans h.len,
    hs.symm ▸ h.room⟩
theorem Ready.step (h:Ready π L s) (hw:WF p)
    (hn : ∀ k,k=255∨k=248 → ¬Writes p k):Ready π L (semXIR I p s) :=
  h.move (inv_sem _ hw h.inv) (size_sem ..)
    (fun k hk => Lvm.X.frame I _ _ hw h.inv k (by unfold regs;omega) (hn _ hk))
theorem toDomain (h:ProjectedRow.Compiled.Admissible x π L) :
    RdDom (pos π) x π L:=⟨rfl,h.2.1,h.2.2⟩
def Keep (m n:Mem):Prop := ∀ k,240≤k→k≠254→ rd n k=rd m k
theorem Keep.hot {m n:Mem} (h:Keep m n) (hd:Hot m d):Hot n d :=
  fun j hj => (h _ (by omega) (by omega)).trans (hd _ hj)
def flag:=XIR.ite 190 (.blk [.op .add 254 rP cOne]) (.blk [])
def seek (p:XIR):=visit (.seq p flag)
def Finds (x:Digest) (π:Proof) (L:Log) (i:ℕ) (m:Mem) (p:XIR):Prop :=
  ∀ (j:ℕ) (hj:j < L.length) (t:St),Inv t.M→Keep m t.M →
    rd t.M rP=toWord (posE4 (pos π) L j) →
    (rd (semXIR (crTape x π L) p t).M 190≠0↔j=i)
theorem seek_wf (h:Small p):WF (seek p):=by
  apply ProjectedRow.LogTree.Depth.wf_visit
  · exact ⟨h.wf,by simp +decide [flag,WF,Prim.dst]⟩
  exact not_or.mpr ⟨h.slim _ (.inr (.inr rfl)),by simp +decide [flag,Writes]⟩
theorem flag_spec (hs:Inv s.M) :
    let u:=semXIR I flag s
    Inv u.M∧rd u.M rP=rd s.M rP∧Keep s.M u.M ∧
    rd u.M 254=if rd s.M 190=0 then rd s.M 254 else rd s.M rP + 1:=by
  have hw:WF flag:=by simp +decide [flag,WF]
  refine ⟨inv_sem I hw hs,?_,?_,?_⟩
  · exact Lvm.X.frame _ _ _ hw hs _ (by decide) (by simp +decide [flag,Writes])
  · intro k hk hne
    simp only [flag,semXIR,runPrims,List.foldl,Prim.run]
    split
    · rfl
    exact rd_set_ne (Ne.symm hne)
  have hm:=hs.1
  have hc:rd s.M cOne=1:=hs.2 _ (by decide)
  simp only [flag,semXIR,runPrims,List.foldl,Prim.run,hc,XOp.eval]
  split
  · rfl
  exact rd_set_self (by unfold regs at hm;omega)
section
attribute [local irreducible] semXIR Lvm.X.rd
theorem seek_spec (h:ProjectedRow.Compiled.Admissible x π L) (hs:Ready π L s)
    (hi:i < L.length) (hp:Small p) (ht:Finds x π L i s.M p) :
    let t:=semXIR (crTape x π L) (seek p) s
    Ready π L t∧Keep s.M t.M∧rd t.M 254=toWord (keyAt π L i):=by
  let P (j:ℕ) (m:Mem):=Keep s.M m∧(i < j→ rd m 254=toWord (keyAt π L i))
  have hcl:ProjectedRow.LogTree.Depth.Closed P:=by
    intro j m n hf hm
    exact ⟨fun k hk hh => (hf _ hk).trans (hm.1 _ hk hh),
      fun hj => (hf _ (by decide)).trans (hm.2 hj)⟩
  have hstep:ProjectedRow.LogTree.Depth.Act x π L (.seq p flag) P:=by
    intro j hj t ht' _ hr hP
    let u:=semXIR (crTape x π L) p t
    have hu:Inv u.M:=inv_sem _ hp.wf ht'
    have hr':rd u.M rP=toWord (posE4 (pos π) L j) :=
      (hp.preserve ht' _ (.inr (.inl rfl))).trans hr
    obtain ⟨hv,ha,hk,hz⟩:=flag_spec (I:=crTape x π L) hu
    rw [semXIR_seq]
    refine ⟨hv,ha.trans hr',fun k hk' hne => (hk _ hk' hne).trans
      ((hp.preserve ht' _ (.inl hk')).trans (hP.1 _ hk' hne)),?_⟩
    intro hj'
    have he:rd u.M 190≠0↔j=i:=ht j hj t ht' hP.1 hr
    rw [hz]
    by_cases hji:j=i
    · rw [ite_eq_right (he.mpr hji),hr',hji,toWord_add_one]
    rw [ite_eq_left (by by_contra hh; exact hji (he.mp hh))]
    exact (hp.preserve ht' 254 (.inl (by decide))).trans (hP.2 (by omega))
  have h0:P 0 s.M:=⟨fun _ _ _ => rfl,by omega⟩
  obtain ⟨hv,hk,hf⟩:=ProjectedRow.LogTree.Depth.iterate h hs.ptr hs.len hs.room h0 hcl hstep
  exact ⟨hs.move hv (size_sem ..) (fun k hh => hk k (by omega) (by omega)),hk,hf hi⟩
theorem seek_reply (h:ProjectedRow.Compiled.Admissible x π L) (hs:Ready π L s)
    (hb : ¬ProjectedTranscript.Bad L) (hi:i < L.length) (hd:Hot s.M L[i].2) :
    let t:=semXIR (crTape x π L) (seek matchesReply) s
    Ready π L t∧Keep s.M t.M∧rd t.M 254=toWord (keyAt π L i):=by
  apply seek_spec h hs hi small_matches
  intro j hj t ht hk hr
  rw [matches_spec (toDomain h) hj ht hr (hk.hot hd)]
  exact ⟨unique_answer hb hj hi,fun e => by subst j;rfl⟩
end
def nextAddr:XIR := .blk [.op .add 253 253 cOne]
def copyOut:List ℕ→XIR
  | [] => .blk []
  | r::rs => .seq (.store 253 r) (.seq nextAddr (copyOut rs))
theorem next_spec (hs:Ready π L s) {a:ℕ} (he:rd s.M 253=toWord a) :
    let v:=semXIR I nextAddr s
    Ready π L v∧rd v.M 253=toWord (a+1) ∧
    ∀ k,k≠253→ rd v.M k=rd s.M k:=by
  have hv:=hs.inv.1
  have hc:rd s.M cOne=1:=hs.inv.2 _ (by decide)
  refine ⟨hs.step (by simp +decide [nextAddr,WF]) (by simp +decide [nextAddr,Writes]),?_,?_⟩
  · simp only [nextAddr,semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by unfold regs at hv;omega),he,hc,XOp.eval,toWord_add_one]
  · intro k hk
    simp only [nextAddr,semXIR,runPrims,List.foldl,Prim.run]
    exact rd_set_ne (Ne.symm hk)
theorem copy_spec (rs:List ℕ) (hs:Ready π L s) {a:ℕ} (he:rd s.M 253=toWord a)
    (hreg : ∀ r∈rs,5≤r∧r < regs∧r≠253) (hl:regs≤a)
    (hh:a+rs.length≤2^34) :
    let v:=semXIR I (copyOut rs) s
    Ready π L v∧rd v.M 253=toWord (a+rs.length) ∧
    (∀ j (hj:j < rs.length),rd v.M (a+j)=rd s.M rs[j]) ∧
    ∀ k,5≤k→k≠253→(k < a∨a+rs.length≤k)→ rd v.M k=rd s.M k:=by
  induction rs generalizing s a with
  | nil => exact ⟨hs,he,fun _ hj => False.elim (Nat.not_lt_zero _ hj),fun _ _ _ _ => rfl⟩
  | cons r rs ih =>
    rw [List.length_cons] at hh
    have ⟨h₁,h₂,h₃⟩:=hreg r (by simp)
    obtain ⟨hw,hf,hv⟩:=store_sem I s hs.inv (v:=r) (by decide)
      (by unfold cTmp;omega) he hl (by omega) (by have:=hs.room;omega)
    have ht:=hs.move hv (size_sem ..) (fun k hk => hf k
      (by unfold regs at hl;omega) (by unfold cTmp;omega))
    obtain ⟨hu,hp,hk⟩:=next_spec (I:=I) ht ((hf 253
      (by unfold regs at hl;omega) (by decide)).trans he)
    obtain ⟨hz,hq,hc,hn⟩:=ih hu hp (fun i hi => hreg i (List.mem_cons_of_mem _ hi))
      (by omega) (by omega)
    rw [copyOut,semXIR_seq,semXIR_seq]
    refine ⟨hz,by rw [hq,List.length_cons];congr 1;omega,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero,List.getElem_cons_zero]
        have hl':256≤a:=hl
        rw [hn _ (by omega) (by omega) (by omega),hk _ (by omega),hw]
      | succ j =>
        rw [List.length_cons] at hj
        have hj':j < rs.length:=by omega
        obtain ⟨hg,hg',hg''⟩:=hreg rs[j] (List.mem_cons_of_mem _ (List.getElem_mem hj'))
        rw [show a+(j+1)=a+1+j by omega,hc _ hj',List.getElem_cons_succ,hk _ hg'',
          hf _ (by omega) (by unfold cTmp;omega)]
    · intro k hl' hne hb
      rw [List.length_cons] at hb
      rw [hn k hl' hne (by omega),hk _ hne,hf k (by omega) (by unfold cTmp;omega)]
def fetch (off:ℕ):XIR := .seq
  (.blk [.const crTA (toWord off),.op .add crTA 254 crTA]) crLd4
theorem fetch_small (off:ℕ):Small (fetch off):=by
  apply Small.seq _ small_read
  constructor
  · simp +decide [WF,Prim.dst]
  · simp +decide [Lo,Prim.dst]
  · intro k hk
    simp [Writes,Prim.dst,crTA]
    unfold rP rCW at hk
    omega
theorem fetch_spec (hs:Ready π L s) (off a:ℕ) (he:rd s.M 254=toWord a)
    (hh:a+off+3 < 2^64) :
    let v:=semXIR I (fetch off) s
    Ready π L v∧(∀ k,240≤k→ rd v.M k=rd s.M k) ∧
    ProjectedRow.LogTree.targetWords v=[I.getD (a+off) 0,I.getD (a+off+1) 0,
      I.getD (a+off+2) 0,I.getD (a+off+3) 0]:=by
  have hm:=hs.inv.1
  have hw:=fetch_small off
  refine ⟨hs.step hw.wf (fun k hk => hw.slim _ (.inl (by omega))),
    fun k hk => hw.preserve hs.inv _ (.inl hk),?_⟩
  have hw':WF (.blk [.const crTA (toWord off),.op .add crTA 254 crTA]) :=
    by simp +decide [WF,Prim.dst]
  rw [fetch,semXIR_seq]
  apply cr_ld4_sem _ _ (inv_sem _ hw' hs.inv) hh
  simp only [semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,crTA] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,he,XOp.eval,toWord_add]
def relocate (r:ℕ):XIR := .blk [.op .or r rQ0 rQ0,.op .or (r+1) rQ1 rQ1,
  .op .or (r+2) rQ2 rQ2,.op .or (r+3) rQ3 rQ3]
theorem relocate_spec (hs:Ready π L s) (r:ℕ) (hr:r=240∨r=244∨r=249) :
    let t:=semXIR I (relocate r) s
    Ready π L t∧(∀ k,k < r∨r+4≤k→ rd t.M k=rd s.M k) ∧
      [rd t.M r,rd t.M (r+1),rd t.M (r+2),rd t.M (r+3)]=ProjectedRow.LogTree.targetWords s:=by
  have hm:=hs.inv.1
  refine ⟨hs.step (by simp [relocate,WF,Prim.dst];omega)
    (by intro k hk;simp [relocate,Writes,Prim.dst];omega),?_,?_⟩
  · intro k hk
    simp only [relocate,semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=omega) only [rd_set_ne]
  simp only [relocate,semXIR,runPrims,List.foldl,Prim.run,ProjectedRow.LogTree.targetWords]
  simp (disch:=(simp only [size_set,regs,rQ0,rQ1,rQ2,rQ3] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,XOp.eval,BitVec.or_self]
def takeWindow (off r:ℕ):=XIR.seq (fetch off) (relocate r)
theorem window_spec (h:RdDom (pos π) x π L) (hs:Ready π L s)
    (hi:i < L.length) (ha:rd s.M 254=toWord (keyAt π L i))
    {off r:ℕ} (hr:r=240∨r=244∨r=249)
    (hl:8*off + 32≤L[i].1.size) (hd:win L[i].1 (8*off)=d) :
    let v:=semXIR (crTape x π L) (takeWindow off r) s
    Ready π L v∧(∀ k,240≤k→k < r∨r+4≤k→ rd v.M k=rd s.M k) ∧
    [rd v.M r,rd v.M (r+1),rd v.M (r+2),rd v.M (r+3)]=packBytes d.toList:=by
  have hb:keyAt π L i + off + 3 < 2^64:=by unfold keyAt;have:=h.posE_lt hi;omega
  obtain ⟨hu,hf,he⟩:=fetch_spec (I:=crTape x π L) hs off _ ha hb
  obtain ⟨hv,hg,hh⟩:=relocate_spec (I:=crTape x π L) hu r hr
  rw [takeWindow,semXIR_seq]
  refine ⟨hv,fun k hk hj => (hg _ hj).trans (hf _ hk),hh.trans (he.trans ?_)⟩
  have hq (j:ℕ) (hj:j < 4) :
      (crTape x π L).getD (keyAt π L i + off + j) 0=(packBytes d.toList).getD j 0:=by
    rw [Nat.add_assoc,←hd]
    exact (cr_tp_q h hi (j:=off+j) (by omega)).trans (cr_win_getD _ hl hj).symm
  rw [show (crTape x π L).getD (keyAt π L i + off) 0=_ from hq 0 (by decide),
    hq 1 (by decide),hq 2 (by decide),hq 3 (by decide)]
  exact (cr_pk_digest_eq4 _).symm
theorem hot_of_list {m:Mem}
    (h:[rd m 240,rd m 241,rd m 242,rd m 243]=packBytes d.toList):Hot m d:=by
  intro j hj
  rw [←h]
  rcases (by omega:j=0∨j=1∨j=2∨j=3) with rfl|rfl|rfl|rfl <;> rfl
end Lvm6.ProjectedFront.Tape
end
