import Lvm6CertRead
import SmallCapsChildOut
import SmallCapsSignedChild
import SmallCapsWordMap
import SmallCapsChildCopy
import SmallCapsMachineFacts

-- SmallCapsExtractReaders.lean
section
set_option autoImplicit false
set_option maxRecDepth 40000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Q
open Lvm.Replay Lvm6.Cert
def physicalLens:=856 :: blkLens physicalBlocks
private theorem physicalLensChecks :
    signedPlan.map PE6.len=7 :: physicalLens ∧
    physicalLens.all (fun n => decide (n % 8=0))=true ∧
    6 + lanesOf physicalLens=51352:=by
  have divisible (l:List Nat) (h:l.all (fun n => n % 8 == 0)=true) :
      l.all (fun n => decide (n % 8=0))=true ∧
      8 * lanesOf l=(l.map (40 + ·)).sum:=by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons n l ih =>
      rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨a,b⟩:=ih h.2
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨h.1,a⟩,?_⟩
      simp only [lanesOf,List.map_cons,List.sum_cons] at b ⊢
      omega
  have shape (p:List PE6) (l:List Nat) (hp:p.map PE6.len=7 :: l)
      (hs:streamOkL6 p=true) (hh:hashedLen6 p=410816) :
      l.all (fun n => decide (n % 8=0))=true ∧ 6 + lanesOf l=51352:=by
    have ok:((p.map PE6.len).tail.all fun n => n % 8 == 0)=true:=by
      rw [← List.map_tail,List.all_map]
      exact (Bool.and_eq_true_iff.mp hs).1
    rw [hp,List.tail_cons] at ok
    obtain ⟨a,b⟩:=divisible l ok
    have size:1+((p.map PE6.len).map (40 + ·)).sum=410816:=by
      rw [List.map_map]
      exact hh
    rw [hp,List.map_cons,List.sum_cons] at size
    exact ⟨a,by omega⟩
  have lengths (p:List PE6) (l:List Nat)
      (h:List.rec (motive:=fun _ => List Nat → Bool) List.isEmpty
        (fun e _ step ys => List.casesOn ys false fun y more =>
          Nat.beq e.len y && step more) p l=true) :
      p.map PE6.len=l:=by
    induction p generalizing l with
    | nil => cases l <;> simp_all
    | cons x xs ih =>
      cases l with
      | nil => exact Bool.noConfusion h
      | cons y ys =>
        change (_ && _)=true at h
        have ok:=Bool.and_eq_true_iff.mp h
        have eq:x.len=y:=beq_iff_eq.mp ((Lvm6.Memo.beq_nat _ _).trans ok.1)
        rw [List.map_cons,eq,ih ys ok.2]
  have plan:signedPlan.map PE6.len=7 :: physicalLens:=lengths _ _ (by decide +kernel)
  exact ⟨plan,shape _ _ plan signedStream signedGeometry⟩
theorem physicalLens_plan:signedPlan.map PE6.len=7 :: physicalLens:=physicalLensChecks.1
theorem physicalLens_ok:physicalLens.all (fun n => decide (n % 8=0))=true:=physicalLensChecks.2.1
theorem physicalLens_size:6 + lanesOf physicalLens=51352:=physicalLensChecks.2.2
theorem kfix_lanes_le (l:List ℕ) (n:ℕ) (h:6 + lanesOf l=51352) (hn:51352≤n) :
    6 + (l.map fun len => 5 + len / 8).sum≤n:=by
  rw [← lanesOf,h]; exact hn
theorem physicalStackTrace (q:Stack) :
    Lvm6.Node.Asm.trOfS q=readTrace6 physicalLens (Ws q):=by
  rw [Lvm6.Node.Asm.trOfS,physicalPlan_eq,wsS_eq]
  apply decode6_readTrace _ physicalLens_plan
    (fun n h => of_decide_eq_true (List.all_eq_true.mp physicalLens_ok n h))
  exact kfix_lanes_le physicalLens nL physicalLens_size (by decide)
theorem canonicalStackTrace (q:Stack) :
    semanticTrace (Lvm6.Node.Asm.wsS q)=readTrace6 lensD (fun j => Ws q (physicalWord j)):=by
  let ws:=Lvm6.Node.Asm.wsS q
  have hLen:ws.length=2^16:=by simp [ws,wsS_eq,nL]
  have hP:hashedLen6 signedPlan≤8*ws.length:=by rw [signedGeometry,hLen]; decide
  have hR:hashedLen6 planP17≤8*ws.length:=by rw [hLen,← planOf_P17_eq,Lvm6.QK.W.blocks_P17.1]; decide
  rw [← canonicalWords_decode _ hP hR]
  have eq:canonicalWords ws=(List.range nL).map (fun j => Ws q (physicalWord j)):=by
    unfold canonicalWords
    rw [hLen]
    apply List.map_congr_left
    intro j hj
    rw [show ws=(List.range nL).map (Ws q) by exact wsS_eq q]
    have fit:=physicalWord_bounds (by decide:51352≤nL) (List.mem_range.mp hj)
    simp only [getD_toArray,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range fit,Option.map_some,
      Option.getD_some]
  change decode6 planP17 (canonicalWords ws)=_
  rw [eq]
  apply decode6_readTrace _
    (by rw [← planOf_P17_eq]; exact planOf_P_lens)
    (fun n h => (lensOK n h).1)
  exact kfix_lanes_le lensD nL lanesD (by decide)
end Multiproof.SmallCaps
end

-- SmallCapsChildEncoding.lean
section
set_option autoImplicit false
set_option maxRecDepth 25000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
theorem concat_answers_bytes (tr:Trace) :
    (concat ((tr.map Prod.snd).map digestBytes)).data.toList =
      (tr.map fun e => e.2.toList).flatten:=by
  induction tr with
  | nil => rfl
  | cons h tr ih =>
    change (digestBytes h.2 ++ concat ((tr.map Prod.snd).map digestBytes)).data.toList =
      h.2.toList ++ (tr.map fun e => e.2.toList).flatten
    rw [ByteArray.data_append,Array.toList_append,ih]
    rfl
theorem proofRun_equiv (W:Nat→Word) (leafLs:List Nat) (len0:Nat)
    (bs:List (Nat × List (Nat × Nat))) :
    segOut W false 0 (pSeg6 leafLs (len0 :: blkLens bs)) =
      segOut W false 0 (pSegB leafLs len0 bs):=by
  rw [pSegB,pSeg6,segOut_cat,segOut_cat,segOut_blksF W (shift_pieceSeg W leafLs),pSegs6_eq]
theorem rawChildProof_bytes (W:Nat→Word) :
    (Lvm6.X.reassemble6 leafLsD (readTrace6 lensD W)).data.toList =
      wordsBytes (segOut W false 0 rawChildProof):=by
  rw [reassemble6_words W leafLsD lensD (fun n h => (lensOK n h).1)]
  rw [lensD_blocks,proofRun_equiv]
  rfl
theorem proofSegment_words (W:Nat→Word) :
    segOut W false 0 proofSegment =
      bytesWords (encodeFallback (Lvm6.X.reassemble6 leafLsD (readTrace6 lensD W))
        (readTrace6 lensD W)).data.toList:=by
  unfold encodeFallback
  rw [ByteArray.data_append,Array.toList_append,concat_answers_bytes,rawChildProof_bytes,lensD_blocks,
    ← answerSegment_bytes,← wordsBytes_append,bytesWords,packBytes_wordsBytes,wordsBytes_length,
    List.length_append,segOut_length,segOut_length]
  rfl
theorem segOut_reads {A B:Nat→Word} {seg:Seg}
    (eq : ∀ j,A j=B j):segOut A false 0 seg=segOut B false 0 seg:=by
  have e:A=B:=funext eq
  rw [e]
def storedLeft (raw physical:Nat→Word) (σ:Sig):Signed :=
  let l:=readTrace6 lensD raw
  ⟨encodeFallback (Lvm6.X.reassemble6 leafLsD l) l,readTrace6 physicalLens physical,σ⟩
theorem storedLeft_stack (q:Stack) :
    storedLeft (fun j => Ws q (physicalWord j)) (Ws q) (Lvm6.Node.Asm.σOfS q) =
      childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q):=by
  have canonical:=canonicalStackTrace q
  have physical:physicalTrace (Lvm6.Node.Asm.wsS q)=Lvm6.Node.Asm.trOfS q:=by
    rw [Lvm6.Node.Asm.trOfS,physicalTrace,physicalPlan_eq]
  have order:=canonicalOrder_semantic (Lvm6.Node.Asm.wsS q)
  rw [physical] at order
  have reassembly:=reassemble6_P (fun j => Ws q (physicalWord j))
  rw [← canonical] at reassembly
  have traceEq:readTrace6 physicalLens (Ws q)=Lvm6.Node.Asm.trOfS q:=(physicalStackTrace q).symm
  unfold storedLeft childFromPhysical
  dsimp only
  rw [traceEq,order,← canonical,reassembly]
end Multiproof.SmallCaps
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
theorem copySpans_noOut (xs:List CopySpan):hasOut (copySpans xs)=false:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (false || hasOut (copySpans xs))=false
    exact ih
attribute [local irreducible] semXIR reorderChild proofSegment traceSegment
private theorem emit_stages (I:Array Word) (s:St) (R P T S:XIR)
    (hu:(semXIR I R s).o=s.o)
    (iu:Inv (semXIR I R s).M)
    (ku:∀ j,regs≤j→(j < canonicalBase∨canonicalBase+streamWords≤j) →
      rd (semXIR I R s).M j=rd s.M j)
    (view:∀ j, j < streamWords → rd (semXIR I R s).M (canonicalBase+j) = rd s.M (tB6+physicalWord j))
    (hp:∀ u:St,Inv u.M →
      (semXIR I P u).o.toList=u.o.toList ++ segOut (src u.M apC canonicalBase) false 0 proofSegment ∧
      (∀ j,regs≤j→ rd (semXIR I P u).M j=rd u.M j) ∧ Inv (semXIR I P u).M)
    (ht:∀ v:St,Inv v.M →
      (semXIR I T v).o.toList=v.o.toList ++ segOut (src v.M apC tB6) false 0 traceSegment ∧
      (∀ j,regs≤j→ rd (semXIR I T v).M j=rd v.M j) ∧ Inv (semXIR I T v).M)
    (hs:∀ w:St,Inv w.M →
      (semXIR I S w).o.toList=w.o.toList ++ wsAt (rd w.M) sB6 597 ∧
      (∀ j,regs≤j→ rd (semXIR I S w).M j=rd w.M j) ∧ Inv (semXIR I S w).M) :
    let st:=semXIR I (.seq R (.seq P (.seq T S))) s
    st.o.toList=s.o.toList ++ RecursionFast.signedWords
      (storedLeft (fun j => rd s.M (tB6+physicalWord j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6)) ∧
    (∀ j,regs≤j→j < canonicalBase→ rd st.M j=rd s.M j)∧Inv st.M:=by
  let u:=semXIR I R s
  let v:=semXIR I P u
  let w:=semXIR I T v
  obtain ⟨ov,kv,iv⟩:=hp u iu
  obtain ⟨ow,kw,iw⟩:=ht v iv
  obtain ⟨os,ks,is⟩:=hs w iw
  have kv0 (j:Nat) (hr:regs≤j) (hh:j < canonicalBase) :
      rd v.M j=rd s.M j:=(kv j hr).trans (ku j hr (Or.inl hh))
  have kw0 (j:Nat) (hr:regs≤j) (hh:j < canonicalBase) :
      rd w.M j=rd s.M j:=(kw j hr).trans (kv0 j hr hh)
  have pTrace:readTrace6 lensD (src u.M apC canonicalBase) =
      readTrace6 lensD (fun j => rd s.M (tB6+physicalWord j)):=by
    apply readTrace6_congr
    intro j hj
    rw [show src u.M apC canonicalBase j=rd u.M (canonicalBase+j) by
      apply src_apC
      rw [lanesD] at hj
      change 2147352576+j < 2^40
      omega]
    exact view j (by rw [lanesD] at hj; exact hj)
  have tTrace:readTrace6 physicalLens (src v.M apC tB6) =
      readTrace6 physicalLens (fun j => rd s.M (tB6+j)):=by
    apply readTrace6_congr
    intro j hj
    rw [physicalLens_size] at hj
    rw [src_apC _ (by simp only [tB6]; omega)]
    exact kv0 _ (by change 256≤70057984+j; omega) (by simp only [canonicalBase,tB6]; omega)
  have sig:wsAt (rd w.M) sB6 597=sigWords (sigOf (rd s.M) sB6):=by
    rw [sigWords_sigOf]
    unfold wsAt
    apply List.map_congr_left
    intro j hj
    exact kw0 _ (by simp only [regs,sB6]; omega) (by have:=List.mem_range.mp hj; simp only [sB6,canonicalBase]; omega)
  have sq : ∀ p q (t:St),semXIR I (.seq p q) t=semXIR I q (semXIR I p t):=fun p q t => semXIR_seq I p q t
  simp only [sq]
  change (semXIR I S w).o.toList=_∧_∧_
  refine ⟨?_,fun j hr hb => (ks j hr).trans (kw0 j hr hb),is⟩
  rw [os,ow,ov,proofSegment_words,traceSegment_words,← show physicalLens=856 :: blkLens physicalBlocks from rfl,
    pTrace,tTrace,sig]
  simp only [RecursionFast.signedWords,storedLeft,List.append_assoc]
  rw [hu]
theorem emitLeftChild_sem (I:Array Word) (s:St) (inv:Inv s.M)
    (room:canonicalBase+streamWords≤s.M.size) :
    let st:=semXIR I emitLeftChild s
    st.o.toList=s.o.toList ++ RecursionFast.signedWords
      (storedLeft (fun j => rd s.M (tB6+physicalWord j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6)) ∧
    (∀ j,regs≤j→j < canonicalBase→ rd st.M j=rd s.M j)∧Inv st.M:=by
  have out:(semXIR I reorderChild s).o=s.o:=by
    apply sem_o
    unfold reorderChild
    exact copySpans_noOut _
  have hr:=reorderChild_sem I s inv room
  exact emit_stages I s reorderChild (emitSegment canonicalBase proofSegment)
    (emitSegment tB6 traceSegment) (outCpIR sB6 597) out hr.1 hr.2.2
    (fun _ hj => reorderChild_view I s inv room hj)
    (fun u h => emitSegment_sem I u h signed_segments.1 signed_segments.2.2.1 (by decide) (by decide))
    (fun v h => emitSegment_sem I v h signed_segments.2.1 signed_segments.2.2.2.1 (by decide) (by decide))
    (fun w h => outCpIR_sem I w h (by decide) (by decide))
end Multiproof.SmallCaps
end

-- SmallCapsNodeOutput.lean
section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
open Lvm.Replay
def nodeOutputSpec (M:Mem) (c' h:Digest) (n:Nat):Wit :=
  .node c' (leafStmt h n)
    (storedLeft (fun j => rd M (tB6+physicalWord j)) (fun j => rd M (tB6+j)) (sigOf (rd M) sB6))
    (rightOf nD (fun m r => rd M (treeColB6+m*treeStride6+r)) (sigOf (rd M) sLB6))
attribute [local irreducible] semXIR
theorem layeredNodeOut_sem (I:Array Word) (s:St) (hM:Inv s.M)
    (room:canonicalBase+streamWords≤s.M.size) (c' h:Digest) (n:Nat)
    (hc:(List.range 4).map (fun j => I.getD (12+j) 0)=packBytes c'.toList)
    (hh : ∀ i < 4,I.getD (8+i) 0=(packBytes h.toList).getD i 0) (hn:I.getD 7 0=toWord n)
    (hn64:n < 2^64) :
    (semXIR I layeredNodeOut s).o.toList=s.o.toList ++ witWords (nodeOutputSpec s.M c' h n):=by
  have sq : ∀ p q (t:St),semXIR I (.seq p q) t=semXIR I q (semXIR I p t):=fun p q t => semXIR_seq I p q t
  simp only [layeredNodeOut,sq]
  obtain ⟨e1,f1⟩:=emit6IR_sem I s hM (toWord 1)
  have i1:=inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x,regs≤x→ rd (semXIR I (emit6IR (toWord 1)) s).M x=rd s.M x :=
    fun x hx => f1 x (by simp only [oW6,regs] at hx ⊢; omega)
  generalize h1:semXIR I (emit6IR (toWord 1)) s=s1 at e1 i1 g1
  obtain ⟨e2,f2,i2,-⟩:=tcp6IR_sem I s1 i1 (a:=12) (n:=4) (by norm_num)
  have g2 : ∀ x,regs≤x→ rd (semXIR I (tcp6IR 12 4) s1).M x=rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6,regs] at hx ⊢; omega) (by simp only [oP6,regs] at hx ⊢; omega)
      (by simp only [oN6,regs] at hx ⊢; omega) (by simp only [oC6,regs] at hx ⊢; omega)
      (by simp only [cTmp,regs] at hx ⊢; omega)
  generalize h2:semXIR I (tcp6IR 12 4) s1=s2 at e2 i2 g2
  obtain ⟨e3,g3⟩:=leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3:=inv_sem I (wf_leafStmtIR 8 7) i2
  generalize h3:semXIR I (leafStmtIR 8 7) s2=s3 at e3 i3 g3
  have room3:canonicalBase+streamWords≤s3.M.size:=by
    rw [← ‹semXIR I (leafStmtIR 8 7) s2=s3›,size_sem,← ‹semXIR I (tcp6IR 12 4) s1=s2›,
      size_sem,← ‹semXIR I (emit6IR (toWord 1)) s=s1›,size_sem]
    exact room
  obtain ⟨e4,g4,i4⟩:=emitLeftChild_sem I s3 i3 room3
  generalize semXIR I emitLeftChild s3=s4 at e4 i4 g4
  obtain ⟨e5,_,_⟩:=rightOutIR_sem I s4 i4 (n:=nD) (colB:=treeColB6) (S:=treeStride6) (sLB:=sLB6)
    (by decide) (by decide) (by decide) (by decide)
  have all3 (j:Nat) (hj:regs≤j):rd s3.M j=rd s.M j :=
    (g3 j hj).trans ((g2 j hj).trans (g1 j hj))
  have all4 (j:Nat) (hj:regs≤j) (hv:j < canonicalBase):rd s4.M j=rd s.M j :=
    (g4 j hj hv).trans (all3 j hj)
  have leftEq :
      storedLeft (fun j => rd s3.M (tB6+physicalWord j)) (fun j => rd s3.M (tB6+j)) (sigOf (rd s3.M) sB6) =
      storedLeft (fun j => rd s.M (tB6+physicalWord j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6):=by
    have a:(fun j => rd s3.M (tB6+physicalWord j))=(fun j => rd s.M (tB6+physicalWord j)) :=
      funext fun j => all3 _ (by simp only [regs,tB6]; omega)
    have b:(fun j => rd s3.M (tB6+j))=(fun j => rd s.M (tB6+j)) :=
      funext fun j => all3 _ (by simp only [regs,tB6]; omega)
    rw [a,b,sigOf_congr (fun j _ => all3 _ (by simp only [regs,sB6]; omega))]
  have rightEq :
      rightOf nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) (sigOf (rd s4.M) sLB6) =
      rightOf nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) (sigOf (rd s.M) sLB6):=by
    have a:xs6 nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) =
        xs6 nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)):=by
      apply xs6_congr
      intro m hm r hr
      apply all4
      · simp only [regs,treeColB6]; omega
      · simp only [canonicalBase,treeColB6,nD,treeStride6] at hr ⊢
        omega
    have b:=sigOf_congr (fun j hj => all4 (sLB6+j) (by simp only [regs,sLB6]; omega)
      (by simp only [canonicalBase,sLB6]; omega))
    simp only [rightOf,a,b]
  rw [e5,e4,e3,e2,e1,hc,leftEq,rightEq]
  simp only [nodeOutputSpec,witWords,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append]
end Multiproof.SmallCaps
end
