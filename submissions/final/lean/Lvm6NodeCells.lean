import SmallCapsWordMap
import Lvm6NodeDeploy
import Lvm6NodeSlots
import Lvm6NodeFacts

-- SmallCapsQInputs.lean
section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Multiproof.SmallCaps
open Lvm Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep
theorem outsideBool {i:Nat} (h:outsideOpenings i=true) :
    ∀ o∈opensTabP17,¬inside o i:=by
  simp only [outsideOpenings,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
  intro o ho
  simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2
theorem assn_unchanged {i:Nat} (hi:i < planP17.length) (h:outsideOpenings i=true) :
    eLane6 signedPlan i=eLane6 planP17 i∧ansLane6 signedPlan i=ansLane6 planP17 i:=by
  have outside:=outsideBool h
  have eq:eLane6 signedPlan i=eLane6 planP17 i :=
    (congrArg (fun x => x/8) (outsideOffset_agree hi.le outside)).symm
  have entry:=(signedSameEntry i hi).2
  rw [toSigned_outside outside] at entry
  exact ⟨eq,by simp only [ansLane6,eq,entry]⟩
def tableSpec (P:List PE6):List (Nat × Nat × Nat) :=
  P.zipIdx.filterMap fun (e,i) =>
    match e.k with
    | .fs st _ => some (i,st,e.len)
    | .seed => some (i,0,e.len)
    | _ => none
open Multiproof.Plan in
private theorem tableInvariant : tableSpec signedPlan=tableSpec planP17:=by
  have indexes (p:List PE6) :
      p.zipIdx=(List.range p.length).map (fun i => (p.getD i default,i)):=by
    apply List.ext_getElem
    · simp
    · intro i h h'
      have hi:i < p.length:=by simpa using h
      simp only [List.getElem_zipIdx,List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi,
        Nat.zero_add,Nat.add_zero]
  rw [tableSpec,tableSpec,indexes,indexes,List.filterMap_map,List.filterMap_map,signedCount,rawCount]
  apply List.filterMap_congr
  intro i hi
  simp only [Function.comp_apply]
  by_cases insideI:∃ o∈opensTabP17,inside o i
  · obtain ⟨o,ho,h⟩:=insideI
    have delta:i-o.i0 < (1+o.path)*o.t:=by
      unfold inside width at h
      clear * - h
      omega
    have ht:0 < o.t:=by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at delta
    let x:=(i-o.i0)%o.t
    let y:=(i-o.i0)/o.t
    have hsigned:signedPlan.getD i default=openingKind o x y:=by
      have e:i=o.i0+Geometry.layerIndex o.t x y:=by
        unfold Geometry.layerIndex x y
        rw [Nat.mul_comm,Nat.div_add_mod,Nat.add_sub_of_le h.1]
      exact (congrArg (fun j => signedPlan.getD j default) e).trans
        (checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) (Nat.mod_lt _ ht) (Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.add_comm 1] at delta; exact delta))))
    obtain ⟨r,z,hr,hz,ei⟩:=rowCoordinates h
    have hraw:planP17.getD i default=openingKind o r z:=by
      rw [← (signedSameEntry i (by rw [rawCount]; exact List.mem_range.mp hi)).2,
        ei,toSigned_at ho hr hz]
      exact checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) hr hz
    rw [hsigned,hraw]
    unfold openingKind
    split_ifs <;> rfl
  · rw [rawOutside_same (fun o ho h => insideI ⟨o,ho,h⟩)]

private theorem table_facts :
    tableSpec signedPlan=tableSpec planP17 ∧
    (tableSpec planP17).all (fun (i,st,_) =>
      decide (i < 3340∧st < 3340) && outsideOpenings i && outsideOpenings st)=true:=by
  refine ⟨tableInvariant,?_⟩
  decide +kernel
theorem tableSpec_shared:tableSpec signedPlan=tableSpec planP17:=table_facts.1
theorem tableSpec_outside:(tableSpec planP17).all (fun (i,st,_) =>
    decide (i < 3340∧st < 3340) && outsideOpenings i && outsideOpenings st)=true:=table_facts.2
def tableLanes (P:List PE6) (lay:Layout6) (r:Nat × Nat × Nat):Nat × Nat × Nat :=
  (lay.sb+eLane6 P r.1,lay.sb+ansLane6 P r.2.1,r.2.2)
theorem tableEntries_decompose (P:List PE6) (lay:Layout6) :
    qltEntries6 P lay=[(lay.sb,lay.sb+1,Lvm.QLink.lane0C),(lay.sb+1,lay.sb+2,lane1C6)] ++
    (tableSpec P).map (tableLanes P lay) ++
    (List.range (17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P/8)).map (fun k =>
      let q:=hashedLen6 P/8+k
      (lay.sb+q,lay.sb+q+1,Lvm.QLink.padLane (hashedLen6 P) q)):=by
  unfold qltEntries6 tableSpec
  rw [List.map_filterMap]
  congr 2
  apply List.filterMap_congr
  rintro ⟨e,i⟩ _
  cases h:e.k <;> simp only [h,tableLanes,Option.map_some,Option.map_none]
theorem table_kept:qltData6 physicalPlan lay6=qltData6 P6 lay6:=by
  have rawGeom:hashedLen6 planP17=410816:=by rw [← planOf_P17_eq]; exact Lvm6.QK.W.blocks_P17.1
  change qltData6 physicalPlan lay6=qltData6 (planOf P17) lay6
  rw [physicalPlan_eq,planOf_P17_eq]
  have maps:(tableSpec planP17).map (tableLanes signedPlan lay6) =
      (tableSpec planP17).map (tableLanes planP17 lay6):=by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i,st,n⟩:=r
    have hit:=List.all_eq_true.mp tableSpec_outside _ hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨⟨⟨hi,hs⟩,first⟩,prior⟩:=hit
    rw [← rawCount] at hi hs
    simp only [tableLanes,(assn_unchanged hi first).1,(assn_unchanged hs prior).2]
  have eq:qltEntries6 signedPlan lay6=qltEntries6 planP17 lay6:=by
    rw [tableEntries_decompose,tableEntries_decompose,signedGeometry,rawGeom,tableSpec_shared,maps]
  simp only [qltData6,qltPadded6,eq]
def positionLaneCheck:Bool :=
  opensP17.all fun o => (List.range o.t).all fun j =>
    let i:=o.pd0+j/o.per
    decide (i < 3340) && outsideOpenings i
theorem positions_kept:positionLaneCheck=true:=by
  rw [positionLaneCheck,opensP17_eq]
  decide +kernel
theorem posLane_same {o:Open6Q} (ho:o∈opensP17) {j:Nat} (hj:j < o.t) :
    ansLane6 physicalPlan (o.pd0+j/o.per)=ansLane6 P6 (o.pd0+j/o.per):=by
  have check:=positions_kept
  unfold positionLaneCheck at check
  have eq:=(List.all_eq_true.mp (List.all_eq_true.mp check o ho)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at eq
  change ansLane6 physicalPlan _=ansLane6 (planOf P17) _
  rw [physicalPlan_eq,planOf_P17_eq]
  exact (assn_unchanged (rawCount ▸ eq.1) eq.2).2
theorem posBits_same {ws:List RecursionFast.Word} {k:Nat} (hk:k < opensP17.length)
    {j:Nat} (hj:j < (opensP17.getD k default).t) (z:Nat) :
    ansBit6 physicalPlan ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z) =
    ansBit6 P6 ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z):=by
  have ho:opensP17.getD k default∈opensP17:=by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  unfold ansBit6
  rw [posLane_same ho hj]
end Multiproof.SmallCaps
end

-- Lvm6NodeCellsAux.lean
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
theorem lhx_ents_at_aux {Q:Program} {lay:Lay} (hlay:lay.Ok Q) {k r j:ℕ} (hk:k < lay.aux.length)
    (hr:r < (lay.aux.getD k default).rows.length) (hj:j < 2 ^ (lay.aux.getD k default).l) (o:ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) =
      (auxRowEnts lay k r j).filter (·.o == o):=by
  obtain ⟨c,hc,hcl⟩:=lh_aux_chunk hlay hk hr
  have hinst:(Q.insts.flatMap (instEntsX Q lay)).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j)=[]:=by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp he
    obtain ⟨b,hb,jf,hjf,t,ht,rfl⟩:=lh_mem_insts hi
    have hcon:=(lhx_instEntsX_slot Q lay _ he).2
    have hx:e.x=lay.slot b t jf:=(lhx_instEntsX_slot Q lay _ he).1
    obtain ⟨c',hcr,hx1,hl⟩:=lh_con_chunk hlay hb ht hcon
    unfold Lay.slot at hx
    rw [hcr] at hx
    have:=(lh_slotR_inj hlay hx1 hc (hl ▸ hjf) (hcl ▸ hj) (hx.symm.trans hp.2)).1
    have:b < lay.blocks.length:=by rw [(lh_ok hlay).2.2.1]; exact hb
    (clear hb hc hcl hcon hcr he hi hj hjf hk hl hlay hp hr ht hx hx1; omega)
  have haux : ∀ k' < lay.aux.length,∀ j' < 2 ^ (lay.aux.getD k' default).l,
      ∀ r' < (lay.aux.getD k' default).rows.length,¬ (k'=k∧j'=j∧r'=r) →
        (auxRowEnts lay k' r' j').filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j)=[]:=by
    intro k' hk' j' hj' r' hr' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    unfold auxRowEnts at he
    obtain ⟨op,-,he⟩:=List.mem_flatMap.mp he
    obtain ⟨-,h2,-⟩:=lh_mem_tagE he
    obtain ⟨c',hc',hcl'⟩:=lh_aux_chunk hlay hk' hr'
    have:=lh_slotR_inj hlay hc' hc (hcl' ▸ hj') (hcl ▸ hj) (h2.symm.trans hp.2)
    exact hne ⟨by (clear * - this; omega),this.2.2,this.2.1⟩
  rw [entsX,List.filter_append,hinst,List.nil_append,auxEnts]
  simp only [List.filter_flatMap]
  rw [lh_flatMap_single _ k _ hk fun k' hk' hne ↦ ?_]
  · rw [lh_flatMap_single _ j _ hj fun j' hj' hne ↦ ?_]
    · rw [lh_flatMap_single _ r _ hr fun r' hr' hne ↦ haux k hk j hj r' hr' fun h ↦ hne h.2.2]
      refine List.filter_congr fun e he ↦ ?_
      unfold auxRowEnts at he
      obtain ⟨op,-,he⟩:=List.mem_flatMap.mp he
      have h2:e.x=lay.auxSlot k r j:=(lh_mem_tagE he).2.1
      simp only [h2,beq_self_eq_true,Bool.and_true]
    · rw [List.flatMap_eq_nil_iff]
      intro r' hr'
      exact haux k hk j' hj' r' (List.mem_range.mp hr') fun h ↦ hne h.2.1
  · rw [List.flatMap_eq_nil_iff]
    intro j' hj'
    rw [List.flatMap_eq_nil_iff]
    intro r' hr'
    exact haux k' hk' j' (List.mem_range.mp hj') r' (List.mem_range.mp hr') fun h ↦ hne h.1
theorem lhx_auxRow (Q:Program) (lay:Lay) (z:ℕ→FK) (hlay:lay.Ok Q) (hone:z lay.one=1)
    (h:WiringRelX Q lay z) {k r j:ℕ} (hk:k < lay.aux.length) (hj:j < 2 ^ (lay.aux.getD k default).l)
    (hr:r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default):=by
  have h4 : ∀ o,4≤o→(auxRowEnts lay k r j).filter (·.o == o)=[]:=fun o ho ↦
    List.filter_eq_nil_iff.mpr fun e he hp ↦ by
      have:=auxRowEnts_o' hlay k r j e he
      simp only [beq_iff_eq] at hp
      omega
  have:=(h (lay.auxSlot k r j)).1
  simp only [relX0,lhx_matZX_eq,lhx_ents_at_aux hlay hk hr hj,h4 4 (le_refl _),h4 5 (by omega)] at this
  simp only [lh_auxVal hone] at this
  have e0:lh_val z []=0:=by simp [lh_val]
  rw [e0,zero_mul,add_zero] at this
  exact this
end Lvm.Typed
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE0_iff)
theorem auxRow_of_tgoodE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (p:Column L.nuMain × Column L.nuRec) (hok:Ti.Ok) (hE3:NoE3 Ti.Q Ti.lay) (hg:TGoodE Ti L pw p)
    {k r j:ℕ} (hk:k < Ti.lay.aux.length) (hj:j < 2 ^ (Ti.lay.aux.getD k default).l)
    (hr:r < (Ti.lay.aux.getD k default).rows.length) :
    ARowHolds Ti.lay (Ti.zX L pw p.1 p.2) j ((Ti.lay.aux.getD k default).rows.getD r default):=by
  have hone:=Ti.zX_one L pw p.1 p.2 hok
  have hT:=(wiringRelE0_iff hok.1 hE3).mp (Ti.wiringRelE0_zX L pw p hg)
  exact lhx_auxRow Ti.Q Ti.lay _ hok.1 hone ((wiringRelT_iff Ti.Q Ti.lay hok.1 _).mp hT) hk hj hr
theorem blkRows_of_tgoodE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (p:Column L.nuMain × Column L.nuRec) (hok:Ti.Ok) (hE3:NoE3 Ti.Q Ti.lay) (hg:TGoodE Ti L pw p)
    {b:ABlk} (hb:b∈Ti.lay.aux) : ∀ r∈b.rows,ARowHolds Ti.lay (Ti.zX L pw p.1 p.2) 0 r:=by
  intro r hr
  obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hb
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hr
  have hgk:Ti.lay.aux.getD k default=Ti.lay.aux[k]:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
  have h:=auxRow_of_tgoodE Ti L pw p hok hE3 hg (k:=k) (r:=i) (j:=0) hk (by positivity)
    (by rw [hgk]; exact hi)
  rw [hgk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at h
  exact h
def PowAuxIn (lay:Lay):Prop := ∀ a∈powAns,∃ bw,powBlk a.2 bw a.1∈lay.aux
theorem powRowsHold_of_tgoodE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (p:Column L.nuMain × Column L.nuRec) (hok:Ti.Ok) (hE3:NoE3 Ti.Q Ti.lay) (hg:TGoodE Ti L pw p)
    (hpow:PowAuxIn Ti.lay):PowRowsHold Ti.lay (Ti.zX L pw p.1 p.2):=by
  intro a ha
  obtain ⟨bw,hb⟩:=hpow a ha
  exact ⟨bw,blkRows_of_tgoodE Ti L pw p hok hE3 hg hb⟩
end Lvm6.Node.Dep
end

-- Lvm6NodeCells.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters
def wsOf (M:Mem):List Word:=(List.range (2 ^ 16)).map fun j ↦ (M.k (sbC + j)).val.toBitVec
theorem wsOf_length (M:Mem):(wsOf M).length=2 ^ 16:=by simp [wsOf]
theorem laneK_wsOf (M:Mem) {j:ℕ} (hj:j < 2 ^ 16):laneK (wsOf M) j=M.k (sbC + j):=by
  simp only [laneK,wsOf,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    Option.getD_some]
def QltCst (lay:Lay):Prop:=lay.cst=[(zC,[0]),(qtC,qltData6 P6 lay6)]
theorem qlt_of_cst_aux {lay:Lay} {D:List FK} (h:lay.cst=[(zC,[0]),(qtC,D)]) (z:ℕ→FK) {x:ℕ}
    (hx:x < D.length):(memOf lay z).k (qtC + x)=D.getD x 0:=by
  have h1 : ¬ (zC≤qtC + x∧qtC + x < zC + [(0:FK)].length):=by
    simp only [zC,qtC,X0,List.length_singleton]; omega
  have h2:qtC≤qtC + x∧qtC + x < qtC + D.length:=⟨by omega,by omega⟩
  show (lay.cst? (qtC + x)).getD _=_
  rw [Lay.cst?,h,List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using h1),
    List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using h2)]
  simp
theorem qlt_of_cst {lay:Lay} (h:QltCst lay) (z:ℕ→FK) {x:ℕ} (hx:x < (qltData6 P6 lay6).length) :
    (memOf lay z).k (lay6.qt + x)=(qltData6 P6 lay6).getD x 0:=by
  have e:lay6.qt=qtC:=rfl
  rw [e]
  exact qlt_of_cst_aux h z hx
def PubCells (Ti:TInst6):Prop :=
  ∀ l < 2 ^ 10,Ti.lay.cst? (pbC + l)=none∧Ti.lay.wordK (pbC + l)=pubBase Ti + l ∧
    Ti.src? (pubBase Ti + l)=some .pub
theorem pub_cell {Ti:TInst6} (hP:PubCells Ti) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (p:Column L.nuMain × Column L.nuRec) {l:ℕ} (hl:l < 2 ^ 10) :
    (memTi Ti L pw p).k (pbC + l)=pw (pubBase Ti + l):=by
  obtain ⟨h1,h2,h3⟩:=hP l hl
  show (Ti.lay.cst? (pbC + l)).getD (Ti.zX L pw p.1 p.2 (Ti.lay.wordK (pbC + l)))=_
  rw [h1,Option.getD_none,h2,Ti.zX_eq_zOf L pw p.1 p.2 (by rw [h3]; simp)]
  unfold TInst6.zOf
  rw [h3]
theorem pwOf_lane (Ti:TInst6) (H:List UInt8) (l:ℕ) :
    pwOf Ti H (pubBase Ti + l)=w64 (le8 H (8 * l)).toUInt64:=by
  simp [pwOf]
theorem pub_lane {Ti:TInst6} (hP:PubCells Ti) (L:Lvm.M3.Lay) (H:List UInt8)
    (p:Column L.nuMain × Column L.nuRec) {l:ℕ} (hl:l < 2 ^ 10) :
    (memTi Ti L (pwOf Ti H) p).k (pbC + l)=w64 (le8 H (8 * l)).toUInt64:=by
  rw [pub_cell hP L _ p hl,pwOf_lane]
theorem le8_expand (H:List UInt8) (o:ℕ):le8 H o =
    (H.getD (o + 0) 0).toNat + (H.getD (o + 1) 0).toNat * 2 ^ 8 + (H.getD (o + 2) 0).toNat * 2 ^ 16 +
      (H.getD (o + 3) 0).toNat * 2 ^ 24 + (H.getD (o + 4) 0).toNat * 2 ^ 32 + (H.getD (o + 5) 0).toNat * 2 ^ 40 +
      (H.getD (o + 6) 0).toNat * 2 ^ 48 + (H.getD (o + 7) 0).toNat * 2 ^ 56:=by
  unfold le8
  simp only [List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,List.map_append,
    List.sum_cons,List.sum_nil,List.sum_append]
  ring
theorem le8_lt (H:List UInt8) (o:ℕ):le8 H o < 2 ^ 64:=by
  have hb : ∀ t,(H.getD (o + t) 0).toNat < 256:=fun t ↦ (H.getD (o + t) 0).toNat_lt
  have h0:=hb 0; have h1:=hb 1; have h2:=hb 2; have h3:=hb 3
  have h4:=hb 4; have h5:=hb 5; have h6:=hb 6; have h7:=hb 7
  clear hb
  rw [le8_expand]
  generalize (H.getD (o + 0) 0).toNat=b0 at h0 ⊢
  generalize (H.getD (o + 1) 0).toNat=b1 at h1 ⊢
  generalize (H.getD (o + 2) 0).toNat=b2 at h2 ⊢
  generalize (H.getD (o + 3) 0).toNat=b3 at h3 ⊢
  generalize (H.getD (o + 4) 0).toNat=b4 at h4 ⊢
  generalize (H.getD (o + 5) 0).toNat=b5 at h5 ⊢
  generalize (H.getD (o + 6) 0).toNat=b6 at h6 ⊢
  generalize (H.getD (o + 7) 0).toNat=b7 at h7 ⊢
  norm_num
  omega
private theorem byte_sum (u:ℕ→ℕ) (hu:∀ i,u i < 256) {t n:ℕ} (ht:t < n) :
    ((∑ i∈Finset.range n,u i * 256^i) / 256^t) % 256 = u t:=by
  induction n generalizing t u with
  | zero => exact False.elim (Nat.not_lt_zero t ht)
  | succ n ih =>
    rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm]
    simp only [pow_succ,← Nat.mul_assoc,← Finset.sum_mul]
    cases t with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hu 0)]
    | succ t =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt (hu 0),zero_add]
      exact ih (fun i => u (i+1)) (fun i => hu _) (Nat.lt_of_succ_lt_succ ht)
theorem byteW_le8 (H:List UInt8) (o:ℕ) {t:ℕ} (ht:t < 8) :
    byteW (le8 H o).toUInt64 t=H.getD (o + t) 0:=by
  rw [byteW_toNat _ ht,show (le8 H o).toUInt64.toNat=le8 H o from by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (le8_lt H o)]
  apply UInt8.toNat_inj.mp
  have e : ∀ y:ℕ,y.toUInt8.toNat=y % 256:=fun y ↦ by simp [Nat.toUInt8]
  have hs:le8 H o=∑ i∈Finset.range 8,(H.getD (o+i) 0).toNat * 256^i:=by
    rw [le8,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [pow_mul,show (2:ℕ)^8=256 by decide]
  rw [e,hs]
  exact byte_sum (fun i => (H.getD (o+i) 0).toNat) (fun _ => UInt8.toNat_lt _) ht
theorem digAt_lanes {v:ℕ→FK} {a k:ℕ} {H:List UInt8}
    (hv : ∀ l < 4,v (a + l)=w64 (le8 H (8 * (k + l))).toUInt64):digAt v a=dig32 H (8 * k):=by
  apply Vector.ext
  intro i hi
  simp only [digAt,dig32,Vector.getElem_ofFn]
  rw [digOfW_get _ hi,hv _ (by omega)]
  show byteW (le8 H (8 * (k + i / 8))).toUInt64 (i % 8)=_
  rw [byteW_le8 _ _ (Nat.mod_lt _ (by norm_num))]
  congr 1
  omega
theorem hdrBytes_split (x:Hdr) :
    hdrBytes x=(V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList) ++ (x.c'.toList ++ (x.vk.toList ++
      (x.accIn.1.flatMap eBytes ++ eBytes x.accIn.2))):=by
  simp [hdrBytes,List.append_assoc]
theorem len56 (x:Hdr):(V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList).length=56:=by
  simp [V.magic6,le64]
theorem dig32_vk (x:Hdr):dig32 (hdrBytes x) (8 * 11)=x.vk:=by
  apply Vector.ext
  intro i hi
  simp only [dig32,Vector.getElem_ofFn]
  rw [hdrBytes_split,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len56]; omega),len56,
    List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
  simp only [Vector.length_toList,Vector.getElem?_toList]
  rw [show 8 * 11 + i - 56 - 32=i by omega,Vector.getElem?_eq_getElem hi,Option.getD_some]
theorem dig32_cp (x:Hdr):dig32 (hdrBytes x) (8 * 7)=x.c':=by
  apply Vector.ext
  intro i hi
  simp only [dig32,Vector.getElem_ofFn]
  rw [hdrBytes_split,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len56]; omega),len56,
    List.getElem?_append_left (by simp; omega)]
  simp only [Vector.getElem?_toList]
  rw [show 8 * 7 + i - 56=i by omega,Vector.getElem?_eq_getElem hi,Option.getD_some]
section Pub
variable {Ti:TInst6} (hP:PubCells Ti) (L:Lvm.M3.Lay) (x:Hdr) (p:Column L.nuMain × Column L.nuRec)
include hP
theorem pub_dig {k:ℕ} (hk:k + 4≤2 ^ 10) :
    digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + k)=dig32 (hdrBytes x) (8 * k) :=
  digAt_lanes fun l hl ↦ by rw [Nat.add_assoc,pub_lane hP L _ p (by omega)]
theorem key_cells:digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 11)=x.vk:=by
  rw [pub_dig hP L x p (by norm_num),dig32_vk]
theorem cp_cells:digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 7)=x.c':=by
  rw [pub_dig hP L x p (by norm_num),dig32_cp]
theorem flag_cell (hb:x.b=1):(memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 1)=1:=by
  rw [pub_lane hP L _ p (by norm_num)]
  have e:le8 (hdrBytes x) (8 * 1)=1:=by
    unfold le8
    have h : ∀ t∈List.range 8,((hdrBytes x).getD (8 * 1 + t) 0).toNat * 2 ^ (8 * t) =
        ((le64 x.b).getD t 0).toNat * 2 ^ (8 * t):=by
      intro t ht
      have ht8:=List.mem_range.mp ht
      rw [hdrBytes_split,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [len56]; omega),
        List.getElem?_append_left (by simp [V.magic6,le64]; omega),
        List.getElem?_append_left (by simp [V.magic6,le64]; omega),
        List.getElem?_append_right (by simp [V.magic6]),List.getD_eq_getElem?_getD,
        show 8 * 1 + t - V.magic6.length=t by simp [V.magic6]]
    rw [List.map_congr_left h,hb]
    decide
  rw [e]
  rfl
end Pub
structure KSAlias (v:ℕ→FK) (X Yl:ℕ→ℕ→K):Prop where
  xs : ∀ r < 912,∀ l < 17,v (xsC + 17 * r + l)=FK.ofBF64 (X r l)
  ys : ∀ r < 449,∀ l < 4,v (ysC + 4 * r + l)=FK.ofBF64 (Yl l (3072 + r))
  ysl : ∀ r < 400,∀ l < 4,v (ysC + 4 * 2 ^ 10 + 4 * r + l)=FK.ofBF64 (Yl l (3584 + r))
  md : ∀ l < 4,v (mdC + l)=FK.ofBF64 (Yl l 3020)
section KS
variable {v:ℕ→FK} {ks:ℕ→K} {X Yl Mx:ℕ→ℕ→K}
theorem sigKS_of_alias (hout:Lvm.KG.OutRel 12 25 ks Yl)
    (hlink:Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hA:KSAlias v X Yl):SigKSin sigI v∧SigKSinC sigIl v:=by
  have hn:=W.nStepRowsC_eq
  refine ⟨W.sigKSin6 (by norm_num) hout hlink (fun r hr l hl ↦ hA.xs r (by omega) l hl)
    (fun r hr l hl ↦ hA.ys r (by omega) l hl) (fun t ht l hl ↦ ?_) (fun l hl ↦ hA.ys 447 (by norm_num) l hl)
    (fun l hl ↦ hA.ys 448 (by norm_num) l hl),
    W.sigKSinC6 (by norm_num) hout hlink (fun r hr l hl ↦ ?_) (fun r hr l hl ↦ hA.ysl r (by omega) l hl)
      (fun t ht l hl ↦ ?_)⟩
  · have:=hA.ys (430 + t) (by omega) l hl
    rw [show ysC + 4 * (430 + t) + l=sigI.yc + 4 * t + l by simp only [sigI]; omega,
      show 3072 + (430 + t)=3072 + 430 + t by omega] at this
    exact this
  · have:=hA.xs (512 + r) (by omega) l hl
    rw [show xsC + 17 * (512 + r) + l=sigIl.xs + 17 * r + l by simp only [sigIl,sigI]; omega] at this
    exact this
  · have:=hA.ysl (383 + t) (by omega) l hl
    rw [show ysC + 4 * 2 ^ 10 + 4 * (383 + t) + l=sigIl.yc + 4 * t + l by simp only [sigIl,sigI,hn]; omega,
      show 3584 + (383 + t)=3584 + 383 + t by omega] at this
    exact this
theorem md_of_alias (hA:KSAlias v X Yl) : ∀ l < 4,v (sigI.md + l)=FK.ofBF64 (Yl l (3021 - 1)) :=
  fun l hl ↦ hA.md l hl
theorem nBlk_P6:(3021:ℕ)=Lvm.KSponge.nBlk (hashedLen6 P6):=W.blocks_P17.2.symm
end KS
def trOfM (mOf:Stack→Mem) (q:Stack):Trace:=decode6 physicalPlan (wsOf (mOf q))
def σOfM (mOf:Stack→Mem) (q:Stack):Sig:=sigAt' (mOf q).k sigI.sg
def σlOfM (mOf:Stack→Mem) (q:Stack):Sig:=sigAtP (mOf q).k sigIl.sg
theorem digAt_congr {v v':ℕ→FK} {a:ℕ} (h : ∀ l < 4,v (a + l)=v' (a + l)):digAt v a=digAt v' a :=
  SigH.digOfW_congr fun l hl ↦ by show (v (a + l)).val=(v' (a + l)).val; rw [h l hl]
theorem sigAt'_congr {v v':ℕ→FK} {a:ℕ} (h : ∀ i < 597,v (a + i)=v' (a + i)) :
    sigAt' v a=sigAt' v' a:=by
  have e1:v a=v' a:=by simpa using h 0 (by norm_num)
  have e2:(List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi':i < 133:=List.mem_range.mp hi
      rw [show a + 1 + 4 * i + l=a + (1 + 4 * i + l) by omega,h _ (by omega)]
  have e3:(List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht':t < 16:=List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l=a + (533 + 4 * t + l) by omega,h _ (by omega)]
  rw [sigAt',sigAt',e1,e2,e3]
theorem sigAtP_congr {v v':ℕ→FK} {a:ℕ} (h : ∀ i < 597,v (a + i)=v' (a + i)) :
    sigAtP v a=sigAtP v' a:=by
  have e1:v a=v' a:=by simpa using h 0 (by norm_num)
  have e2:(List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * posC i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * posC i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi':i < 133:=List.mem_range.mp hi
      have hp:posC i < 133:=by
        obtain ⟨hd,-,hlt,-⟩:=posC_spec hi'
        have hb : ∀ d≤3,gOffC d + (grpC d).length≤133:=by decide +kernel
        exact lt_of_lt_of_le hlt (hb _ hd)
      rw [show a + 1 + 4 * posC i + l=a + (1 + 4 * posC i + l) by omega,h _ (by omega)]
  have e3:(List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht':t < 16:=List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l=a + (533 + 4 * t + l) by omega,h _ (by omega)]
  rw [sigAtP,sigAtP,e1,e2,e3]
theorem readers_of_agree {M:Mem} {mOf:Stack→Mem} {q:Stack}
    (hs : ∀ j < 2 ^ 16,(mOf q).k (sbC + j)=M.k (sbC + j))
    (hσ : ∀ i < 597,(mOf q).k (sgC + i)=M.k (sgC + i))
    (hσl : ∀ i < 597,(mOf q).k (dstC + i)=M.k (dstC + i)) :
    trOfM mOf q=decode6 physicalPlan (wsOf M)∧σOfM mOf q=sigAt' M.k sigI.sg∧σlOfM mOf q=sigAtP M.k sigIl.sg:=by
  refine ⟨?_,sigAt'_congr hσ,sigAtP_congr hσl⟩
  have e:(List.range (2 ^ 16)).map (fun j ↦ ((mOf q).k (sbC + j)).val.toBitVec) =
      (List.range (2 ^ 16)).map (fun j ↦ (M.k (sbC + j)).val.toBitVec) :=
    List.map_congr_left fun j hj ↦ by rw [hs j (List.mem_range.mp hj)]
  unfold trOfM wsOf
  rw [e]
def PosBits6 (ws:List Word) (M:Mem):Prop :=
  ∀ k < opensP17.length,∀ j < (opensP17.getD k default).t,∀ z < (opensP17.getD k default).h,
    M.k (bitBase6 opensP17 lay6 k + (opensP17.getD k default).h * j + z) =
      if ansBit6 P6 ws ((opensP17.getD k default).pd0 + j / (opensP17.getD k default).per)
        (j % (opensP17.getD k default).per * (opensP17.getD k default).h + z) then 1 else 0
theorem nodeFacts6_of_cells (Φ:Phases) (trOf:Stack→Trace) (σOf σlOf:Stack→Sig) (x:Hdr) (q:Stack)
    (hb:x.b=1) (Ti:TInst6) (L:Lvm.M3.Lay)
    (p:Column L.nuMain × Column L.nuRec) (N:ℕ) (ks:ℕ→K) (Yl Mx X:ℕ→ℕ→K)
    (hQ:Ti.Q=progQ6 Ti.lay) (hwf:Ti.Q.wf=true) (htw:Ti.Q.twinsOk=true) (hE3:NoE3 Ti.Q Ti.lay)
    (hok:Ti.Ok) (hrd:ReaddOk Ti.Q (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hg:TGoodE Ti L (pwOf Ti (hdrBytes x)) p)
    (hinj:GInj N) (hN:(ctxOf Ti.Q).cells .K≤N) (hNs:sbC + 2 ^ 16≤N)
    (hinj' : ∀ a b,a < 1024→b < 1024→FK.x ^ a=FK.x ^ b→a=b)
    (hpow:PowAuxIn Ti.lay) (hcst:QltCst Ti.lay) (hpub:PubCells Ti)
    (hA:KSAlias (memTi Ti L (pwOf Ti (hdrBytes x)) p).k X Yl)
    (hpb:PosBits6 (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hbits:SigBits sigI (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK,0⟩)).1.1 (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hbitsL:SigBitsC sigIl (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK,0⟩)).1.2.pa
      (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hProj:Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hout:Lvm.KG.OutRel 12 25 ks Yl)
    (hlink:Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hM : ∀ i < 3072,∀ l < 17,
      (Mx i l).toBitVec.toNat=lw (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (17 * i + l))
    (hdec:F6 Φ P17 (digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk)
      (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
      (accOf P17 (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
        (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))=true)
    (hvk:digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk=x.vk)
    (hcL:digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.cL=x.c')
    (htr:trOf q=physicalTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)))
    (hσ:σOf q=sigAt' (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.sg)
    (hσl:σlOf q=sigAtP (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigIl.sg) :
    NodeFacts6 Φ trOf σOf σlOf x q:=by
  set M:=memTi Ti L (pwOf Ti (hdrBytes x)) p with hMdef
  have hfl:M.k (pbC + 1)=1:=flag_cell hpub L x p hb
  have hks:=sigKS_of_alias hout hlink hA
  have hin:QIn6 physicalPlan opensP17 lay6 (wsOf M) M:=by
    refine ⟨hfl,fun j hj ↦ (laneK_wsOf M hj).symm,?_,?_⟩
    · rw [table_kept]
      exact fun _ hx ↦ qlt_of_cst hcst _ hx
    · intro k hk j hj z hz
      rw [posBits_same hk hj]
      exact hpb k hk j hj z hz
  exact ⟨Ti,L,pwOf Ti (hdrBytes x),p,wsOf M,N,3021,ks,Yl,Mx,X,hQ,hwf,htw,hE3,hok,hrd,hg,
    hin,wsOf_length M,hinj,hN,hNs,hinj',hfl,hks.1,hbits,hfl,hks.2,hbitsL,hProj,
    powRowsHold_of_tgoodE Ti L _ p hok hE3 hg hpow,by norm_num,hout,hlink,nBlk_P6,hM,
    md_of_alias hA,hdec,hvk,hcL,htr,hσ,hσl⟩
end Lvm6.Node.Dep
end
