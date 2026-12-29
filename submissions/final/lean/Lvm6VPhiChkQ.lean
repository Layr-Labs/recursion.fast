import Lvm6VPhiRows
import LvmWiringXF
import LvmE2VPhiTEqC

-- Lvm6VPhiChk.lean
section
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def sumL (l:List (FE2 × ℕ)) (f:ℕ→FE2):FE2:=(l.map fun p => p.1 * f p.2).sum
@[inline] def slotOf (k:ℕ):ℕ:=k / 4 % 2 ^ 20
structure SlotIx where
  off:Array ℕ
  pos:Array ℕ
def SlotIx.cands (ix:SlotIx) (k:ℕ):List ℕ :=
  let s:=slotOf k
  (List.range' (ix.off.getD s 0) (ix.off.getD (s + 1) 0 - ix.off.getD s 0)).map fun p => ix.pos.getD p 0
def findK (ka:Array (FE2 × ℕ)) (ix:SlotIx) (k:ℕ):Option ℕ :=
  (ix.cands k).find? fun i => decide (i < ka.size) && (ka.getD i (0,0)).2 == k
def cancelStep (ka:Array (FE2 × ℕ)) (ix:SlotIx) (st:Array FE2 × List (FE2 × ℕ)) (p:FE2 × ℕ) :
    Array FE2 × List (FE2 × ℕ) :=
  match findK ka ix p.2 with
  | some i => (st.1.modify i (· - p.1),st.2)
  | none => (st.1,p :: st.2)
def zstep (ka:Array (FE2 × ℕ)) (ix:SlotIx) (D:Array FE2) (i:ℕ):Array FE2 :=
  let d:=D.getD i 0
  if d == 0 then D else
    match findK ka ix (ka.getD i (0,0)).2 with
    | some j => if j == i then D else (D.modify j (· + d)).modify i (fun _ => 0)
    | none => D
def zpass (ka:Array (FE2 × ℕ)) (ix:SlotIx) (D:Array FE2):Array FE2 :=
  (List.range ka.size).foldl (zstep ka ix) D
def mkIx (ka:Array (FE2 × ℕ)):SlotIx:=Id.run do
  let n:=2 ^ 20
  let mut cnt:Array ℕ:=Array.replicate (n + 1) 0
  for p in ka do
    cnt:=cnt.modify (slotOf p.2 + 1) (· + 1)
  for s in [0:n] do
    cnt:=cnt.set! (s + 1) (cnt[s + 1]! + cnt[s]!)
  let mut fill:=cnt
  let mut pos:Array ℕ:=Array.replicate ka.size 0
  for i in [0:ka.size] do
    let s:=slotOf (ka[i]!).2
    pos:=pos.set! (fill[s]!) i
    fill:=fill.modify s (· + 1)
  return ⟨cnt,pos⟩
def cancelChk (ka:Array (FE2 × ℕ)) (ix:SlotIx) (pe:List (FE2 × ℕ)):Bool :=
  let st:=pe.foldl (cancelStep ka ix) (ka.map (·.1),[])
  let sa:=st.2.toArray
  (zpass ka ix st.1).all (· == 0) && (zpass sa (mkIx sa) (sa.map (·.1))).all (· == 0)
def tsum (ka:Array (FE2 × ℕ)) (D:Array FE2) (f:ℕ→FE2):FE2 :=
  ((List.range ka.size).map fun i => D.getD i 0 * f (ka.getD i (0,0)).2).sum
theorem findK_some {ka:Array (FE2 × ℕ)} {ix:SlotIx} {k i:ℕ} (h:findK ka ix k=some i) :
    i < ka.size∧(ka.getD i (0,0)).2=k:=by
  have:=List.find?_some h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at this
  exact this
theorem getD_modify' (D:Array FE2) (i j:ℕ) (g:FE2→FE2) (hi:i < D.size) :
    (D.modify i g).getD j 0=if j=i then g (D.getD i 0) else D.getD j 0:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_modify]
  by_cases h:j=i
  · subst h; simp [hi]
  · simp [Ne.symm h,h]
theorem sum_range_update (a:ℕ→FE2) (b:FE2) (i:ℕ) : ∀ n,i < n →
    ((List.range n).map fun j => if j=i then b else a j).sum=((List.range n).map a).sum + (b - a i)
  | 0,h => absurd h (Nat.not_lt_zero _)
  | n + 1,h => by
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append]
    by_cases hi:i < n
    · rw [sum_range_update a b i n hi]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_neg (show n≠i by omega)]
      ring
    · have hin:i=n:=by omega
      subst hin
      have e:((List.range i).map fun j => if j=i then b else a j)=(List.range i).map a :=
        List.map_congr_left fun j hj => if_neg (by have:=List.mem_range.1 hj; omega)
      rw [e]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,↓reduceIte]
      ring
theorem tsum_modify (ka:Array (FE2 × ℕ)) (D:Array FE2) (f:ℕ→FE2) (i:ℕ) (g:FE2→FE2)
    (hD:D.size=ka.size) (hi:i < ka.size) :
    tsum ka (D.modify i g) f=tsum ka D f + (g (D.getD i 0) - D.getD i 0) * f (ka.getD i (0,0)).2:=by
  unfold tsum
  have e:((List.range ka.size).map fun j => (D.modify i g).getD j 0 * f (ka.getD j (0,0)).2) =
      (List.range ka.size).map fun j => if j=i then g (D.getD i 0) * f (ka.getD i (0,0)).2
        else D.getD j 0 * f (ka.getD j (0,0)).2:=by
    refine List.map_congr_left fun j _ => ?_
    rw [getD_modify' D i j g (by omega)]
    by_cases h:j=i
    · subst h; simp
    · simp [h]
  rw [e,sum_range_update _ _ i _ hi]
  ring
theorem tsum_init (ka:Array (FE2 × ℕ)) (f:ℕ→FE2):tsum ka (ka.map (·.1)) f=sumL ka.toList f:=by
  unfold tsum sumL
  have h:=sum_getD ka.toList fun p => p.1 * f p.2
  simp only [Array.length_toList] at h
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj':j < ka.size:=List.mem_range.1 hj
  have e1:(ka.map (·.1)).getD j 0=ka[j].1:=by simp [Array.getD,hj']
  have e2:ka.getD j (0,0)=ka[j]:=by simp [Array.getD,hj']
  have e3:ka.toList.getD j default=ka[j]:=by simp [List.getD_eq_getElem?_getD,hj']
  rw [e1,e2,e3]
theorem tsum_zero (ka:Array (FE2 × ℕ)) (D:Array FE2) (f:ℕ→FE2) (hD:D.size=ka.size)
    (h:D.all (· == 0)=true):tsum ka D f=0:=by
  unfold tsum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨j,hj,rfl⟩:=List.mem_map.1 hx
  have hj':j < D.size:=by rw [hD]; exact List.mem_range.1 hj
  have hz:=(Array.all_eq_true.1 h) j hj'
  simp only [beq_iff_eq] at hz
  simp [Array.getD,hj',hz]
theorem cancel_inv (ka:Array (FE2 × ℕ)) (ix:SlotIx) (f:ℕ→FE2) : ∀ (ps:List (FE2 × ℕ))
    (st:Array FE2 × List (FE2 × ℕ)),st.1.size=ka.size →
    (ps.foldl (cancelStep ka ix) st).1.size=ka.size ∧
      tsum ka (ps.foldl (cancelStep ka ix) st).1 f - sumL (ps.foldl (cancelStep ka ix) st).2 f + sumL ps f =
        tsum ka st.1 f - sumL st.2 f
  | [],st,h => by simp [sumL,h]
  | p :: ps,st,h => by
    rw [List.foldl_cons]
    have hs:(cancelStep ka ix st p).1.size=ka.size:=by
      unfold cancelStep; split <;> simp [h]
    obtain ⟨h1,h2⟩:=cancel_inv ka ix f ps _ hs
    refine ⟨h1,?_⟩
    have hp:sumL (p :: ps) f=p.1 * f p.2 + sumL ps f:=by simp [sumL]
    rw [hp]
    have e:tsum ka (cancelStep ka ix st p).1 f - sumL (cancelStep ka ix st p).2 f =
        tsum ka st.1 f - sumL st.2 f - p.1 * f p.2:=by
      unfold cancelStep
      split
      · rename_i i hk
        obtain ⟨hi,hkey⟩:=findK_some hk
        simp only
        rw [tsum_modify ka st.1 f i _ h hi,hkey]
        ring
      · simp only [sumL,List.map_cons,List.sum_cons]
        ring
    calc _=(tsum ka (List.foldl (cancelStep ka ix) (cancelStep ka ix st p) ps).1 f -
          sumL (List.foldl (cancelStep ka ix) (cancelStep ka ix st p) ps).2 f + sumL ps f) + p.1 * f p.2:=by ring
      _=_:=by rw [h2,e]; ring
theorem zstep_inv (ka:Array (FE2 × ℕ)) (ix:SlotIx) (f:ℕ→FE2) (D:Array FE2) (i:ℕ)
    (h:D.size=ka.size):(zstep ka ix D i).size=ka.size∧tsum ka (zstep ka ix D i) f=tsum ka D f:=by
  unfold zstep
  simp only
  split
  · exact ⟨h,rfl⟩
  · rename_i hd
    split
    · rename_i j hk
      split
      · exact ⟨h,rfl⟩
      · rename_i hji
        have hne:j≠i:=by simpa using hji
        obtain ⟨hj,hkey⟩:=findK_some hk
        have hi:i < ka.size:=by
          by_contra hi
          apply hd
          simp [Array.getD,show ¬ i < D.size by omega]
        have hs1:(D.modify j (· + D.getD i 0)).size=ka.size:=by simp [h]
        refine ⟨by simp [h],?_⟩
        rw [tsum_modify ka _ f i _ hs1 hi,tsum_modify ka D f j _ h hj,getD_modify' D j i _ (by omega),
          if_neg (Ne.symm hne),hkey]
        ring
    · exact ⟨h,rfl⟩
theorem zpass_inv (ka:Array (FE2 × ℕ)) (ix:SlotIx) (f:ℕ→FE2) : ∀ (l:List ℕ) (D:Array FE2),
    D.size=ka.size→(l.foldl (zstep ka ix) D).size=ka.size∧tsum ka (l.foldl (zstep ka ix) D) f=tsum ka D f
  | [],D,h => ⟨h,rfl⟩
  | i :: l,D,h => by
    rw [List.foldl_cons]
    obtain ⟨hs,ht⟩:=zstep_inv ka ix f D i h
    obtain ⟨h1,h2⟩:=zpass_inv ka ix f l _ hs
    exact ⟨h1,h2.trans ht⟩
theorem zpass_tsum (ka:Array (FE2 × ℕ)) (ix:SlotIx) (f:ℕ→FE2) (D:Array FE2) (h:D.size=ka.size) :
    (zpass ka ix D).size=ka.size∧tsum ka (zpass ka ix D) f=tsum ka D f :=
  zpass_inv ka ix f (List.range ka.size) D h
theorem cancelChk_sound {ka:Array (FE2 × ℕ)} {ix:SlotIx} {pe:List (FE2 × ℕ)} (h:cancelChk ka ix pe=true)
    (f:ℕ→FE2):sumL pe f=sumL ka.toList f:=by
  simp only [cancelChk,Bool.and_eq_true] at h
  obtain ⟨hq,hs⟩:=h
  set st:=pe.foldl (cancelStep ka ix) (ka.map (·.1),[]) with hst
  obtain ⟨h1,h2⟩:=cancel_inv ka ix f pe (ka.map (·.1),[]) (by simp)
  rw [← hst] at h1 h2
  obtain ⟨hz1,hz2⟩:=zpass_tsum ka ix f st.1 h1
  have hT:tsum ka st.1 f=0:=hz2.symm.trans (tsum_zero ka _ f hz1 hq)
  set sa:=st.2.toArray with hsa
  obtain ⟨hs1,hs2⟩:=zpass_tsum sa (mkIx sa) f (sa.map (·.1)) (by simp)
  have hS:sumL st.2 f=0:=by
    have e:=tsum_init sa f
    rw [hsa,List.toList_toArray] at e
    rw [← e,← hs2]
    exact tsum_zero _ _ f hs1 hs
  rw [hT,hS,tsum_init] at h2
  simp only [sumL,List.map_nil,List.sum_nil,sub_zero,zero_sub] at h2
  have:sumL pe f=sumL ka.toList f:=by
    unfold sumL; linear_combination h2
  exact this
end Lvm6.V
end

-- Lvm6VPhiCons.lean
section
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def negQ (q:Q4):Q4:=(-q.1,q.2)
def diffZ (k:CTpl) (j:ℕ):List EntT→List (ℕ × Q4)→List Q4
  | e :: es,p :: ps =>
    (if freeAt j p.1 then [toQ e] else if toQ e == ctAt k p.1 j p.2 then [] else [toQ e,negQ (ctAt k p.1 j p.2)]) ++
      diffZ k j es ps
  | es,[] => es.map toQ
  | [],ps => (tAt k j ps).map negQ
def mkC (h:HCls) (tp:Array (List (ℕ × Q4))):CTpl :=
  ⟨h.xb,h.a,h.yb,h.bb,h.n,(if h.n≤1 then 0 else Nat.log2 (h.n - 1) + 1),sglCov (tPart tp 0),
    sglCov (tPart tp 1),sglCov (tPart tp 2)⟩
def clsAccB (k:CTpl):Bool :=
  k.okB && decide (k.xb + 2 ^ (k.a + k.L)≤2 ^ 20) && k.t0.ents.all bndQ && k.t1.ents.all bndQ && k.t2.ents.all bndQ
def accH (ρ:ℕ→List EntT) (N:ℕ):ℕ→List HCls→List (HCls × CTpl × Array (List (ℕ × Q4)))
  | _,[] => []
  | c,h :: hs =>
    if c≤h.g0∧h.g0 + h.n * h.len≤N then
      let tp:=tplOf ρ h
      let k:=mkC h tp
      if clsAccB k then (h,k,tp) :: accH ρ N (h.g0 + h.n * h.len) hs else accH ρ N c hs
    else accH ρ N c hs
def clsDiff (ρ:ℕ→List EntT) (c:HCls × CTpl × Array (List (ℕ × Q4))):List Q4 :=
  (List.range c.1.n).flatMap fun j => (List.range c.1.len).flatMap fun t =>
    diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t [])
def nrmB (q:Q4):Q4 :=
  if bndQ q then q else
    let i:=idxOf q.2.1 q.2.2.1 q.2.2.2
    (q.1,i % 4,i / 4 % 2 ^ 20,i / 4 / 2 ^ 20)
def restQ (ρ:ℕ→List EntT) (N:ℕ) (A:List (HCls × CTpl × Array (List (ℕ × Q4)))):List Q4 :=
  (gaps 0 (A.map (·.1)) N).flatMap (fun p => (List.range' p.1 p.2).flatMap fun g => (ρ g).map toQ) ++
    A.flatMap (clsDiff ρ)
def ptOfRowsG (ρ:ℕ→List EntT) (N:ℕ) (H:Array HCls):PT :=
  let A:=accH ρ N 0 H.toList
  ⟨(A.map (·.2.1)).toArray,sglCov [],#[],#[],#[],#[],rkOf ((restQ ρ N A).map nrmB)⟩
theorem qval_neg (g:ℕ→ℕ→ℕ→FE2) (q:Q4):qval g (negQ q) = -qval g q:=by
  simp [qval,negQ,neg_mul]
private theorem sum_neg_map {β:Type} (l:List β) (f:β→FE2):(l.map fun x => -f x).sum = -(l.map f).sum:=by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
theorem diffZ_sum (k:CTpl) (j:ℕ) (g:ℕ→ℕ→ℕ→FE2) :
    ∀ (es:List EntT) (ps:List (ℕ × Q4)),
      (es.map (qval g ∘ toQ)).sum=((tAt k j ps).map (qval g)).sum + ((diffZ k j es ps).map (qval g)).sum
  | [],[] => by simp [tAt,diffZ]
  | e :: es,[] => by simp [tAt,diffZ,Function.comp_def]
  | [],p :: ps => by
    simp only [diffZ,List.map_map,List.map_nil,List.sum_nil,Function.comp_def,qval_neg,sum_neg_map]
    ring
  | e :: es,p :: ps => by
    have ih:=diffZ_sum k j g es ps
    by_cases hf:freeAt j p.1=true
    · have e2:tAt k j (p :: ps)=tAt k j ps:=by simp [tAt,hf]
      simp only [diffZ,hf,if_true,List.map_append,List.sum_append,e2,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,Function.comp_apply] at ih ⊢
      rw [ih]; ring
    · have e2:tAt k j (p :: ps)=ctAt k p.1 j p.2 :: tAt k j ps:=by simp [tAt,hf]
      rw [e2]
      by_cases hm:toQ e=ctAt k p.1 j p.2
      · simp only [diffZ,hf,Bool.false_eq_true,if_false,hm,beq_self_eq_true,if_true,List.nil_append,
          List.map_cons,List.sum_cons,Function.comp_apply] at ih ⊢
        rw [ih]; ring
      · have hb:(toQ e == ctAt k p.1 j p.2)=false:=by simpa using hm
        simp only [diffZ,hf,Bool.false_eq_true,if_false,hb,List.cons_append,List.nil_append,List.map_cons,
          List.sum_cons,Function.comp_apply,qval_neg] at ih ⊢
        rw [ih]; ring
private theorem accH_segs (ρ:ℕ→List EntT) (N:ℕ) :
    ∀ (c:ℕ) (hs:List HCls),c≤N→segsOkB c ((accH ρ N c hs).map (·.1)) N=true
  | c,[],hc => by simp [accH,segsOkB,hc]
  | c,h :: hs,hc => by
    unfold accH
    split
    · rename_i hh
      simp only
      split
      · simp only [List.map_cons,segsOkB,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨hh.1,accH_segs ρ N _ hs hh.2⟩
      · exact accH_segs ρ N c hs hc
    · exact accH_segs ρ N c hs hc
private theorem accH_mem (ρ:ℕ→List EntT) (N:ℕ) :
    ∀ (c:ℕ) (hs:List HCls),∀ x∈accH ρ N c hs,
      x.2.2=tplOf ρ x.1∧x.2.1=mkC x.1 x.2.2∧clsAccB x.2.1=true
  | c,[],x,hx => by simp [accH] at hx
  | c,h :: hs,x,hx => by
    unfold accH at hx
    split at hx
    · simp only at hx
      split at hx
      · rename_i ha
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨rfl,rfl,ha⟩
        · exact accH_mem ρ N _ hs x hx
      · exact accH_mem ρ N c hs x hx
    · exact accH_mem ρ N c hs x hx
theorem tplOf_size (ρ:ℕ→List EntT) (h:HCls):(tplOf ρ h).size=h.len:=by simp [tplOf]
theorem acc_sum (ρ:ℕ→List EntT) (x:HCls × CTpl × Array (List (ℕ × Q4))) (hx1:x.2.2.size=x.1.len)
    (hx2:x.2.1=mkC x.1 x.2.2) (g:ℕ→ℕ→ℕ→FE2) :
    ((List.range' x.1.g0 (x.1.n * x.1.len)).map fun r => ((ρ r).map (qval g ∘ toQ)).sum).sum =
      (x.2.1.ents.map (qval g)).sum + ((clsDiff ρ x).map (qval g)).sum:=by
  obtain ⟨h,k,tp⟩:=x
  simp only at hx1 hx2 ⊢
  subst hx2
  rw [sum_seg]
  have e1:((List.range h.n).map fun j => ((List.range h.len).map fun t =>
      ((ρ (h.g0 + j * h.len + t)).map (qval g ∘ toQ)).sum).sum).sum =
      ((List.range h.n).map fun j => ((List.range h.len).map fun t =>
        ((tAt (mkC h tp) j (tp.getD t [])).map (qval g)).sum).sum).sum +
        ((clsDiff ρ (h,mkC h tp,tp)).map (qval g)).sum:=by
    simp only [clsDiff]
    rw [sum_map_flatMap,← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [sum_map_flatMap,← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun t _ => diffZ_sum _ j g _ _)
  rw [e1]
  congr 1
  simp only [tAt_sum,List.sum_map_add,ite_sum,← hx1]
  simp only [sum_tPart]
  rw [range_ite,ents_sum]
  simp only [mkC,sglCov_ents]
theorem nrmB_val (pt:List FE2) (q:Q4):qval (phW pt) (nrmB q)=qval (phW pt) q:=by
  unfold nrmB
  split
  · rfl
  · simp only [qval,phW]
    congr 2
    unfold idxOf
    have h20:(2:ℕ) ^ 20=1048576:=by norm_num
    rw [h20]
    omega
theorem nrmB_bnd (q:Q4):bndQ (nrmB q)=true:=by
  unfold nrmB
  split
  · assumption
  · simp only [bndQ,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by norm_num),Nat.mod_lt _ (by positivity)⟩
private theorem ptG_ents (ρ:ℕ→List EntT) (N:ℕ) (H:Array HCls) :
    (ptOfRowsG ρ N H).ents=((accH ρ N 0 H.toList).map (·.2.1)).flatMap CTpl.ents ++
      (restQ ρ N (accH ρ N 0 H.toList)).map nrmB:=by
  simp [ptOfRowsG,PT.ents,PT.kents,sglCov_ents,rkOf_ents]
theorem ptOfRowsG_eval (ρ:ℕ→List EntT) (N:ℕ) (H:Array HCls) (pt:List FE2) :
    (ptOfRowsG ρ N H).eval pt=(((List.range N).flatMap ρ).map (qval (phW pt) ∘ toQ)).sum:=by
  set A:=accH ρ N 0 H.toList with hA
  have hmem:=accH_mem ρ N 0 H.toList
  rw [← hA] at hmem
  have hok:(ptOfRowsG ρ N H).okB=true:=by
    simp only [PT.okB,ptOfRowsG,Bool.and_eq_true,List.all_eq_true,List.toList_toArray,List.mem_map]
    refine ⟨fun k ⟨x,hx,hk⟩ => ?_,by simp [PT.kok]⟩
    rw [← hA] at hx
    have:=(hmem x hx).2.2
    simp only [clsAccB,Bool.and_eq_true] at this
    exact hk ▸ this.1.1.1.1
  have hb:(ptOfRowsG ρ N H).ents.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20))=true:=by
    rw [ptG_ents,← hA,List.all_append,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
    refine ⟨fun q hq => ?_,fun q hq => ?_⟩
    · simp only [List.mem_flatMap,List.mem_map] at hq
      obtain ⟨k,⟨x,hx,rfl⟩,hq⟩:=hq
      have hc:=(hmem x hx).2.2
      simp only [clsAccB,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
      exact ctpl_bnd _ hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2 q hq
    · obtain ⟨q',_,rfl⟩:=List.mem_map.1 hq
      exact nrmB_bnd q'
  rw [eval_ents _ hok hb,List.map_map]
  show ((ptOfRowsG ρ N H).ents.map (qval (phW pt))).sum=_
  rw [ptG_ents,← hA,List.map_append,List.sum_append,List.map_map]
  have hn:((restQ ρ N A).map (qval (phW pt) ∘ nrmB)).sum=((restQ ρ N A).map (qval (phW pt))).sum :=
    congrArg List.sum (List.map_congr_left fun q _ => nrmB_val pt q)
  rw [hn]
  have hseg:=sum_segs (fun r => ((ρ r).map (qval (phW pt) ∘ toQ)).sum) 0 (A.map (·.1)) N
    (accH_segs ρ N 0 H.toList (Nat.zero_le N))
  rw [Nat.sub_zero,← List.range_eq_range'] at hseg
  have hc : ∀ x∈A,((List.range' x.1.g0 (x.1.n * x.1.len)).map fun r => ((ρ r).map (qval (phW pt) ∘ toQ)).sum).sum =
      (x.2.1.ents.map (qval (phW pt))).sum + ((clsDiff ρ x).map (qval (phW pt))).sum:=by
    intro x hx
    obtain ⟨h1,h2,_⟩:=hmem x hx
    exact acc_sum ρ x (by rw [h1,tplOf_size]) (h2) _
  rw [sum_map_flatMap (List.range N) ρ,hseg,List.map_map]
  rw [show (List.map ((fun h => ((List.range' h.g0 (h.n * h.len)).map fun r =>
      ((ρ r).map (qval (phW pt) ∘ toQ)).sum).sum) ∘ fun x => x.1) A) =
      A.map fun x => (x.2.1.ents.map (qval (phW pt))).sum + ((clsDiff ρ x).map (qval (phW pt))).sum from
    List.map_congr_left hc]
  rw [List.sum_map_add,restQ,List.map_append,List.sum_append]
  simp only [sum_map_flatMap,List.map_map,Function.comp_def]
  ring
end Lvm6.V
end

-- Lvm6VPhiConsA.lean
section
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
@[inline] def pushL {α β:Type} (f:α→β) (a:Array β) (l:List α):Array β:=l.foldl (fun a x => a.push (f x)) a
theorem pushL_toList {α β:Type} (f:α→β) : ∀ (l:List α) (a:Array β),(pushL f a l).toList=a.toList ++ l.map f
  | [],a => by simp [pushL]
  | x :: l,a => by
    have ih:=pushL_toList f l (a.push (f x))
    simp only [pushL,List.foldl_cons] at ih ⊢
    rw [ih,Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append]
theorem foldl_app {α β:Type} (G:Array β→α→Array β) (F:α→List β)
    (hG : ∀ a x,(G a x).toList=a.toList ++ F x) :
    ∀ (l:List α) (a:Array β),(l.foldl G a).toList=a.toList ++ l.flatMap F
  | [],a => by simp
  | x :: l,a => by
    rw [List.foldl_cons,foldl_app G F hG l,hG,List.flatMap_cons,List.append_assoc]
def toSgl (q:Q4):Q4:=q
def restA (ρ:ℕ→List EntT) (N:ℕ) (A:List (HCls × CTpl × Array (List (ℕ × Q4)))):Array Q4 :=
  let a0:=(gaps 0 (A.map (·.1)) N).foldl (fun a p =>
    (List.range' p.1 p.2).foldl (fun a g => pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)) a) #[]
  A.foldl (fun a c => (List.range c.1.n).foldl (fun a j => (List.range c.1.len).foldl (fun a t =>
    pushL (fun q => toSgl (nrmB q)) a (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a) a) a0
theorem restA_eq (ρ:ℕ→List EntT) (N:ℕ) (A:List (HCls × CTpl × Array (List (ℕ × Q4)))) :
    (restA ρ N A).toList=((restQ ρ N A).map nrmB).map toSgl:=by
  have hrow : ∀ (a:Array Q4) (g:ℕ),(pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)).toList =
      a.toList ++ (((ρ g).map toQ).map nrmB).map toSgl:=by
    intro a g; rw [pushL_toList]; simp [List.map_map,Function.comp_def]
  have hgap : ∀ (a:Array Q4) (p:ℕ × ℕ),((List.range' p.1 p.2).foldl
      (fun a g => pushL (fun e => toSgl (nrmB (toQ e))) a (ρ g)) a).toList =
      a.toList ++ (((List.range' p.1 p.2).flatMap fun g => (ρ g).map toQ).map nrmB).map toSgl:=by
    intro a p
    rw [foldl_app _ (fun g => (((ρ g).map toQ).map nrmB).map toSgl) hrow]
    simp [List.map_flatMap]
  have hd : ∀ (c:HCls × CTpl × Array (List (ℕ × Q4))) (j:ℕ) (a:Array Q4),((List.range c.1.len).foldl
      (fun a t => pushL (fun q => toSgl (nrmB q)) a (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a).toList =
      a.toList ++ (((List.range c.1.len).flatMap fun t => diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t [])).map
        nrmB).map toSgl:=by
    intro c j a
    rw [foldl_app _ (fun t => ((diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t [])).map nrmB).map toSgl)
      (fun a t => by rw [pushL_toList]; simp [List.map_map,Function.comp_def])]
    simp [List.map_flatMap]
  have hc : ∀ (a:Array Q4) (c:HCls × CTpl × Array (List (ℕ × Q4))),((List.range c.1.n).foldl (fun a j =>
      (List.range c.1.len).foldl (fun a t => pushL (fun q => toSgl (nrmB q)) a
        (diffZ c.2.1 j (ρ (c.1.g0 + j * c.1.len + t)) (c.2.2.getD t []))) a) a).toList =
      a.toList ++ ((clsDiff ρ c).map nrmB).map toSgl:=by
    intro a c
    rw [foldl_app _ _ (fun a j => hd c j a)]
    simp [clsDiff,List.map_flatMap]
  unfold restA
  simp only
  rw [foldl_app _ (fun c => ((clsDiff ρ c).map nrmB).map toSgl) hc,
    foldl_app _ (fun p => (((List.range' p.1 p.2).flatMap fun g => (ρ g).map toQ).map nrmB).map toSgl) hgap]
  simp [restQ,List.map_flatMap]
def ptOfRowsA (ρ:ℕ→List EntT) (N:ℕ) (H:Array HCls):PT :=
  let A:=accH ρ N 0 H.toList
  ⟨(A.map (·.2.1)).toArray,sglCov [],#[],#[],#[],#[],rkOf (restA ρ N A).toList⟩
theorem ptOfRowsA_eq (ρ:ℕ→List EntT) (N:ℕ) (H:Array HCls):ptOfRowsA ρ N H=ptOfRowsG ρ N H:=by
  have h:(restA ρ N (accH ρ N 0 H.toList)).toList=(restQ ρ N (accH ρ N 0 H.toList)).map nrmB:=by
    rw [restA_eq]; simp [toSgl]
  simp only [ptOfRowsA,ptOfRowsG,h]
end Lvm6.V
end

-- Lvm6VPhiRowsQ.lean
section
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def rowIs (Q:Program) (lay:Lay):List (TSrc × ℕ) :=
  (rowsOf Q lay).flatMap fun s => (List.range (2 ^ srcL Q lay s)).map (s,·)
def rowE (Q:Program) (lay:Lay) (r:TSrc × ℕ):List EntT :=
  ((rawX Q lay r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)
def rawXF (G:K.FLF):TSrc→ℕ→List Ent
  | .row b t,jf => G.rowEntsX b t jf
  | .aux k r,j => G.srcEnts (.aux k r) j
theorem rawXF_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (s:TSrc) (jf:ℕ) :
    rawXF (K.FLF.ofLay Q lay) s jf=rawX Q lay s jf:=by
  cases s with
  | row b t => simp only [rawXF,rawX]; rw [flf_rowEntsX,fl_rowEntsX Q lay hlay]
  | aux k r =>
    simp only [rawXF,rawX]
    rw [K.flf_srcEnts,rowEnts_eq Q lay hlay]
    rfl
def rowsRes (Q:Program) (lay:Lay) (H:Hints):PT × Bool :=
  let G:=K.FLF.ofLay Q lay
  let R:=(rowIs Q lay).toArray
  rowsResG (fun g => (R[g]?.map fun r => ((rawXF G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)).getD [])
    R.size H
def rowsChk (Q:Program) (lay:Lay) (H:Hints):Bool:=(rowsRes Q lay H).2
def ptOfRows (Q:Program) (lay:Lay) (H:Hints):PT:=(rowsRes Q lay H).1
theorem rows_getElem? {β:Type} (l:List β) (f:β→List EntT) (F:List EntT→FE2)
    (g:β→List EntT) (hfg : ∀ b,f b=g b) :
    ((List.range l.length).map fun i => F ((l.toArray[i]?.map f).getD [])).sum=(l.map fun b => F (g b)).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,List.map_cons,
      List.sum_cons,← ih]
    simp [hfg,Function.comp_def]
theorem entsR_eq (Q:Program) (lay:Lay):(rowIs Q lay).flatMap (rowE Q lay)=Lvm6.Ty.entsR Q lay:=by
  simp only [rowIs,rowE,Lvm6.Ty.entsR,List.flatMap_assoc,List.flatMap_map]
theorem sum_entsE_rows (Q:Program) (lay:Lay) (hinl:lay.inl=[]) (pt:List FE2) :
    Lvm6.Ty.PhiQFE Q lay pt=((rowIs Q lay).map fun r => ((rowE Q lay r).map (qval (phW pt) ∘ toQ)).sum).sum:=by
  have hφ : ∀ e:EntT,e.c * eqWT pt (Lvm6.Ty.EntT.idxE e)=(qval (phW pt) ∘ toQ) e:=by
    intro e; rw [eqWT_eq]; rfl
  rw [Lvm6.Ty.PhiQFE,foldr_add_eq,List.map_congr_left fun e _ => hφ e,Lvm6.Ty.entsE,hinl,
    Lvm6.Inl.inlineEnts_nil,← entsR_eq,sum_map_flatMap]
theorem ptOfRows_ok {Q:Program} {lay:Lay} {H:Hints} (hlay:lay.Ok Q) (hinl:lay.inl=[])
    (h:rowsChk Q lay H=true) :
    PhiOk (ptOfRows Q lay H).eval Q lay:=by
  intro pt
  rw [ptOfRows,rowsRes,rowsResG_eval h,sum_entsE_rows Q lay hinl,sum_map_flatMap,List.size_toArray]
  exact rows_getElem? (rowIs Q lay) _ (fun l => (l.map (qval (phW pt) ∘ toQ)).sum) (rowE Q lay)
    (fun r => by simp only [rowE,rawXF_eq Q lay hlay])
end Lvm6.V
end

-- Lvm6VPhiChkQ.lean
section
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def rowsK (Q:Program) (lay:Lay):Array (FE2 × ℕ) :=
  let G:=K.FLF.ofLay Q lay
  (rowIs Q lay).foldl (fun a r => pushL keyE a (((rawXF G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)))
    (Array.mkEmpty 1700000)
theorem rowsK_toList (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    (rowsK Q lay).toList=((rowIs Q lay).flatMap (rowE Q lay)).map keyE:=by
  unfold rowsK
  rw [foldl_app _ (fun r => (rowE Q lay r).map keyE) (fun a r => by rw [pushL_toList,rowE,rawXF_eq Q lay hlay])]
  simp [List.map_flatMap]
def unkeyE (p:FE2 × ℕ):EntT:=⟨p.2 % 4,p.2 / 4 % 2 ^ 20,p.2 / 4 / 2 ^ 20,p.1⟩
theorem unkeyE_keyE {e:EntT} (ho:e.o < 4) (hx:e.x < 2 ^ 20):unkeyE (keyE e)=e:=by
  obtain ⟨o,x,y,c⟩:=e
  simp only at ho hx
  have h1:(o + 4 * (x + 2 ^ 20 * y)) % 4=o:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
  have h2:(o + 4 * (x + 2 ^ 20 * y)) / 4=x + 2 ^ 20 * y:=by
    rw [Nat.add_mul_div_left _ _ (by norm_num),Nat.div_eq_of_lt ho,zero_add]
  have h3:(x + 2 ^ 20 * y) % 2 ^ 20=x:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  have h4:(x + 2 ^ 20 * y) / 2 ^ 20=y:=by
    rw [Nat.add_mul_div_left _ _ (by norm_num),Nat.div_eq_of_lt hx,zero_add]
  simp only [unkeyE,keyE,Lvm6.Ty.EntT.idxE,xVars,h1,h2,h3,h4]
theorem keyE_unkeyE (p:FE2 × ℕ):keyE (unkeyE p)=p:=by
  obtain ⟨c,k⟩:=p
  simp only [keyE,unkeyE,Lvm6.Ty.EntT.idxE,xVars]
  congr 1
  have h1:=Nat.mod_add_div (k / 4) (2 ^ 20)
  have h2:=Nat.mod_add_div k 4
  omega
@[inline] def stepKI (D:Array (Option Lvm6.Inl.LinF)) (S:Array Bool) (a:Array (FE2 × ℕ)) (k:FE2 × ℕ) :
    Array (FE2 × ℕ) :=
  let e:=unkeyE k
  if S.getD e.x false then a
  else match D.getD e.y none with
    | none => a.push k
    | some f => pushL (fun q:ℕ × FK => keyE ⟨e.o,e.x,q.1,k.1 * FE2.ofK q.2⟩) a f
theorem stepKI_toList (D:Array (Option Lvm6.Inl.LinF)) (S:Array Bool) (a:Array (FE2 × ℕ))
    (k:FE2 × ℕ):(stepKI D S a k).toList =
      a.toList ++ (Lvm6.Inl.substEnts (Lvm6.Inl.dOf D) (fun x => S.getD x false) [unkeyE k]).map keyE:=by
  unfold stepKI Lvm6.Inl.substEnts
  dsimp only
  by_cases hs:S.getD (unkeyE k).x false=true
  · simp only [hs,↓reduceIte,List.filter_cons,Bool.not_true,Bool.false_eq_true,List.filter_nil,
      List.flatMap_nil,List.map_nil,List.append_nil]
  · have hs':S.getD (unkeyE k).x false=false:=by simpa using hs
    simp only [hs',Bool.false_eq_true,↓reduceIte,List.filter_cons,Bool.not_false,List.filter_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    unfold Lvm6.Inl.substE Lvm6.Inl.dOf
    cases hd:D.getD (unkeyE k).y none with
    | none => simp only [Array.toList_push,List.map_cons,List.map_nil,keyE_unkeyE]
    | some f => simp only [pushL_toList,List.map_map]; rfl
def inlKO (lay:Lay) (ka:Array (FE2 × ℕ)):Option (Array (FE2 × ℕ)) :=
  match lay.inl with
  | [] => some ka
  | inl =>
    match Lvm6.Inl.planR (fun S => Lvm6.Inl.rowsArrF unkeyE S ka) (ysrcL lay.yregs) inl with
    | none => none
    | some (D,S) =>
      let wx:=Lvm6.Inl.wslotArr (inl.foldl (fun m it => max m (it.2.1 + 1)) 0) inl
      if ka.all fun k => let e:=unkeyE k; e.o != 3 || (let s:=wx.getD e.y 0; s == 0 || s == e.x + 1) then
        some (ka.foldl (stepKI D S) (Array.mkEmpty ka.size))
      else none
theorem inlKO_spec {lay:Lay} {ka kb:Array (FE2 × ℕ)} (h:inlKO lay ka=some kb) :
    kb.toList=(Lvm6.Inl.inlineEnts (ka.toList.map unkeyE) (ysrcL lay.yregs) lay.inl).map keyE:=by
  unfold inlKO at h
  split at h
  · rename_i hn
    cases h
    rw [hn,Lvm6.Inl.inlineEnts_nil,List.map_map]
    exact ((List.map_congr_left fun p _ => keyE_unkeyE p).trans (List.map_id _)).symm
  · rename_i inl hn
    rw [Lvm6.Inl.planR_rowsArrF] at h
    split at h
    · cases h
    · rename_i D S hp
      simp only at h
      split at h
      · cases h
        have hfold : ∀ (l:List (FE2 × ℕ)) (a:Array (FE2 × ℕ)),(l.foldl (stepKI D S) a).toList =
            a.toList ++ (Lvm6.Inl.substEnts (Lvm6.Inl.dOf D) (fun x => S.getD x false) (l.map unkeyE)).map keyE :=
          by
          intro l
          induction l with
          | nil => intro a; simp [Lvm6.Inl.substEnts]
          | cons k l ih =>
            intro a
            rw [List.foldl_cons,ih,stepKI_toList,List.append_assoc,← List.map_append]
            congr 2
            simp [Lvm6.Inl.substEnts,List.filter_cons]
            split <;> simp
        rw [← Array.foldl_toList,hfold,Lvm6.Inl.inlineEnts,hp]
        simp
      · cases h
theorem rowsK_unkey (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    (rowsK Q lay).toList.map unkeyE=Lvm6.Ty.entsR Q lay:=by
  rw [rowsK_toList Q lay hlay,entsR_eq,List.map_map]
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  have hf:=Lvm6.Ty.entsE0_fit Q lay hlay e (Lvm6.Ty.mem_entsR he)
  exact unkeyE_keyE hf.1 hf.2.1
theorem inlKO_rowsK (Q:Program) (lay:Lay) (hlay:lay.Ok Q) {kb:Array (FE2 × ℕ)}
    (h:inlKO lay (rowsK Q lay)=some kb):kb.toList=(Lvm6.Ty.entsE Q lay).map keyE:=by
  rw [inlKO_spec h,rowsK_unkey Q lay hlay]
  rfl
theorem inlKO_plan {lay:Lay} {ka kb:Array (FE2 × ℕ)} (hne:lay.inl≠[]) (h:inlKO lay ka=some kb) :
    (Lvm6.Inl.plan (ka.toList.map unkeyE) (ysrcL lay.yregs) lay.inl).isSome=true:=by
  unfold inlKO at h
  split at h
  · rename_i hn
    exact absurd hn hne
  · rw [Lvm6.Inl.planR_rowsArrF] at h
    split at h
    · cases h
    · rename_i D S hp
      rw [hp]; rfl
theorem inlKO_dup {lay:Lay} {ka:Array (FE2 × ℕ)} {it:Lvm6.Inl.InlIt} (h:lay.inl=[it,it]) :
    inlKO lay ka=none:=by
  unfold inlKO
  simp only [h,Lvm6.Inl.planR_rowsArrF,Lvm6.Inl.plan_dup]
def phiBody (ka:Array (FE2 × ℕ)) (P:PT):Bool :=
  let pe:=P.ents
  P.okB && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) && cancelChk ka (mkIx ka) (pe.map toIdx)
def phiChk (Q:Program) (lay:Lay) (P:PT):Bool :=
  match inlKO lay (rowsK Q lay) with
  | none => false
  | some ka => phiBody ka P
theorem phiChk_ok {Q:Program} {lay:Lay} {P:PT} (hlay:lay.Ok Q) (h:phiChk Q lay P=true) :
    PhiOk P.eval Q lay:=by
  intro pt
  unfold phiChk at h
  split at h
  · cases h
  · rename_i ka hka
    simp only [phiBody,Bool.and_eq_true] at h
    obtain ⟨⟨hok,hb⟩,hc⟩:=h
    rw [eval_ents P hok hb pt]
    have hs:=cancelChk_sound hc (eqAtF pt)
    unfold sumL at hs
    rw [hs,inlKO_rowsK Q lay hlay hka,Lvm6.Ty.PhiQFE,foldr_add_eq,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply,keyE,eqWT_eq]
theorem phiChk_dup {Q:Program} {lay:Lay} {P:PT} {it:Lvm6.Inl.InlIt} (h:lay.inl=[it,it]) :
    phiChk Q lay P=false:=by
  unfold phiChk
  rw [inlKO_dup h]
theorem phiChk_plan {Q:Program} {lay:Lay} {P:PT} (hlay:lay.Ok Q) (hne:lay.inl≠[])
    (h:phiChk Q lay P=true) :
    (Lvm6.Inl.plan (Lvm6.Ty.entsR Q lay) (ysrcL lay.yregs) lay.inl).isSome=true:=by
  unfold phiChk at h
  split at h
  · cases h
  · rename_i ka hka
    have hp:=inlKO_plan hne hka
    rwa [rowsK_unkey Q lay hlay] at hp
theorem phiChk_item_defW {Q:Program} {lay:Lay} {P:PT} (hlay:lay.Ok Q) (h:phiChk Q lay P=true)
    {it:Lvm6.Inl.InlIt} (hit:it∈lay.inl) :
    Lvm6.Inl.defW (Lvm6.Ty.entsR Q lay) (ysrcL lay.yregs) lay.inl it.2.1=true:=by
  have hp:=phiChk_plan hlay (List.ne_nil_of_mem hit) h
  obtain ⟨⟨Da,Sa⟩,hDa⟩:=Option.isSome_iff_exists.mp hp
  exact Lvm6.Inl.plan_item_defW hDa hit
end Lvm6.V
end
