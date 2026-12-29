import FourCheckpointMessage
import FourCheckpointSponge
import SixCheckpointClaims

-- FourCheckpointState.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four.Fast
open Lvm Lvm.E2V Lvm6.V Lvm6.VBMulti Lvm6.Subfield32.Fast Finset
structure LowRow where
  same:FE2
  storedEdge:FE2
  next:FE2
  nextEdge:FE2
  carry:FE2
def lowRow (p u:ℕ→FE2):LowRow :=
  let same:=fun z => m2B (p z) (u z)
  let shifted:=fun z => m2B (p z) (u (z+1))
  let top:=sumRangeFE2 64 fun i => same (192+i)
  let bottom:=sumRangeFE2 192 shifted
  ⟨sumRangeFE2 192 same + top,top,bottom + sumRangeFE2 63 (fun i => shifted (192+i)),
    bottom,m2B (p 255) (u 0)⟩
private theorem low_same (p u:ℕ→FE2) :
    (lowRow p u).same = ∑ z∈range 256,p z * u z:=by
  rw [show 256=192+64 from rfl,sum_range_add]
  simp only [lowRow,sumRangeFE2_eq,m2B_mul]
private theorem low_next (p u:ℕ→FE2) :
    (lowRow p u).next = ∑ z∈range 255,p z * u (z+1):=by
  rw [show 255=192+63 from rfl,sum_range_add]
  simp only [lowRow,sumRangeFE2_eq,m2B_mul]
def storedChunk (low:LowRow) (t:ℕ):FE2 :=
  if t%16 < 11 then 0 else if t%16=11 then low.storedEdge else low.same
def shiftedChunk (low:LowRow) (t:ℕ) (v vNext:FE2):FE2 :=
  if t%16 < 11 then m2B low.next v + m2B low.carry vNext
  else if t%16=11 then m2B low.nextEdge v else 0
theorem storedChunk_eq (p u:ℕ→FE2) (t:ℕ) :
    storedChunk (lowRow p u) t = ∑ z∈range 256,
      if 3008≤256*(t%16)+z then p z * u z else 0:=by
  unfold storedChunk
  split_ifs with h e
  · exact (sum_eq_zero fun z hz => if_neg (by have:=mem_range.mp hz; omega)).symm
  · rw [show 256=192+64 from rfl,sum_range_add]
    rw [sum_eq_zero (s:=range 192) (fun z hz => if_neg (by have:=mem_range.mp hz; omega)),zero_add]
    simp only [lowRow,sumRangeFE2_eq,m2B_mul]
    exact sum_congr rfl fun z _ => (if_pos (by omega)).symm
  · rw [low_same]
    exact sum_congr rfl fun z _ => (if_pos (by omega)).symm
theorem shiftedChunk_eq (p u:ℕ→FE2) (t:ℕ) (v vNext:FE2) :
    shiftedChunk (lowRow p u) t v vNext = ∑ z∈range 256,
      if 256*(t%16)+z < 3008 then p z * u ((z+1)%256) * (if z=255 then vNext else v) else 0:=by
  unfold shiftedChunk
  split_ifs with h e
  · rw [show 256=255+1 from rfl,sum_range_succ,low_next]
    simp only [m2B_mul,lowRow,sum_mul]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro z hz
      have hz':=mem_range.mp hz
      rw [if_pos (by omega),if_neg (by omega),Nat.mod_eq_of_lt (by omega)]
    · rw [if_pos (by omega)]
      simp
  · rw [show 256=192+64 from rfl,sum_range_add]
    rw [sum_eq_zero (s:=range 64) (fun z _ => if_neg (by omega)),add_zero]
    simp only [m2B_mul,lowRow,sumRangeFE2_eq,sum_mul]
    apply sum_congr rfl
    intro z hz
    have hz':=mem_range.mp hz
    rw [if_pos (by omega),if_neg (by omega),Nat.mod_eq_of_lt (by omega)]
  · exact (sum_eq_zero fun z _ => if_neg (by omega)).symm
structure StateRows where
  checkpoint:Array FE2
  output:Array FE2
  shifted:Array FE2
def stateRows (p u h:ℕ→FE2) (s:Array FE2):StateRows :=
  let low:=lowRow p u
  let build:=fun (f:ℕ→ℕ→FE2) => Array.ofFn (n:=8) fun (c:Fin 8) =>
    sumRangeFE2 32 fun t => m2B (h t) (f t (32*c.val+t))
  ⟨build (fun _ i => m2B low.same (s.getD i 0)),
    build (fun t i => m2B (storedChunk low t) (s.getD i 0)),
    build (fun t i => shiftedChunk low t (s.getD i 0) (s.getD (i+1) 0))⟩
def highRowParts (low:LowRow) (h:ℕ→FE2) (s:Array FE2) (c:ℕ):FE2 × FE2 × FE2 :=
  let sectionSum:=fun (keep:ℕ→Bool) (shift:ℕ) =>
    sumRangeFE2 32 fun t => if keep t then m2B (h t) (s.getD (32*c+t+shift) 0) else 0
  let before:=sectionSum (fun t => decide (t%16<11)) 0
  let edge:=sectionSum (fun t => decide (t%16=11)) 0
  let after:=sectionSum (fun t => decide (11<t%16)) 0
  let carry:=sectionSum (fun t => decide (t%16<11)) 1
  (m2B low.same ((before+edge)+after),m2B low.storedEdge edge + m2B low.same after,
    (m2B low.next before + m2B low.carry carry) + m2B low.nextEdge edge)
theorem highRowParts_eq (low:LowRow) (h:ℕ→FE2) (s:Array FE2) (c:ℕ) :
    highRowParts low h s c =
      (sumRangeFE2 32 (fun t => m2B (h t) (m2B low.same (s.getD (32*c+t) 0))),
       sumRangeFE2 32 (fun t => m2B (h t) (m2B (storedChunk low t) (s.getD (32*c+t) 0))),
       sumRangeFE2 32 (fun t => m2B (h t) (shiftedChunk low t (s.getD (32*c+t) 0)
          (s.getD (32*c+t+1) 0)))):=by
  simp only [highRowParts,sumRangeFE2_eq,m2B_mul,decide_eq_true_eq,Nat.add_zero,
    mul_add,mul_sum,← sum_add_distrib,Prod.mk.injEq]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;> intro t _
  all_goals
    by_cases hlt:t%16 < 11
    · have hne:t%16≠11:=by omega
      have hng : ¬11 < t%16:=by omega
      simp only [storedChunk,shiftedChunk,hlt,hne,hng,ite_true,ite_false,m2B_mul]; ring
    · by_cases he:t%16=11
      · have hng : ¬11<t%16:=by omega
        simp only [storedChunk,shiftedChunk,hlt,he,hng,lt_self_iff_false,ite_false,ite_true,m2B_mul]; ring
      · have hgt:11<t%16:=by omega
        simp only [storedChunk,shiftedChunk,hlt,he,hgt,ite_true,ite_false,m2B_mul]; ring
def lowBlocks (p u P U:ℕ→FE2):LowRow :=
  let same:=sumRangeFE2 64 fun i => m2B (p i) (u i)
  let next:=sumRangeFE2 63 fun i => m2B (p i) (u (i+1))
  let carry:=m2B (p 63) (u 0)
  let both:=fun k => m2B (P k) (U k)
  let endSame:=m2B same (both 3)
  let bottom:=sumRangeFE2 3 fun k => m2B next (both k) + m2B carry (m2B (P k) (U (k+1)))
  ⟨m2B same (sumRangeFE2 3 both) + endSame,endSame,
    bottom + m2B next (both 3),bottom,m2B carry (m2B (P 3) (U 0))⟩
private theorem congrArg5Low (a b c d e A B C D E:FE2)
    (h₁:a=A) (h₂:b=B) (h₃:c=C) (h₄:d=D) (h₅:e=E) :
    LowRow.mk a b c d e=LowRow.mk A B C D E:=by
  subst_vars
  rfl
set_option maxHeartbeats 900000 in
private theorem lowBlocks_eq (p u P U a b:ℕ→FE2)
    (pa : ∀ i<256,a i=p (i%64)*P (i/64))
    (ub : ∀ i<256,b i=u (i%64)*U (i/64)) :
    lowBlocks p u P U=lowRow a b:=by
  let S:=fun k => ∑ i∈range 64,a (64*k+i)*b (64*k+i)
  let T:=fun k => ∑ i∈range 63,a (64*k+i)*b (64*k+i+1)
  have same (k:ℕ) (hk:k<4) :
      (∑ i∈range 64,p i*u i) * (P k*U k)=S k:=by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h:=mem_range.mp hi
    rw [pa _ (by omega),ub _ (by omega),show (64*k+i)%64=i by omega,
      show (64*k+i)/64=k by omega]
    ring
  have next (k:ℕ) (hk:k<4) :
      (∑ i∈range 63,p i*u (i+1)) * (P k*U k)=T k:=by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h:=mem_range.mp hi
    rw [pa _ (by omega),ub _ (by omega),show (64*k+i)%64=i by omega,
      show (64*k+i)/64=k by omega,show (64*k+i+1)%64=i+1 by omega,
      show (64*k+i+1)/64=k by omega]
    ring
  have bottom:(∑ k∈range 3,((∑ i∈range 63,p i*u (i+1)) * (P k*U k) +
      (p 63*u 0)*(P k*U (k+1)))) = ∑ i∈range 192,a i*b (i+1):=by
    rw [show 192=3*64 by rfl,sum_range_mulK]
    refine sum_congr rfl fun k hk => ?_
    have hh:=mem_range.mp hk
    rw [next k (by omega)]
    conv_rhs => rw [show 64=63+1 by rfl,sum_range_succ]
    apply congrArg (T k + ·)
    rw [pa _ (by omega),ub _ (by omega),show (64*k+63)%64=63 by omega,
      show (64*k+63)/64=k by omega,show (64*k+63+1)%64=0 by omega,
      show (64*k+63+1)/64=k+1 by omega]
    ring
  have botSame:(∑ i∈range 64,p i*u i)*(∑ k∈range 3,P k*U k) =
      ∑ i∈range 192,a i*b i:=by
    rw [mul_sum,show 192=3*64 by rfl,sum_range_mulK]
    exact sum_congr rfl fun k hk => same k (by have:=mem_range.mp hk; omega)
  have botNext:=bottom
  have thirdSame:=same 3 (by decide)
  have thirdNext:=next 3 (by decide)
  dsimp only [S,T] at thirdSame thirdNext
  have carried:(p 63*u 0)*(P 3*U 0)=a 255 * b 0:=by
    rw [pa 255 (by decide),ub 0 (by decide)]
    change (p 63*u 0)*(P 3*U 0)=(p 63*P 3)*(u 0*U 0)
    ring
  simp only [lowBlocks,lowRow,sumRangeFE2_eq,m2B_mul]
  exact congrArg5Low _ _ _ _ _ _ _ _ _ _
    (congrArg₂ (·+·) botSame thirdSame) thirdSame (congrArg₂ (·+·) botNext thirdNext)
    botNext carried
def stateWithLow (low:LowRow) (h:ℕ→FE2) (s:Array FE2):StateRows :=
  let rows:=Array.ofFn (n:=8) fun c => highRowParts low h s c.val
  ⟨rows.map Prod.fst,rows.map (·.2.1),rows.map (·.2.2)⟩
theorem stateWithLow_eq (p u h:ℕ→FE2) (s:Array FE2) :
    stateWithLow (lowRow p u) h s=stateRows p u h s:=by
  simp only [stateWithLow,Array.map_ofFn,Function.comp_def,highRowParts_eq,stateRows]
inductive StatePart where
  | checkpoint
  | output
  | shifted
def StateRows.read (rows:StateRows) (part:StatePart):Array FE2 :=
  match part with
  | .checkpoint => rows.checkpoint
  | .output => rows.output
  | .shifted => rows.shifted
def StatePart.includes (part:StatePart) (x:ℕ):Bool :=
  match part with
  | .checkpoint => true
  | .output => decide (3008≤x%4096)
  | .shifted => decide (x%4096 < 3008)
def StatePart.offset:StatePart→ℕ
  | .shifted => 1
  | _ => 0
private theorem tab {n:ℕ} (f:Fin n→FE2) (i:ℕ) (hi:i < n) :
    (Array.ofFn f).getD i 0=f ⟨i,hi⟩:=by simp [Array.getD_eq_getD_getElem?,hi]
theorem stateRead (part:StatePart) (p u h:ℕ→FE2) (s:Array FE2) (c:ℕ) (hc:c < 8) :
    ((stateRows p u h s).read part).getD c 0 =
      ∑ x∈range 8192,if part.includes x then
        (p (x%256) * h (x/256)) * u ((x+part.offset)%256) *
          s.getD (32*c+(x+part.offset)/256) 0 else 0:=by
  let fold (f:ℕ→ℕ→FE2) := ∑ t∈range 32,h t * f t (32*c+t)
  let L:=lowRow p u
  let f:=match part with
    | .checkpoint => fun (_ i:ℕ) => L.same * s.getD i 0
    | .output => fun t i => storedChunk L t * s.getD i 0
    | .shifted => fun t i => shiftedChunk L t (s.getD i 0) (s.getD (i+1) 0)
  have he:((stateRows p u h s).read part).getD c 0=fold f:=by
    cases part <;> simp only [stateRows,StateRows.read,tab _ _ hc,fold,f,L,sumRangeFE2_eq,m2B_mul]
  rw [he,show 8192=32*256 from rfl,sum_range_mulK 32 256]
  unfold fold
  apply sum_congr rfl
  intro t ht
  have ht':=mem_range.mp ht
  have coords (z:ℕ) (hz:z < 256) :
      (256*t+z)%256=z∧(256*t+z)/256=t∧(256*t+z)%4096=256*(t%16)+z:=by omega
  cases part with
  | checkpoint =>
    simp only [f,L,low_same,sum_mul,mul_sum,StatePart.includes,ite_true,StatePart.offset,Nat.add_zero]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a,b,_⟩:=coords z (mem_range.mp hz)
    rw [a,b]; ring
  | output =>
    simp only [f,L,storedChunk_eq,sum_mul,mul_sum,StatePart.includes,decide_eq_true_eq,
      StatePart.offset,Nat.add_zero]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a,b,d⟩:=coords z (mem_range.mp hz)
    rw [a,b,d]
    split_ifs <;> ring
  | shifted =>
    simp only [f,L,shiftedChunk_eq,mul_sum,StatePart.includes,decide_eq_true_eq,StatePart.offset]
    refine sum_congr rfl fun z hz => ?_
    have hz':=mem_range.mp hz
    obtain ⟨a,b,d⟩:=coords z hz'
    rw [a,b,d]
    split_ifs with hv hlast
    all_goals first | rw [show (256*t+z+1)%256=(z+1)%256 by omega] | skip
    all_goals first | rw [show (256*t+z+1)/256=t+1 by omega,Nat.add_assoc] | skip
    all_goals first | rw [show (256*t+z+1)/256=t by omega] | skip
    all_goals ring
def stateWeight {F:Type} [Field F] (part:StatePart) (slot:ℕ) (r X:List F):F :=
  ∑ x∈range 8192,(if part.includes x then eqAtF r x else 0) *
    eqAtF X (Dup.dupAddr (8192*slot+x+part.offset))
private theorem pushedCell (lo hi s:List FE2) (hlo:lo.length=8) {slot x:ℕ}
    (hs:slot<225) (hx:x<8192) :
    Six.Fast.cellDot lo hi s.toArray (Dup.dupAddr (8192*slot+x)) =
      eqAtF lo x * eqAtF hi (slot/8) * (pushSA s.toArray).getD (32*(slot%8)+x/256) 0:=by
  let j:=32*(slot%8)+x/256
  have hj:j<256:=by dsimp [j]; omega
  have hpt (n:ℕ) (he:n%256=x%256):eqAtF lo n=eqAtF lo x:=by
    rw [eqAtF_mod lo n,eqAtF_mod lo x,hlo]; exact congrArg _ he
  unfold Six.Fast.cellDot Dup.dupAddr pushSA
  simp only [m2B_mul,eqAtFB_eq]
  rw [tab _ _ hj]
  dsimp only
  by_cases hv:7680≤x
  · rw [if_pos (by omega),if_pos (by omega)]
    rw [hpt _ (by omega)]
    rw [show (8192*slot+x-4096)/65536=slot/8 by omega,
      show (8192*slot+x-4096)/256%256=32*(slot%8)+x/256-16 by omega]
  · rw [if_neg (by omega),if_neg (by omega)]
    rw [hpt _ (by omega)]
    rw [show (8192*slot+x)/65536=slot/8 by omega,
      show (8192*slot+x)/256%256=32*(slot%8)+x/256 by omega]
private theorem eqTab (p:List FE2) (i:ℕ) (hi:i < 2^p.length) :
    (eqKernelAFB p).getD i 0=eqAtF p i:=by
  rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left hi]
private def partTable (p:List FE2) (n i:ℕ):FE2:=(eqArrB n p).getD i 0
private theorem splitByte (p:List FE2) (hp:p.length=8) {i:ℕ} (hi:i<256) :
    (eqKernelAFB p).getD i 0=partTable (p.take 6) 6 (i%64) * partTable (p.drop 6) 2 (i/64):=by
  have ht:(p.take 6).length=6:=by simp [hp]
  rw [eqTab p _ (by simpa [hp] using hi),partTable,partTable,eqArrB_getD _ (by omega),
    eqArrB_getD _ (by omega)]
  have he:=eqAtF_append (p.take 6) (p.drop 6) i
  rw [List.take_append_drop,ht,eqAtF_mod (p.take 6) i,ht] at he
  exact he
def finishLow (same next carry:FE2) (P U:ℕ→FE2):LowRow :=
  let both:=fun k => m2B (P k) (U k)
  let endSame:=m2B same (both 3)
  let bottom:=sumRangeFE2 3 fun k => m2B next (both k) + m2B carry (m2B (P k) (U (k+1)))
  ⟨m2B same (sumRangeFE2 3 both) + endSame,endSame,
    bottom + m2B next (both 3),bottom,m2B carry (m2B (P 3) (U 0))⟩
private theorem sixCorr (r u:List FE2) (hr:r.length=6) (hu:u.length=6) (d:ℕ) :
    corrAFB (corrTabF r u) d = ∑ z∈range 64,
      partTable r 6 z * partTable u 6 ((z+d)%64):=by
  rw [corrAFB_eq,corrAF_eq _ _ hr hu,corrGF,sumF_map_range]
  simp [partTable,eqArrB,hr,hu,eqKernelAFB_eq]
def correlatedLow (r u R U:List FE2):LowRow :=
  let weights:=corrTabF r u
  let common:=corrAFB weights 0
  let wrap:=m2B (eqAtFB r 63) (eqAtFB u 0)
  let shifted:=corrAFB weights 1 + wrap
  let a:=eqArrB 2 R
  let b:=eqArrB 2 U
  finishLow common shifted wrap (a.getD · 0) (b.getD · 0)
private theorem correlatedLow_eq (r u R U:List FE2) (hr:r.length=6) (hu:u.length=6) :
    correlatedLow r u R U=lowBlocks (partTable r 6) (partTable u 6)
       (partTable R 2) (partTable U 2):=by
  let a:=partTable r 6
  let b:=partTable u 6
  have wrap:m2B (eqAtFB r 63) (eqAtFB u 0)=m2B (a 63) (b 0):=by
    simp [a,b,partTable,eqAtFB_eq,eqArrB_getD (n:=6) r (i:=63) (by decide),
      eqArrB_getD (n:=6) u (i:=0) (by decide)]
  have same:corrAFB (corrTabF r u) 0=sumRangeFE2 64 (fun z => m2B (a z) (b z)):=by
    rw [sixCorr r u hr hu,sumRangeFE2_eq]
    exact sum_congr rfl fun z hz => by simp [a,b,Nat.mod_eq_of_lt (mem_range.mp hz),m2B_mul]
  have next:corrAFB (corrTabF r u) 1 + m2B (a 63) (b 0) =
      sumRangeFE2 63 (fun z => m2B (a z) (b (z+1))):=by
    rw [sixCorr r u hr hu,show 64=63+1 from rfl,sum_range_succ,sumRangeFE2_eq]
    change ((∑ z∈range 63,a z*b ((z+1)%64)) + a 63*b 0) + m2B (a 63) (b 0)=_
    rw [m2B_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact sum_congr rfl fun z hz => by
      rw [m2B_mul,Nat.mod_eq_of_lt (by have:=mem_range.mp hz; omega)]
  simp only [correlatedLow,same,wrap,next]
  rfl
def byteLow (r lo:List FE2):LowRow :=
  correlatedLow (r.take 6) (lo.take 6) (r.drop 6) (lo.drop 6)
private theorem byteLow_eq (r lo:List FE2) (hr:r.length=8) (hl:lo.length=8) :
    byteLow r lo=lowRow ((eqKernelAFB r).getD · 0) ((eqKernelAFB lo).getD · 0):=by
  rw [byteLow,correlatedLow_eq _ _ _ _ (by simp [hr]) (by simp [hl])]
  exact lowBlocks_eq _ _ _ _ _ _ (fun _ hi => splitByte r hr hi) (fun _ hi => splitByte lo hl hi)
def pointRows (r lo:List FE2) (sP:Array FE2):StateRows :=
  let h:=eqKernelAFB (r.drop 8)
  stateWithLow (byteLow (r.take 8) lo) (h.getD · 0) sP
theorem stateTerminal (part:StatePart) (slot:ℕ) (hs:slot < 225) (r lo hi s:List FE2)
    (hr:r.length=13) (hlo:lo.length=8) :
    m2B (eqAtFB hi (slot/8)) (((pointRows r lo (pushSA s.toArray)).read part).getD (slot%8) 0) =
      dot8 (stateWeight part slot r) lo hi s:=by
  rw [m2B_mul,eqAtFB_eq,pointRows,byteLow_eq _ _ (by simp [hr]) hlo,stateWithLow_eq,stateRead _ _ _ _ _ _ (by omega),mul_sum]
  unfold stateWeight
  simp only [dot8_finsum,dot8_mul_left]
  refine sum_congr rfl fun x hx => ?_
  have hx':=mem_range.mp hx
  have h8:(r.take 8).length=8:=by simp [hr]
  have h5:(r.drop 8).length=5:=by simp [hr]
  by_cases inc:part.includes x
  swap
  · simp only [inc,ite_false,zero_mul,mul_zero,Bool.false_eq_true]
  have hnext:x+part.offset < 8192:=by
    cases part <;> simp [StatePart.includes,StatePart.offset] at inc ⊢ <;> omega
  simp only [inc,ite_true]
  rw [eqTab (r.take 8) _ (by rw [h8]; omega),eqTab (r.drop 8) _ (by rw [h5]; omega),
    eqTab lo _ (by rw [hlo]; omega),← Six.Fast.cellDot_eq _ _ _ hlo]
  rw [Nat.add_assoc (8192*slot),pushedCell _ _ _ hlo hs hnext]
  have hp:=eqAtF_append (r.take 8) (r.drop 8) x
  rw [List.take_append_drop,h8,eqAtF_mod (r.take 8) x,h8] at hp
  rw [hp,eqAtF_mod lo (x+part.offset),hlo]
  ring
end Lvm6.KBB.Four.Fast
end

-- FourCheckpointOpening.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier Lvm.E2V Lvm6.SPB Lvm6.K Lvm6.FrobK Finset
def laneXY (l:ℕ):List E2:=bitsF (l%5) 3 ++ bitsF (l/5) 3
theorem lane_selected {l j:ℕ} (hl:l < 25) (hj:j < 25) :
    lwB (laneXY l) j=if j=l then 1 else 0:=by
  have h:(bitsF (l%5) 3:List E2).length=3:=bitsF_length ..
  unfold laneXY lwB
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  simp only [List.drop_append,h,List.drop_eq_nil_of_le h.le,Nat.sub_self,
    List.drop_zero,List.nil_append]
  rw [eqAtF_bitsF_lt (m:=3) (by omega) (by omega),eqAtF_bitsF_lt (m:=3) (by omega) (by omega)]
  split_ifs <;> first | omega | simp_all
theorem lane_select_sum {l:ℕ} (hl:l < 25) (v:ℕ→E2) :
    ∑ j∈range 25,lwB (laneXY l) j * v j=v l:=by
  rw [sum_eq_single l]
  · simp [lane_selected hl hl]
  · intro j hj hne
    rw [lane_selected hl (mem_range.mp hj),if_neg hne,zero_mul]
  · exact fun h ↦ False.elim (h (mem_range.mpr hl))
def endWord (q:Stack) (s l:ℕ):ℕ→LeanVM.Parameters.K :=
  if s=4 then yOfB q l else fun x ↦ q (x + 8192 * (25*s+l))
def laneWeight (r:List E2) (s l:ℕ):List E2→E2 :=
  if s=4 then Six.outputWeight r (List.replicate 3 0 ++ laneXY l)
  else wLaneB (laneXY l) r (25*s)
theorem laneWeight_dot (r:List E2) (hr:r.length=13) {s l:ℕ}
    (hs:s < 5) (hl:l < 25) (q:Stack) :
    dotM 22 (laneWeight r s l) q=stepMleK 13 r (endWord q s l):=by
  change dotS _ q=_
  by_cases h:s=4
  · have ha:(List.replicate 3 (0:E2) ++ laneXY l).drop 3=laneXY l := by
      simp only [List.drop_append,List.length_replicate,List.drop_replicate,Nat.sub_self,
        List.replicate_zero,List.drop_zero,List.nil_append]
    rw [laneWeight,if_pos h,endWord,if_pos h]
    refine (Six.outputWeight_value _ _ hr q).trans ?_
    rw [ha]
    exact lane_select_sum hl (fun j ↦ stepMleK 13 r (yOfB q j))
  · rw [laneWeight,if_neg h,endWord,if_neg h]
    exact (dotS_wLaneB (laneXY l) r (25*s) hr (by omega) q).trans
      (lane_select_sum hl (fun j ↦ stepMleK 13 r (fun x ↦ q (x + 2^13 * (25*s+j)))))
theorem lane_slices (r:List E2) (hr:r.length=13) (w:ℕ→E2)
    {s l:ℕ} (hs:s < 5) (hl:l < 25) (q:Stack) :
    ∑ k∈range 64,invFrobE2 k (ups w k * dotM 22 (laneWeight (r.map (frobE2 k)) s l) q) =
      ∑ z∈range 64,w z * ∑ x∈range 8192,eqAtF r x * bitE (endWord q s l x) z:=by
  let f:=endWord q s l
  have eqpoint (p:List E2) (hp:p.length=13) (i:ℕ):eqPt p (boolPt 13 i)=eqAtF p i:=by
    simpa only [hp] using eqPt_boolPt p i
  have at_row (k:ℕ):dotM 13 ((sliceB r w 0).C k) f =
      ups w k * dotM 22 (laneWeight (r.map (frobE2 k)) s l) q:=by
    have hm:(r.map (frobE2 k)).length=13:=by simp [hr]
    rw [laneWeight_dot _ hm hs hl]
    unfold sliceB dotM
    simp only [eqpoint _ hm,stepMleK,kF,mul_sum,mul_assoc,f]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ ups w k *
      (eqAtF (r.map (frobE2 k)) i * kF (endWord q s l i))) _
  have e:=sliceB_sumOn 13 r w 0 f
  change ∑ k∈range 64,invFrobE2 k (dotM 13 ((sliceB r w 0).C k) f)=_ at e
  simp only [at_row,eqpoint _ hr] at e
  rw [e]
  refine sum_congr rfl fun z _ ↦ congrArg (w z * ·) ?_
  exact Fin.sum_univ_eq_sum_range (fun i ↦ eqAtF r i * bitE (f i) z) _
theorem sum_four (p:List E2) (hp:p.length=3) (v:ℕ→E2) :
    ∑ i∈range 8,eqAtF p i * v (i%4) =
      ∑ m∈range 4,eqAtF (p.take 2) m * v m:=by
  let a:=p.take 2
  let b:=p.drop 2
  have ha:a.length=2:=by simp [a,hp]
  have hb:b.length=1:=by simp [b,hp]
  have split:=col_splitF (s:=b) ha (fun i ↦ v (i%4))
  rw [hb,show a ++ b=p from List.take_append_drop ..,show (2:ℕ)^(2+1)=8 from rfl] at split
  rw [split]
  have hn : ∀ n,∑ x∈range 4,eqAtF a x * v ((x+4*n)%4) = ∑ x∈range 4,eqAtF a x * v x:=by
    intro n
    exact sum_congr rfl fun x hx ↦ by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hx)]
  simp only [show (2:ℕ)^2=4 from rfl,hn,← sum_mul]
  have one:=sum_eqAtF b
  rw [hb] at one
  rw [one,one_mul]
theorem endpoint_col (p:List E2) (hp:p.length=16) (g:ℕ→ℕ→E2) :
    (∑ u∈range (2^16),eqAtF p u * g ((u/8192)%4) (u%8192)) =
      ∑ m∈range 4,eqAtF ((p.drop 13).take 2) m *
        ∑ x∈range 8192,eqAtF (p.take 13) x * g m x:=by
  have hr:(p.take 13).length=13:=by simp [hp]
  have hs:(p.drop 13).length=3:=by simp [hp]
  have split:=col_splitF (s:=p.drop 13) hr (fun u ↦ g ((u/8192)%4) (u%8192))
  rw [hs,List.take_append_drop] at split
  refine split.trans (Eq.trans ?_ (sum_four _ hs (fun m ↦
    ∑ x∈range 8192,eqAtF (p.take 13) x * g m x)))
  apply sum_congr rfl
  intro m _
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro x hx
  have hx':x < 8192:=mem_range.mp hx
  simp only [show (2:ℕ)^13=8192 from rfl,Nat.add_mul_div_left _ _ (by decide:0 < 8192),
    Nat.div_eq_of_lt hx',zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
open LeanVM.Protocol.KeccakGkr
theorem checkpoint_bit (q:Stack) {s j:ℕ} (hs:s≤4) (hj:j < 1600) (x:ℕ) :
    (bitF (sbit (checkpoint 13 q (yOfB q) s x) j):E2) =
      bitE (endWord q s (j/64) x) (j%64):=by
  have hl:j/64 < 25:=by omega
  rw [bitE_eq,sbit,checkpoint,endWord]
  by_cases h:s < 4
  · rw [if_pos h,if_neg (by omega:s≠4),lane_inState _ _ _ _ hl]
    rfl
  · rw [if_neg h,if_pos (by omega:s=4),lane_eq _ hl,Vector.getElem_ofFn]
    rfl
def sideWeights (p w:List E2) (m l z:ℕ):E2 :=
  eqAtF ((p.drop 13).take 2) m * w.getD (64*l+z) 0
def sideSlices (off:ℕ) (p w:List E2) (q:Stack):E2 :=
  ∑ m∈range 4,∑ l∈range 25,∑ z∈range 64,sideWeights p w m l z *
    ∑ x∈range 8192,eqAtF (p.take 13) x * bitE (endWord q (m+off) l x) z
theorem side_endpoint (off:ℕ) (hoff:off≤1) (p w:List E2) (hp:p.length=16) (q:Stack) :
    weightedDirect (fun j ↦ w.getD j 0) (column 16
      (fun u j ↦ bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+off) (u%8192)) j)) p) =
      sideSlices off p w q:=by
  have col (j:ℕ) (hj:j < 1600):column 16
        (fun u i ↦ bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+off) (u%8192)) i)) p j =
      ∑ m∈range 4,eqAtF ((p.drop 13).take 2) m *
        ∑ x∈range 8192,eqAtF (p.take 13) x * bitE (endWord q (m+off) (j/64) x) (j%64):=by
    refine (endpoint_col p hp (fun m x ↦ bitF (sbit (checkpoint 13 q (yOfB q) (m+off) x) j))).trans ?_
    exact sum_congr rfl fun m hm ↦ congrArg (_ * ·) (sum_congr rfl fun x _ ↦
      congrArg (_ * ·) (checkpoint_bit q (by have:=mem_range.mp hm; omega) hj x))
  unfold weightedDirect sideSlices
  rw [sum_congr rfl (fun j hj ↦ congrArg (w.getD j 0 * ·) (col j (mem_range.mp hj)))]
  refine Eq.trans (sum_congr rfl fun j _ ↦ mul_sum _ _ _) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [show 1600=25*64 from rfl,sum_range_mulK]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun z hz ↦ ?_
  have hz':=mem_range.mp hz
  simp only [sideWeights,show (64*l+z)/64=l by omega,show (64*l+z)%64=z by omega]
  rw [mul_left_comm,mul_assoc]
theorem cycle_endpoint (b:Boundary) (hp:b.point.length=16) (q:Stack) :
    b.CycleHolds true 0 q↔b.value=sideSlices 0 b.point b.weights.forward q +
      sideSlices 1 b.point b.weights.backward q:=by
  rw [← side_endpoint 0 (by decide) _ _ hp q,← side_endpoint 1 (by decide) _ _ hp q]
  have f:bitsOf (stateBits q 0)=fun u j ↦
      bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4) (u%8192)) j):=by
    funext u j
    rfl
  have a:bitsOf (fun u ↦ sbit (backEndpoint true q u))=fun u j ↦
      bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+1) (u%8192)) j):=by
    funext u j
    rfl
  simp only [Boundary.CycleHolds,f,a,Nat.add_zero]
theorem endWord_logical (q:Stack) {s l x:ℕ} (hs:s < 5) (hl:l < 25) (hx:x < 8192) :
    endWord (logicalStack q) s l x=endWord (Dup.dupS q) s l x:=by
  have keep (a:ℕ) (ha:a<37*65536) (h:a < 2048*928∨2048*945≤a):logicalStack q a=Dup.dupS q a:=by
    unfold logicalStack Function.comp childAddr messageSource
    rw [if_neg (by omega)]
    rw [if_neg (by omega)]
  have message:mOfB (logicalStack q) (x/4096) (x%4096+1) l =
      mOfB (Dup.dupS q) (x/4096) (x%4096+1) l:=by
    unfold mOfB
    apply keep
    all_goals unfold streamSlotB; split <;> omega
  unfold endWord
  split_ifs with h
  · unfold yOfB
    rw [keep (x + 1 + 2^13*l) (by omega) (Or.inl (by omega)),keep (x+2^13*(200+l)) (by omega) (Or.inl (by omega)),message]
  · exact keep _ (by omega) (Or.inl (by omega))
theorem side_logical (off:ℕ) (hoff:off≤1) (p w:List E2) (q:Stack) :
    sideSlices off p w (logicalStack q)=sideSlices off p w (Dup.dupS q):=by
  unfold sideSlices
  apply sum_congr rfl
  intro m hm
  have hmo:m+off < 5:=by have:=mem_range.mp hm; omega
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro z _
  apply congrArg (sideWeights p w m l z * ·)
  apply sum_congr rfl
  intro x hx
  rw [endWord_logical q hmo (mem_range.mp hl) (mem_range.mp hx)]
noncomputable def sideConjugate (off:ℕ) (p w:List E2) (k:ℕ) (pt:List E2):E2 :=
  ∑ m∈range 4,∑ l∈range 25,ups (sideWeights p w m l) k *
    laneWeight ((p.take 13).map (frobE2 k)) (m+off) l pt
theorem sideConjugate_sum (off:ℕ) (hoff:off≤1) (p w:List E2) (hp:p.length=16) (q:Stack) :
    ∑ k∈range 64,invFrobE2 k (dotM 22 (sideConjugate off p w k) q)=sideSlices off p w q:=by
  have hr:(p.take 13).length=13:=by simp [hp]
  unfold sideConjugate sideSlices
  simp only [dotM_sum,dotM_smul,invFrobE2_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  exact sum_congr rfl fun l hl ↦ lane_slices _ hr _ (by have:=mem_range.mp hm; omega) (mem_range.mp hl) q
noncomputable def endpointBundle (b:Boundary):FrobB :=
  ⟨64,fun k pt ↦ sideConjugate 0 b.point b.weights.forward k pt +
    sideConjugate 1 b.point b.weights.backward k pt,b.value⟩
theorem endpointBundle_holds (b:Boundary) (hp:b.point.length=16) (q:Stack) :
    (endpointBundle b).push.Holds 22 q↔b.CycleHolds true 0 (logicalStack q):=by
  rw [FrobB.push_holds,cycle_endpoint _ hp,side_logical 0 (by decide),side_logical 1 (by decide)]
  unfold FrobB.Holds endpointBundle
  dsimp only
  rw [sum_congr rfl (fun k _ ↦ congrArg (invFrobE2 k) (dotM_add ..))]
  simp only [invFrobE2_add,sum_add_distrib,sideConjugate_sum 0 (by decide) _ _ hp,
    sideConjugate_sum 1 (by decide) _ _ hp]
  exact eq_comm
private theorem storedLane_ma (xy p:List E2) (base μ:ℕ):IsMA μ (wLaneB xy p base) :=
  isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
private theorem outputLane_ma (r sl:List E2) (μ:ℕ):IsMA μ (Six.outputWeight r sl):=by
  have hn:IsMA μ (wNextB r sl):=isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hm:IsMA μ (wMsgB r sl):=isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hst:IsMA μ (Six.storedWeight r sl):=by
    apply isMA_finsetSum
    intro t _
    exact ((storedLane_ma _ _ _ _).smul _).add ((storedLane_ma _ _ _ _).smul _)
  unfold Six.outputWeight
  exact (hst.add hn).add hm
theorem laneWeight_ma (r:List E2) (s l μ:ℕ):IsMA μ (laneWeight r s l):=by
  unfold laneWeight
  split
  · exact outputLane_ma _ _ _
  · exact storedLane_ma _ _ _ _
theorem sideConjugate_ma (off:ℕ) (p w:List E2) (k μ:ℕ):IsMA μ (sideConjugate off p w k):=by
  apply isMA_finsetSum
  intro m _
  apply isMA_finsetSum
  intro l _
  exact (laneWeight_ma _ _ _ _).smul _
theorem endpointBundle_ma (b:Boundary):(endpointBundle b).MA 22 :=
  fun k ↦ (sideConjugate_ma 0 _ _ k 22).add (sideConjugate_ma 1 _ _ k 22)
end Lvm6.KBB.Four
end

-- FourCheckpointPhysical.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters Lvm.E2V Lvm6.SPB Lvm6.K Lvm6.Ride Lvm6.FrobK Finset
open Fast (StatePart stateWeight)
def messageLane {F:Type} [Field F] (r:List F) (l:ℕ) (X:List F):F :=
  ∑ t∈range 2,∑ x∈range 3008,(eqAtF [r.getD 12 0] t * eqAtF (r.take 12) x) *
    eqAtF X (17*(x+1)+l+65536*streamSlotB t)
def physicalLane {F:Type} [Field F] (r:List F) (s l:ℕ) (X:List F):F :=
  if s=4 then stateWeight .output (200+l) r X + stateWeight .shifted l r X +
    (if l<17 then messageLane r l X else 0)
  else stateWeight .checkpoint (25*s+l) r X
private theorem dotCell {a:ℕ} (ha:a<2^22) (q:Stack) :
    dotM 22 (fun X => eqAtF X a) q=kF (q a):=by
  unfold dotM
  simp only [Ty.boolPt_eq_bitsF]
  rw [Fin.sum_univ_eq_sum_range (fun x => eqAtF (bitsF x 22:List E2) a * algebraMap K E2 (q x))]
  exact PhB.sum_bits_eqAtF ha _
private theorem dotState (part:StatePart) (slot:ℕ) (hs:slot<225) (r:List E2) (q:Stack) :
    dotM 22 (stateWeight part slot r) q =
      ∑ x∈range 8192,(if part.includes x then eqAtF r x else 0) *
        kF ((Dup.dupS q) (8192*slot+x+part.offset)):=by
  unfold stateWeight
  rw [dotM_sum]
  apply sum_congr rfl
  intro x hx
  have hx':=mem_range.mp hx
  have hb:part.offset≤1:=by cases part <;> decide
  rw [dotM_smul,dotCell (lt_of_le_of_lt (Dup.dupAddr_le _) (by omega))]
  rfl
private theorem dotMessage (r:List E2) (hr:r.length=13) (l:ℕ) (hl:l<17) (q:Stack) :
    dotM 22 (messageLane r l) q =
      ∑ x∈range 8192,(if x%4096<3008 then eqAtF r x else 0) *
        kF (mOfB (Dup.dupS q) (x/4096) (x%4096+1) l):=by
  unfold messageLane
  simp only [dotM_sum,dotM_smul]
  rw [show 8192=2*4096 from rfl,sum_range_mulK 2 4096]
  apply sum_congr rfl
  intro t ht
  have ht':=mem_range.mp ht
  rw [show 4096=3008+1088 from rfl,sum_range_add]
  have zeroTail:(∑ z∈range 1088,
      (if (4096*t+(3008+z))%4096<3008 then eqAtF r (4096*t+(3008+z)) else 0) *
        kF (mOfB (Dup.dupS q) ((4096*t+(3008+z))/4096) ((4096*t+(3008+z))%4096+1) l):E2)=0:=by
    refine sum_eq_zero fun z hz => ?_
    have hz':=mem_range.mp hz
    rw [if_neg (by omega),zero_mul]
  rw [zeroTail,add_zero]
  apply sum_congr rfl
  intro x hx
  have hx':=mem_range.mp hx
  have hs:streamSlotB t=30∨streamSlotB t=31:=by unfold streamSlotB; split <;> simp
  rw [dotCell (by omega),if_pos (by omega),eqAtF_half r hr t x (by omega)]
  simp only [mOfB,show (4096*t+x)/4096=t by omega,show (4096*t+x)%4096=x by omega]
  rw [Dup.dupS_of_ge q (by omega)]
  ring
theorem physicalLane_dot (r:List E2) (hr:r.length=13) {s l:ℕ} (hs:s<5) (hl:l<25) (q:Stack) :
    dotM 22 (physicalLane r s l) q=dotM 22 (laneWeight r s l) (Dup.dupS q):=by
  rw [laneWeight_dot r hr hs hl]
  unfold physicalLane endWord
  by_cases hv:s=4
  swap
  · simp only [hv,ite_false]
    rw [dotState _ _ (by omega)]
    unfold stepMleK
    simp only [StatePart.includes,ite_true,StatePart.offset,Nat.add_zero]
    exact sum_congr rfl fun x _ => by rw [Nat.add_comm (8192*(25*s+l))]
  simp only [hv,ite_true]
  rw [dotM_add,dotM_add,dotState _ _ (by omega),dotState _ _ (by omega)]
  unfold stepMleK
  by_cases hm:l<17
  · simp only [hm,ite_true]
    rw [dotMessage _ hr _ hm,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [StatePart.includes,StatePart.offset,decide_eq_true_eq,kF_yOfB,hm,ite_true,
      Nat.add_zero,Nat.add_comm (8192*(200+l)) x,show 8192*l+x+1=x+1+8192*l by omega]
    by_cases h:x%4096<3008 <;> simp [h,show (3008≤x%4096) ↔ ¬x%4096<3008 by omega,mul_add]
  · simp only [hm,ite_false]
    have hz:dotM 22 (fun _ => 0) q=0:=by simp [dotM]
    rw [hz,add_zero,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [StatePart.includes,StatePart.offset,decide_eq_true_eq,kF_yOfB,hm,ite_false,
      add_zero,Nat.add_zero,Nat.add_comm (8192*(200+l)) x,show 8192*l+x+1=x+1+8192*l by omega]
    by_cases h:x%4096<3008 <;> simp [h,show (3008≤x%4096) ↔ ¬x%4096<3008 by omega]
noncomputable def laneFactor (p w:List E2) (m l k:ℕ):E2 :=
  frobE2 k (eqAtF ((p.drop 13).take 2) m) * ups (fun z => w.getD (64*l+z) 0) k
theorem laneFactor_eq (p w:List E2) (m l k:ℕ) :
    laneFactor p w m l k=ups (sideWeights p w m l) k:=by
  unfold laneFactor sideWeights ups upsT
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [frobE2_mul]; ring
noncomputable def physicalSide (off:ℕ) (p w:List E2) (k:ℕ) (X:List E2):E2 :=
  ∑ m∈range 4,∑ l∈range 25,laneFactor p w m l k *
    physicalLane ((p.take 13).map (frobE2 k)) (m+off) l X
theorem physicalSide_dot (off:ℕ) (ho:off≤1) (p w:List E2) (hp:p.length=16)
    (k:ℕ) (q:Stack) :
    dotM 22 (physicalSide off p w k) q=dotM 22 (sideConjugate off p w k) (Dup.dupS q):=by
  unfold physicalSide sideConjugate
  simp only [dotM_sum,dotM_smul,laneFactor_eq]
  refine sum_congr rfl fun m hm => sum_congr rfl fun l hl => congrArg (_ * ·) ?_
  exact physicalLane_dot _ (by simp [hp]) (by have:=mem_range.mp hm; omega) (mem_range.mp hl) q
noncomputable def physicalBundle (b:Boundary):FrobB :=
  ⟨64,fun k X => physicalSide 0 b.point b.weights.forward k X +
    physicalSide 1 b.point b.weights.backward k X,b.value⟩
theorem physicalBundle_holds (b:Boundary) (hp:b.point.length=16) (q:Stack) :
    (physicalBundle b).Holds 22 q↔b.CycleHolds true 0 (logicalStack q):=by
  rw [← endpointBundle_holds b hp,FrobB.push_holds]
  simp only [FrobB.Holds,physicalBundle,endpointBundle,dotM_add,
    physicalSide_dot 0 (by decide) _ _ hp,physicalSide_dot 1 (by decide) _ _ hp]
theorem physicalLane_ma (r:List E2) (s l μ:ℕ):IsMA μ (physicalLane r s l):=by
  have st (p:StatePart) (b:ℕ):IsMA μ (stateWeight p b r) :=
    isMA_finsetSum _ _ fun _ _ => (isMA_eqAtF _ _).smul _
  have msg:IsMA μ (messageLane r l) :=
    isMA_finsetSum _ _ fun _ _ => isMA_finsetSum _ _ fun _ _ => (isMA_eqAtF _ _).smul _
  unfold physicalLane
  by_cases hv:s=4
  · simp only [hv,ite_true]
    by_cases hm:l<17
    · simp only [hm,ite_true]; exact ((st ..).add (st ..)).add msg
    · simp only [hm,ite_false,add_zero]; exact (st ..).add (st ..)
  · simp only [hv,ite_false]; exact st ..
theorem physicalBundle_ma (b:Boundary):(physicalBundle b).MA 22:=by
  have side (off:ℕ) (w:List E2) (k:ℕ):IsMA 22 (physicalSide off b.point w k) :=
    isMA_finsetSum _ _ fun _ _ => isMA_finsetSum _ _ fun _ _ => (physicalLane_ma ..).smul _
  exact fun k => (side 0 _ k).add (side 1 _ k)
end Lvm6.KBB.Four
end

-- FourCheckpointSwitch.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm Lvm6.ProgB Lvm6.SPB Lvm6.PhB Lvm6.Ride Lvm6.Ty
open Lvm6.Ring Lvm6.FrobK
open Lvm.ASM (εS)
open scoped ENNReal
noncomputable def frobClaimFour (sp:Boundary) (w:BitClaim) (μ:E2) (rl:List (E2 × E2)):StackClaim6 :=
  ((FrobB.merge μ (physicalBundle sp) (bundleOf w)).halves rl).claim
theorem frobClaim_maFour (sp:Boundary) (w:BitClaim) (μ:E2) (rl:List (E2 × E2)):(frobClaimFour sp w μ rl).Multiaffine 22 :=
  FrobB.MA.claim (FrobB.MA.halves rl (FrobB.MA.merge (physicalBundle_ma sp) (bundleOf_ma 22 w) μ))
noncomputable def frobEndBFour (sp:Boundary) (w:BitClaim):VerifierProgram StackClaim6 :=
  e2Sample gC1 >>= fun μ ↦ frobRounds 6 >>= fun rl ↦ pure (frobClaimFour sp w μ rl)
section Spec
variable {β:Type} [Finite β] {C:List Ev→Set β}
open Classical in
noncomputable def frobEndSpecBFour (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (stk:β→Stack)
    (R:β→Prop) (sp:Boundary) (hp:sp.point.length=16) (w:BitClaim) :
    Spec (frobEndBFour sp w)
      (Doomed C (fun q ↦ (sp.CycleHolds true 0 (logicalStack (stk q))∧w.Holds 22 (stk q))∧R q))
      (fun cl h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q)∧R q) h) εS 0 0 :=
  (doomE2SampleSpec (εmax:=εS) (T:=0) hst hcard
      (fun q ↦ (sp.CycleHolds true 0 (logicalStack (stk q))∧w.Holds 22 (stk q))∧R q)
      (fun μ q ↦ (FrobB.merge μ (physicalBundle sp) (bundleOf w)).Holds 22 (stk q)∧R q) (errG gC1 1)
      (fun q hq ↦ esc_and (g:=gC1) (A:=sp.CycleHolds true 0 (logicalStack (stk q))∧w.Holds 22 (stk q)) (R:=R q)
        (A':=fun μ ↦ (FrobB.merge μ (physicalBundle sp) (bundleOf w)).Holds 22 (stk q)) (e:=errG gC1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) 22 (physicalBundle sp) (bundleOf w) rfl (stk q)
          (fun h ↦ hb ⟨(physicalBundle_holds sp hp _).mp h.1,
            (bundleOf_holds 22 w _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
    (frobRoundsSpec hst hcard stk R 6 (FrobB.merge μ (physicalBundle sp) (bundleOf w)) rfl).bind' fun rl ↦
      if hl:rl.length=6 then
        (Spec.ret (Post:=fun (cl:StackClaim6) h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q)∧R q) h)
            (frobClaimFour sp w μ rl)).mono
          (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc,hR⟩ ↦
            ⟨(FrobB.holds_one (b:=(FrobB.merge μ (physicalBundle sp) (bundleOf w)).halves rl)
              (by rw [FrobB.halves_n,hl]; show (64:ℕ) / 2 ^ 6=1; norm_num) (stk q)).mpr hc,hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Spec
theorem fp_frobEndBFour (sp:Boundary) (w:BitClaim):FollowsP (fun _:StackClaim6 ↦ True) (frobEndBFour sp w) frobOpsB:=by
  unfold frobEndBFour frobOpsB
  exact FollowsP.bind_eq (fp_e2Sample gC1) (fun μ _ ↦ FollowsP.bind_eq (fp_frobRounds 6)
    (fun rl _ ↦ fp_ret (P:=fun _:StackClaim6 ↦ True) _ trivial) (List.append_nil _)) rfl
theorem frobEndB_followsFour (sp:Boundary) (w:BitClaim) (levs:List Lvm6.V.Lev) :
    Follows (frobEndBFour sp w) (opsOf levs subTB.bus):=by
  rw [← frobOpsB_eq levs]
  exact (fp_frobEndBFour sp w).follows
theorem nc_frobEndBFour (sp:Boundary) (w:BitClaim):(frobEndBFour sp w).NoCommit:=by
  unfold frobEndBFour
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (nc_frobRounds 6) fun _ ↦ trivial
theorem frobEndB_ncFour (sp:Boundary) (w:BitClaim):Lvm6.Stmt.noCommit (frobEndBFour sp w) :=
  fun _ _ hl ↦ (nc_frobEndBFour sp w).reach_commits hl
theorem frobEndB_maFour (sp:Boundary) (w:BitClaim):RetAll (fun cl:StackClaim6 ↦ cl.Multiaffine 22) (frobEndBFour sp w):=by
  unfold frobEndBFour
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobClaim_maFour sp w μ rl
end Lvm6.KBB.Four
end
