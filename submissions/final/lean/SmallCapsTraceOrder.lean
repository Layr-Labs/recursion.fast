import SmallCapsWordMap
set_option autoImplicit false
set_option maxRecDepth 15000
namespace Multiproof.SmallCaps
open RecursionFast
open Multiproof.Plan
def returnWithin (o:Lvm6.Q.Open6Q) (i:Nat):Nat :=
  o.i0 + Geometry.toRows o.t (1+o.path) (i-o.i0)
def toRawItem (i:Nat):Nat :=
  if inside o0 i then returnWithin o0 i
  else if inside o1 i then returnWithin o1 i
  else if inside o2 i then returnWithin o2 i
  else i
def ordersInverse:Bool:=(List.range 3340).all fun i =>
  decide (toSigned i < 3340∧toRawItem i < 3340 ∧
    toSigned (toRawItem i)=i∧toRawItem (toSigned i)=i)
theorem ordersChecked:ordersInverse=true:=by
  have back {o:Lvm6.Q.Open6Q} (ho:o∈Lvm6.opensTabP17) {i:Nat} (hi:inside o i) :
      toRawItem i=returnWithin o i:=by
    simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact if_pos hi
    · change 2207≤ i∧i < 2882 at hi
      have h0:¬inside o0 i:=by change ¬(992≤ i∧i < 2176); omega
      rw [toRawItem,if_neg h0,if_pos (show inside o1 i from hi)]
    · change 2896≤ i∧i < 3331 at hi
      have h0:¬inside o0 i:=by change ¬(992≤ i∧i < 2176); omega
      have h1:¬inside o1 i:=by change ¬(2207≤ i∧i < 2882); omega
      rw [toRawItem,if_neg h0,if_neg h1,if_pos (show inside o2 i from hi)]
  apply List.all_eq_true.mpr
  intro i mem
  have hi:=List.mem_range.mp mem
  apply decide_eq_true
  by_cases opened:∃ o∈Lvm6.opensTabP17,inside o i
  · obtain ⟨o,ho,insideI⟩:=opened
    have bound:o.i0+width o≤3340:=by
      simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl <;> decide
    obtain ⟨row,slot,hr,hs,eq⟩:=rowCoordinates insideI
    have forwardInside:inside o (toSigned i):=by
      rw [eq,toSigned_at ho hr hs]
      exact lay_index_inside hr hs
    have delta:i-o.i0 < (1+o.path)*o.t:=by
      unfold inside width at insideI
      clear * - insideI
      omega
    have ht:0 < o.t:=by
      by_contra! zero
      simp [Nat.eq_zero_of_le_zero zero] at delta
    have reverseInside:inside o (toRawItem i):=by
      rw [back ho insideI,returnWithin,Geometry.toRows]
      exact row_index_inside (Nat.mod_lt _ ht)
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.add_comm 1] at delta; exact delta)))
    refine ⟨lt_of_lt_of_le forwardInside.2 bound,lt_of_lt_of_le reverseInside.2 bound,?_,?_⟩
    · rw [toSigned_inside ho reverseInside,back ho insideI,sendWithin,returnWithin,
        Nat.add_sub_cancel_left,Geometry.toLayers_toRows delta,Nat.add_sub_of_le insideI.1]
    · rw [back ho forwardInside,toSigned_inside ho insideI,sendWithin,returnWithin,
        Nat.add_sub_cancel_left,Geometry.toRows_toLayers (by rwa [Nat.mul_comm]),Nat.add_sub_of_le insideI.1]
  · have outside:∀ o∈Lvm6.opensTabP17,¬inside o i:=fun o ho h => opened ⟨o,ho,h⟩
    have e:toRawItem i=i:=by
      rw [opensConcrete] at outside
      simp [toRawItem,outside o0 (by simp),outside o1 (by simp),outside o2 (by simp)]
    rw [e,toSigned_outside outside,e]
    exact ⟨hi,hi,rfl,rfl⟩
theorem orders_at {i:Nat} (h:i < 3340) :
    toSigned i < 3340∧toRawItem i < 3340 ∧
    toSigned (toRawItem i)=i∧toRawItem (toSigned i)=i :=
  of_decide_eq_true (List.all_eq_true.mp ordersChecked _ (List.mem_range.mpr h))
def physicalOrder (tr:Trace):Trace:=toCanonical 3340 toRawItem tr
def canonicalOrder (tr:Trace):Trace:=toCanonical 3340 toSigned tr
theorem physicalOrder_at (tr:Trace) {i:Nat} (hi:i < 3340) :
    (physicalOrder tr).getD i default=tr.getD (toRawItem i) default :=
  toCanonical_at _ _ _ hi
theorem canonicalOrder_at (tr:Trace) {i:Nat} (hi:i < 3340) :
    (canonicalOrder tr).getD i default=tr.getD (toSigned i) default :=
  toCanonical_at _ _ _ hi
theorem physical_canonical (tr:Trace) (len:tr.length=3340) :
    physicalOrder (canonicalOrder tr)=tr:=by
  apply List.ext_getElem
  · simp [physicalOrder,len]
  · intro i hi ht
    have hi':i < 3340:=by rwa [len] at ht
    have idx:=(orders_at hi').2.1
    rw [← List.getD_eq_getElem _ default hi,← List.getD_eq_getElem _ default ht,
      physicalOrder_at _ hi',canonicalOrder_at _ idx,(orders_at hi').2.2.1]
theorem canonical_physical (tr:Trace) (len:tr.length=3340) :
    canonicalOrder (physicalOrder tr)=tr:=by
  apply List.ext_getElem
  · simp [canonicalOrder,len]
  · intro i hi ht
    have hi':i < 3340:=by rwa [len] at ht
    have idx:=(orders_at hi').1
    rw [← List.getD_eq_getElem _ default hi,← List.getD_eq_getElem _ default ht,
      canonicalOrder_at _ hi',physicalOrder_at _ idx,(orders_at hi').2.2.2]
theorem canonicalOrder_semantic (ws:List Word) :
    canonicalOrder (physicalTrace ws)=semanticTrace ws:=by
  unfold canonicalOrder semanticTrace
  rw [rawCount]
  rfl
end Multiproof.SmallCaps
