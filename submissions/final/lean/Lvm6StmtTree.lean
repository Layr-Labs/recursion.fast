import Lvm6LeafBlock
import Lvm6LeafTree
import LvmFields

-- Lvm6LeafRows.lean
section
namespace Lvm6
open RecursionFast RecursionFast.Keccak
def laneOf (a:State) (j:ℕ):UInt64:=a.toArray.getD j 0
structure RowsOk (xs:List Digest) (In Out:ℕ→State):Prop where
  perm : ∀ κ,1≤κ→κ < 2 * xs.length→Out κ=keccakF (In κ)
  node : ∀ k,1≤k→k < xs.length →
    In k=nodeLanes (laneOf (Out (2 * k))) (laneOf (Out (2 * k + 1)))
  leaf : ∀ i (hi:i < xs.length),In (xs.length + i)=itemLanes (dLane xs[i])
theorem nodeLanes_congr {l l' r r':ℕ→UInt64} (hl : ∀ j < 4,l j=l' j)
    (hr : ∀ j < 4,r j=r' j):nodeLanes l r=nodeLanes l' r':=by
  simp only [nodeLanes,hl 0 (by decide),hl 1 (by decide),hl 2 (by decide),hl 3 (by decide),
    hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide)]
theorem laneOf_eq (a:State) {j:ℕ} (hj:j < 4):laneOf a j=dLane (outDigest a) j:=by
  rw [dLane_outDigest _ hj,laneOf]
  simp [Array.getD_eq_getD_getElem?,show j < 25 by omega]
theorem heapOk_of_rows {xs:List Digest} {In Out:ℕ→State} (h:RowsOk xs In Out) :
    HeapOk xs (fun κ => outDigest (Out κ)) where
  leaf i hi:=by
    rw [h.perm _ (by omega) (by omega),h.leaf i hi,← leafItem_block]
  node k h1 h2:=by
    rw [h.perm _ h1 (by omega),h.node k h1 h2,dataNode_block]
    exact congrArg (fun s => outDigest (keccakF s))
      (nodeLanes_congr (fun j hj => laneOf_eq _ hj) (fun j hj => laneOf_eq _ hj))
theorem rows_sound {k:ℕ} {xs:List Digest} (hn:xs.length=2 ^ k) {In Out:ℕ→State}
    (h:RowsOk xs In Out):outDigest (Out 1)=dataRoot xs :=
  tree_sound hn (heapOk_of_rows h)
theorem rows_root {k:ℕ} {xs:List Digest} (hn:xs.length=2 ^ k) {In Out:ℕ→State}
    (h:RowsOk xs In Out) {d:Digest} (hd : ∀ j < 4,laneOf (Out 1) j=dLane d j) :
    dataRoot xs=d:=by
  rw [← rows_sound hn h]
  exact digest_ext_dLane fun j hj => by rw [← laneOf_eq _ hj,hd j hj]
def rowsIn (xs:List Digest) (κ:ℕ):State :=
  if κ < xs.length then nodeLanes (dLane (heapOf xs (2 * κ))) (dLane (heapOf xs (2 * κ + 1)))
  else itemLanes (dLane (xs.getD (κ - xs.length) d0))
theorem heapOf_eq_rows (xs:List Digest) {κ:ℕ} (h1:1≤κ) (h2:κ < 2 * xs.length) :
    heapOf xs κ=outDigest (keccakF (rowsIn xs κ)):=by
  rw [heapOf,rowsIn]
  by_cases h:xs.length≤κ
  · rw [dite_eq_left h,ite_eq_right (by omega),← leafItem_block]
    simp [List.getD_eq_getElem?_getD,show κ - xs.length < xs.length by omega]
  · rw [dite_eq_right h,ite_eq_right (by omega),ite_eq_left (by omega),dataNode_block]
theorem rowsIn_ok (xs:List Digest) :
    RowsOk xs (rowsIn xs) (fun κ => keccakF (rowsIn xs κ)) where
  perm _ _ _:=rfl
  node k h1 h2:=by
    rw [rowsIn,ite_eq_left h2]
    refine nodeLanes_congr (fun j hj => ?_) (fun j hj => ?_) <;>
      rw [laneOf_eq _ hj,← heapOf_eq_rows _ (by omega) (by omega)]
  leaf i hi:=by
    rw [rowsIn,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp [List.getD_eq_getElem?_getD,hi]
end Lvm6
end

-- Lvm6StmtTree.lean
section
set_option autoImplicit false
namespace Lvm6
open RecursionFast RecursionFast.Keccak LeanVM.Parameters
abbrev Stack:Type:=ℕ→K
variable (k:ℕ)
def slot (q:Stack) (r s:ℕ):UInt64:=K.lane (q (r + 2 ^ (k + 1) * s))
def rowIn (q:Stack) (r:ℕ):State :=
  if r < 2 ^ k then nodeLanes (fun m => slot k q r m) (fun m => slot k q r (4 + m))
  else itemLanes (fun m => slot k q r m)
def rowOut (q:Stack) (r m:ℕ):UInt64:=laneOf (keccakF (rowIn k q r)) m
structure TreeOkAt (q:Stack) (h:Digest):Prop where
  left : ∀ r,1≤r→ r < 2 ^ k → ∀ m < 4,slot k q r m=rowOut k q (2 * r) m
  right : ∀ r < 2 ^ k,∀ m < 4,slot k q r (4 + m)=rowOut k q (2 * r + 1) m
  root : ∀ m < 4,slot k q 0 (4 + m)=dLane h m
def blocksOfAt (q:Stack):List Digest :=
  (List.range (2 ^ k)).map fun i => ofWords fun m => slot k q (2 ^ k + i) m
abbrev TreeOk:Stack→Digest→Prop:=TreeOkAt 17
abbrev blocksOf:Stack→List Digest:=blocksOfAt 17
theorem itemLanes_congr {w w':ℕ→UInt64} (hw : ∀ j < 4,w j=w' j) :
    itemLanes w=itemLanes w':=by
  simp only [itemLanes,hw 0 (by decide),hw 1 (by decide),hw 2 (by decide),hw 3 (by decide)]
theorem length_blocksOfAt (q:Stack):(blocksOfAt k q).length=2 ^ k:=by simp [blocksOfAt]
theorem getElem_blocksOfAt (q:Stack) {i:ℕ} (hi:i < (blocksOfAt k q).length) :
    (blocksOfAt k q)[i]=ofWords fun m => slot k q (2 ^ k + i) m:=by
  simp [blocksOfAt]
theorem rowsOk_of_treeOk {q:Stack} {h:Digest} (hT:TreeOkAt k q h) :
    RowsOk (blocksOfAt k q) (rowIn k q) (fun r => keccakF (rowIn k q r)) where
  perm _ _ _:=rfl
  node r h1 h2:=by
    rw [length_blocksOfAt] at h2
    rw [rowIn,ite_eq_left h2]
    exact nodeLanes_congr (fun j hj => hT.left r h1 h2 j hj) (fun j hj => hT.right r h2 j hj)
  leaf i hi:=by
    have hi':i < 2 ^ k:=by rwa [length_blocksOfAt] at hi
    rw [getElem_blocksOfAt,length_blocksOfAt,rowIn,ite_eq_right (by omega)]
    exact itemLanes_congr fun j hj => (dLane_ofWords (fun m => slot k q (2 ^ k + i) m) hj).symm
theorem TreeOkAt.sound {q:Stack} {h:Digest} (hT:TreeOkAt k q h) :
    dataRoot (blocksOfAt k q)=h :=
  rows_root (length_blocksOfAt k q) (rowsOk_of_treeOk k hT) fun j hj => by
    have:=hT.right 0 (by positivity) j hj
    rw [hT.root j hj] at this
    exact this.symm
theorem treeOk_sound {q:Stack} {h:Digest}:TreeOk q h→dataRoot (blocksOf q)=h :=
  TreeOkAt.sound 17
def honestSlot (xs:List Digest) (r s:ℕ):UInt64 :=
  if r < 2 ^ k then
    if s < 4 then (if r=0 then 0 else dLane (heapOf xs (2 * r)) s)
    else if s < 8 then dLane (heapOf xs (2 * r + 1)) (s - 4) else 0
  else if s < 4 then dLane (xs.getD (r - 2 ^ k) d0) s else 0
def honestStack (xs:List Digest):Stack:=fun i =>
  K.ofLane (honestSlot k xs (i % 2 ^ (k + 1)) (i / 2 ^ (k + 1)))
theorem slot_honest (xs:List Digest) {r:ℕ} (hr:r < 2 ^ (k + 1)) (s:ℕ) :
    slot k (honestStack k xs) r s=honestSlot k xs r s:=by
  have hp:0 < 2 ^ (k + 1):=by positivity
  have h1:(r + 2 ^ (k + 1) * s) % 2 ^ (k + 1)=r:=by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have h2:(r + 2 ^ (k + 1) * s) / 2 ^ (k + 1)=s:=by
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]
  simp only [slot,honestStack,h1,h2]
  rfl
theorem rowIn_honest {xs:List Digest} (hn:xs.length=2 ^ k) {r:ℕ} (h1:1≤r)
    (h2:r < 2 ^ (k + 1)):rowIn k (honestStack k xs) r=rowsIn xs r:=by
  rw [rowIn,rowsIn,hn]
  by_cases hr:r < 2 ^ k
  · rw [ite_eq_left hr,ite_eq_left hr]
    refine nodeLanes_congr (fun j hj => ?_) (fun j hj => ?_)
    · rw [slot_honest k xs h2,honestSlot,ite_eq_left hr,ite_eq_left hj,ite_eq_right (by omega)]
    · rw [slot_honest k xs h2,honestSlot,ite_eq_left hr,ite_eq_right (by omega),
        ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · rw [ite_eq_right hr,ite_eq_right hr]
    refine itemLanes_congr fun j hj => ?_
    rw [slot_honest k xs h2,honestSlot,ite_eq_right hr,ite_eq_left hj]
theorem rowOut_honest {xs:List Digest} (hn:xs.length=2 ^ k) {r:ℕ} (h1:1≤r)
    (h2:r < 2 ^ (k + 1)) {m:ℕ} (hm:m < 4) :
    rowOut k (honestStack k xs) r m=dLane (heapOf xs r) m:=by
  rw [rowOut,rowIn_honest k hn h1 h2,laneOf_eq _ hm,
    ← heapOf_eq_rows xs h1 (by rw [hn,← pow_succ']; exact h2)]
theorem honest_treeOk {xs:List Digest} (hn:xs.length=2 ^ k) :
    TreeOkAt k (honestStack k xs) (dataRoot xs) where
  left r h1 h2 m hm:=by
    rw [slot_honest k xs (by rw [pow_succ]; omega),honestSlot,ite_eq_left h2,ite_eq_left hm,
      ite_eq_right (by omega),rowOut_honest k hn (by omega) (by rw [pow_succ]; omega) hm]
  right r h2 m hm:=by
    rw [slot_honest k xs (by rw [pow_succ]; omega),honestSlot,ite_eq_left h2,
      ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,
      rowOut_honest k hn (by omega) (by rw [pow_succ]; omega) hm]
  root m hm:=by
    rw [slot_honest k xs (by positivity),honestSlot,ite_eq_left (by positivity:0 < 2 ^ k),
      ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,
      Nat.mul_zero,Nat.zero_add,heapOf_one hn]
theorem blocksOf_honest {xs:List Digest} (hn:xs.length=2 ^ k) :
    blocksOfAt k (honestStack k xs)=xs:=by
  refine List.ext_getElem (by rw [length_blocksOfAt,hn]) fun i hi _ => ?_
  have hi':i < 2 ^ k:=by rwa [length_blocksOfAt] at hi
  rw [getElem_blocksOfAt]
  refine digest_ext_dLane fun j hj => ?_
  rw [dLane_ofWords _ hj,slot_honest k xs (by rw [pow_succ]; omega),honestSlot,
    ite_eq_right (by omega),ite_eq_left hj,Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD,hn ▸ hi']
end Lvm6
end
