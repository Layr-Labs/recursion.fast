import PrivateVerifier
import PackedExtChainRecover

-- Adapt the packed chain recovery to the shared front. The first
-- seven nonces consume 47 bits, leaving one bit of the next nonce
-- in the header. Its other five bits are in word 461.
namespace Packed674.Machine.Chain.Private
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

abbrev sharedAddr := denseBase + 39
def sharedRead (word : Nat) : XIR := .seq (recoverWord (64*word) 5 rE) (.blk [.const 211 (toWord sharedAddr)])
def sharedMix : XIR := .blk [.const 214 2,.op .mul rE 214 rE,.op .add rE 212 rE]
def patchShared (word : Nat) : XIR :=
  .seq (sharedRead word) (.seq (.load 212 211) (.seq sharedMix (.store 211 rE)))

theorem patchShared_static (word : Nat) : WF (patchShared word) ∧ NoLoopT (patchShared word) ∧ hasOut (patchShared word) = false ∧
    sizeIR (patchShared word) ≤ 80 ∧ ∀ t, cost (patchShared word) t ≤ 80 := by
  simp +decide [patchShared,sharedRead,sharedMix,WF,NoLoopT,cost,blkSteps,Prim.dst,hasOut,sizeIR,
    recoverWord,joinedWord,Nat.mul_mod_right,readAt,maskWord,rDenseTmp,rE,rA]

theorem patchShared_sem (word : Nat) (hw : word + 6 < 2^64) (I : Array Word) (s : St) (hs : Inv s.M) (hz : sharedAddr < s.M.size) :
    let t := semXIR I (patchShared word) s
    rd t.M sharedAddr = rd s.M sharedAddr + 2 * restoredValue I (64*word) 5 ∧
    ∀ z, regs ≤ z → z ≠ sharedAddr → rd t.M z = rd s.M z := by
  let a := semXIR I (recoverWord (64*word) 5 rE) s
  let b := semXIR I (sharedRead word) s
  let d := semXIR I (.load 212 211) b
  let e := semXIR I sharedMix d
  have ha : Inv a.M := inv_sem I (recoverWord_wf _ _ _ (by decide)) hs
  have hb : Inv b.M := inv_sem I (patchShared_static word).1.1 hs
  have ba : rd b.M 211 = toWord sharedAddr ∧ rd b.M rE = restoredValue I (64*word) 5 := by
    change rd (semXIR I (.blk [.const 211 (toWord sharedAddr)]) a).M 211 = _ ∧
      rd (semXIR I (.blk [.const 211 (toWord sharedAddr)]) a).M rE = _
    rw [kc_blk_rd (by simp [Prim.dst]) I a ha.1]
    simp only [kcEval]
    exact ⟨rfl,recoverWord_reads _ _ _ _ hs (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 64)]; omega)⟩
  have frameB := hframeK I (sharedRead word) s
    (show LoK (sharedRead word) from ⟨recoverWord_lo ..,by simp [LoK,Prim.dst,regs]⟩)
  obtain ⟨value,fd,hd⟩ := load_sem I b hb (d := 212) (by decide) (by decide) ba.1 (by decide)
  have he : Inv e.M := inv_sem I (patchShared_static word).1.2.2.1 hd
  have addr : rd e.M 211 = toWord sharedAddr :=
    (frame I sharedMix d (patchShared_static word).1.2.2.1 hd 211 (by decide)
      (by simp [sharedMix,Writes,Prim.dst,rE])).trans ((fd 211 (by decide)).trans ba.1)
  have result : rd e.M rE = rd s.M sharedAddr + 2 * restoredValue I (64*word) 5 := by
    have old : rd d.M 212 = rd s.M sharedAddr := value.trans (frameB _ (by decide))
    have high : rd d.M rE = restoredValue I (64*word) 5 := (fd _ (by decide)).trans ba.2
    unfold e sharedMix
    rw [kc_blk_rd (by simp [Prim.dst,rE]) I d hd.1]
    simp [kcEval,kcStep,upd,XOp.eval,rE] at old high ⊢
    rw [old,high]
  have fit : sharedAddr < e.M.size := by simp only [e,d,b,size_sem]; exact hz
  obtain ⟨put,fr,_⟩ := store_sem I e he (v := rE) (by decide) (by decide) addr (by decide)
    (by decide) fit
  refine ⟨put.trans result,?_⟩
  intro z hr hn
  exact (fr z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframeK I sharedMix d (by simp [sharedMix,LoK,Prim.dst,rE,regs]) z hr).trans
      ((fd z (by unfold regs at hr; omega)).trans (frameB z hr)))

structure SharedPlan where
  fields : List Slot
  count : Nat
  word : Nat
  len : fields.length = count
  room : count ≤ 2236
  bound : 64*word + 5 ≤ 8*shortFrontBytes
  good : fields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) = true
  split : fields[39]? = some (55,1) ∧ (fields.take 39 ++ fields.drop 40).contains (55,1) = false

namespace SharedPlan
variable (p : SharedPlan)

def code := XIR.seq (recoverList p.fields.zipIdx) (patchShared p.word)

def read (π : Proof) (s : Slot) : ByteArray :=
  if s = (55,1) then putLE64 (extractBitsNat π 55 1 + 2 * extractBitsNat π (64*p.word) 5)
    else inflateWord π s

theorem resources : WF p.code ∧ NoLoopT p.code ∧ hasOut p.code = false ∧
    sizeIR p.code ≤ 30*p.count+82 ∧ ∀ t, cost p.code t ≤ 41*p.count+82 := by
  obtain ⟨w,n,o,s,c⟩ := patchShared_static p.word
  unfold code
  refine ⟨⟨prefix_fold_wf _,w⟩,⟨noLoop_recoverList _,n⟩,?_,?_,?_⟩
  · simp [hasOut,hasOut_recoverList,o]
  · have h := size_recoverList_le p.fields.zipIdx
    rw [List.length_zipIdx,p.len] at h
    simp only [sizeIR]; omega
  · intro t
    have h := cost_recoverList p.fields.zipIdx t
    rw [List.length_zipIdx,p.len] at h
    have := c t
    simp only [cost]; omega

theorem fits (size : Nat) (h : denseBase + p.count ≤ size) :
    ∀ e ∈ p.fields.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp p.good _ (List.mem_of_getElem? he))
  rw [p.len] at hi
  unfold SlotFits
  have := p.room
  unfold denseBase shortFrontBytes at *
  rcases valid with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> exact ⟨by omega, by omega, by omega⟩

theorem unique_slots : (p.fields.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem cross_slot {j : Nat} {s : Slot} (he : p.fields[j]? = some s) : s = (55,1) ↔ j = 39 := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  constructor
  · intro h
    subst s
    by_contra hn
    have m : (55,1) ∈ p.fields.take 39 ++ p.fields.drop 40 := by
      rw [List.mem_append]
      by_cases hj' : j < 39
      · left; apply List.mem_of_getElem? (i := j)
        rwa [List.getElem?_take_of_lt hj']
      · right; apply List.mem_of_getElem? (i := j-40)
        rwa [List.getElem?_drop,Nat.add_sub_of_le (by omega)]
    have hit := List.contains_iff_mem.mpr m
    rw [p.split.2] at hit
    contradiction
  · rintro rfl
    exact Option.some.inj (he.symm.trans p.split.1)

theorem read_word (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + p.count ≤ s.M.size)
    {j : Nat} (hj : j < p.count) :
    let v := semXIR (extractorInput c π L).toArray p.code s
    rd v.M (denseBase+j) = toWord (ofLE (p.read π (p.fields[j]'(by rw [p.len]; exact hj))).data.toList) := by
  let I := (extractorInput c π L).toArray
  let t := semXIR I (recoverList p.fields.zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have enough : 39 < p.count := by rw [← p.len]; exact (List.getElem?_eq_some_iff.mp p.split.1).1
  have hroom : sharedAddr < t.M.size := by unfold t; rw [size_sem]; unfold sharedAddr; omega
  obtain ⟨eq,frame⟩ := patchShared_sem p.word (by have := p.bound; unfold shortFrontBytes at this; omega) I t ht hroom
  have hj' : j < p.fields.length := by rw [p.len]; exact hj
  let f := p.fields[j]
  have entry : p.fields[j]? = some f := List.getElem?_eq_getElem hj'
  have good := of_decide_eq_true (List.all_eq_true.mp p.good _ (List.mem_of_getElem? entry))
  have hit : rd t.M (denseBase+j) = restoredValue I f.1 f.2 :=
    recoverList_hit I p.fields.zipIdx s hs (p.fits _ hz) p.unique_slots (f,j) (List.mem_zipIdx_iff_getElem?.mpr entry)
  dsimp only
  rw [code,semXIR_seq]
  change rd (semXIR I (patchShared p.word) t).M (denseBase+j) = toWord (ofLE (p.read π f).data.toList)
  by_cases h : j = 39
  · have hf := (p.cross_slot entry).mpr h
    subst j
    rw [eq,hit,hf]
    have low := restored_slot_bits c π L hp 55 1 (by decide)
    have high := restored_slot_bits c π L hp (64*p.word) 5 (Or.inr ⟨by decide,p.bound⟩)
    unfold I
    simp only [read,low,high,inflateWord,ite_eq_right (by decide : 1 ≠ (65:Nat)),
      ite_eq_right (by decide : 5 ≠ (65:Nat)),ofLE_putLE64]
    simp [toWord]
    rw [ofLE_putLE64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add,BitVec.toNat_mul]
  · rw [frame _ (denseRegion_high _) (by unfold sharedAddr; omega),hit,read,
      ite_eq_right (mt (p.cross_slot entry).mp h)]
    exact restored_slot_bits c π L hp f.1 f.2 good

end SharedPlan

end Packed674.Machine.Chain.Private

namespace Packed674.Columns14.PrivatePrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

def body : List (Nat × Nat) → Nat → Nat → List Slot
  | [], _, _ => []
  | (n,w)::rest, word, bit =>
    let nonce := if bit+w ≤ 48 then (8+bit,w)
      else if 48 ≤ bit then (8*3688+(bit-48),w) else (55,1)
    raw word (2*n) ++ (if w = 0 then [] else [nonce]) ++
      body rest (word+2*n) (bit+w)

/-- Each opening nonce is now a contiguous slice within one of two rows. -/
def nonceSlot (b n : Nat) : Slot :=
  ((if b < 256 then 8*5208+b else 8*5464+(b-256)), n)

def pieces : List (Nat × Nat × Nat) → Nat → List PieceSpec
  | [], w => [(w,64,1851-w)]
  | (p,b,n)::xs, w =>
    let j := 471+p/8
    let s := nonceSlot b n
    (w,64,j-w) :: (s.1,s.2,1) :: pieces xs (j+1)

/-- The first 28 words of each row are on disk. Four zero words are restored.
The 1949-word chain window ends 66 field elements into the final polynomial. -/
def rows : List PieceSpec :=
  (List.range 15).flatMap fun i => [(623+32*i,64,28),(0,65,4)]

def seed14 : List PieceSpec := [(471,64,4),(41664,22,1),(476,64,12)]

def disk14 : List PieceSpec :=
  (pieces ((Trial.slots.drop 1).take 7) 488).dropLast ++ rows ++
    pieces ((Trial.slots.drop 8).take 12) 1103

-- Slots 3..6 will be filled from the statement on the extractor tape.
def frontFields (slots : List (Nat × Nat)) :=
  headerSlots.take 3 ++ List.replicate 12 (0,65) ++ seed14.flatMap pieceSlots ++ body slots 1 0

def normalFront := frontFields Internal.slots
def narrowFront := frontFields Internal.compactSlots
def tripleFront := frontFields Internal.tripleSlots
def commonFields := disk14.flatMap pieceSlots
def fields := normalFront ++ commonFields

theorem fields_length : fields.length = 1949 := by decide +kernel

theorem fields_good : fields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel

theorem fields_split : fields[39]? = some (55,1) ∧
    (fields.take 39 ++ fields.drop 40).contains (55,1) = false := by decide +kernel

def plan14 : SharedPlan :=
  ⟨fields,1949,461,fields_length,by decide,by decide,fields_good,fields_split⟩

def narrowFields := narrowFront ++ commonFields

theorem narrowFields_length : narrowFields.length = 1949 := by decide +kernel

theorem narrowFields_good : narrowFields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel

theorem narrowFields_split : narrowFields[39]? = some (55,1) ∧
    (narrowFields.take 39 ++ narrowFields.drop 40).contains (55,1) = false := by decide +kernel

def narrowPlan : SharedPlan :=
  ⟨narrowFields,1949,461,narrowFields_length,by decide,by decide,narrowFields_good,narrowFields_split⟩

def tripleFields := tripleFront ++ commonFields

theorem tripleFields_length : tripleFields.length = 1949 := by decide +kernel

theorem tripleFields_good : tripleFields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel

theorem tripleFields_split : tripleFields[39]? = some (55,1) ∧
    (tripleFields.take 39 ++ tripleFields.drop 40).contains (55,1) = false := by decide +kernel

def triplePlan : SharedPlan :=
  ⟨tripleFields,1949,461,tripleFields_length,by decide,by decide,tripleFields_good,tripleFields_split⟩

/-- Bit 6 at proof byte 3767 selects the literal-zero transport. -/
def literalFlag (π : Proof) : Word :=
  toWord (ofLE (inflateWord π (30142,1)).data.toList)

-- The top two bits select the width plan. Both 10 and 11 select the
-- two-bit saving. The 01 format includes the literal-zero transport.
def flag (p : Proof) : Word := toWord (ofLE (inflateWord p (30143,1)).data.toList)

def chosen (p : Proof) : SharedPlan :=
  if flag p = 0 then (if literalFlag p = 0 then plan14 else triplePlan) else narrowPlan

theorem chosen_count (p : Proof) : (chosen p).count = 1949 := by
  unfold chosen
  split
  · split <;> rfl
  · rfl

theorem chosen_length (p : Proof) : (chosen p).fields.length = 1949 :=
  (chosen p).len.trans (chosen_count p)

def selectCode : XIR := recoverWord 30143 1 rE

def secondCode : XIR := recoverWord 30142 1 rE

-- Only the first 586 words depend on the layout. Execute one of three
-- front readers, then the shared 1363 words and split-nonce correction.
def commonCode : XIR :=
  .seq (recoverList (commonFields.zipIdx 586)) (patchShared 461)

def restoreCode : XIR :=
  .seq selectCode (.seq (.ite rE (recoverList narrowFront.zipIdx)
    (.seq secondCode (.ite rE (recoverList tripleFront.zipIdx)
      (recoverList normalFront.zipIdx)))) commonCode)

theorem select_static : WF selectCode ∧ NoLoopT selectCode ∧ hasOut selectCode = false ∧
    sizeIR selectCode ≤ 21 ∧ ∀ t, cost selectCode t ≤ 21 := by
  simp +decide [selectCode,recoverWord,joinedWord,readAt,maskWord,alignPair,WF,NoLoopT,cost,blkSteps,rA,rE,rDenseTmp,rDenseAux]

theorem second_static : WF secondCode ∧ NoLoopT secondCode ∧ hasOut secondCode = false ∧
    sizeIR secondCode ≤ 21 ∧ ∀ t, cost secondCode t ≤ 21 := by
  simp +decide [secondCode,recoverWord,joinedWord,readAt,maskWord,alignPair,WF,NoLoopT,cost,blkSteps,rA,rE,rDenseTmp,rDenseAux]

private theorem recover_size (xs : List Slot) (k : Nat) :
    sizeIR (recoverList (xs.zipIdx k)) = (xs.map recoveryCount).sum + 1 := by
  rw [size_recoverList,
      show (fun x : Slot × Nat => recoveryCount x.1) = recoveryCount ∘ Prod.fst from rfl,
      ← List.map_map,List.zipIdx_map_fst]

private theorem normal_len : normalFront.length = 586 := by decide +kernel
private theorem narrow_len : narrowFront.length = 586 := by decide +kernel
private theorem triple_len : tripleFront.length = 586 := by decide +kernel
private theorem triple_count : (tripleFront.map recoveryCount).sum = 8698 := by decide +kernel
private theorem common_len : commonFields.length = 1363 := by decide +kernel
private theorem normal_count : (normalFront.map recoveryCount).sum = 8684 := by decide +kernel
private theorem narrow_count : (narrowFront.map recoveryCount).sum = 8670 := by decide +kernel
private theorem common_count : (commonFields.map recoveryCount).sum = 16564 := by decide +kernel

theorem restore_delta : sizeIR restoreCode = sizeIR plan14.code + 17418 := by
  have e : sizeIR selectCode = 21 := by decide
  have q : sizeIR secondCode = 21 := by decide
  have f : sizeIR plan14.code = sizeIR (recoverList fields.zipIdx) + sizeIR (patchShared 461) + 1 := rfl
  rw [f,recover_size,fields,List.map_append,List.sum_append]
  simp only [restoreCode,commonCode,sizeIR,recover_size,normal_count,narrow_count,common_count,triple_count,e,q]
  omega

theorem resources : WF restoreCode ∧ NoLoopT restoreCode ∧ hasOut restoreCode = false ∧
    sizeIR restoreCode ≤ 42748 ∧ ∀ t, cost restoreCode t ≤ 80100 := by
  obtain ⟨a,b,c,_,e⟩ := select_static
  obtain ⟨a2,b2,c2,q,e2⟩ := second_static
  obtain ⟨u,v,w,d,f⟩ := patchShared_static 461
  refine ⟨⟨a,⟨prefix_fold_wf _,a2,prefix_fold_wf _,prefix_fold_wf _⟩,prefix_fold_wf _,u⟩,
      ⟨b,⟨noLoop_recoverList _,b2,noLoop_recoverList _,noLoop_recoverList _⟩,noLoop_recoverList _,v⟩,?_,?_,?_⟩
  · simp only [restoreCode,commonCode,hasOut,c,c2,w,hasOut_recoverList,Bool.or_self]
  · have h : sizeIR selectCode = 21 := by decide
    have t : sizeIR secondCode = 21 := by decide
    simp only [restoreCode,commonCode,sizeIR,recover_size,normal_count,narrow_count,common_count,triple_count,h,t]
    omega
  · intro t
    have n := cost_recoverList normalFront.zipIdx t
    have m := cost_recoverList narrowFront.zipIdx t
    have p := cost_recoverList tripleFront.zipIdx t
    rw [List.length_zipIdx,triple_len] at p
    specialize e2 t
    have z := cost_recoverList (commonFields.zipIdx 586) t
    rw [List.length_zipIdx,normal_len] at n
    rw [List.length_zipIdx,narrow_len] at m
    rw [List.length_zipIdx,common_len] at z
    specialize e t
    specialize f t
    simp only [restoreCode,commonCode,cost]
    omega

private theorem recover_append (xs ys : List (Slot × Nat)) (I : Array Word) (s : St) :
    semXIR I (recoverList (xs ++ ys)) s =
      semXIR I (recoverList ys) (semXIR I (recoverList xs) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨item,j⟩ := x
    exact ih (semXIR I (recoverSlot j item) s)

private theorem head_tail (a : List Slot) (h : a.length = 586) (q : SharedPlan)
    (hf : q.fields = a ++ commonFields) (hw : q.word = 461) (I : Array Word) (s : St) :
    semXIR I commonCode (semXIR I (recoverList a.zipIdx) s) = semXIR I q.code s := by
  rw [SharedPlan.code,hf,hw,List.zipIdx_append,h,Nat.zero_add]
  simp only [commonCode,semXIR_seq,recover_append]

theorem restore_eq (I : Array Word) (s : St) :
    semXIR I restoreCode s = semXIR I (.seq selectCode (.ite rE narrowPlan.code
      (.seq secondCode (.ite rE triplePlan.code plan14.code)))) s := by
  simp only [restoreCode,semXIR_seq,semXIR_ite]
  split
  · split
    · exact head_tail normalFront normal_len plan14 rfl rfl I _
    · exact head_tail tripleFront triple_len triplePlan rfl rfl I _
  · exact head_tail narrowFront narrow_len narrowPlan rfl rfl I _

/-- Patch two words following an ordinary load. Use the same code for
the dense chain prefix and the first high block in the opening reader. -/
def repair (j : Nat) : XIR :=
  .seq (recoverWord 30142 1 rE)
    (.ite rE (.seq (recoverSlot j (0,65)) (recoverSlot (j+1) (0,65))) (.blk []))

theorem repair_static (j : Nat) : WF (repair j) ∧ NoLoopT (repair j) ∧
    hasOut (repair j) = false ∧ sizeIR (repair j) ≤ 64 ∧ ∀ t, cost (repair j) t ≤ 128 := by
  refine ⟨⟨recoverWord_wf _ _ _ (by decide),⟨recoverSlot_wf ..,recoverSlot_wf ..⟩,
    by simp [WF]⟩,⟨recoverWord_noLoop ..,⟨recoverSlot_noLoop ..,recoverSlot_noLoop ..⟩,
    by simp [NoLoopT]⟩, ?_⟩
  simp +decide [repair,recoverSlot,recoverWord,joinedWord,readAt,maskWord,alignPair,
    hasOut,sizeIR,cost,blkSteps]

private theorem repair_skip (I : Array Word) (st : St) : semXIR I (.blk []) st = st := by
  simp [semXIR,runPrims]

theorem repair_heap (I : Array Word) (s : St) (j : Nat)
    (hs : Inv s.M) (hz : denseBase+j+1 < s.M.size) (fit : denseBase+j+1 < 2^64)
    (z : Nat) (hr : regs ≤ z) :
    rd (semXIR I (repair j) s).M z =
      if restoredValue I 30142 1 ≠ 0 ∧ (z = denseBase+j ∨ z = denseBase+j+1)
      then 0 else rd s.M z := by
  let a := semXIR I (recoverWord 30142 1 rE) s
  let b := semXIR I (recoverSlot j (0,65)) a
  have ha : Inv a.M := inv_sem _ (recoverWord_wf _ _ _ (by decide)) hs
  have hb : Inv b.M := inv_sem _ (recoverSlot_wf ..) ha
  have fa : rd a.M z = rd s.M z := hframeK I _ s (recoverWord_lo ..) z hr
  have fb : rd b.M z = if z = denseBase+j then 0 else rd a.M z :=
    recoverSlot_heap I a j (0,65) ha (by decide) (by omega)
      (by unfold a; rw [size_sem]; omega) z hr
  have fc := recoverSlot_heap I b (j+1) (0,65) hb (by decide) (by omega)
    (by unfold b a; rw [size_sem,size_sem]; omega) z hr
  rw [repair,semXIR_seq,semXIR_ite,recoverWord_reads _ _ _ _ hs (by decide)]
  by_cases h : restoredValue I 30142 1 = 0
  · rw [ite_eq_left h,repair_skip,ite_eq_right (fun H => H.1 h)]
    exact fa
  · rw [ite_eq_right h,semXIR_seq]
    change rd (semXIR I (recoverSlot (j+1) (0,65)) b).M z = _
    rw [fc,fb,fa,← Nat.add_assoc]
    have zero : restoredValue I (0,65).1 (0,65).2 = 0 := rfl
    rw [zero]
    by_cases e : z = denseBase + j + 1
    · rw [ite_eq_left e,ite_eq_left ⟨h,.inr e⟩]
    · rw [ite_eq_right e]
      by_cases f : z = denseBase + j
      · rw [ite_eq_left f,ite_eq_left ⟨h,.inl f⟩]
      · rw [ite_eq_right f,ite_eq_right (by simp [e,f])]

theorem repair_read (c : Digest) (π : Proof) (L : Log) (s : St) (j : Nat)
    (hp : shortFrontBytes + 16 ≤ π.size)
    (hs : Inv s.M) (hz : denseBase+j+1 < s.M.size) (fit : denseBase+j+1 < 2^64)
    (z : Nat) (hr : regs ≤ z) :
    rd (semXIR (extractorInput c π L).toArray (repair j) s).M z =
      if literalFlag π ≠ 0 ∧ (z = denseBase+j ∨ z = denseBase+j+1)
      then 0 else rd s.M z := by
  rw [repair_heap _ _ _ hs hz fit z hr]
  have eq : restoredValue (extractorInput c π L).toArray 30142 1 = literalFlag π :=
    restored_slot_bits c π L hp 30142 1 (by decide)
  rw [eq]

/-- Dense slot 586 starts at physical word 488. Physical words 603
and 604 therefore occupy slots 701 and 702. -/
def decodedFields (π : Proof) : List Slot :=
  if literalFlag π = 0 then (chosen π).fields
  else ((chosen π).fields.set 701 (0,65)).set 702 (0,65)

theorem decoded_length (π : Proof) : (decodedFields π).length = 1949 := by
  unfold decodedFields
  split <;> simp only [List.length_set,chosen_length]

def decodedCode : XIR := .seq restoreCode (repair 701)

theorem decoded_resources : WF decodedCode ∧ NoLoopT decodedCode ∧ hasOut decodedCode = false ∧
    sizeIR decodedCode ≤ 42822 ∧ ∀ t, cost decodedCode t ≤ 80300 := by
  obtain ⟨a,b,c,d,e⟩ := resources
  obtain ⟨f,g,h,i,j⟩ := repair_static 701
  refine ⟨⟨a,f⟩,⟨b,g⟩,?_,?_,?_⟩
  · simp only [decodedCode,hasOut,c,h,Bool.or_self]
  · simp only [decodedCode,sizeIR]; omega
  · intro t
    specialize j t
    specialize e t
    simp only [decodedCode,cost]; omega

def tape (π : Proof) := concatBytes ((decodedFields π).map ((chosen π).read π))

attribute [local irreducible] plan14 narrowPlan fields narrowFields semXIR

theorem read_word (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    {j : Nat} (hj : j < 1949) :
    let v := semXIR (extractorInput c π L).toArray restoreCode s
    rd v.M (denseBase+j) = toWord (ofLE ((chosen π).read π
      ((chosen π).fields[j]'(by rw [chosen_length]; exact hj))).data.toList) := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I selectCode s
  have hu : Inv u.M := inv_sem I select_static.1 hs
  have zu : denseBase + 1949 ≤ u.M.size := by
    unfold u
    rw [size_sem]
    exact hz
  have hr : rd u.M rE = flag π :=
    (recoverWord_reads I s 30143 1 hs (by decide)).trans
      (restored_slot_bits c π L hp 30143 1 (by decide))
  let v := semXIR I secondCode u
  have hv : Inv v.M := inv_sem I second_static.1 hu
  have zv : denseBase + 1949 ≤ v.M.size := by
    unfold v
    rw [size_sem]
    exact zu
  have hr2 : rd v.M rE = literalFlag π :=
    (recoverWord_reads I u 30142 1 hu (by decide)).trans
      (restored_slot_bits c π L hp 30142 1 (by decide))
  have applyPlan (x : St) (hx : Inv x.M) (zx : denseBase + 1949 ≤ x.M.size) :
      rd (semXIR I (chosen π).code x).M (denseBase+j) =
        toWord (ofLE ((chosen π).read π
          ((chosen π).fields[j]'(by rw [chosen_length]; exact hj))).data.toList) :=
    (chosen π).read_word c π L x hp hx (by rw [chosen_count]; exact zx)
      (j := j) (by rw [chosen_count]; exact hj)
  dsimp only
  rw [restore_eq,semXIR_seq,semXIR_ite,hr]
  by_cases h : flag π = 0
  · rw [ite_eq_left h,semXIR_seq,semXIR_ite,hr2]
    have e := applyPlan v hv zv
    by_cases h2 : literalFlag π = 0
    · rw [ite_eq_left h2]
      have eq : chosen π = plan14 := by simp only [chosen,h,h2,↓reduceIte]
      rw [← eq]
      exact e
    · rw [ite_eq_right h2]
      have eq : chosen π = triplePlan := by simp only [chosen,h,h2,↓reduceIte]
      rw [← eq]
      exact e
  · rw [ite_eq_right h]
    have eq : chosen π = narrowPlan := by simp only [chosen,h,↓reduceIte]
    rw [← eq]
    exact applyPlan u hu zu

theorem decoded_read (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    {j : Nat} (hj : j < 1949) :
    let v := semXIR (extractorInput c π L).toArray decodedCode s
    rd v.M (denseBase+j) = toWord (ofLE ((chosen π).read π
      ((decodedFields π)[j]'(by rw [decoded_length]; exact hj))).data.toList) := by
  dsimp only
  rw [decodedCode,semXIR_seq,repair_read c π L _ _ hp (inv_sem _ resources.1 hs)
    (by rw [size_sem]; omega) (by decide) _ (denseRegion_high _),
    read_word c π L s hp hs hz hj]
  by_cases flag : literalFlag π = 0
  · simp only [decodedFields,flag,ne_eq,not_true_eq_false,false_and,↓reduceIte]
  · have zero : toWord (ofLE ((chosen π).read π (0,65)).data.toList) = 0 := by
      rw [SharedPlan.read,ite_eq_right (by decide),inflateWord,ite_eq_left rfl,ofLE_putLE64]
      rfl
    simp only [decodedFields,flag,↓reduceIte]
    by_cases a : 702 = j
    · subst j
      rw [List.getElem_set_self,zero,ite_eq_left ⟨flag,.inr rfl⟩]
    · rw [List.getElem_set_ne a]
      by_cases b : 701 = j
      · subst j
        rw [List.getElem_set_self,zero,ite_eq_left ⟨flag,.inl rfl⟩]
      · rw [List.getElem_set_ne b,ite_eq_right (by omega)]

def statementCopies := (List.range 4).map fun i => (false,i,denseBase+3+i)

def code : XIR := .seq decodedCode (cpsIR statementCopies)

theorem code_static : WF code ∧ NoLoopT code ∧ hasOut code = false ∧
    sizeIR code ≤ 72500 ∧ ∀ t, cost code t ≤ 99000 := by
  obtain ⟨a,b,c,d,e⟩ := decoded_resources
  refine ⟨⟨a,wf_cpsIR _⟩,⟨b,noLoopT_cpsIR _⟩,?_,?_,?_⟩
  · simp [code,hasOut,c,hasOut_cpsIR]
  · have h := sizeIR_cpsIR statementCopies
    rw [show statementCopies.length = 4 by decide] at h
    simp only [code,sizeIR]; omega
  · intro t
    have h := cost_cpsIR t statementCopies
    rw [show statementCopies.length = 4 by decide] at h
    specialize e t
    simp only [code,cost]; omega

def virtualPrefix (pi front : Proof) :=
  front.extract 0 120 ++ pi.extract 3768 3904 ++ front.extract 120 4552 ++ pi.extract 3904 14808

end Packed674.Columns14.PrivatePrefix
