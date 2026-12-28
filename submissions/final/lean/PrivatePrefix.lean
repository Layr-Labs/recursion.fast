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
def fields := headerSlots.take 3 ++ List.replicate 12 (0,65) ++ seed14.flatMap pieceSlots ++ body Internal.slots 1 0 ++
  disk14.flatMap pieceSlots

theorem fields_length : fields.length = 1949 := by decide +kernel

theorem fields_good : fields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel

theorem fields_split : fields[39]? = some (55,1) ∧
    (fields.take 39 ++ fields.drop 40).contains (55,1) = false := by decide +kernel

def plan14 : SharedPlan :=
  ⟨fields,1949,461,fields_length,by decide,by decide,fields_good,fields_split⟩

theorem resources : WF plan14.code ∧ NoLoopT plan14.code ∧ hasOut plan14.code = false ∧
    sizeIR plan14.code ≤ 60682 ∧ ∀ t, cost plan14.code t ≤ 82902 := by
  obtain ⟨a,b,c,d,e⟩ := plan14.resources
  exact ⟨a,b,c,d.trans (by decide),fun t => (e t).trans (by decide)⟩

def tape (π : Proof) := concatBytes (fields.map (plan14.read π))

theorem read_word (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    {j : Nat} (hj : j < 1949) :
    let v := semXIR (extractorInput c π L).toArray plan14.code s
    rd v.M (denseBase+j) = toWord (ofLE (plan14.read π (fields[j]'(by rw [fields_length]; exact hj))).data.toList) :=
  plan14.read_word c π L s hp hs hz hj


def statementCopies := (List.range 4).map fun i => (false,i,denseBase+3+i)

def code : XIR := .seq plan14.code (cpsIR statementCopies)

theorem code_static : WF code ∧ NoLoopT code ∧ hasOut code = false ∧
    sizeIR code ≤ 72500 ∧ ∀ t, cost code t ≤ 99000 := by
  obtain ⟨a,b,c,d,e⟩ := resources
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
