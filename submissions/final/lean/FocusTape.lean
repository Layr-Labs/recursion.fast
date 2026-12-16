import FocusSort
import FocusLanes
namespace Lvm.Bip
open RecursionFast Lvm.X Lvm6.FocusWire
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
def focusChild (b : ℕ) (q : ByteArray) (side : ℕ) : Digest :=
  masked b (if side = 0 then xWin q 0 else xWin q 32)
theorem bits_range (tree d : ℕ) (ht : tree < 3) (hd : d ≤ mchgTreeHt tree) :
    128 ≤ bits tree d := by
  have all : ∀ t : Fin 3, ∀ k : Fin 27, k.val ≤ mchgTreeHt t.val → 128 ≤ bits t.val k.val := by decide +kernel
  exact all ⟨tree,ht⟩ ⟨d,by have := mchgTreeHt_le26 ht; omega⟩ hd

def mchgFindEntry (Lc : Log) (isInt : Bool) (tree d j : ℕ) (t : Digest) : Option (ByteArray × Digest) :=
  Lc.find? (mchgEntryPred isInt tree d j t)

def readStepMchg (tree d H : ℕ) (Lc : Log) (p : ℕ) (t : Digest) : Option Digest :=
  (mchgFindEntry Lc true tree d (p / 2 ^ (H - d)) t).map fun e =>
    focusChild (bits tree (d + 1)) e.1 (p / 2 ^ (H - 1 - d) % 2)

def followPathMchg (tree H : ℕ) (Lc : Log) : ℕ → ℕ → Digest → Option Digest
  | 0, _, t => some t
  | n + 1, p, t => (readStepMchg tree (H - (n + 1)) H Lc p t).bind (followPathMchg tree H Lc n p)

def projectedReadMchg (tree H : ℕ) (Lc : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ H]?).bind fun v =>
    ((followPathMchg tree H Lc H p v).bind (mchgFindEntry Lc false tree H p)).map fun e => xQb e.1

private theorem ofLE_five (b0 b1 b2 b3 b4 : UInt8) :
    ofLE [b0, b1, b2, b3, b4] = b0.toNat + 256 * ofU32LE b1 b2 b3 b4 := by
  simp only [ofLE, List.foldr, ofU32LE]; ring

private theorem packBytes_mchgHdr5 (q : ByteArray)
    (hsz : q.size = 69 ∨ q.size = 349 ∨ q.size = 261) :
    (packBytes q.data.toList).getD (q.size / 8) 0 = mchgHdr5OfQuery q := by
  have h5 : 5 ≤ q.size := by rcases hsz with h | h | h <;> omega
  have hdiv : q.size = 8 * (q.size / 8) + 5 := by rcases hsz with h | h | h <;> omega
  rw [cr_pk_getD']
  have ho : q.data.size - 5 = 8 * (q.size / 8) := by change q.size - 5 = _; omega
  have hslice : (q.data.toList.drop (8 * (q.size / 8))).take 8 =
      [q.data[q.data.size - 5]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega)] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data,
        List.length_cons, List.length_nil]
      omega
    · intro i hi _
      have hi5 : i < 5 := by simp at hi; omega
      simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1; omega
  rw [hslice, ofLE_five]
  unfold mchgHdr5OfQuery mchgHdr5Parts
  rw [dite_eq_left h5]
  dsimp only
  unfold hdr5Word toWord
  have hnid : ofU32LE (q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega)) < 2 ^ 32 := by
    unfold ofU32LE
    have h1 := UInt8.toNat_lt (q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega))
    have h2 := UInt8.toNat_lt (q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega))
    have h3 := UInt8.toNat_lt (q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega))
    have h4 := UInt8.toNat_lt (q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega))
    omega
  rw [Nat.mod_eq_of_lt hnid]
def suffix5 (q : ByteArray) := q.data.toList.drop (q.size-5)
lemma hdr_little (q : ByteArray) (sz : q.size = 69 ∨ q.size = 261) :
    mchgHdr5OfQuery q = toWord (little (suffix5 q)) := by
  rw [← packBytes_mchgHdr5 q (by tauto),cr_pk_getD',little_ofLE,
      show 8*(q.size/8) = q.size-5 by omega,List.take_of_length_le (by simp;omega)]
  rfl

lemma header_little {t d j : ℕ} (ht : t < 3) (hd : d ≤ 26) (hj : j < 2^d) (i : Bool) :
    toWord (little (header t d j (!i)).data.toList) =
      hdr5Word (focusTag i t d) (mchgNodeId t d j) := by
  let n := mchgNodeId t d j
  have hn : n < 2^32 := mchgNodeId_lt t d j ht hd hj
  have enc : little [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8] = n := by
    simp only [little,Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  have eq : (header t d j (!i)).data.toList =
      (focusTag i t d) :: [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8] := by
    cases i <;> rfl
  rw [eq,little,enc,hdr5Word,Nat.mod_eq_of_lt hn]
  rfl

lemma valid_width {t d : ℕ} (ht : t < 3) (hd : d ≤ 26-t) : 160 < bits t d ∧ bits t d ≤ 256 := by
  have all : ∀ x : Fin 3, ∀ y : Fin 27, y.val ≤ 26-x.val →
      160 < bits x.val y.val ∧ bits x.val y.val ≤ 256 := by decide +kernel
  exact all ⟨t,ht⟩ ⟨d,by omega⟩ hd

lemma tag_width {t d : ℕ} (ht : t < 3) (hd : d ≤ 26-t) (j : ℕ) (i : Bool) :
    hdrWidth ((hdr5Word (focusTag i t d) j).toNat % 128) = bits t d := by
  have h := valid_width ht hd
  unfold hdr5Word focusTag hdrWidth
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.toUInt8,UInt8.toNat_ofNat',BitVec.toNat_ofNat] <;>
    split_ifs <;> omega
theorem exact_entry {t d j : ℕ} (ht : t < 3) (hd : d ≤ 26-t) (hj : j < 2^d)
    (i : Bool) (a : Digest) (e : ByteArray × Digest) :
    mchgEntryPred i t d j a e = true ↔
      e.1.size = (if i then 69 else 261) ∧ suffix5 e.1 = (header t d j (!i)).data.toList ∧
      masked (bits t d) e.2 = a := by
  have st : mchgSortTag i t ≤ 2 := by cases i <;> simp [mchgSortTag]
  have tag : toWord (sortTagLen e.1.size) = toWord (mchgSortTag i t) ↔
      e.1.size = (if i then 69 else 261) := by
    rw [← BitVec.toNat_inj,toNat_toWord (by have := sortTagLen_lt e.1.size; omega),
        toNat_toWord (by omega),sortTagLen_eq_mchg st]
    cases i <;> rfl
  simp only [mchgEntryPred,decide_eq_true_eq,tapeKey,List.cons.injEq,tag]
  apply and_congr_right
  intro len
  have sz : e.1.size = 69 ∨ e.1.size = 261 := by split at len <;> tauto
  rw [ite_eq_left (by tauto : e.1.size = 69 ∨ e.1.size = 349 ∨ e.1.size = 261)]
  have he : mchgHdr5OfQuery e.1 = hdr5Word (focusTag i t d) (mchgNodeId t d j) ↔
      suffix5 e.1 = (header t d j (!i)).data.toList := by
    rw [hdr_little _ sz,← header_little ht (by omega) hj]
    have hl : (suffix5 e.1).length = 5 := by simp [suffix5];omega
    have hr : (header t d j (!i)).data.toList.length = 5 := rfl
    have bound (x : List UInt8) (hx : x.length = 5) : little x < 2^64 := by
      have h := little_bound x
      rw [hx] at h;omega
    rw [← BitVec.toNat_inj,toNat_toWord (bound _ hl),toNat_toWord (bound _ hr)]
    exact ⟨little_inj (hl.trans hr.symm),congrArg little⟩
  rw [← he]
  apply and_congr_right
  intro hh
  rw [hh,mchgMask2Word,mchgMaskWord,tag_width ht hd]
  rw [pack_masked e.2 (bits t d) (by have := valid_width ht hd;omega)]
  exact ⟨packBytes_digest_inj,fun h => by rw [h]⟩
#print axioms exact_entry
end Lvm.Bip
