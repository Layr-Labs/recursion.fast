import PrivateReplay
import PrivatePipeline
import Batteries.Tactic.OpenPrivate
open private Packed674.Layer.mchgHdr5Parts_toQ_append from PackedIndexKeys
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Lvm.FS (Bytes toQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log}
theorem trial_node_range (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) :
    l.idx * 2^29 + i < 2^32 := by
  cases l <;> simp [idx,Columns14.Trial.sites] at * <;> omega

theorem trial_index_parts (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (prefixBytes : ByteArray) :
    mchgHdr5Parts (prefixBytes ++ (Columns14.Trial.header l) i) = some (l.trialTag i,l.idx * 2^29 + i) := by
  have eq : prefixBytes ++ (Columns14.Trial.header l) i =
      toQ (prefixBytes.data.toList ++ hdr5Bytes (l.trialTag i) (l.idx * 2^29 + i)) := by
    apply ByteArray.ext
    simp [Columns14.Trial.header,toQ]
  rw [eq]
  exact Packed674.Layer.mchgHdr5Parts_toQ_append _ _ _ (trial_node_range l i hi)

theorem trial_index_keys (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ (Columns14.Trial.header l) i) = hdr5Word (l.trialTag i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ (Columns14.Trial.header l) i) = (Columns14.Trial.width l) i := by
  delta mchgWidthOfQuery
  rw [mchgHdr5OfQuery,trial_index_parts l i hi]
  refine ⟨rfl,?_⟩
  have hw := Columns14.Trial.width_ok l i
  have hz : mchgDropBits (Columns14.Trial.width l i) < 32 := by
    unfold mchgDropBits mchgBitWidth
    split <;> omega
  dsimp only
  unfold trialTag
  dsimp only
  rw [ite_eq_right (by omega)]
  have hmod : ((if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i)).toUInt8.toNat =
      (if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i) := by
    change (((if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i)) % 256) = _
    split <;> omega
  have hval : 128 ≤ (if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i) ∧
      (if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i) < 192 := by
    split <;> omega
  have hdrop : ((if i ≥ Columns14.Trial.sites l then 160 else 128) +
      mchgDropBits (Columns14.Trial.width l i)) % 32 =
      mchgDropBits (Columns14.Trial.width l i) := by
    split <;> omega
  rw [hmod]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [hdrop]
  unfold mchgBwOfDrop mchgDropBits mchgBitWidth
  generalize Columns14.Trial.width l i = w at hw ⊢
  rcases hw with ⟨lo, hi⟩ | rfl | rfl
  · have hlt : w < 23 := by omega
    simp only [hlt, ↓reduceIte]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · decide
  · decide

theorem trial_leaf_depth (l : Layer) (p : Nat) (hp : p < (Columns14.Trial.sites l)) :
    ((Columns14.Trial.leaf l) p).log2 = if p < (Columns14.Trial.deep l) then (Columns14.Trial.depth l) else (Columns14.Trial.depth l)-1 := by
  have hpos := (trial_leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [Columns14.Trial.sites] at hpos <;> omega)).mpr
  unfold Columns14.Trial.leaf
  split <;> cases l <;> simp [Columns14.Trial.deep,Columns14.Trial.sites,Columns14.Trial.depth] at * <;> omega

theorem trial_tape_answer {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat)
    (hHdr : mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.trialTag i) (l.idx * 2^29 + i)) :
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg ((Columns14.Trial.width l) i) L[k].2) := by
  have hw := Columns14.Trial.width_ok l i
  have good : Columns14.Trial.width l i < 23 ∨ Columns14.Trial.width l i = 31 ∨
      Columns14.Trial.width l i = 32 := by omega
  have low : (hdr5Word (l.trialTag i) (l.idx * 2^29 + i)).toNat % 256 = (l.trialTag i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (l.trialTag i)
    have hlt : (l.trialTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : mchgMask64Byte ((l.trialTag i).toNat) =
      (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< mchgDropBits (Columns14.Trial.width l i) := by
    have hz : mchgDropBits (Columns14.Trial.width l i) < 32 := by
      unfold mchgDropBits mchgBitWidth
      split <;> omega
    unfold trialTag
    dsimp only
    rw [ite_eq_right (by omega)]
    unfold mchgMask64Byte
    have hmod : ((if i ≥ Columns14.Trial.sites l then 160 else 128) +
        mchgDropBits (Columns14.Trial.width l i)).toUInt8.toNat =
        (if i ≥ Columns14.Trial.sites l then 160 else 128) +
        mchgDropBits (Columns14.Trial.width l i) := by
      change (((if i ≥ Columns14.Trial.sites l then 160 else 128) +
        mchgDropBits (Columns14.Trial.width l i)) % 256) = _
      split <;> omega
    rw [hmod]
    by_cases hc : i ≥ Columns14.Trial.sites l
    · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right hc, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
  have early (b : Nat) (v : Word) :
      wordLabelMchg2 (Columns14.Trial.width l i) v = v &&& mchgMask2_64 b := by
    rw [wordLabelMchg2,ite_eq_right (by omega)]
    have same : mchgMask2_64 b = BitVec.allOnes 64 := by
      unfold mchgMask2_64
      split <;> decide
    rw [same,BitVec.and_allOnes]
  unfold ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_1bit_digest good]
  unfold lanesLabelMchg mchgMask2Word mchgMaskWord
  rw [low,mask,wordLabelMchg_1bit_eq_mask good,← early]
  rfl

-- The old metadata parser fixes the Columns14.Trial.leaf depth. Establish the key
-- directly from the packed suffix at either depth instead.
theorem trial_tape_keys {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (q : ByteArray)
    (he : L[k].1 = q ++ (Columns14.Trial.header l) i) (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf) ∧
    mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.trialTag i) (l.idx * 2^29 + i) ∧
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg ((Columns14.Trial.width l) i) L[k].2) := by
  have sz : ((Columns14.Trial.header l) i).size = 5 := by simp [Columns14.Trial.header,ByteArray.size]
  have hsz : L[k].1.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) + 5 := by
    rw [he,ByteArray.size_append,hlen,sz]
  have hlen' : IsMerkleSize L[k].1.size := by
    rw [hsz]; exact l.trial_merkleSize i
  have hHdr := mchgHdrKey_entry4 c π L hs hq ht hk
  rw [ite_eq_left hlen'.index_sizes,he,(trial_index_keys l i hi q).1] at hHdr
  refine ⟨?_,hHdr,?_⟩
  · rw [tagW_entry4 c π L hs hq ht hk,hsz]; split <;> cases l <;> rfl
  exact trial_tape_answer c π L hs hq ht hk l i hHdr
theorem trial_lookup_present {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (l.trialTag i) (l.idx * 2^29+i))
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ (Columns14.Trial.header l) i)
    (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg ((Columns14.Trial.width l) i) (L[k]'(lt_trans hkj hjSep)).2)) :
    let st := if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    ∃ j ≤ k, ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L j) ∧
      keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) := by
  classical
  have hk := lt_trans hkj hjSep
  let st := if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf
  let hdr := hdr5Word (l.trialTag i) (l.idx * 2^29+i)
  let t := trimMchg ((Columns14.Trial.width l) i) L[k].2
  let key := fun j => keyPrefixT (crTape c π L) (toWord (posE4 pL L j))
  obtain ⟨ht,hh,ha⟩ := trial_tape_keys c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  have target : key k = toWord st :: hdr :: packBytes t.toList := by
    unfold key keyPrefixT crTape
    rw [ht,hh,ha]
    rfl
  have existsKey : ∃ j, key j = key k := ⟨k,rfl⟩
  let j := Nat.find existsKey
  have hj : j ≤ k := Nat.find_min' existsKey rfl
  have matchKey : key j = key k := Nat.find_spec existsKey
  have first : ∀ j' < j, key j' ≠ toWord st :: hdr :: packBytes t.toList := by
    intro j' hlt
    rw [← target]
    exact Nat.find_min existsKey hlt
  obtain ⟨⟨b,hb,hlo,hfd,hpos⟩,_⟩ := packed_lookup_first hbX hbX2 hpL hpR hp64 hD hX
    st (by unfold st; split <;> cases l <;> decide) hdr jSep hjSep s hM hPL hSep hHdr hXs t hT
    j (lt_of_le_of_lt hj hkj) (matchKey.trans target) first
  exact ⟨j,hj,b,hb,hlo,hfd,hpos,matchKey⟩

theorem trial_key_match {pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hD : RdDom pL c π L) (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l))
    {j k : Nat} (hj : j < L.length) (hk : k < L.length) (q : ByteArray)
    (he : L[k].1 = q ++ (Columns14.Trial.header l) i)
    (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)
    (hm : keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        keyPrefixT (crTape c π L) (toWord (posE4 pL L k))) :
    L[j].1.size = L[k].1.size ∧ mchgHdr5OfQuery L[j].1 = mchgHdr5OfQuery L[k].1 ∧
      trimMchg ((Columns14.Trial.width l) i) L[j].2 = trimMchg ((Columns14.Trial.width l) i) L[k].2 := by
  obtain ⟨ht,hh,ha⟩ := trial_tape_keys c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  simp only [keyPrefixT,crTape,List.cons.injEq] at hm
  obtain ⟨st,hdr,ans⟩ := hm
  rw [tagW_entry4 c π L hD.hs hD.hq hD.ht hj,ht] at st
  have htj := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := sortTagLen_lt L[j].1.size; omega),
      toNat_toWord (by split <;> cases l <;> decide)] at htj
  have sz : ((Columns14.Trial.header l) i).size = 5 := by simp [Columns14.Trial.header,ByteArray.size]
  have len : L[j].1.size = L[k].1.size := by
    rw [he,ByteArray.size_append,hlen,sz]
    split at htj
    · simpa [targetLenMchg, *] using (sortTagLen_eq_mchg (st := 0) (by decide) _).mp htj
    · have h := (sortTagLen_eq_mchg (st := l.sortLeaf) (by cases l <;> decide) _).mp htj
      cases l <;> simp [targetLenMchg, sortLeaf, payloadSize, *]
  have hs : IsMerkleSize L[k].1.size := by
    rw [he,ByteArray.size_append,hlen,sz]; exact l.trial_merkleSize i
  refine ⟨len,?_,?_⟩
  · rw [mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hj,
        mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hk,len,ite_eq_left hs.index_sizes,ite_eq_left hs.index_sizes] at hdr
    exact hdr
  · rw [trial_tape_answer c π L hD.hs hD.hq hD.ht hj l i (hdr.trans hh),ha] at ans
    exact packBytes_digest_inj ans

def trial_Competing (l : Layer) (i : Nat) (L : Log) (q : ByteArray) (a : Digest) : Prop :=
  ∃ q' b, (q',b) ∈ L ∧ q' ≠ q ∧ q'.size = q.size ∧
    mchgHdr5OfQuery q' = mchgHdr5OfQuery q ∧
    trimMchg ((Columns14.Trial.width l) i) b = trimMchg ((Columns14.Trial.width l) i) a

theorem trial_lookup_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (l.trialTag i) (l.idx * 2^29+i))
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ (Columns14.Trial.header l) i)
    (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg ((Columns14.Trial.width l) i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ l.trial_Competing i (L.take k) (q ++ (Columns14.Trial.header l) i) (L[k]'(lt_trans hkj hjSep)).2) :
    let st := if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  obtain ⟨j,hj,b,hb,hlo,hfd,hpos,hm⟩ := trial_lookup_present hbX hbX2 hpL hpR hp64 hD hX
    l i hi jSep hjSep s hM hPL hSep hHdr hXs k hkj q he hlen hT
  have hk := lt_trans hkj hjSep
  have hjl := lt_of_le_of_lt hj hk
  obtain ⟨hs,hh,ha⟩ := trial_key_match hD l i hi hjl hk q he hlen hm
  have eq : L[j].1 = L[k].1 := by
    by_contra ne
    apply hu
    rw [← he]
    have lt : j < k := lt_of_le_of_ne hj (by intro h; subst j; exact ne rfl)
    have mem : L[j] ∈ L.take k := by
      have hh' : j < (L.take k).length := by simp; omega
      simpa only [List.getElem_take] using List.getElem_mem hh'
    exact ⟨_,_,mem,ne,hs,hh,ha⟩
  have jk : j = k := by
    have mapped : (L.map Prod.fst)[j]'(by simpa using hjl) = (L.map Prod.fst)[k]'(by simpa using hk) := by simpa using eq
    exact hd.getElem_inj_iff.mp mapped
  exact ⟨b,hb,hlo,hfd,jk ▸ hpos⟩
theorem trial_address_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (p shift : Nat) (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord ((Columns14.Trial.leaf l) p)) :
    let i := (Columns14.Trial.leaf l) p / 2^shift
    rd (semXIR I (l.address shift (l.trialTag i)) s).M rHdr =
      hdr5Word (l.trialTag i) (l.idx * 2^29+i) := by
  have hb := (l.trial_leaf_range p hp).2
  have hc : (Columns14.Trial.sites l) ≤ 16777216 := by cases l <;> decide
  have hdiv := Nat.div_le_self ((Columns14.Trial.leaf l) p) (2^shift)
  have hn := trial_node_range l ((Columns14.Trial.leaf l) p / 2^shift) (by omega)
  have h64 : (Columns14.Trial.leaf l) p < 2 ^ 64 := by omega
  have h8 : (Columns14.Trial.leaf l) p / 2^shift * 2^8 < 2^64 := by omega
  dsimp only
  rw [address,kc_blk_rd (by simp [Prim.dst,crK,rHdr]) I s hs.1]
  change XOp.add.eval (XOp.shl.eval (XOp.shr.eval (rd s.M crP) (toWord shift)) (toWord 8)) (toWord ((l.trialTag ((Columns14.Trial.leaf l) p / 2^shift)).toNat + 256*(l.idx*2^29))) = _
  rw [hreg,shr_toWord h64 hshift,shl_toWord (by decide : 8 < 64) h8,add_toWord]
  unfold hdr5Word toWord
  rw [Nat.mod_eq_of_lt hn]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem trial_seek_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*(Columns14.Trial.sites l)) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (p shift : Nat) (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord ((Columns14.Trial.leaf l) p)) (hid : (Columns14.Trial.leaf l) p / 2^shift = i)
    (tag : UInt8) (htag : tag = l.trialTag i)
    (st : Nat) (hst : st = if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf)
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ (Columns14.Trial.header l) i)
    (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg ((Columns14.Trial.width l) i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ l.trial_Competing i (L.take k) (q ++ (Columns14.Trial.header l) i) (L[k]'(lt_trans hkj hjSep)).2) :
    let s' := semXIR (crTape c π L) (l.seek shift tag st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  subst st tag
  let I := crTape c π L
  let a := l.address shift (l.trialTag i)
  have wf := (address_static l shift (l.trialTag i) 0).1
  have lo : Lo a := by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs]
  have high := hframe I a s lo
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf hM
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.trialTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := trial_address_sem l I s hM p shift hp hshift hreg
  dsimp only at hh
  rw [hid] at hh
  simp only [seek,semXIR_seq]
  apply trial_lookup_exact hbX hbX2 hpL hpR hp64 hD hX l i hi jSep hjSep
    (semXIR I a s) (inv_sem I wf hM) ((high pLAddr hpR).trans hPL)
    ((fr crSep (by simp)).trans hSep) hh (fun x hx =>
      (high (bX+x) (by omega)).trans (hXs x hx)) k hkj q he hlen _ hd hu
  rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]
  exact hT
theorem trial_fetch_exact (l : Layer) (r : Reader c π L) (s : St) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64) (hid : (Columns14.Trial.leaf l) p / 2^shift = i)
    (h : Ready r ((Columns14.Trial.leaf l) p) s) (tag : UInt8) (htag : tag = l.trialTag i)
    (st : Nat) (hst : st = if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf)
    (k : Nat) (hk : k < r.cutoff) (q : ByteArray)
    (he : (L[k]'(lt_trans hk r.hc)).1 = q ++ (Columns14.Trial.header l) i)
    (hlen : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)
    (ht : target s = lanes (trimMchg ((Columns14.Trial.width l) i) (L[k]'(lt_trans hk r.hc)).2))
    (hu : ¬ l.trial_Competing i (L.take k) (q ++ (Columns14.Trial.header l) i) (L[k]'(lt_trans hk r.hc)).2) :
    let t := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
    Ready r ((Columns14.Trial.leaf l) p) t ∧ rd t.M crX = toWord (posE4 r.start L k) ∧
      rd t.M crQn = toWord (L[k]'(lt_trans hk r.hc)).1.size := by
  have hi := lt_of_le_of_lt (hid ▸ Nat.div_le_self ((Columns14.Trial.leaf l) p) (2^shift) : i ≤ (Columns14.Trial.leaf l) p)
    (l.trial_leaf_range p hp).2
  obtain ⟨b,hb,hlo,hfd,hix⟩ := trial_seek_exact r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted
    l i hi r.cutoff r.hc s h.inv h.ptr h.sep p shift hp hshift h.position hid tag htag st hst
    h.ix k hk q he hlen ht r.unique hu
  let I := crTape c π L
  let a := l.seek shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek_static l shift tag st r.base r.slot 0).1
  have lo : LoK a := ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP,crOk,crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx
    · simp only [a,seek,Writes,not_or]
      refine ⟨(address_static l shift tag 0).2.2.2.2.2 x ?_ ?_,nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx <;>
        rcases hx with rfl|rfl|rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx,hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP,crOk,crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx'
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx'
      rcases hx' with rfl|rfl|rfl <;> simp +decide [crGet,Writes,Prim.dst]
  dsimp only
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm,?_,(low' crSep (by simp)).trans h.sep,?_,
    (low' crP (by simp)).trans h.position,(low' crOk (by simp)).trans h.ok⟩,hx,hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

def trial_Clear (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, (Columns14.Trial.leaf l) p / 2^shift = i → 0 < i →
    ∀ q a, JointBinding.Linked l root (L.take r.cutoff) i a →
      ∀ k, ∀ hk : k < r.cutoff, L[k]'(lt_trans hk r.hc) = (q ++ (Columns14.Trial.header l) i,a) →
      q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) →
      ¬ l.trial_Competing i (L.take k) (q ++ (Columns14.Trial.header l) i) a

theorem trial_inner_tag (l : Layer) (i : Nat) (hi : 0 < i) (hl : i < (Columns14.Trial.sites l)) :
    l.trialTag (2^i.log2) = l.trialTag i := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  have hlt : 2^i.log2 < (Columns14.Trial.sites l) := lt_of_le_of_lt h.1 hl
  have he : (2^i.log2 : Nat).log2 = i.log2 := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    rw [pow_succ]; constructor <;> omega
  simp only [trialTag,Columns14.Trial.width,he,ite_eq_right (not_le.mpr hlt),ite_eq_right (not_le.mpr hl)]

theorem trial_node_raw (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hi : 0 < i) (hl : i < (Columns14.Trial.sites l)) (hshift : shift+1 < 64)
    (hid : (Columns14.Trial.leaf l) p / 2^(shift+1) = i) {root : Digest} (hc : l.trial_Clear r root p)
    (x y d : Digest) (he : (ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ (Columns14.Trial.header l) i,d) ∈ L.take r.cutoff)
    (link : JointBinding.Linked l root (L.take r.cutoff) i d)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s)
    (ht : target s = lanes (trimMchg ((Columns14.Trial.width l) i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.trialTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r ((Columns14.Trial.leaf l) p) t ∧ target t =
      lanes (if (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 then x else y) := by
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
  have hq : q.size = if i < (Columns14.Trial.sites l) then 64 else l.payloadSize := by
    rw [ite_eq_left hl]; unfold q
    rw [ByteArray.size_append]
    change x.toArray.size + y.toArray.size = 64
    rw [x.size_toArray,y.size_toArray]
  have hp64 : (Columns14.Trial.leaf l) p < 2^64 := by
    have hc' : (Columns14.Trial.sites l) ≤ 16777216 := by cases l <;> decide
    have hb := (l.trial_leaf_range p hp).2
    clear * - hc' hb; omega
  obtain ⟨k,hk,hek⟩ := frozen_entry (r := r) he
  obtain ⟨hr,hx,_⟩ := trial_fetch_exact l r s p (shift+1) i hp hshift hid h
    _ (trial_inner_tag l i hi hl) 0 (by rw [ite_eq_left hl]) k hk q
    (congrArg Prod.fst hek) hq (by rw [hek]; exact ht)
    (by rw [hek]; exact hc _ i hid hi q d link k hk hek hq)
  dsimp only
  rw [semXIR_seq]
  refine ⟨hr.half_frame _ _,?_⟩
  rw [half_sem r _ _ _ k hr hp64 hshift (lt_trans hk r.hc) hx x y
    ((Columns14.Trial.header l) i) (congrArg Prod.fst hek)]

theorem trial_node_step (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hi : 0 < i) (hl : i < (Columns14.Trial.sites l)) (hshift : shift+1 < 64)
    (hid : (Columns14.Trial.leaf l) p / 2^(shift+1) = i) {root : Digest} (hc : l.trial_Clear r root p)
    (a b d : Digest) (he : ((Columns14.Trial.pair l) i a b,d) ∈ L.take r.cutoff)
    (link : JointBinding.Linked l root (L.take r.cutoff) i d)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s)
    (ht : target s = lanes (trimMchg ((Columns14.Trial.width l) i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.trialTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r ((Columns14.Trial.leaf l) p) t ∧ target t =
      lanes (trimMchg ((Columns14.Trial.width l) (2*i)) (if (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 then a else b)) := by
  unfold Columns14.Trial.pair at he
  dsimp only at he ⊢
  rw [apply_ite (trimMchg ((Columns14.Trial.width l) (2*i)))]
  exact trial_node_raw l r p shift i hp hi hl hshift hid hc _ _ d he link s h ht
theorem trial_walk_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (hp : p < (Columns14.Trial.sites l)) (root : Digest) (hc : l.trial_Clear r root p)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s) (ht : target s = lanes root)
    {i : Nat} {d : Digest} (link : JointBinding.Linked l root (L.take r.cutoff) i d)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) (hs : shift + i.log2 < 64)
    (hi : i < 2*(Columns14.Trial.sites l)) :
    let t := semXIR (crTape c π L) (l.trial_walk r.base r.slot shift i.log2) s
    Ready r ((Columns14.Trial.leaf l) p) t ∧ target t = lanes (trimMchg ((Columns14.Trial.width l) i) d) := by
  induction link generalizing shift with
  | top =>
    rw [show (1:Nat).log2 = 0 by decide,trial_walk,show (Columns14.Trial.width l) 1 = 32 from rfl,trimMchg_32]
    exact ⟨h,ht⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [trial_walk,semXIR_seq]
    have step := trial_node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_left (show (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 by omega)] at step
    exact step
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep := child_log i 1 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [trial_walk,semXIR_seq,trial_sibling_width l pos]
    have step := trial_node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_right (show ¬ (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 by omega)] at step
    exact step
theorem trial_leaf_tag (l : Layer) (p : Nat) (hp : p < (Columns14.Trial.sites l)) :
    l.trialTag (max (Columns14.Trial.sites l) (2^((Columns14.Trial.leaf l) p).log2)) = l.trialTag ((Columns14.Trial.leaf l) p) := by
  have hc : 0 < (Columns14.Trial.sites l) := by cases l <;> decide
  have hl := (l.trial_leaf_range p hp).1
  have h := (Nat.log2_eq_iff (lt_of_lt_of_le hc hl).ne').mp rfl
  have he : (max (Columns14.Trial.sites l) (2^((Columns14.Trial.leaf l) p).log2)).log2 = ((Columns14.Trial.leaf l) p).log2 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨le_max_right ..,by omega⟩
  simp only [trialTag,Columns14.Trial.width,he,ite_eq_left (le_max_left ..),ite_eq_left hl]

theorem trial_path_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (hc : l.trial_Clear r root p) (row : ByteArray) (op : l.trial_Opened root (L.take r.cutoff) p row)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s) (ht : target s = lanes root) :
    let u := semXIR (crTape c π L) (l.trial_path r.base r.slot ((Columns14.Trial.leaf l) p).log2) s
    Ready r ((Columns14.Trial.leaf l) p) u ∧ ∃ k, ∃ hk : k < L.length,
      L[k].1 = l.payload row ++ (Columns14.Trial.header l) ((Columns14.Trial.leaf l) p) ∧
      rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  obtain ⟨hp,hs,d,he,link⟩ := op
  have hd : ((Columns14.Trial.leaf l) p).log2 < 64 := by
    rw [trial_leaf_depth l p hp]; split <;> cases l <;> decide
  have ⟨hl,hu⟩ := l.trial_leaf_range p hp
  have id : (Columns14.Trial.leaf l) p / 2^0 = (Columns14.Trial.leaf l) p := by simp
  obtain ⟨hh,hv⟩ := trial_walk_sem l r p hp root hc s h ht link 0 id (by omega) hu
  obtain ⟨k,hk,hk'⟩ := frozen_entry (r := r) he
  have sz : (l.payload row).size = if (Columns14.Trial.leaf l) p < (Columns14.Trial.sites l) then 64 else l.payloadSize := by rw [ite_eq_right (not_lt.mpr hl),l.payload_size hs.1]
  obtain ⟨hu',hx,hn⟩ := trial_fetch_exact l r _ p 0 ((Columns14.Trial.leaf l) p) hp (by decide) id hh
    _ (trial_leaf_tag l p hp) l.sortLeaf (by rw [ite_eq_right (not_lt.mpr hl)]) k hk (l.payload row)
    (congrArg Prod.fst hk') sz (by rw [hk']; exact hv)
    (by rw [hk']; exact hc _ _ id link.positive (l.payload row) d link k hk hk' sz)
  dsimp only
  rw [trial_path,semXIR_seq]
  exact ⟨hu',k,lt_trans hk r.hc,congrArg Prod.fst hk',hx,hn⟩
structure trial_Reads (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray) : Prop where
  range : p < (Columns14.Trial.sites l)
  size : l.ValidRow row
  run : ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes root →
    let u := semXIR (crTape c π L) (l.trial_path r.base r.slot ((Columns14.Trial.leaf l) p).log2) s
    Ready r ((Columns14.Trial.leaf l) p) u ∧ ∃ k, ∃ hk : k < L.length, ∃ suffix : ByteArray,
      L[k].1 = l.payload row ++ suffix ∧ rd u.M crX = toWord (posE4 r.start L k) ∧
        rd u.M crQn = toWord L[k].1.size

theorem trial_reads_of_opened (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray)
    (op : l.trial_Opened root (L.take r.cutoff) p row) (hc : l.trial_Clear r root p) :
    l.trial_Reads r root p row := by
  refine ⟨op.1,op.2.1,fun s h ht => ?_⟩
  obtain ⟨hu,k,hk,eq,hx,hn⟩ := trial_path_sem l r p root hc row op s h ht
  exact ⟨hu,k,hk,_,eq,hx,hn⟩

theorem trial_read_row_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (root : Digest) (row : ByteArray)
    (op : l.trial_Reads r root p row)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s) (ht : target s = lanes root)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let depth := if p < (Columns14.Trial.deep l) then (Columns14.Trial.depth l) else (Columns14.Trial.depth l)-1
    let u := semXIR (crTape c π L) (l.trial_readRow r.base r.slot depth) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  let a := l.trial_path r.base r.slot ((Columns14.Trial.leaf l) p).log2
  obtain ⟨hr,k,hk,_,he,hx,hn⟩ := op.run s h ht
  obtain ⟨wf,lo,_,_,nw,_⟩ := trial_path_static l r.base r.slot ((Columns14.Trial.leaf l) p).log2 0
  have hw' := (frame I a s wf h.inv crWA (by decide) nw).trans hw
  obtain ⟨hm,hwa,wds,fr⟩ := copy_sem l r (semXIR I a s) hr.inv dst ha ha'
    (by rw [size_sem]; exact hsz) hw' k hk hx hn row _ he op.size
  dsimp only
  rw [← trial_leaf_depth l p op.range,trial_readRow,semXIR_seq,semXIR_ite,hr.ok,ite_eq_right (by decide)]
  exact ⟨hm,hwa,wds,fun y hy hout => (fr y hy hout).trans (hframeK I a s lo y hy)⟩

open Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
theorem trial_prepare_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M) (p : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hj : rd s.M cursor = toWord p) :
    let v := semXIR I l.trial_prepare s
    rd v.M crP = toWord ((Columns14.Trial.leaf l) p) ∧ rd v.M crOk = 1 ∧
    rd v.M crB = (if p < (Columns14.Trial.deep l) then 1 else 0) := by
  let a := XIR.blk [.const crOk 1,.const crK (toWord (Columns14.Trial.deep l)),.op .ltu crB cursor crK]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crOk,crK,crB]) hs
  have he : (Columns14.Trial.deep l) ≤ (Columns14.Trial.sites l) := by cases l <;> decide
  have hc : (Columns14.Trial.sites l) < 2^64 := by cases l <;> decide
  have cmp : (toWord p < toWord (Columns14.Trial.deep l)) ↔ p < (Columns14.Trial.deep l) := by
    rw [BitVec.lt_def,toNat_toWord (lt_trans hp hc),toNat_toWord (lt_of_le_of_lt he hc)]
  have flag : rd u.M crB = if p < (Columns14.Trial.deep l) then 1 else 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    change (if rd s.M cursor < toWord (Columns14.Trial.deep l) then (1:Word) else 0) = _
    simp only [hj,cmp]
  have put (b : Nat) :
      let v := semXIR I (offset b) u
      rd v.M crP = toWord (b+p) ∧ rd v.M crOk = 1 ∧
        rd v.M crB = if p < (Columns14.Trial.deep l) then 1 else 0 := by
    dsimp only
    rw [offset,kc_blk_rd (by simp [Prim.dst,crK,crP]) I u hm.1]
    change XOp.add.eval (toWord b) (rd u.M cursor) = _ ∧ rd u.M crOk = 1 ∧ rd u.M crB = _
    refine ⟨?_,?_,flag⟩ <;> unfold u a <;>
      rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    · change XOp.add.eval (toWord b) (rd s.M cursor) = _
      rw [hj,add_toWord]
    · rfl
  change let v := semXIR I (.ite crB (offset (2^(Columns14.Trial.depth l))) (offset ((Columns14.Trial.sites l)-(Columns14.Trial.deep l)))) u
         rd v.M crP = _ ∧ rd v.M crOk = 1 ∧ rd v.M crB = _
  dsimp only
  rw [semXIR_ite,flag,Columns14.Trial.leaf]
  by_cases h : p < (Columns14.Trial.deep l)
  · simpa only [ite_eq_left h,ite_eq_right (by decide : (1:Word) ≠ 0)] using put (2^(Columns14.Trial.depth l))
  · simpa only [ite_eq_right h,ite_true,show (Columns14.Trial.sites l)+p-(Columns14.Trial.deep l) = (Columns14.Trial.sites l)-(Columns14.Trial.deep l)+p by omega]
      using put ((Columns14.Trial.sites l)-(Columns14.Trial.deep l))

theorem trial_route_sem (l : Layer) (body : Nat → XIR) (I : Array Word) (s : St)
    (hs : Inv s.M) (p : Nat) (hp : p < (Columns14.Trial.sites l)) (hj : rd s.M cursor = toWord p) :
    semXIR I (l.trial_route body) s =
    semXIR I (body (if p < (Columns14.Trial.deep l) then (Columns14.Trial.depth l) else (Columns14.Trial.depth l)-1)) (semXIR I l.trial_prepare s) := by
  rw [trial_route,semXIR_seq,semXIR_ite,(trial_prepare_sem l I s hs p hp hj).2.2]
  split <;> simp

theorem trial_prepared (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat)
    (s : St) (h : Primed r root p s) (hp : p < (Columns14.Trial.sites l)) :
    let v := semXIR (crTape c π L) l.trial_prepare s
    Ready r ((Columns14.Trial.leaf l) p) v ∧ target v = lanes root ∧ rd v.M crWA = rd s.M crWA := by
  let I := crTape c π L
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := trial_prepare_static l 0
  have high := hframeK I _ s lo
  have low : ∀ z ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], rd (semXIR I l.trial_prepare s).M z = rd s.M z := by
    intro z hz
    apply frame I _ s wf h.inv
    · exact (by decide : ∀ j ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], j < regs) z hz
    · apply nw <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pos,ok,_⟩ := trial_prepare_sem l I s h.inv p hp h.position
  refine ⟨⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low _ (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),pos,ok⟩,
    ?_,low _ (by simp)⟩
  change target (semXIR I l.trial_prepare s) = _
  unfold target
  rw [low rQ0 (by simp),low rQ1 (by simp),low rQ2 (by simp),low rQ3 (by simp)]
  exact h.digest

theorem trial_routed_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (row : ByteArray) (op : l.trial_Reads r root p row)
    (s : St) (h : Primed r root p s)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let u := semXIR (crTape c π L) (l.trial_routedRead r.base r.slot) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  obtain ⟨hr,ht,hw'⟩ := trial_prepared l r root p s h op.range
  obtain ⟨hu,hn,hv,hf⟩ := l.trial_read_row_sem r p root row op _ hr ht dst ha ha'
    (by rw [size_sem]; exact hsz) (hw'.trans hw)
  dsimp only
  rw [trial_routedRead,trial_route_sem _ _ _ _ h.inv p op.range h.position]
  exact ⟨hu,hn,hv,fun y hy ho =>
    (hf y hy ho).trans (hframeK I _ s (trial_prepare_static l 0).2.1 y hy)⟩

structure trial_BatchInput (l : Layer) (k : Fin 3) (r : Reader c π L) (root : Digest)
    (pos : Fin (Rows.quota k) → Nat) (rows : Fin (Rows.quota k) → ByteArray) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  ptr : rd M r.slot = toWord r.start
  slot : r.slot < Samples.base
  base : XB.mem6B ≤ r.base
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M crSep = toWord (posE4 r.start L r.cutoff)
  rootWords : savedRoot M = lanes root
  positions : ∀ j, rd M (Rows.positions+j.val) = toWord (pos j)
  reads : ∀ j, l.trial_Reads r root (pos j) (rows j)

variable {l : Layer} {k : Fin 3} {r : Reader c π L} {root : Digest}
  {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray} {M : Mem}

theorem trial_batch_step (h : l.trial_BatchInput k r root pos rows M)
    (j : Nat) (s : St) (hj : j < Rows.quota k) (v : BatchState k rows M j s) :
    BatchState k rows M (j+1) (decS 196 (semXIR (crTape c π L)
      (.seq loadCursor (l.trial_routedRead r.base r.slot)) s)) := by
  let I := crTape c π L
  let u := semXIR I loadCursor s
  let a := l.trial_routedRead r.base r.slot
  let t := semXIR I a u
  rw [semXIR_seq]
  change BatchState k rows M (j+1) (decS 196 t)
  obtain ⟨wf,lo,_,_,nw⟩ := recall_static
  have high := hframeK I loadCursor s lo
  have low := frame I loadCursor s wf v.inv
  have hq := Rows.quota_bound k
  obtain ⟨_,hb,hp,_,he⟩ := Samples.limits k
  have hstep : Samples.start k (j+1) = Samples.start k j + 32 := Samples.start_step k j
  have last : Samples.start k j + 32 < XB.mem6B := by
    rw [← hstep]
    exact lt_of_le_of_lt (Samples.start_mono k hj) he
  have first : Samples.base ≤ Samples.start k j := Nat.le_add_right ..
  have addr : regs ≤ Rows.positions + j ∧ Rows.positions + j < Samples.base := by
    have : regs ≤ Rows.positions := by decide
    omega
  have small : XB.mem6B + 34 < 2^64 := by decide
  have ux : u.M.size = M.size := (size_sem ..).trans v.size
  obtain ⟨cur,inc,dig⟩ := recall_sem I s v.inv (Rows.positions+j) (by omega) v.pos
  have hu : Primed r root (pos ⟨j,hj⟩) u := by
    refine ⟨inv_sem I wf v.inv,?_,?_,?_,?_,?_⟩
    · exact (high _ r.hs).trans ((v.outside _ r.hs (.inl h.slot)).trans h.ptr)
    · exact (low crSep (by decide) (nw _ (.inr (by decide)))).trans
        ((v.regsEq crSep (by simp)).trans h.sep)
    · intro i hi
      have hbi := r.hb.trans (Nat.le_add_right r.base i)
      exact (high _ hbi).trans ((v.outside _ hbi (.inr (by have := h.base; omega))).trans (h.index i hi))
    · exact cur.trans ((v.outside _ addr.1 (.inl addr.2)).trans (h.positions ⟨j,hj⟩))
    · refine dig.trans (Eq.trans ?_ h.rootWords)
      simp only [savedRoot,v.regsEq 212 (by simp),v.regsEq 213 (by simp),
        v.regsEq 214 (by simp),v.regsEq 215 (by simp)]
  obtain ⟨ht,hd,words,fr⟩ := l.trial_routed_sem r _ root _ (h.reads ⟨j,hj⟩) u hu
    (Samples.start k j) (hb.trans first) (by omega) (by have := h.mem; omega)
    ((low crWA (by decide) (nw _ (.inl rfl))).trans v.dst)
  obtain ⟨wa,_,_,_,_,fa⟩ := l.trial_routed_static r.base r.slot 0
  have keep (z : Nat) (hz : 186 ≤ z) (hz' : z < regs) (hne : 196 ≠ z) :
      rd (decS 196 t).M z = rd u.M z :=
    (rd_decS hne t).trans (frame I a u wa hu.inv z hz' (fa z hz))
  have outside (z : Nat) (hz : regs ≤ z) (ho : z < Samples.start k j ∨ Samples.start k j + 32 ≤ z) :
      rd (decS 196 t).M z = rd s.M z :=
    (rd_decS (by unfold regs at hz; omega : 196 ≠ z) t).trans ((fr z hz ho).trans (high z hz))
  constructor
  · exact inv_decS (s := t) ht (by decide)
  · simp only [size_decS,t,size_sem,ux]
  · intro z hz
    refine (keep z ?_ ?_ ?_).trans ((low z ?_ (nw z (.inr ?_))).trans (v.regsEq z hz)) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [← Nat.add_assoc]
    exact (keep 197 (by decide) (by decide) (by decide)).trans inc
  · rw [hstep]
    exact (rd_decS (by decide : 196 ≠ crWA) t).trans hd
  · intro z hz ho
    exact (outside z hz (by omega)).trans (v.outside _ hz (by omega))
  · intro i hi n hn
    by_cases eq : i.val = j
    · have eq' : i = ⟨j,hj⟩ := Fin.ext eq
      subst i
      exact (rd_decS (i := Samples.start k j+n) (c := 196)
        (by unfold regs at hb; omega) t).trans (words n hn)
    · have hi' : i.val < j := by omega
      have hi'' := Samples.start_mono k (show i.val+1 ≤ j from hi')
      rw [Samples.start_step,Samples.width] at hi''
      have : Samples.base ≤ Samples.start k i.val := Nat.le_add_right ..
      exact (outside (Samples.start k i.val+n) ((hb.trans this).trans (Nat.le_add_right ..))
        (.inl (lt_of_lt_of_le (Nat.add_lt_add_left hn _) hi''))).trans (v.data i hi' n hn)

theorem trial_batch_sem (h : l.trial_BatchInput k r root pos rows M) (s : St) (hs : Inv s.M) (hm : s.M = M) :
    BatchState k rows M (Rows.quota k)
      (semXIR (crTape c π L) (l.trial_batch k r.base r.slot) s) := by
  subst M
  let I := crTape c π L
  obtain ⟨hn,h0⟩ := batch_initial k rows I s hs
  rw [trial_batch,semXIR_seq]
  exact loopK_run I _ (BatchState k rows s.M) _ (inv_sem I (by simp [batchStart,WF,Prim.dst,crWA]) hs)
    (by decide) (by decide) (by decide) hn (by have := Rows.quota_bound k; omega) h0 (trial_batch_step h)

open Lvm LeanVM.Parameters Polynomial Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Recovery

theorem trial_batch_decode (h : l.trial_BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (P : Fin 16 → E2[X]) (ht : DegLE (Recovery.degree k) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR (crTape c π L) (.seq (l.trial_batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ Retains s.M t.M ∧ ∀ n < 32, ∀ j ≤ Recovery.degree k,
      rdK t.M (Decoder.destination k n+j) = Samples.project k n ((P (Recovery.slot n)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (l.trial_batch k r.base r.slot) s
  have b := trial_batch_sem h s hs hm
  have coords (i : Fin (Rows.quota k)) : dom i = rdK v.M (Rows.coords+i.val) := by
    refine (hx i).trans (congrArg wK (b.outside _ ?_ (.inl ?_)).symm)
    · exact le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    · have hq := Rows.quota_bound k
      have hh : Rows.coords + 65554 ≤ Samples.base := by decide
      omega
  have hz : XB.mem6B ≤ v.M.size := h.mem.trans_eq b.size.symm
  obtain ⟨hv,hy,keep⟩ := coefficients k I v b.inv hz dom rows coords
    (fun n hn i => b.data i i.isLt n hn) P ht miss
  rw [semXIR_seq]
  refine ⟨hv,?_,hy⟩
  intro z hz
  have sm : Samples.start k (Rows.quota k) ≤ XB.mem6B := by fin_cases k <;> decide
  have hi : Decoder.destination k 32 ≤ XB.mem6B := by fin_cases k <;> decide
  have lo : Samples.base ≤ Decoder.bank false := by decide
  obtain ⟨reg,_,addr⟩ := hz
  have h202 : 202 < regs := by decide
  exact (keep z ⟨by omega,by omega⟩).trans ((b.outside z reg (by omega)).trans (congrArg (fun m => X.rd m z) hm.symm))

def trial_Missing (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) :=
  ∀ k < r.cutoff, keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) ≠
    toWord (if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf) :: hdr5Word (l.trialTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem trial_fetch_missing (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64) (hid : (Columns14.Trial.leaf l) p / 2^shift = i)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.trialTag i) (st : Nat) (hst : st = if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf)
    (miss : l.trial_Missing r i t) :
    rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0 := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.trialTag i)
  have wf := (address_static l shift (l.trialTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.trialTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := trial_address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).1 miss
  let v := semXIR I (l.seek shift (l.trialTag i) st r.base r.slot) s
  have hv : Inv v.M := inv_sem I (seek_static l shift _ st r.base r.slot 0).1 h.inv
  have hfd : rd v.M rFd = 0 := by unfold v seek; rw [semXIR_seq]; exact res
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_left rfl]
  change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
  rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
  simp [kcEval,kcStep,upd]

def trial_Matches (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) (k : Nat) :=
  keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) =
    toWord (if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf) :: hdr5Word (l.trialTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem trial_matching_size (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) (h : l.trial_Matches r i t k) :
    L[k].1.size = if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5 := by
  simp only [trial_Matches,keyPrefixT,crTape,List.cons.injEq] at h
  have st := h.1
  rw [tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk] at st
  have ht := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := sortTagLen_lt L[k].1.size; omega),
      toNat_toWord (by split <;> cases l <;> decide)] at ht
  split at ht
  next hi => rw [ite_eq_left hi]; exact (sortTagLen_eq_mchg (st := 0) (by decide) _).mp ht
  next hi =>
    rw [ite_eq_right hi]
    have h := (sortTagLen_eq_mchg (st := l.sortLeaf) (by cases l <;> decide) _).mp ht
    cases l <;> exact h

-- Prefix-only lookup, including malformed inputs with a matching sort key.
def trial_keyMatch (l : Layer) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (l.trialTag i) (l.idx * 2^29+i) ∧
    lanes (trimMchg ((Columns14.Trial.width l) i) e.2) = packBytes t.toList)

def trial_firstKey (l : Layer) (pre : Log) (i : Nat) (t : Digest) :=
  pre.find? (l.trial_keyMatch i t)

theorem trial_matches_iff (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) :
    l.trial_Matches r i t k ↔ l.trial_keyMatch i t L[k] = true := by
  rw [trial_keyMatch,decide_eq_true_eq]
  have helper (sz : L[k].1.size = if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5) :
      mchgHdrKey (crTape c π L) (toWord (posE4 r.start L k)) = mchgHdr5OfQuery L[k].1 := by
    rw [crTape,mchgHdrKey_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,
      ite_eq_left (by rw [sz]; split <;> cases l <;> decide)]
  constructor
  · intro h
    have sz := trial_matching_size l r i t hk h
    simp only [trial_Matches,keyPrefixT,List.cons.injEq] at h
    exact ⟨sz,(helper sz).symm.trans h.2.1,
      (trial_tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i h.2.1).symm.trans h.2.2⟩
  · rintro ⟨sz,hdr,ans⟩
    have key := (helper sz).trans hdr
    simp only [trial_Matches,keyPrefixT,List.cons.injEq]
    refine ⟨?_,key,(trial_tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i key).trans ans⟩
    rw [crTape,tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,sz]
    split <;> cases l <;> rfl

theorem trial_firstKey_hit (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < r.cutoff) (h : l.trial_Matches r i t k)
    (first : ∀ j < k, ¬ l.trial_Matches r i t j) :
    l.trial_firstKey (L.take r.cutoff) i t = some (L[k]'(lt_trans hk r.hc)) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(trial_matches_iff l r i t _).mp h,k,by rw [List.length_take]; exact lt_min hk (lt_trans hk r.hc),
    List.getElem_take,?_⟩
  intro j hj
  rw [List.getElem_take]
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun e => first j hj ((trial_matches_iff l r i t _).mpr e))

theorem trial_firstKey_miss (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    (miss : l.trial_Missing r i t) : l.trial_firstKey (L.take r.cutoff) i t = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact fun h => miss j (lt_min_iff.mp hj).1 ((trial_matches_iff l r i t _).mpr h)

theorem trial_seek_match (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64) (hid : (Columns14.Trial.leaf l) p / 2^shift = i)
    (s : St) (h : Ready r ((Columns14.Trial.leaf l) p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.trialTag i) (st : Nat) (hst : st = if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf)
    (k : Nat) (hk : k < r.cutoff) (matchKey : l.trial_Matches r i t k)
    (first : ∀ j < k, ¬ l.trial_Matches r i t j) :
    let v := semXIR (crTape c π L) (l.seek shift tag st r.base r.slot) s
    ∃ b < L.length, rd v.M rLo = toWord b ∧ rd v.M rFd = 1 ∧
      r.index b = toWord (posE4 r.start L k) := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.trialTag i)
  have wf := (address_static l shift (l.trialTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.trialTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := trial_address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).2 k hk matchKey first
  rw [seek,semXIR_seq]
  exact res

theorem trial_fetch_split (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Columns14.Trial.sites l)) (hshift : shift < 64) (hid : (Columns14.Trial.leaf l) p / 2^shift = i)
    (t : Digest) (tag : UInt8) (htag : tag = l.trialTag i)
    (st : Nat) (hst : st = if i < (Columns14.Trial.sites l) then 0 else l.sortLeaf) :
    (l.trial_firstKey (L.take r.cutoff) i t = none ∧ ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes t →
      rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0) ∨
    ∃ k, ∃ hk : k < L.length, l.trial_firstKey (L.take r.cutoff) i t = some L[k] ∧ L[k].1.size = (if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5) ∧
      ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes t →
        let u := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
        Ready r ((Columns14.Trial.leaf l) p) u ∧ rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  classical
  by_cases miss : l.trial_Missing r i t
  · exact .inl ⟨trial_firstKey_miss l r i t miss,fun s h ht => trial_fetch_missing l r p shift i hp hshift hid s h t ht tag htag st hst miss⟩
  have ex : ∃ k, k < r.cutoff ∧ l.trial_Matches r i t k := by
    by_contra! h
    exact miss h
  let k := Nat.find ex
  obtain ⟨hk,matchKey⟩ := Nat.find_spec ex
  have first : ∀ j < k, ¬ l.trial_Matches r i t j := fun j hj hm =>
    Nat.find_min ex hj ⟨lt_trans hj hk,hm⟩
  refine .inr ⟨k,lt_trans hk r.hc,trial_firstKey_hit l r i t hk matchKey first,trial_matching_size l r i t (lt_trans hk r.hc) matchKey,?_⟩
  intro s h ht
  obtain ⟨b,hb,hlo,hfd,hix⟩ := trial_seek_match l r p shift i hp hshift hid s h t ht tag htag st hst k hk matchKey first
  let I := crTape c π L
  let a := l.seek shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek_static l shift tag st r.base r.slot 0).1
  have lo : LoK a := ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP,crOk,crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx
    · simp only [a,seek,Writes,not_or]
      refine ⟨(address_static l shift tag 0).2.2.2.2.2 x ?_ ?_,nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx <;>
        rcases hx with rfl|rfl|rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx,hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by unfold k; omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP,crOk,crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx'
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx'
      rcases hx' with rfl|rfl|rfl <;> simp +decide [crGet,Writes,Prim.dst]
  dsimp only
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm,?_,(low' crSep (by simp)).trans h.sep,?_,
    (low' crP (by simp)).trans h.position,(low' crOk (by simp)).trans h.ok⟩,hx,hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

def trial_prefixWalk (l : Layer) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d+1 => do
    let t ← l.trial_prefixWalk pre p root (shift+1) d
    let e ← l.trial_firstKey pre ((Columns14.Trial.leaf l) p / 2^(shift+1)) t
    return if (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32

def trial_prefixRow (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← l.trial_prefixWalk pre p root 0 ((Columns14.Trial.leaf l) p).log2
  let e ← l.trial_firstKey pre ((Columns14.Trial.leaf l) p) t
  return l.expandPayload (e.1.extract 0 l.payloadSize)

theorem trial_walk_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < (Columns14.Trial.sites l))
    (root : Digest) (shift d : Nat) (depth : shift+d = ((Columns14.Trial.leaf l) p).log2) :
    (l.trial_prefixWalk (L.take r.cutoff) p root shift d = none ∧ ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.trial_walk r.base r.slot shift d) s).M crOk = 0) ∨
    ∃ t : Digest, l.trial_prefixWalk (L.take r.cutoff) p root shift d = some t ∧ ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes root →
      let u := semXIR (crTape c π L) (l.trial_walk r.base r.slot shift d) s
      Ready r ((Columns14.Trial.leaf l) p) u ∧ target u = lanes t := by
  induction d generalizing shift with
  | zero =>
    right
    exact ⟨root,by rw [trial_prefixWalk],fun s h ht => by rw [trial_walk]; exact ⟨h,ht⟩⟩
  | succ d ih =>
    let I := crTape c π L
    let i := (Columns14.Trial.leaf l) p / 2^(shift+1)
    have hd : ((Columns14.Trial.leaf l) p).log2 < 64 := by
      rw [trial_leaf_depth l p hp]; split <;> cases l <;> decide
    have hr := l.trial_leaf_range p hp
    have big : 0 < (Columns14.Trial.leaf l) p := lt_of_lt_of_le (by cases l <;> decide) hr.1
    have size := (Nat.log2_eq_iff big.ne').mp rfl
    have div : 2^d ≤ i ∧ i < 2^(d+1) := by
      unfold i
      rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← pow_add,
        show d+(shift+1) = ((Columns14.Trial.leaf l) p).log2 by omega,show d+1+(shift+1) = ((Columns14.Trial.leaf l) p).log2+1 by omega]
      exact size
    have hi : 0 < i := lt_of_lt_of_le (by positivity) div.1
    have di : i.log2 = d := (Nat.log2_eq_iff hi.ne').mpr div
    have inner : i < (Columns14.Trial.sites l) := by
      unfold i; rw [pow_succ,← Nat.div_div_eq_div_mul]
      have := Nat.div_le_self ((Columns14.Trial.leaf l) p) (2^shift)
      omega
    let a := l.trial_walk r.base r.slot (shift+1) d
    let b := l.fetch (shift+1) (l.trialTag (2^d)) 0 r.base r.slot
    have wa := (trial_walk_static l r.base r.slot (shift+1) d 0).1
    have wb := (fetch_static l (shift+1) (l.trialTag (2^d)) 0 r.base r.slot 0).1
    have keep (s : St) (hs : Inv s.M) :
        rd (semXIR I (l.trial_walk r.base r.slot shift (d+1)) s).M crOk =
        rd (semXIR I b (semXIR I a s)).M crOk := by
      rw [trial_walk,semXIR_seq,semXIR_seq]
      obtain ⟨wf,_,_,_,_,_,nw⟩ := half_static shift 0
      exact frame I _ _ wf (inv_sem I wb (inv_sem I wa hs)) _ (by decide) (nw _ (by simp))
    rcases ih (shift+1) (by omega) with ⟨lost,dead⟩|⟨t,prev,hit⟩
    · exact .inl ⟨by simp [trial_prefixWalk,lost],fun s h ht => (keep s h.inv).trans
        (fetch_zero l I _ (inv_sem I wa h.inv) (dead s h ht) _ _ _ _ _)⟩
    rcases trial_fetch_split l r p (shift+1) i hp (by omega) rfl t (l.trialTag (2^d))
        (by rw [← di]; exact trial_inner_tag l i hi inner) 0 (by rw [ite_eq_left inner]) with
      ⟨missing,absent⟩|⟨k,hk,key,len,found⟩
    · exact .inl ⟨by simp only [trial_prefixWalk,prev,bind,Option.bind_some]; rw [show (Columns14.Trial.leaf l) p / 2^(shift+1) = i from rfl,missing]; rfl,fun s h ht => (keep s h.inv).trans (absent _ (hit s h ht).1 (hit s h ht).2)⟩
    right
    refine ⟨if (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32,?_,?_⟩
    · simp only [trial_prefixWalk,prev,bind,Option.bind_some]; rw [show (Columns14.Trial.leaf l) p / 2^(shift+1) = i from rfl,key]; rfl
    intro s h ht
    obtain ⟨ready,hx,_⟩ := found _ (hit s h ht).1 (hit s h ht).2
    rw [ite_eq_left inner] at len
    have lim : (Columns14.Trial.sites l) ≤ 16777216 := by cases l <;> decide
    dsimp only
    rw [trial_walk,semXIR_seq,semXIR_seq]
    exact ⟨ready.half_frame I shift, half_raw r _ _ shift k ready (by omega) (by omega) hk hx (by omega)⟩

theorem trial_path_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < (Columns14.Trial.sites l))
    (root : Digest) :
    (l.trial_prefixRow (L.take r.cutoff) root p = none ∧ ∀ s : St, Ready r ((Columns14.Trial.leaf l) p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.trial_path r.base r.slot ((Columns14.Trial.leaf l) p).log2) s).M crOk = 0) ∨
    ∃ row, l.trial_prefixRow (L.take r.cutoff) root p = some row ∧ l.trial_Reads r root p row := by
  let I := crTape c π L
  have wf := (trial_walk_static l r.base r.slot 0 ((Columns14.Trial.leaf l) p).log2 0).1
  rcases trial_walk_split l r p hp root 0 ((Columns14.Trial.leaf l) p).log2 (by simp) with ⟨lost,dead⟩|⟨t,prev,hit⟩
  · left
    refine ⟨by simp [trial_prefixRow,lost],?_⟩
    intro s h ht
    rw [trial_path,semXIR_seq]
    exact fetch_zero l I _ (inv_sem I wf h.inv) (dead s h ht) _ _ _ _ _
  rcases trial_fetch_split l r p 0 ((Columns14.Trial.leaf l) p) hp (by decide) (by simp) t _ (trial_leaf_tag l p hp) l.sortLeaf
      (by rw [ite_eq_right (not_lt.mpr (l.trial_leaf_range p hp).1)]) with ⟨missing,dead⟩|⟨k,hk,key,len,found⟩
  · left
    refine ⟨by simp [trial_prefixRow,prev,missing],?_⟩
    intro s h ht
    rw [trial_path,semXIR_seq]
    exact dead _ (hit s h ht).1 (hit s h ht).2
  rw [ite_eq_right (not_lt.mpr (l.trial_leaf_range p hp).1)] at len
  let q := L[k].1.extract 0 l.payloadSize
  have hq : q.size = l.payloadSize := by unfold q; rw [ByteArray.size_extract]; omega
  obtain ⟨ok,eq⟩ := l.expand_valid hq
  have split : q ++ L[k].1.extract l.payloadSize L[k].1.size = L[k].1 := by
    unfold q
    rw [Lvm6.Inner4Ary.Node.extract_append_extract _ (Nat.zero_le _) (by omega) le_rfl,
      Lvm6.CompactB.ByteArray.extract_self]
  refine .inr ⟨l.expandPayload q,by simp [trial_prefixRow,prev,key,q],hp,ok,?_⟩
  intro s h ht
  obtain ⟨hu,hx,hn⟩ := found _ (hit s h ht).1 (hit s h ht).2
  dsimp only
  rw [trial_path,semXIR_seq]
  exact ⟨hu,k,hk,_,by rw [eq]; exact split.symm,hx,hn⟩


end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning LeanVM.Parameters Polynomial Layer
open Lvm6.Balanced.Rows (cursor)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest} {M N : Mem} {cs : Array (FE2 × FE2)} {P : E2[X]}
theorem trial_locate_reads (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).trial_Reads r root j row) :
    let v := semXIR (crTape c π L) (trial_locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length, ∃ suffix : ByteArray,
      L[a].1 = (tree k).payload row ++ suffix ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := trial_prepared (tree k) r root j _ h op.range
  obtain ⟨hv,hq⟩ := op.run _ ready digest
  rw [trial_locate,semXIR_seq,trial_route_sem _ _ _ _ h.inv j op.range h.position,← st.base,← st.slot,
    ← trial_leaf_depth _ _ op.range]
  exact ⟨hv.ok,hq⟩

theorem trial_prefix_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (j : Columns14.JointDomain.Position k) (hj : rd s.M cursor = toWord j.val) :
    let u := semXIR I (trial_probePrefix k) s
    let v := semXIR I (trial_locate k) s
    X.Inv u.M ∧ rd u.M crP = toWord j.val ∧
      (if (rd u.M 192).toNat = 1 then some (rd u.M 187).toNat else none) =
        JointScan.point s.M k.val j.val ∧
      (∀ z ∈ [crX,crQn,crOk], rd u.M z = rd v.M z) ∧
      rd u.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → rd u.M z = rd s.M z := by
  obtain ⟨⟨wf,_,_,_,_⟩,lo,nw,_,_⟩ := trial_prefix_static k 0
  obtain ⟨wl,ll,_,_,_,_,fl⟩ := trial_locate_static k 0
  let v := semXIR I (trial_locate k) s
  let w := semXIR I logical v
  have hv : X.Inv v.M := inv_sem I wl hs
  have ww : WF logical := by simp [logical,WF,Prim.dst,crP]
  have hw : X.Inv w.M := inv_sem I ww hv
  have hpos : rd w.M crP = toWord j.val := (logical_sem I v hv).trans
    ((frame I _ s wl hs cursor (by decide) (fl _ (by simp))).trans hj)
  obtain ⟨point,low⟩ := TrialRows.coord_sem k I w hw hpos j.isLt
  have high (z : Nat) (hz : regs ≤ z) : rd w.M z = rd s.M z :=
    (hframe I logical v (by simp [logical,Lo,Prim.dst,crP,regs]) z hz).trans (hframeK I _ s ll z hz)
  refine ⟨inv_sem I wf hs,?_,?_,?_,frame I _ s wf hs 209 (by decide) nw,hframeK I _ s lo⟩
  · rw [trial_probePrefix,semXIR_seq,semXIR_seq]
    exact (low crP (by decide)).trans hpos
  · rw [trial_probePrefix,semXIR_seq,semXIR_seq]
    refine point.trans ?_
    have hb : regs ≤ JointScan.slot k.val (j.val / 4) :=
      le_trans (show regs ≤ JointScan.base k.val by unfold JointScan.base regs; omega) (Nat.le_add_right ..)
    simp only [JointScan.point,high _ (hb.trans (Nat.le_add_right _ 4)),
      high _ (hb.trans (Nat.le_add_right _ (j.val%4)))]
  · intro z hz
    rw [trial_probePrefix,semXIR_seq,semXIR_seq]
    refine (low z ?_).trans (frame I logical v ww hv z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl <;> simp +decide [logical,Writes]

noncomputable def trial_accepts (visible : Columns14.JointDomain.Position k → Bool) (x : Columns14.JointDomain.Position k → Word) (data : Columns14.JointDomain.Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (j : Columns14.JointDomain.Position k) : Bool :=
  visible j && decide (RowFold.result (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j))))

structure trial_Coverage (k : Fin 3) (r : Layer.Reader c π L) (root : Digest) (M : Mem)
    (visible : Columns14.JointDomain.Position k → Bool) (x : Columns14.JointDomain.Position k → Word) (data : Columns14.JointDomain.Position k → ByteArray) : Prop where
  staged : Staged k r root M
  hit : ∀ j, visible j = true →
    JointScan.point M k.val j.val = some (x j).toNat ∧
    (tree k).trial_Reads r root j.val (data j)
  miss : ∀ j, visible j = false → JointScan.point M k.val j.val = none ∨
    ∀ s : St, X.Inv s.M → Rows.Outside M s.M → rd s.M cursor = toWord j.val →
      rd (semXIR (crTape c π L) (trial_locate k) s).M crOk = 0

theorem trial_scan_point (out : Rows.Outside M N) (j : Columns14.JointDomain.Position k) :
    JointScan.point N k.val j.val = JointScan.point M k.val j.val := by
  have hj : j.val < 2^24 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan.slot k.val (j.val / 4)+i) = rd M (JointScan.slot k.val (j.val / 4)+i) := by
    have := k.isLt
    apply out.2.2
    · unfold JointScan.slot JointScan.base regs; omega
    · left; unfold JointScan.slot JointScan.base Rows.countAddr; omega
  simp only [JointScan.point,f 4 le_rfl,f (j.val%4) (by omega)]

theorem trial_probe_ok {r : Layer.Reader c π L} {root : Digest}
    {visible : Columns14.JointDomain.Position k → Bool} {x : Columns14.JointDomain.Position k → Word} {data : Columns14.JointDomain.Position k → ByteArray}
    (cov : trial_Coverage k r root M visible x data) (tb : Tables k cs P M) :
    TrialRows.ProbeOk x (trial_accepts visible x data cs P) (crTape c π L) M (trial_probe k) := by
  intro j s hs out hj
  let I := crTape c π L
  let u := semXIR I (trial_probePrefix k) s
  obtain ⟨hu,idx,point,reg,keep,high⟩ := trial_prefix_sem k I s hs j hj
  rw [trial_scan_point out j] at point
  obtain ⟨⟨wf,_⟩,_,_,nw⟩ := eligible_static k 0
  have fr (a : Nat) (ha : a ∈ [209,187,crP]) : rd (semXIR I (eligible k) u).M a = rd u.M a :=
    frame I _ u wf hu a ((by decide : ∀ i ∈ [209,187,crP], i < regs) a ha) (nw a ha)
  rw [trial_probe,semXIR_seq]
  let t := semXIR I (eligible k) u
  have res : (∀ z, regs ≤ z → rd t.M z = rd s.M z) ∧
      (rd t.M 208 ≠ 0 ↔ trial_accepts visible x data cs P j = true) ∧
      (trial_accepts visible x data cs P j = true → rd t.M 187 = x j) := by
    cases hv : visible j with
    | false =>
      have miss : rd u.M 192 ≠ 1 ∨ rd u.M crOk = 0 := by
        rcases cov.miss j hv with absent|fail
        · left
          intro h
          rw [absent,show (rd u.M 192).toNat = 1 by rw [h]; rfl,ite_eq_left rfl] at point
          cases point
        · exact .inr ((reg _ (by simp)).trans (fail s hs out hj))
      obtain ⟨zero,f⟩ := eligible_miss k I u hu miss
      refine ⟨fun z hz => (f z hz).trans (high z hz),?_,?_⟩
      · change rd t.M 208 = 0 at zero
        rw [zero]; simp only [trial_accepts,hv,Bool.false_and]; decide
      · simp only [trial_accepts,hv,Bool.false_and,Bool.false_eq_true,false_implies]
    | true =>
      obtain ⟨vis,op⟩ := cov.hit j hv
      rw [vis] at point
      split at point
      next h =>
        have seen : rd u.M 192 = 1 := BitVec.eq_of_toNat_eq h
        have hx : rd u.M 187 = x j := BitVec.eq_of_toNat_eq (Option.some.inj point)
        obtain ⟨ok,a,ha,_,he,addr,_⟩ := trial_locate_reads s hs (cov.staged.outside out) j.val hj _ op
        have tables : Tables k cs P u.M := (tb.keep (fun z hz =>
          out.2.2 z (le_trans (by decide : regs ≤ Rows.positions+65554) hz) (.inr hz))).high high
        obtain ⟨eq,f⟩ := eligible_hit r u hu tables ((reg _ (by simp)).trans ok) seen
          a ha ((reg _ (by simp)).trans addr) _ _ he op.size
        refine ⟨fun z hz => (f z hz).trans (high z hz),?_,fun _ => (fr 187 (by simp)).trans hx⟩
        simpa only [trial_accepts,hv,Bool.true_and,decide_eq_true_eq,Lvm.X.rdK,hx] using eq
      next => cases point
  exact ⟨(fr 209 (by simp)).trans keep,res.1,res.2.1,res.2.2,(fr crP (by simp)).trans idx⟩

end Packed674.Machine
