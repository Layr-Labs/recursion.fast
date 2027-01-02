import OpeningTrace76Prefix
import PrivateReplay
import PublicPipeline76
import Batteries.Tactic.OpenPrivate
open private Packed674.Layer.mchgHdr5Parts_toQ_append from PackedIndexKeys
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Lvm.FS (Bytes toQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log}
theorem public_leaf_range (l : Layer) (p : Nat) (hp : p < Trial.Entry.Opening.sites l) :
    Trial.Entry.Opening.sites l ≤ Trial.Entry.Opening.leaf l p ∧ Trial.Entry.Opening.leaf l p < 2 * Trial.Entry.Opening.sites l :=
  Trial.Entry.Opening.Trace.Auth.leaf_range l p hp
theorem public_leaf_depth (l : Layer) (p : Nat) (hp : p < (Trial.Entry.Opening.sites l)) :
    ((Trial.Entry.Opening.leaf l) p).log2 = if p < (Trial.Entry.Opening.deep l) then (Trial.Entry.Opening.depth l) else (Trial.Entry.Opening.depth l)-1 := by
  have hpos := (public_leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [idx,Recovered.domains,Trial.Entry.Opening.sites] at hpos <;> omega)).mpr
  unfold Trial.Entry.Opening.leaf
  split <;> cases l <;> simp [idx,Recovered.domains,Trial.Entry.Opening.deep,Trial.Entry.Opening.sites,Trial.Entry.Opening.depth] at * <;> omega
theorem public_tape_answer {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat)
    (hHdr : mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.publicTag i) (l.idx * 2^29 + i)) :
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg ((Trial.Entry.Opening.width l) i) L[k].2) := by
  have hw := Trial.Entry.Opening.Trace.Late.width_ok l i
  have good : Trial.Entry.Opening.width l i < 23 ∨ Trial.Entry.Opening.width l i = 31 ∨
      Trial.Entry.Opening.width l i = 32 := by omega
  have low : (hdr5Word (l.publicTag i) (l.idx * 2^29 + i)).toNat % 256 = (l.publicTag i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (l.publicTag i)
    have hlt : (l.publicTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : mchgMask64Byte ((l.publicTag i).toNat) =
      (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< mchgDropBits (Trial.Entry.Opening.width l i) := by
    unfold publicTag
    generalize Trial.Entry.Opening.width l i = w at hw ⊢
    rcases hw with ⟨lo,hi⟩ | rfl | rfl
    · interval_cases w <;> split <;> decide
    · split <;> decide
    · split <;> decide
  have early (b : Nat) (v : Word) :
      wordLabelMchg2 (Trial.Entry.Opening.width l i) v = v &&& mchgMask2_64 b := by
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
theorem public_address_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (p shift : Nat) (hp : p < (Trial.Entry.Opening.sites l)) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord ((Trial.Entry.Opening.leaf l) p)) :
    let i := (Trial.Entry.Opening.leaf l) p / 2^shift
    rd (semXIR I (l.address shift (l.publicTag i)) s).M rHdr =
      hdr5Word (l.publicTag i) (l.idx * 2^29+i) := by
  have hb := (l.public_leaf_range p hp).2
  have hc : (Trial.Entry.Opening.sites l) ≤ 23592960 := by cases l <;> decide
  have hdiv := Nat.div_le_self ((Trial.Entry.Opening.leaf l) p) (2^shift)
  have hn := Trial.Entry.Opening.Trace.Auth.node_range l ((Trial.Entry.Opening.leaf l) p / 2^shift) (by omega)
  have h64 : (Trial.Entry.Opening.leaf l) p < 2 ^ 64 := by omega
  have h8 : (Trial.Entry.Opening.leaf l) p / 2^shift * 2^8 < 2^64 := by omega
  dsimp only
  rw [address,kc_blk_rd (by simp [Prim.dst,crK,rHdr]) I s hs.1]
  change XOp.add.eval (XOp.shl.eval (XOp.shr.eval (rd s.M crP) (toWord shift)) (toWord 8)) (toWord ((l.publicTag ((Trial.Entry.Opening.leaf l) p / 2^shift)).toNat + 256*(l.idx*2^29))) = _
  rw [hreg,shr_toWord h64 hshift,shl_toWord (by decide : 8 < 64) h8,add_toWord]
  unfold hdr5Word toWord
  rw [Nat.mod_eq_of_lt hn]
  apply congrArg (BitVec.ofNat 64)
  omega
theorem public_inner_tag (l : Layer) (i : Nat) (hi : 0 < i) (hl : i < (Trial.Entry.Opening.sites l)) :
    l.publicTag (2^i.log2) = l.publicTag i := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  have hlt : 2^i.log2 < (Trial.Entry.Opening.sites l) := lt_of_le_of_lt h.1 hl
  have he : (2^i.log2 : Nat).log2 = i.log2 := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    rw [pow_succ]; constructor <;> omega
  simp only [publicTag,Trial.Entry.Opening.width,he,ite_eq_right (not_le.mpr hlt),ite_eq_right (not_le.mpr hl)]
theorem public_leaf_tag (l : Layer) (p : Nat) (hp : p < (Trial.Entry.Opening.sites l)) :
    l.publicTag (max (Trial.Entry.Opening.sites l) (2^((Trial.Entry.Opening.leaf l) p).log2)) = l.publicTag ((Trial.Entry.Opening.leaf l) p) := by
  have hc : 0 < (Trial.Entry.Opening.sites l) := by cases l <;> decide
  have hl := (l.public_leaf_range p hp).1
  have h := (Nat.log2_eq_iff (lt_of_lt_of_le hc hl).ne').mp rfl
  have he : (max (Trial.Entry.Opening.sites l) (2^((Trial.Entry.Opening.leaf l) p).log2)).log2 = ((Trial.Entry.Opening.leaf l) p).log2 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨le_max_right ..,by omega⟩
  simp only [publicTag,Trial.Entry.Opening.width,he,ite_eq_left (le_max_left ..),ite_eq_left hl]
structure public_Reads (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray) : Prop where
  range : p < (Trial.Entry.Opening.sites l)
  size : l.ValidRow row
  run : ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes root →
    let u := semXIR (crTape c π L) (l.public_path r.base r.slot ((Trial.Entry.Opening.leaf l) p).log2) s
    Ready r ((Trial.Entry.Opening.leaf l) p) u ∧ ∃ k, ∃ hk : k < L.length, ∃ suffix : ByteArray,
      L[k].1 = l.payload row ++ suffix ∧ rd u.M crX = toWord (posE4 r.start L k) ∧
        rd u.M crQn = toWord L[k].1.size
theorem public_read_row_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (root : Digest) (row : ByteArray)
    (op : l.public_Reads r root p row)
    (s : St) (h : Ready r ((Trial.Entry.Opening.leaf l) p) s) (ht : target s = lanes root)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let depth := if p < (Trial.Entry.Opening.deep l) then (Trial.Entry.Opening.depth l) else (Trial.Entry.Opening.depth l)-1
    let u := semXIR (crTape c π L) (l.public_readRow r.base r.slot depth) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  let a := l.public_path r.base r.slot ((Trial.Entry.Opening.leaf l) p).log2
  obtain ⟨hr,k,hk,_,he,hx,hn⟩ := op.run s h ht
  obtain ⟨wf,lo,_,_,nw,_⟩ := public_path_static l r.base r.slot ((Trial.Entry.Opening.leaf l) p).log2 0
  have hw' := (frame I a s wf h.inv crWA (by decide) nw).trans hw
  obtain ⟨hm,hwa,wds,fr⟩ := copy_sem l r (semXIR I a s) hr.inv dst ha ha'
    (by rw [size_sem]; exact hsz) hw' k hk hx hn row _ he op.size
  dsimp only
  rw [← public_leaf_depth l p op.range,public_readRow,semXIR_seq,semXIR_ite,hr.ok,ite_eq_right (by decide)]
  exact ⟨hm,hwa,wds,fun y hy hout => (fr y hy hout).trans (hframeK I a s lo y hy)⟩
open Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
theorem public_prepare_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M) (p : Nat)
    (hp : p < (Trial.Entry.Opening.sites l)) (hj : rd s.M cursor = toWord p) :
    let v := semXIR I l.public_prepare s
    rd v.M crP = toWord ((Trial.Entry.Opening.leaf l) p) ∧ rd v.M crOk = 1 ∧
    rd v.M crB = (if p < (Trial.Entry.Opening.deep l) then 1 else 0) := by
  let a := XIR.blk [.const crOk 1,.const crK (toWord (Trial.Entry.Opening.deep l)),.op .ltu crB cursor crK]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crOk,crK,crB]) hs
  have he : (Trial.Entry.Opening.deep l) ≤ (Trial.Entry.Opening.sites l) := by cases l <;> decide
  have hc : (Trial.Entry.Opening.sites l) < 2^64 := by cases l <;> decide
  have cmp : (toWord p < toWord (Trial.Entry.Opening.deep l)) ↔ p < (Trial.Entry.Opening.deep l) := by
    rw [BitVec.lt_def,toNat_toWord (lt_trans hp hc),toNat_toWord (lt_of_le_of_lt he hc)]
  have flag : rd u.M crB = if p < (Trial.Entry.Opening.deep l) then 1 else 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    change (if rd s.M cursor < toWord (Trial.Entry.Opening.deep l) then (1:Word) else 0) = _
    simp only [hj,cmp]
  have put (b : Nat) :
      let v := semXIR I (offset b) u
      rd v.M crP = toWord (b+p) ∧ rd v.M crOk = 1 ∧
        rd v.M crB = if p < (Trial.Entry.Opening.deep l) then 1 else 0 := by
    dsimp only
    rw [offset,kc_blk_rd (by simp [Prim.dst,crK,crP]) I u hm.1]
    change XOp.add.eval (toWord b) (rd u.M cursor) = _ ∧ rd u.M crOk = 1 ∧ rd u.M crB = _
    refine ⟨?_,?_,flag⟩ <;> unfold u a <;>
      rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    · change XOp.add.eval (toWord b) (rd s.M cursor) = _
      rw [hj,add_toWord]
    · rfl
  change let v := semXIR I (.ite crB (offset (2^(Trial.Entry.Opening.depth l))) (offset ((Trial.Entry.Opening.sites l)-(Trial.Entry.Opening.deep l)))) u
         rd v.M crP = _ ∧ rd v.M crOk = 1 ∧ rd v.M crB = _
  dsimp only
  rw [semXIR_ite,flag,Trial.Entry.Opening.leaf]
  by_cases h : p < (Trial.Entry.Opening.deep l)
  · simpa only [ite_eq_left h,ite_eq_right (by decide : (1:Word) ≠ 0)] using put (2^(Trial.Entry.Opening.depth l))
  · simpa only [ite_eq_right h,ite_true,show (Trial.Entry.Opening.sites l)+p-(Trial.Entry.Opening.deep l) = (Trial.Entry.Opening.sites l)-(Trial.Entry.Opening.deep l)+p by omega]
      using put ((Trial.Entry.Opening.sites l)-(Trial.Entry.Opening.deep l))
theorem public_route_sem (l : Layer) (body : Nat → XIR) (I : Array Word) (s : St)
    (hs : Inv s.M) (p : Nat) (hp : p < (Trial.Entry.Opening.sites l)) (hj : rd s.M cursor = toWord p) :
    semXIR I (l.public_route body) s =
    semXIR I (body (if p < (Trial.Entry.Opening.deep l) then (Trial.Entry.Opening.depth l) else (Trial.Entry.Opening.depth l)-1)) (semXIR I l.public_prepare s) := by
  rw [public_route,semXIR_seq,semXIR_ite,(public_prepare_sem l I s hs p hp hj).2.2]
  split
  · simp
  · have ne : Trial.Entry.Opening.deep l ≠ Trial.Entry.Opening.sites l := by omega
    simp [shortDepth,ne]
theorem public_prepared (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat)
    (s : St) (h : Primed r root p s) (hp : p < (Trial.Entry.Opening.sites l)) :
    let v := semXIR (crTape c π L) l.public_prepare s
    Ready r ((Trial.Entry.Opening.leaf l) p) v ∧ target v = lanes root ∧ rd v.M crWA = rd s.M crWA := by
  let I := crTape c π L
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := public_prepare_static l 0
  have high := hframeK I _ s lo
  have low : ∀ z ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], rd (semXIR I l.public_prepare s).M z = rd s.M z := by
    intro z hz
    apply frame I _ s wf h.inv
    · exact (by decide : ∀ j ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], j < regs) z hz
    · apply nw <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pos,ok,_⟩ := public_prepare_sem l I s h.inv p hp h.position
  refine ⟨⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low _ (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),pos,ok⟩,
    ?_,low _ (by simp)⟩
  change target (semXIR I l.public_prepare s) = _
  unfold target
  rw [low rQ0 (by simp),low rQ1 (by simp),low rQ2 (by simp),low rQ3 (by simp)]
  exact h.digest
theorem public_routed_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (row : ByteArray) (op : l.public_Reads r root p row)
    (s : St) (h : Primed r root p s)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let u := semXIR (crTape c π L) (l.public_routedRead r.base r.slot) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  obtain ⟨hr,ht,hw'⟩ := public_prepared l r root p s h op.range
  obtain ⟨hu,hn,hv,hf⟩ := l.public_read_row_sem r p root row op _ hr ht dst ha ha'
    (by rw [size_sem]; exact hsz) (hw'.trans hw)
  dsimp only
  rw [public_routedRead,public_route_sem _ _ _ _ h.inv p op.range h.position]
  exact ⟨hu,hn,hv,fun y hy ho =>
    (hf y hy ho).trans (hframeK I _ s (public_prepare_static l 0).2.1 y hy)⟩
structure public_BatchInput (l : Layer) (k : Fin 3) (r : Reader c π L) (root : Digest)
    (pos : Fin (Rows.quota k) → Nat) (rows : Fin (Rows.quota k) → ByteArray) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  ptr : rd M r.slot = toWord r.start
  slot : r.slot < Samples.base
  base : XB.mem6B ≤ r.base
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M crSep = toWord (posE4 r.start L r.cutoff)
  rootWords : savedRoot M = lanes root
  positions : ∀ j, rd M (Rows.positions+j.val) = toWord (pos j)
  reads : ∀ j, l.public_Reads r root (pos j) (rows j)
variable {l : Layer} {k : Fin 3} {r : Reader c π L} {root : Digest}
  {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray} {M : Mem}
theorem public_batch_step (h : l.public_BatchInput k r root pos rows M)
    (j : Nat) (s : St) (hj : j < Rows.quota k) (v : BatchState k rows M j s) :
    BatchState k rows M (j+1) (decS 196 (semXIR (crTape c π L)
      (.seq loadCursor (l.public_routedRead r.base r.slot)) s)) := by
  let I := crTape c π L
  let u := semXIR I loadCursor s
  let a := l.public_routedRead r.base r.slot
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
  obtain ⟨ht,hd,words,fr⟩ := l.public_routed_sem r _ root _ (h.reads ⟨j,hj⟩) u hu
    (Samples.start k j) (hb.trans first) (by omega) (by have := h.mem; omega)
    ((low crWA (by decide) (nw _ (.inl rfl))).trans v.dst)
  obtain ⟨wa,_,_,_,_,fa⟩ := l.public_routed_static r.base r.slot 0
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
theorem public_batch_sem (h : l.public_BatchInput k r root pos rows M) (s : St) (hs : Inv s.M) (hm : s.M = M) :
    BatchState k rows M (Rows.quota k)
      (semXIR (crTape c π L) (l.public_batch k r.base r.slot) s) := by
  subst M
  let I := crTape c π L
  obtain ⟨hn,h0⟩ := batch_initial k rows I s hs
  rw [public_batch,semXIR_seq]
  exact loopK_run I _ (BatchState k rows s.M) _ (inv_sem I (by simp [batchStart,WF,Prim.dst,crWA]) hs)
    (by decide) (by decide) (by decide) hn (by have := Rows.quota_bound k; omega) h0 (public_batch_step h)
open Lvm LeanVM.Parameters Polynomial Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Recovery
theorem public_batch_decode (h : l.public_BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (P : Fin 16 → E2[X]) (ht : DegLE (Recovery.degree k) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR (crTape c π L) (.seq (l.public_batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ Retains s.M t.M ∧ ∀ n < 32, ∀ j ≤ Recovery.degree k,
      rdK t.M (Decoder.destination k n+j) = Samples.project k n ((P (Recovery.slot n)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (l.public_batch k r.base r.slot) s
  have b := public_batch_sem h s hs hm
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
def public_Missing (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) :=
  ∀ k < r.cutoff, keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) ≠
    toWord (if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf) :: hdr5Word (l.publicTag i) (l.idx * 2^29+i) ::
      packBytes t.toList
theorem public_fetch_missing (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Trial.Entry.Opening.sites l)) (hshift : shift < 64) (hid : (Trial.Entry.Opening.leaf l) p / 2^shift = i)
    (s : St) (h : Ready r ((Trial.Entry.Opening.leaf l) p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.publicTag i) (st : Nat) (hst : st = if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf)
    (miss : l.public_Missing r i t) :
    rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0 := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.publicTag i)
  have wf := (address_static l shift (l.publicTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.publicTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := public_address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).1 miss
  let v := semXIR I (l.seek shift (l.publicTag i) st r.base r.slot) s
  have hv : Inv v.M := inv_sem I (seek_static l shift _ st r.base r.slot 0).1 h.inv
  have hfd : rd v.M rFd = 0 := by unfold v seek; rw [semXIR_seq]; exact res
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_left rfl]
  change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
  rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
  simp [kcEval,kcStep,upd]
def public_Matches (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) (k : Nat) :=
  keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) =
    toWord (if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf) :: hdr5Word (l.publicTag i) (l.idx * 2^29+i) ::
      packBytes t.toList
theorem public_matching_size (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) (h : l.public_Matches r i t k) :
    L[k].1.size = if i < (Trial.Entry.Opening.sites l) then 69 else l.payloadSize + 5 := by
  simp only [public_Matches,keyPrefixT,crTape,List.cons.injEq] at h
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
def public_keyMatch (l : Layer) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < (Trial.Entry.Opening.sites l) then 69 else l.payloadSize + 5) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (l.publicTag i) (l.idx * 2^29+i) ∧
    lanes (trimMchg ((Trial.Entry.Opening.width l) i) e.2) = packBytes t.toList)
def public_firstKey (l : Layer) (pre : Log) (i : Nat) (t : Digest) :=
  pre.find? (l.public_keyMatch i t)
theorem public_matches_iff (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) :
    l.public_Matches r i t k ↔ l.public_keyMatch i t L[k] = true := by
  rw [public_keyMatch,decide_eq_true_eq]
  have helper (sz : L[k].1.size = if i < (Trial.Entry.Opening.sites l) then 69 else l.payloadSize + 5) :
      mchgHdrKey (crTape c π L) (toWord (posE4 r.start L k)) = mchgHdr5OfQuery L[k].1 := by
    rw [crTape,mchgHdrKey_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,
      ite_eq_left (by rw [sz]; split <;> cases l <;> decide)]
  constructor
  · intro h
    have sz := public_matching_size l r i t hk h
    simp only [public_Matches,keyPrefixT,List.cons.injEq] at h
    exact ⟨sz,(helper sz).symm.trans h.2.1,
      (public_tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i h.2.1).symm.trans h.2.2⟩
  · rintro ⟨sz,hdr,ans⟩
    have key := (helper sz).trans hdr
    simp only [public_Matches,keyPrefixT,List.cons.injEq]
    refine ⟨?_,key,(public_tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i key).trans ans⟩
    rw [crTape,tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,sz]
    split <;> cases l <;> rfl
theorem public_firstKey_hit (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < r.cutoff) (h : l.public_Matches r i t k)
    (first : ∀ j < k, ¬ l.public_Matches r i t j) :
    l.public_firstKey (L.take r.cutoff) i t = some (L[k]'(lt_trans hk r.hc)) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(public_matches_iff l r i t _).mp h,k,by rw [List.length_take]; exact lt_min hk (lt_trans hk r.hc),
    List.getElem_take,?_⟩
  intro j hj
  rw [List.getElem_take]
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun e => first j hj ((public_matches_iff l r i t _).mpr e))
theorem public_firstKey_miss (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    (miss : l.public_Missing r i t) : l.public_firstKey (L.take r.cutoff) i t = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact fun h => miss j (lt_min_iff.mp hj).1 ((public_matches_iff l r i t _).mpr h)
theorem public_seek_match (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Trial.Entry.Opening.sites l)) (hshift : shift < 64) (hid : (Trial.Entry.Opening.leaf l) p / 2^shift = i)
    (s : St) (h : Ready r ((Trial.Entry.Opening.leaf l) p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.publicTag i) (st : Nat) (hst : st = if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf)
    (k : Nat) (hk : k < r.cutoff) (matchKey : l.public_Matches r i t k)
    (first : ∀ j < k, ¬ l.public_Matches r i t j) :
    let v := semXIR (crTape c π L) (l.seek shift tag st r.base r.slot) s
    ∃ b < L.length, rd v.M rLo = toWord b ∧ rd v.M rFd = 1 ∧
      r.index b = toWord (posE4 r.start L k) := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.publicTag i)
  have wf := (address_static l shift (l.publicTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.publicTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := public_address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).2 k hk matchKey first
  rw [seek,semXIR_seq]
  exact res
theorem public_fetch_split (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < (Trial.Entry.Opening.sites l)) (hshift : shift < 64) (hid : (Trial.Entry.Opening.leaf l) p / 2^shift = i)
    (t : Digest) (tag : UInt8) (htag : tag = l.publicTag i)
    (st : Nat) (hst : st = if i < (Trial.Entry.Opening.sites l) then 0 else l.sortLeaf) :
    (l.public_firstKey (L.take r.cutoff) i t = none ∧ ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes t →
      rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0) ∨
    ∃ k, ∃ hk : k < L.length, l.public_firstKey (L.take r.cutoff) i t = some L[k] ∧ L[k].1.size = (if i < (Trial.Entry.Opening.sites l) then 69 else l.payloadSize + 5) ∧
      ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes t →
        let u := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
        Ready r ((Trial.Entry.Opening.leaf l) p) u ∧ rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  classical
  by_cases miss : l.public_Missing r i t
  · exact .inl ⟨public_firstKey_miss l r i t miss,fun s h ht => public_fetch_missing l r p shift i hp hshift hid s h t ht tag htag st hst miss⟩
  have ex : ∃ k, k < r.cutoff ∧ l.public_Matches r i t k := by
    by_contra! h
    exact miss h
  let k := Nat.find ex
  obtain ⟨hk,matchKey⟩ := Nat.find_spec ex
  have first : ∀ j < k, ¬ l.public_Matches r i t j := fun j hj hm =>
    Nat.find_min ex hj ⟨lt_trans hj hk,hm⟩
  refine .inr ⟨k,lt_trans hk r.hc,public_firstKey_hit l r i t hk matchKey first,public_matching_size l r i t (lt_trans hk r.hc) matchKey,?_⟩
  intro s h ht
  obtain ⟨b,hb,hlo,hfd,hix⟩ := public_seek_match l r p shift i hp hshift hid s h t ht tag htag st hst k hk matchKey first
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
def public_prefixWalk (l : Layer) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d+1 => do
    let t ← l.public_prefixWalk pre p root (shift+1) d
    let e ← l.public_firstKey pre ((Trial.Entry.Opening.leaf l) p / 2^(shift+1)) t
    return if (Trial.Entry.Opening.leaf l) p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32
def public_prefixRow (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← l.public_prefixWalk pre p root 0 ((Trial.Entry.Opening.leaf l) p).log2
  let e ← l.public_firstKey pre ((Trial.Entry.Opening.leaf l) p) t
  return l.expandPayload (e.1.extract 0 l.payloadSize)
theorem public_walk_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < (Trial.Entry.Opening.sites l))
    (root : Digest) (shift d : Nat) (depth : shift+d = ((Trial.Entry.Opening.leaf l) p).log2) :
    (l.public_prefixWalk (L.take r.cutoff) p root shift d = none ∧ ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.public_walk r.base r.slot shift d) s).M crOk = 0) ∨
    ∃ t : Digest, l.public_prefixWalk (L.take r.cutoff) p root shift d = some t ∧ ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes root →
      let u := semXIR (crTape c π L) (l.public_walk r.base r.slot shift d) s
      Ready r ((Trial.Entry.Opening.leaf l) p) u ∧ target u = lanes t := by
  induction d generalizing shift with
  | zero =>
    right
    exact ⟨root,by rw [public_prefixWalk],fun s h ht => by rw [public_walk]; exact ⟨h,ht⟩⟩
  | succ d ih =>
    let I := crTape c π L
    let i := (Trial.Entry.Opening.leaf l) p / 2^(shift+1)
    have hd : ((Trial.Entry.Opening.leaf l) p).log2 < 64 := by
      rw [public_leaf_depth l p hp]; split <;> cases l <;> decide
    have hr := l.public_leaf_range p hp
    have big : 0 < (Trial.Entry.Opening.leaf l) p := lt_of_lt_of_le (by cases l <;> decide) hr.1
    have size := (Nat.log2_eq_iff big.ne').mp rfl
    have div : 2^d ≤ i ∧ i < 2^(d+1) := by
      unfold i
      rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← pow_add,
        show d+(shift+1) = ((Trial.Entry.Opening.leaf l) p).log2 by omega,show d+1+(shift+1) = ((Trial.Entry.Opening.leaf l) p).log2+1 by omega]
      exact size
    have hi : 0 < i := lt_of_lt_of_le (by positivity) div.1
    have di : i.log2 = d := (Nat.log2_eq_iff hi.ne').mpr div
    have inner : i < (Trial.Entry.Opening.sites l) := by
      unfold i; rw [pow_succ,← Nat.div_div_eq_div_mul]
      have := Nat.div_le_self ((Trial.Entry.Opening.leaf l) p) (2^shift)
      omega
    let a := l.public_walk r.base r.slot (shift+1) d
    let b := l.fetch (shift+1) (l.publicTag (2^d)) 0 r.base r.slot
    have wa := (public_walk_static l r.base r.slot (shift+1) d 0).1
    have wb := (fetch_static l (shift+1) (l.publicTag (2^d)) 0 r.base r.slot 0).1
    have keep (s : St) (hs : Inv s.M) :
        rd (semXIR I (l.public_walk r.base r.slot shift (d+1)) s).M crOk =
        rd (semXIR I b (semXIR I a s)).M crOk := by
      rw [public_walk,semXIR_seq,semXIR_seq]
      obtain ⟨wf,_,_,_,_,_,nw⟩ := half_static shift 0
      exact frame I _ _ wf (inv_sem I wb (inv_sem I wa hs)) _ (by decide) (nw _ (by simp))
    rcases ih (shift+1) (by omega) with ⟨lost,dead⟩|⟨t,prev,hit⟩
    · exact .inl ⟨by simp [public_prefixWalk,lost],fun s h ht => (keep s h.inv).trans
        (fetch_zero l I _ (inv_sem I wa h.inv) (dead s h ht) _ _ _ _ _)⟩
    rcases public_fetch_split l r p (shift+1) i hp (by omega) rfl t (l.publicTag (2^d))
        (by rw [← di]; exact public_inner_tag l i hi inner) 0 (by rw [ite_eq_left inner]) with
      ⟨missing,absent⟩|⟨k,hk,key,len,found⟩
    · exact .inl ⟨by simp only [public_prefixWalk,prev,bind,Option.bind_some]; rw [show (Trial.Entry.Opening.leaf l) p / 2^(shift+1) = i from rfl,missing]; rfl,fun s h ht => (keep s h.inv).trans (absent _ (hit s h ht).1 (hit s h ht).2)⟩
    right
    refine ⟨if (Trial.Entry.Opening.leaf l) p / 2^shift % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32,?_,?_⟩
    · simp only [public_prefixWalk,prev,bind,Option.bind_some]; rw [show (Trial.Entry.Opening.leaf l) p / 2^(shift+1) = i from rfl,key]; rfl
    intro s h ht
    obtain ⟨ready,hx,_⟩ := found _ (hit s h ht).1 (hit s h ht).2
    rw [ite_eq_left inner] at len
    have lim : (Trial.Entry.Opening.sites l) ≤ 23592960 := by cases l <;> decide
    dsimp only
    rw [public_walk,semXIR_seq,semXIR_seq]
    exact ⟨ready.half_frame I shift, half_raw r _ _ shift k ready (by omega) (by omega) hk hx (by omega)⟩
theorem public_path_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < (Trial.Entry.Opening.sites l))
    (root : Digest) :
    (l.public_prefixRow (L.take r.cutoff) root p = none ∧ ∀ s : St, Ready r ((Trial.Entry.Opening.leaf l) p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.public_path r.base r.slot ((Trial.Entry.Opening.leaf l) p).log2) s).M crOk = 0) ∨
    ∃ row, l.public_prefixRow (L.take r.cutoff) root p = some row ∧ l.public_Reads r root p row := by
  let I := crTape c π L
  have wf := (public_walk_static l r.base r.slot 0 ((Trial.Entry.Opening.leaf l) p).log2 0).1
  rcases public_walk_split l r p hp root 0 ((Trial.Entry.Opening.leaf l) p).log2 (by simp) with ⟨lost,dead⟩|⟨t,prev,hit⟩
  · left
    refine ⟨by simp [public_prefixRow,lost],?_⟩
    intro s h ht
    rw [public_path,semXIR_seq]
    exact fetch_zero l I _ (inv_sem I wf h.inv) (dead s h ht) _ _ _ _ _
  rcases public_fetch_split l r p 0 ((Trial.Entry.Opening.leaf l) p) hp (by decide) (by simp) t _ (public_leaf_tag l p hp) l.sortLeaf
      (by rw [ite_eq_right (not_lt.mpr (l.public_leaf_range p hp).1)]) with ⟨missing,dead⟩|⟨k,hk,key,len,found⟩
  · left
    refine ⟨by simp [public_prefixRow,prev,missing],?_⟩
    intro s h ht
    rw [public_path,semXIR_seq]
    exact dead _ (hit s h ht).1 (hit s h ht).2
  rw [ite_eq_right (not_lt.mpr (l.public_leaf_range p hp).1)] at len
  let q := L[k].1.extract 0 l.payloadSize
  have hq : q.size = l.payloadSize := by unfold q; rw [ByteArray.size_extract]; omega
  obtain ⟨ok,eq⟩ := l.expand_valid hq
  have split : q ++ L[k].1.extract l.payloadSize L[k].1.size = L[k].1 := by
    unfold q
    rw [Lvm6.Inner4Ary.Node.extract_append_extract _ (Nat.zero_le _) (by omega) le_rfl,
      Lvm6.CompactB.ByteArray.extract_self]
  refine .inr ⟨l.expandPayload q,by simp [public_prefixRow,prev,key,q],hp,ok,?_⟩
  intro s h ht
  obtain ⟨hu,hx,hn⟩ := found _ (hit s h ht).1 (hit s h ht).2
  dsimp only
  rw [public_path,semXIR_seq]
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
theorem public_locate_reads (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).public_Reads r root j row) :
    let v := semXIR (crTape c π L) (public_locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length, ∃ suffix : ByteArray,
      L[a].1 = (tree k).payload row ++ suffix ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := public_prepared (tree k) r root j _ h op.range
  obtain ⟨hv,hq⟩ := op.run _ ready digest
  rw [public_locate,semXIR_seq,public_route_sem _ _ _ _ h.inv j op.range h.position,← st.base,← st.slot,
    ← public_leaf_depth _ _ op.range]
  exact ⟨hv.ok,hq⟩
theorem public_prefix_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (j : Opening76Domain.Position k) (hj : rd s.M cursor = toWord j.val) :
    let u := semXIR I (public_probePrefix k) s
    let v := semXIR I (public_locate k) s
    X.Inv u.M ∧ rd u.M crP = toWord j.val ∧
      (if (rd u.M 192).toNat = 1 then some (rd u.M 187).toNat else none) =
        JointScan.point s.M k.val j.val ∧
      (∀ z ∈ [crX,crQn,crOk], rd u.M z = rd v.M z) ∧
      rd u.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → rd u.M z = rd s.M z := by
  obtain ⟨⟨wf,_,_,_,_⟩,lo,nw,_,_⟩ := public_prefix_static k 0
  obtain ⟨wl,ll,_,_,_,_,fl⟩ := public_locate_static k 0
  let v := semXIR I (public_locate k) s
  let w := semXIR I logical v
  have hv : X.Inv v.M := inv_sem I wl hs
  have ww : WF logical := by simp [logical,WF,Prim.dst,crP]
  have hw : X.Inv w.M := inv_sem I ww hv
  have hpos : rd w.M crP = toWord j.val := (logical_sem I v hv).trans
    ((frame I _ s wl hs cursor (by decide) (fl _ (by simp))).trans hj)
  obtain ⟨point,low⟩ := PublicRows.coord_sem k I w hw hpos j.isLt
  have high (z : Nat) (hz : regs ≤ z) : rd w.M z = rd s.M z :=
    (hframe I logical v (by simp [logical,Lo,Prim.dst,crP,regs]) z hz).trans (hframeK I _ s ll z hz)
  refine ⟨inv_sem I wf hs,?_,?_,?_,frame I _ s wf hs 209 (by decide) nw,hframeK I _ s lo⟩
  · rw [public_probePrefix,semXIR_seq,semXIR_seq]
    exact (low crP (by decide)).trans hpos
  · rw [public_probePrefix,semXIR_seq,semXIR_seq]
    refine point.trans ?_
    have hb : regs ≤ JointScan.slot k.val (j.val / 4) :=
      le_trans (show regs ≤ JointScan.base k.val by unfold JointScan.base regs; omega) (Nat.le_add_right ..)
    simp only [JointScan.point,high _ (hb.trans (Nat.le_add_right _ 4)),
      high _ (hb.trans (Nat.le_add_right _ (j.val%4)))]
  · intro z hz
    rw [public_probePrefix,semXIR_seq,semXIR_seq]
    refine (low z ?_).trans (frame I logical v ww hv z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl <;> simp +decide [logical,Writes]
noncomputable def public_accepts (visible : Opening76Domain.Position k → Bool) (x : Opening76Domain.Position k → Word) (data : Opening76Domain.Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (j : Opening76Domain.Position k) : Bool :=
  visible j && decide (RowFold.result (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j))))
structure public_Coverage (k : Fin 3) (r : Layer.Reader c π L) (root : Digest) (M : Mem)
    (visible : Opening76Domain.Position k → Bool) (x : Opening76Domain.Position k → Word) (data : Opening76Domain.Position k → ByteArray) : Prop where
  staged : Staged k r root M
  hit : ∀ j, visible j = true →
    JointScan.point M k.val j.val = some (x j).toNat ∧
    (tree k).public_Reads r root j.val (data j)
  miss : ∀ j, visible j = false → JointScan.point M k.val j.val = none ∨
    ∀ s : St, X.Inv s.M → Rows.Outside M s.M → rd s.M cursor = toWord j.val →
      rd (semXIR (crTape c π L) (public_locate k) s).M crOk = 0
theorem public_scan_point (out : Rows.Outside M N) (j : Opening76Domain.Position k) :
    JointScan.point N k.val j.val = JointScan.point M k.val j.val := by
  have hj : j.val < 23592960 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan.slot k.val (j.val / 4)+i) = rd M (JointScan.slot k.val (j.val / 4)+i) := by
    have := k.isLt
    apply out.2.2
    · unfold JointScan.slot JointScan.base regs; omega
    · left; unfold JointScan.slot JointScan.base Rows.countAddr; omega
  simp only [JointScan.point,f 4 le_rfl,f (j.val%4) (by omega)]
theorem public_probe_ok {r : Layer.Reader c π L} {root : Digest}
    {visible : Opening76Domain.Position k → Bool} {x : Opening76Domain.Position k → Word} {data : Opening76Domain.Position k → ByteArray}
    (cov : public_Coverage k r root M visible x data) (tb : Tables k cs P M) :
    PublicRows.ProbeOk x (public_accepts visible x data cs P) (crTape c π L) M (public_probe k) := by
  intro j s hs out hj
  let I := crTape c π L
  let u := semXIR I (public_probePrefix k) s
  obtain ⟨hu,idx,point,reg,keep,high⟩ := public_prefix_sem k I s hs j hj
  rw [public_scan_point out j] at point
  obtain ⟨⟨wf,_⟩,_,_,nw⟩ := eligible_static k 0
  have fr (a : Nat) (ha : a ∈ [209,187,crP]) : rd (semXIR I (eligible k) u).M a = rd u.M a :=
    frame I _ u wf hu a ((by decide : ∀ i ∈ [209,187,crP], i < regs) a ha) (nw a ha)
  rw [public_probe,semXIR_seq]
  let t := semXIR I (eligible k) u
  have res : (∀ z, regs ≤ z → rd t.M z = rd s.M z) ∧
      (rd t.M 208 ≠ 0 ↔ public_accepts visible x data cs P j = true) ∧
      (public_accepts visible x data cs P j = true → rd t.M 187 = x j) := by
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
        rw [zero]; simp only [public_accepts,hv,Bool.false_and]; decide
      · simp only [public_accepts,hv,Bool.false_and,Bool.false_eq_true,false_implies]
    | true =>
      obtain ⟨vis,op⟩ := cov.hit j hv
      rw [vis] at point
      split at point
      next h =>
        have seen : rd u.M 192 = 1 := BitVec.eq_of_toNat_eq h
        have hx : rd u.M 187 = x j := BitVec.eq_of_toNat_eq (Option.some.inj point)
        obtain ⟨ok,a,ha,_,he,addr,_⟩ := public_locate_reads s hs (cov.staged.outside out) j.val hj _ op
        have tables : Tables k cs P u.M := (tb.keep (fun z hz =>
          out.2.2 z (le_trans (by decide : regs ≤ Rows.positions+65554) hz) (.inr hz))).high high
        obtain ⟨eq,f⟩ := eligible_hit r u hu tables ((reg _ (by simp)).trans ok) seen
          a ha ((reg _ (by simp)).trans addr) _ _ he op.size
        refine ⟨fun z hz => (f z hz).trans (high z hz),?_,fun _ => (fr 187 (by simp)).trans hx⟩
        simpa only [public_accepts,hv,Bool.true_and,decide_eq_true_eq,Lvm.X.rdK,hx] using eq
      next => cases point
  exact ⟨(fr 209 (by simp)).trans keep,res.1,res.2.1,res.2.2,(fr crP (by simp)).trans idx⟩
end Packed674.Machine
namespace Packed674.Layer
open RecursionFast Trial.Entry.Opening.Trace
theorem public_prefix_eq (l : Layer) (pre : Log) (root : Digest) (p : Nat) :
    l.public_prefixRow pre root p = Auth.prefixRow l pre root p := by
  have key : l.public_firstKey = Auth.firstKey l := by cases l <;> rfl
  have sz : l.payloadSize = Auth.payloadSize l := by cases l <;> rfl
  have exp : l.expandPayload = Auth.expandPayload l := by cases l <;> rfl
  have hw (shift d : Nat) :
      l.public_prefixWalk pre p root shift d = Auth.prefixWalk l pre p root shift d := by
    induction d generalizing shift with
    | zero => rfl
    | succ d ih =>
      simp only [public_prefixWalk,Auth.prefixWalk,ih,key]
  unfold public_prefixRow Auth.prefixRow
  simp only [hw,key,sz,exp]
end Packed674.Layer
