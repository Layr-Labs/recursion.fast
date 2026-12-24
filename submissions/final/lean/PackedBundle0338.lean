import PackedBEEPExpand
import PackedBundle0331
import PackedBundle0335
import PackedBundle0318
import Batteries.Tactic.OpenPrivate
import PackedBEEPKRun
import PackedBundle0333
import PackedBundle0307

section ScopePackedBEEPEvaluate


namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem expand_read (z : FE2) (skip n : Nat) (hn : skip+n ≤ 16) :
    (expand (factors z) skip n).size = 2^n ∧
    ∀ i < 2^n, (expand (factors z) skip n)[i]!.toE2 = atom z.toE2 (2^skip*i) := by
  induction n with
  | zero =>
    simp only [expand,List.range_zero,List.foldl_nil,Array.size_singleton,pow_zero]
    refine ⟨trivial,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [atom_zero]
  | succ n ih =>
    obtain ⟨len,read⟩ := ih (by omega)
    let xs := expand (factors z) skip n
    let f := (factors z)[skip+n]!
    have ef : f.toE2 = factorVal z.toE2 (skip+n) := factors_spec z _ (by omega)
    have step : expand (factors z) skip (n+1) = stretch xs f xs.size := by
      simp only [expand,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,xs,f]
    change xs.size = 2^n at len
    change ∀ i < 2^n, xs[i]!.toE2 = _ at read
    obtain ⟨size,lo,hi⟩ := stretch_read xs f xs.size le_rfl
    rw [step,size,pow_succ,mul_two]
    refine ⟨by rw [len],fun i h => ?_⟩
    by_cases small : i < 2^n
    · rw [lo i (by omega),read i small]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show xs.size ≤ i by omega)
      have hj : j < 2^n := by omega
      rw [hi j (by omega),FE2.fe2_mul_eq,ef,read j hj,len,mul_add,← pow_add,
        atom_add _ (by omega) (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hj (by positivity))]

theorem evaluate_spec (z : FE2) (skip : Nat) (hs : skip+7 ≤ 16) (poly : Array FE2)
    (hp : 128 ≤ poly.size) :
    (evaluate7 (factors z) skip poly).toE2 =
      ∑ i ∈ Finset.range 128, poly[i]!.toE2 * atom z.toE2 (2^skip*i) := by
  obtain ⟨len,read⟩ := expand_read z skip 7 hs
  rw [evaluate_eq,zip_sum (· * ·) FE2.toE2 FE2.fe2_mul_eq _ _ 0 (by rw [Array.length_toList,len]; exact hp)]
  rw [FE2.toE2_zero,zero_add,Array.length_toList,len]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Array.getElem!_toList,read i (Finset.mem_range.mp hi),Nat.zero_add,mul_comm]

end Packed674.BEEP

end ScopePackedBEEPEvaluate

section ScopePackedExtChainSlots



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 24000

abbrev Slot := Nat × Nat
def raw (start n : Nat) : List Slot :=
  (List.range n).map fun i => (64 * (start+i),64)

-- Slot 164 straddles the two nonce fragments. Recover its two low bits
-- with the other words and add the five high bits afterwards.
def nonce (bit n : Nat) : Slot :=
  if bit+n ≤ 48 then (8+bit,n)
  else if 48 ≤ bit then (8*6104+(bit-48),n) else (54,2)

def unpack (π : Proof) (s : Slot) : ByteArray :=
  if s = (54,2) then putLE64 (extractBitsNat π 54 2 + 4 * extractBitsNat π (8*6104) 5)
    else inflateWord π s

def bodySlots : List Slot → Nat → Nat → List Slot
  | [],_,_ => []
  | (tag,n)::tail,w,bit =>
    if tag = 0 then raw w n ++ bodySlots tail (w+n) bit
    else nonce bit n :: bodySlots tail w (bit+n)

def validBody : List Slot → Nat → Nat → Bool
  | [],w,bit => decide (w = 763 ∧ bit = 1002)
  | (tag,n)::tail,w,bit =>
    if tag = 0 then decide (w+n ≤ 763) && validBody tail (w+n) bit
    else decide (n < 64 ∧ bit+n ≤ 1008 ∧
      (bit+n ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ n = 7) ∧ (bit = 46 → n = 7)) &&
      validBody tail w (bit+n)

def bodySpec := frontSpec.toList.extract 6 268
def headerSlots : List Slot := [(216173015878495315,65),(1,65),(131072,65)] ++ raw 1 102
def slots := headerSlots ++ raw 778 17 ++ bodySlots bodySpec 103 0 ++ raw 795 1487

theorem body_valid : validBody bodySpec 103 0 := by decide +kernel
theorem slots_length : slots.length = Dense.denseWordsB := by decide +kernel
theorem slots_good : slots.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel
theorem slots_split : slots[164]? = some (54,2) ∧
    (slots.take 164 ++ slots.drop 165).contains (54,2) = false := by decide +kernel

theorem nonce_eq (π : Proof) (hp : 6224 ≤ π.size)
    (bit width : Nat) (hw : width < 64) (fit : bit + width ≤ 1008)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ width = 7)
    (split : bit = 46 → width = 7) :
    unpack π (nonce bit width) = putLE64 (extractBitsU64 (stream π) bit width).toNat := by
  rw [extractBitsU64_toNat _ _ _ hw,extract_stream π hp _ _ (by omega) fit aligned]
  unfold nonce
  split
  next h =>
    have ne : (8+bit,width) ≠ (54,2) := by simp; omega
    simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
  next h =>
    split
    next h' =>
      have ne : (8*6104+(bit-48),width) ≠ (54,2) := by simp; omega
      simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
    next => simp [unpack]

theorem dataRun_eq (p : ByteArray) (wStart count : Nat) (h : 8 * (wStart + count) ≤ p.size) :
    concatBytes (((List.range count).map fun i => (64 * (wStart + i), 64)).map (inflateWord p)) =
      p.extract (8 * wStart) (8 * wStart + 8 * count) := by
  induction count generalizing wStart with
  | zero =>
    simp [concatBytes]
  | succ count ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
    have hmap : ((List.range count).map (· + 1)).map (fun i => (64 * (wStart + i), 64)) =
        (List.range count).map (fun i => (64 * (wStart + 1 + i), 64)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap]
    change inflateWord p (64 * (wStart + 0), 64) ++
      concatBytes (((List.range count).map (fun i => (64 * (wStart + 1 + i), 64))).map (inflateWord p)) = _
    rw [Nat.add_zero, ih (wStart + 1) (by omega), inflateWord_aligned64 p wStart (by omega)]
    rw [show 8 * (wStart + 1) = 8 * wStart + 8 by omega, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1; omega

theorem raw_eq (π : Proof) (w count : Nat) (h : 8*(w+count) ≤ π.size) :
    concatBytes ((raw w count).map (unpack π)) = π.extract (8*w) (8*w+8*count) := by
  rw [← dataRun_eq π w count h]
  apply congrArg concatBytes
  unfold raw
  apply List.map_congr_left
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact ite_eq_right (by simp)

end Packed674.Machine.Chain

end ScopePackedExtChainSlots

section ScopePackedFreeze



open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot

namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS
set_option maxRecDepth 5000

theorem seed_window (c : Cursor) (hn : c.k + 40 ≤ c.pi.size)
    (hs : (seedQuery c).size ≤ queryCap) : InWins (seedRoot c) (seedQuery c) := by
  let cap := c.pi.extract c.k (c.k+32)
  let nonce := c.pi.extract (c.k+32) (c.k+40)
  have hc : cap.size = 32 := by unfold cap; rw [ByteArray.size_extract]; omega
  have h8 : nonce.size = 8 := by unfold nonce; rw [ByteArray.size_extract]; omega
  have root : (seedRoot c).toList = cap.data.toList := by
    apply List.ext_getElem
    · simp [show cap.data.size = 32 from hc]
    intro i hi hj
    have hl : i < cap.size := by simpa using hj
    simp only [seedRoot,Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos cap i hl
  change InWins _ (digestBytes c.st ++ ((c.pending ++ cap) ++ nonce))
  rw [Lvm6.UnifiedPot.digestBytes_eq_toQ]
  apply Scheme.inWins_of_inMsg
  · change 32 + (c.pending ++ cap ++ nonce).size ≤ queryCap
    change (digestBytes c.st ++ ((c.pending ++ cap) ++ nonce)).size ≤ queryCap at hs
    rw [ByteArray.size_append,show (digestBytes c.st).size = 32 from c.st.size_toArray] at hs
    exact hs
  · left
    have hl : nonce.data.toList.length = 8 := by simpa using h8
    rw [ByteArray.data_append,ByteArray.data_append,Array.toList_append,Array.toList_append,← root,
      List.append_assoc,List.length_append,List.length_append,Vector.length_toList,hl]
    refine ⟨by omega,?_⟩
    rw [show c.pending.data.toList.length + (32 + 8) - 40 = c.pending.data.toList.length by omega,
      List.drop_left,Scheme.dg_toList_append]

theorem seed_before {L : Log} (c : Cursor) (hn : c.k+40 ≤ c.pi.size)
    (hs : (seedQuery c).size ≤ queryCap) (hb : ¬ FullBad L) (i : Fin L.length)
    (hi : L[i.val].1 = seedQuery c) {q : ByteArray} (hq : (q,seedRoot c) ∈ L) :
    (q,seedRoot c) ∈ L.take i.val := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hq
  have early : j < i.val := by
    by_contra! h
    apply hb
    right; right
    refine ⟨i.val,j,h,hj,?_⟩
    rw [hi,e]
    exact seed_window c hn hs
  have ht : j < (L.take i.val).length := by simp; omega
  exact List.mem_iff_getElem.mpr ⟨j,ht,by rwa [List.getElem_take]⟩

end Packed674.Wire

namespace Packed674.Layer
open RecursionFast

def NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = l.pair i x y) ∨ ∃ row : ByteArray, row.size = 256 ∧ q = row ++ l.header i

def LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, l.NodeRequest child q ∧ (l.pair i a b,d) ∈ L.take cutoff ∧ l.Linked root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))

variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}

theorem Linked.freeze (link : l.Linked root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2^s = j → 0 < j → ¬l.LateEdge root L cutoff j)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) :
    l.Linked root (L.take cutoff) i d ∧ ∀ q, l.NodeRequest i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩

theorem Opened.freeze {row : ByteArray} (op : l.Opened root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2^s = j → 0 < j → ¬l.LateEdge root L cutoff j) :
    l.Opened root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := hl.freeze early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨row,hr,rfl⟩) hm,h⟩

end Packed674.Layer

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Packed674.Wire
set_option maxRecDepth 5000

structure FrozenRoot (l : Layer) (L : Log) (root : Digest) (i : Fin L.length) : Prop where
  chain : Chain L L[i.val].1
  paid : ticket L[i.val].2 < fee (seedPrice l)
  unique : ∀ j : Fin L.length, L[j.val].1 = L[i.val].1 → j = i
  early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take i.val

theorem frozen_seed {L : Log} {l : Layer} {initial : Digest × Array Sample}
    {c t : Cursor} (h : Success L (seed l) c initial t) (ha : Anchored L c.st)
    (hb : ¬ FullBad L) (size : c.pending.size + 72 ≤ queryCap) :
    ∃ i : Fin L.length, FrozenRoot l L initial.1 i := by
  obtain ⟨root,chain,hn,i,hi,paid,unique⟩ := seed_cutoff h ha (Classical.byContradiction fun e => hb (.inl e))
  have hs : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    omega
  rw [root]
  refine ⟨i,?_,paid,?_,fun _ hq => seed_before c hn hs hb i hi hq⟩
  · rwa [hi]
  · rwa [hi]

theorem LiveTranscript.first_root {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    ∃ front initial t i, Front.expand pi = some front ∧
      (Front.afterSeed front t initial).runLog L = some true ∧
      FrozenRoot .first L initial.1 i := by
  obtain ⟨front,_,st,t,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  exact ⟨front,initial,t,i,he,rest,frozen⟩

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000

theorem FrozenRoot.lookup {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3}
    (r : Reader c π L) (atSeed : FrozenRoot (tree k) L root ⟨r.cutoff,r.hc⟩)
    (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Opened root L j row) (hc : (tree k).Clear r root j)
    (early : ∀ shift i, (tree k).leaf j / 2^shift = i → 0 < i →
      ¬ (tree k).LateEdge root L r.cutoff i) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf j) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size :=
  locate_sem s hs st j hj row (op.freeze atSeed.early early) hc

end Packed674.Machine

end ScopePackedFreeze

section ScopePackedExtScanFrame


open private Lvm6.Balanced.DomainLog.init_loop from PackedDomainLog
open private Lvm6.Balanced.DomainLog.run_loop from PackedDomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def AwayFrom (l z : Nat) := regs ≤ z ∧ (z < base l ∨ base l + 2^24 ≤ z)

theorem deposit_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (deposit l) s).M z = rd s.M z := by
  obtain ⟨high,away⟩ := free
  unfold regs at high
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 z (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      have lim := groups_le l
      rw [hw,ite_eq_right (by unfold slot; omega)]
      exact hf z (by omega)
    · simp only [h',ite_false,ite_true]
      exact hf z (by omega)
  · rw [ite_eq_right h]; rfl

theorem step_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (step l) s).M z = rd s.M z := by
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  rw [step,semXIR_seq,hframe I _ _ (skip_static 5).2.1 z free.1,visit,semXIR_seq,
    deposit_frame I v hv hz' hl free,hframe I _ s (readGroup_static l).2.1 z free.1]

theorem iter_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) (n : Nat) :
    rd (iterL (semXIR I (step l)) 207 n s).M z = rd s.M z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    have h := free.1
    rw [iterL_succ',rd_decS (by unfold regs at h; omega),step_frame I t hi hsize hl free]
    exact ih

theorem scan_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (scan l) s).M z = rd s.M z := by
  obtain ⟨hw,hsize,_,hslot⟩ := Lvm6.Balanced.DomainLog.init_loop I s start start_static.1 start_static.2.1 hs hz z free.1
  rw [scan,Lvm6.Balanced.DomainLog.run_loop I s start (step l) _ rfl]
  exact (iter_frame I _ hw hsize hl free _).trans hslot

end Lvm6.Balanced.DomainLog

end ScopePackedExtScanFrame

section ScopePackedBEEPKBasis


namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem k_spec (x : FK) (rs : List FK) (hb : rs.length ≤ 8)
    (h : ∀ i, i < rs.length → rs[i]!.toBF64 = vanishingAt i (basisVec i)) :
    let st := rs.foldl kStep (#[1],x)
    st.1.size = min 132 (2^rs.length) ∧ st.2.toBF64 = vanishingAt rs.length x.toBF64 ∧
      ∀ i, i < st.1.size → Quad.C st.1[i]!.toBF64 = atom (Quad.C x.toBF64) i := by
  induction rs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,by simp [vanishingAt],?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [atom_zero,quad_cast]
  | append_singleton rs r ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hb
    have prev (i : Nat) (hi : i < rs.length) : rs[i]!.toBF64 = vanishingAt i (basisVec i) := by
      have hh := h i (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left hi] at hh
      rw [getElem!_pos rs i hi]
      exact hh
    have hr : r.toBF64 = vanishingAt rs.length (basisVec rs.length) := by
      have hh := h rs.length (by simp)
      rw [getElem!_pos _ _ (by simp),List.getElem_append_right le_rfl] at hh
      simpa using hh
    let st := rs.foldl kStep (#[1],x)
    obtain ⟨len,ev,read⟩ := ih (by omega) prev
    have small : 2^rs.length ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (show rs.length ≤ 7 by omega)
    change st.1.size = _ at len
    rw [min_eq_right (by omega)] at len
    change st.2.toBF64 = _ at ev
    let n := min st.1.size (132-st.1.size)
    let f := st.2*r⁻¹
    obtain ⟨size,lo,hi⟩ := stretch_read st.1 f n (min_le_left _ _)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add]
    change (stretch st.1 f n).size = _ ∧ (st.2*st.2+r*st.2).toBF64 = _ ∧ _
    refine ⟨by rw [size,pow_succ]; unfold n; omega,?_,?_⟩
    · simp only [FK.toBF64_add,FK.toBF64_mul,hr,ev,vanishingAt_succ,pow_two]
    · intro i hit
      change i < (stretch st.1 f n).size at hit
      change Quad.C (stretch st.1 f n)[i]!.toBF64 = _
      rw [size] at hit
      by_cases lt : i < st.1.size
      · rw [lo i lt]
        exact read i lt
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show st.1.size ≤ i by omega)
      have jn : j < n := by omega
      have js : j < st.1.size := jn.trans_le (min_le_left _ _)
      have fj : Quad.C f.toBF64 = factorVal (Quad.C x.toBF64) rs.length := by
        simp only [f,FK.toBF64_mul,FK.toBF64_inv,ev,hr,factorVal,normVanishing,
          Polynomial.map_mul,map_C,eval_mul,eval_C,quad_cast,map_mul,map_inv₀]
        rw [mul_comm]
        simp only [eval_map_apply,eval_vanishing]
      have rj : Quad.C st.1[j]!.toBF64 = atom (Quad.C x.toBF64) j := read j js
      rw [hi j jn,FK.toBF64_mul,show ∀ a b : K, Quad.C (a*b) = Quad.C a * Quad.C b by
        intro a b; simp only [quad_cast,map_mul],rj,fj,len,atom_add _ (by omega) (by omega)]

end Packed674.BEEP

end ScopePackedBEEPKBasis

section ScopePackedBEEPTerminal



namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
open Lvm6.Balanced.Adaptive
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def terminalPoly (poly : Array FE2) := Basis.message 132 (fun i => poly[i]!.toE2)

theorem terminal_eval (z : FE2) (poly : Array FE2) (hp : poly.size = 132) :
    (evaluate7 (factors z) 0 poly + overflow (factors z) 7 (poly.extract 128 132)).toE2 =
      (terminalPoly poly).eval z.toE2 := by
  rw [FE2.toE2_add,evaluate_spec z 0 (by decide) _ (by omega),overflow_spec _ _ (by decide),
    terminalPoly,show 132 = 128+4 by decide,message_at,message_at,Finset.sum_range_add,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [pow_zero,one_mul]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    have read : (poly.extract 128 132)[j]! = poly[128+j]! := by
      rw [getElem!_pos _ _ (by simp [hp]; omega),Array.getElem_extract,getElem!_pos poly _ (by omega)]
    have add : atom z.toE2 (128+j) = atom z.toE2 j * factorVal z.toE2 7 :=
      atom_add z.toE2 (v:=7) (i:=j) (by decide) (by omega)
    rw [read,add]
    ring

theorem terminal_passes {poly : Array FE2} (hp : poly.size = 132) {ss : Array Sample}
    (h : ss.all (fun s => terminalCheck s poly) = true) :
    passes ss.toList (fun _ : Fin 0 → Bool => terminalPoly poly) := by
  intro s hs
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hs
  rw [Array.getElem_toList] at eq
  have check := Array.all_eq_true.mp h i (by simpa using hi)
  rw [eq] at check
  have e := eq_of_beq (Bool.and_eq_true_iff.mp check).2
  change (terminalPoly poly).eval s.z.toE2 = s.target.toE2
  rw [e,terminal_eval _ _ hp]

end
end Packed674.BEEP

end ScopePackedBEEPTerminal

section ScopePackedBEEPTerm


namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def scale (z : E2) (alpha : Nat → E2) (n : Nat) : E2 :=
  ∏ i ∈ Finset.range n, (1 + alpha i + alpha i * factorVal z i)

def scaleRun (z : FE2) (alpha : Nat → FE2) (u : FE2) (n : Nat) : FE2 :=
  (List.range n).foldl (fun s i => s * (1 + alpha i + alpha i * (factors z)[i]!)) u

theorem scale_eq (z : FE2) (alpha : Nat → FE2) (u : FE2) (n : Nat) (hn : n ≤ 16) :
    (scaleRun z alpha u n).toE2 = u.toE2 * scale z.toE2 (fun i => (alpha i).toE2) n := by
  induction n with
  | zero => simp [scaleRun,scale]
  | succ n ih =>
    have step : scaleRun z alpha u (n+1) =
        scaleRun z alpha u n * (1 + alpha n + alpha n * (factors z)[n]!) := by
      simp only [scaleRun,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step,FE2.fe2_mul_eq,ih (by omega)]
    simp only [FE2.toE2_add,FE2.toE2_one,FE2.fe2_mul_eq,factors_spec z n hn,
      scale,Finset.prod_range_succ,mul_assoc]

theorem term_eq (t : Term) (alphas poly : Array FE2) (hs : t.skip + 7 ≤ 16) (hp : 128 ≤ poly.size) :
    (t.final alphas poly).toE2 =
      t.scale.toE2 * scale t.z.toE2 (fun i => alphas[12-t.skip+i]!.toE2) t.skip *
      ∑ i ∈ Finset.range 128, poly[i]!.toE2 * atom t.z.toE2 (2^t.skip*i) := by
  let a := fun i => alphas[12-t.skip+i]!
  have step : t.final alphas poly =
      scaleRun t.z a t.scale t.skip * evaluate7 (factors t.z) t.skip poly := by
    simp only [Term.final,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl,pure_bind,← List.range_eq_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    rfl
  rw [step,FE2.fe2_mul_eq,scale_eq _ _ _ _ (by omega),evaluate_spec _ _ hs _ hp]

end
end Packed674.BEEP

end ScopePackedBEEPTerm

section ScopePackedExtWalk


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- Local interface for a merge on two adjacent source halves. -/
structure BlockOk (v : Nat) (x : XIR) : Prop where
  wf : WF x
  loop : NoLoopT x
  silent : hasOut x = false
  writes : ∀ z, 193 < z → ¬ Writes x z
  run : ∀ (I : Array Word) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
    ∀ (p q : Nat), rd s.M 195 = toWord p → rd s.M 196 = toWord q →
    regs ≤ p → regs ≤ q → p+2*2^(v+1) ≤ XB.mem6B → q+2*2^(v+1) ≤ XB.mem6B →
    (p+2*2^(v+1) ≤ q ∨ q+2*2^(v+1) ≤ p) →
    ∀ (lo hi : Nat → E2), (∀ i < 2^v, rdE2 s.M (p+2*i) = lo i) →
    (∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i) →
    (∀ i < 2*2^(v+1), rd s.M (q+i) = 0) →
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = merge v lo hi i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z

def stageStart (src dst h v : Nat) : XIR := .blk [
  .const 195 (toWord src),.const 196 (toWord dst),.const 197 (toWord (2^(h-(v+1))))]
def stageAdvance (v : Nat) : XIR := .blk [
  .const 194 (toWord (2*2^(v+1))),.op .add 195 195 194,.op .add 196 196 194]
def stageWalk (src dst h v : Nat) (x : XIR) : XIR :=
  .seq (stageStart src dst h v)
    (.loopK 198 197 (toWord (2^(h-(v+1)))) (.seq x (stageAdvance v)))

theorem stage_count (h v : Nat) (hh : h ≤ 17) : 2^(h-(v+1)) < (2:Nat)^64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem stageWalk_static (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17) :
    WF (stageWalk src dst h v x) ∧ NoLoopT (stageWalk src dst h v x) ∧
    hasOut (stageWalk src dst h v x) = false ∧
    sizeIR (stageWalk src dst h v x) = 23+sizeIR x ∧
    (∀ t, cost (stageWalk src dst h v x) t = 14+2^(h-(v+1))*(cost x t+9)) ∧
    ∀ z, 198 < z → ¬ Writes (stageWalk src dst h v x) z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [stageWalk,stageStart,stageAdvance,WF,Prim.dst,ok.wf,Writes,
      ok.writes 198 (by decide),cTmp,regs]
  · simp [stageWalk,stageStart,stageAdvance,NoLoopT,ok.loop]
  · simp [stageWalk,stageStart,stageAdvance,hasOut,ok.silent]
  · simp [stageWalk,stageStart,stageAdvance,sizeIR,blkSteps]; omega
  · intro t
    simp [stageWalk,stageStart,stageAdvance,cost,blkSteps,toNat_toWord (stage_count h v hh)]
    ring
  · intro z hz
    simp [stageWalk,stageStart,stageAdvance,Writes,Prim.dst,ok.writes z (by omega),cTmp]; omega

structure StageWalkInv (M : Mem) (src dst v : Nat) (a : Nat → E2) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  read : rd s.M 195 = toWord (src+j*(2*2^(v+1)))
  write : rd s.M 196 = toWord (dst+j*(2*2^(v+1)))
  out : ∀ b < j, ∀ i < 2^(v+1),
    rdE2 s.M (dst+b*(2*2^(v+1))+2*i) = forward (v+1) (fun u => a (b*2^(v+1)+u)) i
  keep : ∀ z, 198 < z → (z < dst ∨ dst+j*(2*2^(v+1)) ≤ z) → rd s.M z = rd M z

theorem stageAdvance_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (stageAdvance v) s
    Inv t.M ∧ rd t.M 195 = toWord (p+2*2^(v+1)) ∧ rd t.M 196 = toWord (q+2*2^(v+1)) ∧
    ∀ z, 196 < z → rd t.M z = rd s.M z := by
  refine ⟨inv_sem I (by simp [stageAdvance,WF,Prim.dst]) hs,?_⟩
  rw [stageAdvance,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,hp,hq,add_toWord]
  intro z hz
  simp [show z ≠ 194 by omega,show z ≠ 195 by omega,show z ≠ 196 by omega]

theorem stageWalk_entry (src dst h v : Nat) (a : Nat → E2) (M : Mem) (s : St)
    (hs : Inv s.M) (hz : s.M.size = M.size)
    (hp : rd s.M 195 = toWord src) (hq : rd s.M 196 = toWord dst)
    (hf : ∀ z, 198 < z → rd s.M z = rd M z) :
    StageWalkInv M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) s.M,s.o⟩ := by
  refine ⟨inv_entryK hs (by decide),?_,?_,?_,fun _ hb => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hp]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hq]
  · intro z he _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega),hf z he]

theorem stageWalk_start (src dst h v : Nat) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : Inv s.M) :
    let t := semXIR I (stageStart src dst h v) s
    Inv t.M ∧ rd t.M 197 = toWord (2^(h-(v+1))) ∧
    StageWalkInv s.M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) t.M,t.o⟩ := by
  let t := semXIR I (stageStart src dst h v) s
  have ht : Inv t.M := inv_sem I (by simp [stageStart,WF,Prim.dst]) hs
  have he : rd t.M 195 = toWord src ∧ rd t.M 196 = toWord dst ∧
      rd t.M 197 = toWord (2^(h-(v+1))) ∧ ∀ z, 198 < z → rd t.M z = rd s.M z := by
    unfold t stageStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz
    simp [show z ≠ 195 by omega,show z ≠ 196 by omega,show z ≠ 197 by omega]
  exact ⟨ht,he.2.2.1,stageWalk_entry src dst h v a s.M t ht (size_sem I _ s) he.1 he.2.1 he.2.2.2⟩

theorem stageWalk_block (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    let q := dst+j*(2*2^(v+1))
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = forward (v+1) (fun u => a (j*2^(v+1)+u)) i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z := by
  have bound := Layer.block_bound hv j hj
  let p := src+j*(2*2^(v+1))
  let q := dst+j*(2*2^(v+1))
  have read (k : Nat) (hk : k < 2*2^(v+1)) :
      rd s.M (p+k) = rd M (p+k) := by
    unfold regs at ls
    unfold p
    exact hs.keep _ (by omega) (by omega)
  have he (k : Nat) (hk : k+1 < 2*2^(v+1)) :
      rdE2 s.M (p+k) = rdE2 M (p+k) := by
    apply rdE2_of_frame (read k (by omega))
    rw [Nat.add_assoc]; exact read (k+1) hk
  have clear (k : Nat) (hk : k < 2*2^(v+1)) : rd s.M (q+k) = 0 := by
    unfold regs at ld
    unfold q
    rw [hs.keep _ (by omega) (by omega),Nat.add_assoc]
    exact zero _ (by omega)
  obtain ⟨hl,hr⟩ := ha.pair hv j hj
  have hp : p = src+2*(j*2^(v+1)) := by unfold p; rw [Nat.mul_left_comm j]
  have hw : 2^(v+1) = 2^v*2 := pow_succ _ _
  have hs' : XB.mem6B ≤ s.M.size := hz.trans_eq hs.size.symm
  have low (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*i) = forward v (fun u => a (j*2^(v+1)+u)) i := by
    rw [he _ (by omega),hp]; exact hl i hi
  have high (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*2^v+2*i) = forward v (fun u => a (j*2^(v+1)+(2^v+u))) i := by
    rw [Nat.add_assoc,he _ (by omega),hp,← Nat.add_assoc]; exact hr i hi
  obtain ⟨ht,out,keep⟩ := ok.run I s hs.inv hs' p q hs.read hs.write
    (by unfold p; omega) (by unfold q; omega) (by unfold p; omega) (by unfold q; omega)
    (by unfold p q; omega) _ _ low high clear
  refine ⟨ht,fun i hi => ?_,keep⟩
  rw [forward]
  exact out i hi

theorem stageWalk_step (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    StageWalkInv M src dst v a (j+1) (decS 198 (semXIR I (.seq x (stageAdvance v)) s)) := by
  let t := semXIR I x s
  obtain ⟨ht,out,keep⟩ := stageWalk_block src dst h v x ok hv I M hz ls ld bs bd sep a ha zero j s hj hs
  unfold regs at ld
  have hp := (keep 195 (by decide) (by omega)).trans hs.read
  have hq := (keep 196 (by decide) (by omega)).trans hs.write
  obtain ⟨hu,hr,hw,hf⟩ := stageAdvance_sem v I t ht hp hq
  let w := decS 198 (semXIR I (stageAdvance v) t)
  have same (z : Nat) (he : 198 < z) : rd w.M z = rd t.M z :=
    (rd_decS (by omega) _).trans (hf _ (by omega))
  rw [semXIR_seq]
  refine ⟨inv_decS hu (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,hs.size]
  · rw [rd_decS (by decide),hr,Nat.succ_mul j,Nat.add_assoc]
  · rw [rd_decS (by decide),hw,Nat.succ_mul j,Nat.add_assoc]
  · intro b hb i hi
    have hu' := rdE2_of_frame (same (dst+b*(2*2^(v+1))+2*i) (by omega))
      (same _ (by omega))
    refine hu'.trans ?_
    by_cases he : b = j
    · subst b; exact out i hi
    · have hbj : b < j := by omega
      have bound := Nat.mul_le_mul_right (2*2^(v+1)) (Nat.succ_le_of_lt hbj)
      rw [Nat.succ_mul] at bound
      exact (rdE2_of_frame (keep _ (by omega) (by omega)) (keep _ (by omega) (by omega))).trans
        (hs.out b hbj i hi)
  · intro z he ho
    rw [Nat.succ_mul] at ho
    exact (same z he).trans ((keep z (by omega) (by omega)).trans (hs.keep z he (by omega)))

theorem stageWalk_sem (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17)
    (hv : v < h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer s.M src h v a) (zero : ∀ i < 2*2^h, rd s.M (dst+i) = 0) :
    let t := semXIR I (stageWalk src dst h v x) s
    Inv t.M ∧ Layer t.M dst h (v+1) a ∧
    ∀ z, 198 < z → (z < dst ∨ dst+2*2^h ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,hn,h0⟩ := stageWalk_start src dst h v a I s hs
  have he := loopK_run I (c := 198) (n := 197) (.seq x (stageAdvance v))
    (StageWalkInv s.M src dst v a) _ hu (by decide) (by decide) (by decide) hn
    (stage_count h v hh) h0 (stageWalk_step src dst h v x ok hv I s.M hz ls ld bs bd sep a ha zero)
  refine ⟨he.inv,?_,?_⟩
  · intro b hb i hi
    rw [mul_add,← Nat.add_assoc,Nat.mul_left_comm 2 b]
    exact he.out b hb i hi
  · intro z he' ho
    exact he.keep z he' (by rw [Layer.total hv]; exact ho)

end Lvm6.Balanced.Basis

end ScopePackedExtWalk

section ScopePackedExtFinish


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def normalization (k : Fin 3) : XIR := Basis.transform k 32
def finish : XIR := .seq (normalization 0) (.seq install nodeOutIRBC)

theorem normalization_static (k : Fin 3) (t : Nat) :
    WF (normalization k) ∧ NoLoopT (normalization k) ∧ hasOut (normalization k) = false ∧
    sizeIR (normalization k) = 69120 ∧ cost (normalization k) t = 57176+32*(Basis.conversionCost k+1) := by
  obtain ⟨wf,nl,no,sz,ct,_⟩ := Basis.transform_static k 32
  exact ⟨wf,nl,no,sz,ct t⟩

theorem finish_static (t : Nat) :
    SafeStage finish ∧ outs finish t ≤ outCap ∧ sizeIR finish ≤ 124908 ∧
    cost finish t ≤ 832000000000 := by
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := install_static t
  have fixed : NoLoopT finish := ⟨nl,b,noLoopT_nodeOutIRBC⟩
  refine ⟨⟨⟨wf,a,wf_nodeOutIRBC⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · rw [finish,outs,outs,no_outputs _ _ no,no_outputs _ _ c,zero_add,zero_add]
    exact (outs_nodeOutIRBC t).trans (by decide)
  · have := sizeIR_nodeOutIRBC
    rw [finish,sizeIR,sizeIR,sz]; omega
  · have := cost_nodeOutIRBC t
    have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finish,cost,cost,ct]; omega

structure OutputHeader (I : Array Word) (x : Hdr) : Prop where
  count : x.n.toNat = 131072
  child : (List.range 4).map (fun j => I.getD (10+j) 0) = packBytes x.c'.toList
  leaf : ∀ i < 4, I.getD (6+i) 0 = (packBytes x.h.toList).getD i 0

def gridValue (l : Fin 3) (P : Nat → K[X]) (k j : Nat) : K :=
  coeffsAt Lvm6.Subfield32.point 16 (Basis.bits l) 0
    (fun z => (P k).eval (Lvm6.Subfield32.point z)) j

def decoded (l : Fin 3) (T : Tup E2 4) := Recovery.component l (Layer.lanesPoly T)

def DecodedAt (l : Fin 3) (T : Tup E2 4) (M : Mem) : Prop :=
  ∀ a < 32, ∀ j ≤ Recovery.degree l, rdK M (Decoder.destination l a+j) =
    Samples.project l a ((Layer.lanesPoly T (Recovery.slot a)).coeff j)

theorem normalization_sem (l : Fin 3) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) :
    let t := semXIR I (normalization l) s
    X.Inv t.M ∧ (∀ i < 32, ∀ j < Basis.dim l,
      rdK t.M (Basis.slot l i+j) = gridValue l (decoded l T) i j) ∧
    ∀ z, regs ≤ z → (z < Basis.tableBase ∨ Basis.slot l 32 ≤ z) → rd t.M z = rd s.M z := by
  have h : Decoder.Recovered l (decoded l T) s.M (Samples.width l) := by
    intro i hi _ j hj
    rw [atMem i hi j hj,decoded,Recovery.component,Solver.component_coeff]
  have deg : ∀ i < Samples.width l, (decoded l T i).natDegree ≤ Samples.degree l :=
    fun i _ => (Solver.component_deg _ _).trans (hd _)
  obtain ⟨a,_,b,_,fr⟩ := Basis.transform_sem l I s hs hz _ deg h 32 le_rfl
  exact ⟨a,fun i hi => b i hi hi,fr⟩

def Children (T : Tup E2 4) (q : Stack) :=
  ∀ i < 8, ∀ j < 8192, gridValue 0 (decoded 0 T) (20+i) (4*j+3) =
    unpackStack32 q (29*32768 + i/2*16384 + 2*j + i%2)

attribute [local irreducible] normalization install nodeOutIRBC decodeWit
theorem finish_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (x : Hdr) (header : OutputHeader I x) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M) (children : Children T q) :
    decodeWit (semXIR I finish s).o.toList = some (witOfB x q) := by
  let a := semXIR I (normalization 0) s
  let b := semXIR I install a
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have child : ChildData q a.M := by
    intro i hi j hj
    exact (data _ (by omega : 20+i < 32) _ (by
      change 4*j+3 < 32768
      omega)).trans (children i hi j hj)
  obtain ⟨hb,heap⟩ := install_sem q I a ha size child
  have room : tB6 + XB.halfStrideB ≤ b.M.size := by
    unfold b; rw [size_sem]; exact le_trans (by decide) size
  have no : b.o.toList = [] := by
    unfold b a
    rw [sem_o _ _ _ (install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  have eq := nodeOutIRBC_sem I b hb room x.c' x.h header.child header.leaf
  rw [no,List.nil_append,← header.count,XB.out_witOfB heap x,XB.witOfB,padded_wit] at eq
  unfold b a at eq
  rw [finish,semXIR_seq,semXIR_seq,eq]
  exact XB.decodeWit_witOfB x q

end
end Packed674.Machine

end ScopePackedExtFinish

section ScopePackedExtChainAnswers


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem chain_state (v : Proof) (p : Nat) (st : Digest) (hp : 0 < p) :
    stateIn (target v p st) = some st := by
  have hd : (target v p st).data.toList =
      st.toList ++ (piece v (span p)).data.toList := by
    rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append]; rfl
  have hz : (target v p st).size = 32 + (piece v (span p)).size := by
    rw [target,ite_eq_right hp.ne',ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray]
  have hl : (target v p st).data.toList.length = (target v p st).size := Array.length_toList
  have cap : 32 + (piece v (span p)).size ≤ queryCap := by
    obtain ⟨_,_,h⟩ := span_valid p
    rw [piece,ByteArray.size_extract]; unfold queryCap; omega
  rw [stateIn,ite_eq_left ⟨by omega,hz.trans_le cap⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn,List.getD_eq_getElem _ _ (by omega),List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega),Vector.getElem_toList]

def Answers (L : Log) (v : Proof) (M : Array Word) : Prop :=
  ∀ p < 336, ∀ a, fmAns (target v) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB + 4*p + m) = (packBytes a.toList).getD m 0

theorem scanned (c : Digest) (π : Proof) (L : Log) (s : St)
    (len : 19288 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (Dense.denseChainDyn 336 replayTab sd6) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L hv).trans_le ht
  have model := Dense.virtualOf_model c π L s len hInv hScratch
  have heq := Dense.denseChainDyn_exact _ _ s _ 336 replayTab (by decide)
    (by rw [replayTab_length]; decide) model hsz hPL
  dsimp only [crTape]
  rw [heq]
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hv]; rfl
  have tab := replayTab_spec c v L (by omega)
  have seed : SeedOK sd6 (crTape c v L) (target v 0 zeroDL) := seedOK_sd6 _
  obtain ⟨_,hans,hheap⟩ := chainIR_sem c v L hpLv hq hVt (by decide : 336 < 2^11)
    tab seed rfl s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_,hheap⟩
  have hsc := scanC_answers (N := 336) (st₀ := zeroDL) (chain_state v) hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := 336) (st₀ := zeroDL) (L := L) (chain_state v) hS).1
  have hpl : p < (scanC (target v) 336 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [hans p hpl m hm,List.getD_eq_getElem?_getD (l := (scanC (target v) 336 zeroDL L).2.2),hsc,Option.getD_some]

theorem virtual_eq (π : Proof) {s t : St}
    (keep : ∀ i < 2411, rd t.M (denseBase+i) = rd s.M (denseBase+i)) :
    Dense.virtualOf π t = Dense.virtualOf π s := by
  have eq : Dense.prefixWords t = Dense.prefixWords s := by
    unfold Dense.prefixWords
    exact List.map_congr_left (fun i hi => keep i (List.mem_range.mp hi))
  rw [Dense.virtualOf,Dense.virtualOf,eq]

theorem guarded_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (len : 19288 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (guardedScan replayTab) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let I := crTape c π L
  let u := semXIR I lengthTest s
  let v := semXIR I startReplay u
  obtain ⟨hu,short,fu⟩ := lengthTest_sem c π L s hs (by unfold outCap at hp; omega)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨hv,off,zero,fv⟩ := startReplay_sem c π L u hp hu size
  have sz : chEnd ≤ v.M.size := by unfold v; rw [size_sem]; exact le_trans (by decide) size
  have keep (i : Nat) (hi : regs ≤ i) : rd v.M i = rd s.M i := by
    by_cases h : i = pLSlot
    · subst i; exact off.trans hPL.symm
    · exact (fv i hi h).trans (fu i hi)
  have virt : Dense.virtualOf π v = Dense.virtualOf π s :=
    virtual_eq π (fun i _ => keep _ (denseRegion_high i))
  obtain ⟨ans,fr⟩ := scanned c π L v len hq ht hS hv zero sz off
  rw [virt] at ans
  dsimp only [guardedScan,semXIR_seq]
  rw [semXIR,ite_eq_left (short.mpr len),scanReplay,semXIR_seq]
  exact ⟨ans,fun y hr hn => (fr y hr hn).trans (keep y hr)⟩

end Packed674.Machine.Chain

end ScopePackedExtChainAnswers

section ScopePackedExtChainRoute


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {v : Proof} {p : Nat} {s t u : Digest} {xs ys : List Span}

theorem first_match {q : ByteArray} {d : Digest} (unique : (L.map Prod.fst).Nodup)
    (log : (q,d) ∈ L) : (L.find? fun e => e.1 = q) = some (q,d) := by
  induction L with
  | nil => cases log
  | cons e L ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.find?_cons]
    rcases List.mem_cons.mp log with rfl|later
    · simp
    · have ne : e.1 ≠ q := fun he => unique.1 (List.mem_map.mpr ⟨_,later,he.symm⟩)
      simp [ne,ih unique.2 later]

def Fits (p : Nat) (xs : List Span) := ∀ i m, xs[i]? = some m → span (p+i) = m

theorem Fits.left (h : Fits p (xs ++ ys)) : Fits p xs := by
  intro i m hi
  apply h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]

theorem Fits.right (h : Fits p (xs ++ ys)) : Fits (p + xs.length) ys := by
  intro i m hi
  rw [Nat.add_assoc]
  apply h
  rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem Fits.head {m : Span} (h : Fits p (m :: xs)) : span p = m := h 0 m rfl
theorem Fits.tail {m : Span} (h : Fits p (m :: xs)) : Fits (p+1) xs :=
  Fits.right (xs := [m]) h

theorem fits_all : Fits 0 schedule := by
  intro i m hi
  rw [span,Nat.zero_add,List.getD_eq_getElem?_getD,hi]; rfl

structure At (L : Log) (v : Proof) (p : Nat) (d : Digest) : Prop where
  unique : (L.map Prod.fst).Nodup
  pos : 0 < p
  answer : fmPrev (target v) zeroDL L p = some d

theorem At.step {m : Span} (a : At L v p s) (h : span p = m)
    (mem : (digestBytes s ++ piece v m,t) ∈ L) : At L v (p+1) t := by
  refine ⟨a.unique,by omega,?_⟩
  rw [fmPrev,fmAns_eq,a.answer,Option.bind_some,target,ite_eq_right a.pos.ne',h,first_match a.unique mem]
  rfl

def Route (L : Log) (v : Proof) (xs : List Span) (s t : Digest) : Prop :=
  ∀ p, Fits p xs → At L v p s → At L v (p+xs.length) t

theorem Route.empty : Route L v [] s s := fun _ _ h => h
theorem Route.one {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) :
    Route L v [m] s t := fun _ h a => a.step h.head mem

theorem Route.append (a : Route L v xs s t) (b : Route L v ys t u) : Route L v (xs ++ ys) s u := by
  intro p h e
  rw [List.length_append,← Nat.add_assoc]
  exact b _ h.right (a _ h.left e)

theorem Route.cons {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) (r : Route L v xs t u) :
    Route L v (m::xs) s u := (Route.one mem).append r

theorem piece_empty (v : Proof) (o : Nat) : piece v (o,0) = .empty := by simp [piece]

theorem Route.blank (o : Nat) (mem : (digestBytes s,t) ∈ L) : Route L v [(o,0)] s t :=
  Route.one (by simp only [piece_empty,ByteArray.append_empty]; exact mem)

theorem at_header {a st : Digest} (h : (L.map Prod.fst).Nodup) (first : (V.q0Q,a) ∈ L)
    (second : (digestBytes a ++ piece v (0,840),st) ∈ L)
    (atOne : span 1 = (0,840)) : At L v 2 st := by
  have one : At L v 1 a := by
    refine ⟨h,by decide,?_⟩
    rw [fmPrev,fmAns,target,ite_eq_left rfl,first_match h first]
    rfl
  exact one.step atOne second

end Packed674.Machine.Chain

end ScopePackedExtChainRoute

section ScopePackedExtChainExpand


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem loop_eq (π : Proof) (hp : 6224 ≤ π.size)
    (xs : List Slot) (w bit : Nat) (out : ByteArray) (last : UnpackState)
    (f : Slot → UnpackState → Option (ForInStep UnpackState))
    (ok : validBody xs w bit) (loop : forIn xs (out,8*w,bit) f = some last)
    (step : ∀ tag n o off b z, f (tag,n) (o,off,b) = some z →
      z = .yield (if tag = 0 then (o ++ π.extract off (off+8*n),off+8*n,b)
        else (pushU64LE o (extractBitsU64 (stream π) b n),off,b+n))) :
    last.1 = out ++ concatBytes ((bodySlots xs w bit).map (unpack π)) := by
  induction xs generalizing w bit out with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop
    simp [bodySlots,concatBytes]
  | cons x xs ih =>
    obtain ⟨tag,n⟩ := x
    rw [List.forIn_cons] at loop
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp loop
    rw [step _ _ _ _ _ _ hz] at h
    simp only [validBody,bodySlots] at ok ⊢
    by_cases h0 : tag = 0
    · simp only [ite_eq_left h0,Bool.and_eq_true,decide_eq_true_eq] at h ok ⊢
      rw [show 8*w+8*n = 8*(w+n) by omega] at h
      rw [ih (w+n) bit _ ok.2 h,List.map_append,concatBytes_append,raw_eq π w n (by omega),
        Nat.mul_add,ByteArray.append_assoc]
    · simp only [ite_eq_right h0,Bool.and_eq_true,decide_eq_true_eq] at h ok ⊢
      obtain ⟨⟨hw,fit,al,sp⟩,rest⟩ := ok
      rw [ih w (bit+n) _ rest h,pushU64LE_eq,ByteArray.append_assoc,
        ← nonce_eq π hp bit n hw fit al sp]
      rfl

theorem expanded (π front : Proof) (h : expand π = some front) :
    front = frontHeader π ++ concatBytes ((bodySlots bodySpec 103 0).map (unpack π)) := by
  have hp := (expand_prefix h).1
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  rw [← Array.forIn_toList,Array.toList_extract] at loop
  apply loop_eq π hp _ _ _ _ _ _ body_valid loop
  intro tag n o off b z hz
  dsimp only at hz
  split at hz
  next h0 =>
    rw [ite_eq_left (beq_iff_eq.mp h0)]
    cases hz
    rfl
  next h0 =>
    rw [ite_eq_right (fun he => h0 (beq_iff_eq.mpr he))]
    simp only [guard] at hz
    split at hz
    · cases hz; rfl
    · cases hz

theorem header_eq (π : Proof) (hp : 6224 ≤ π.size) :
    concatBytes (headerSlots.map (unpack π)) = frontHeader π := by
  rw [headerSlots,List.map_append,concatBytes_append,raw_eq _ _ _ (by omega)]
  unfold frontHeader
  rw [pushU64LE_eq,pushU64LE_eq]
  congr 1

def virtualPrefix (π front : Proof) :=
  front.extract 0 840 ++ π.extract 6224 6360 ++ front.extract 840 7256 ++ π.extract 6360 18256

theorem full_prefix (π front : Proof) (hp : 18256 ≤ π.size)
    (h : expand π = some front) (sz : front.size = 7256) :
    concatBytes (slots.map (unpack π)) = virtualPrefix π front := by
  let body := concatBytes ((bodySlots bodySpec 103 0).map (unpack π))
  have hs : (frontHeader π).size = 840 := by
    unfold frontHeader
    rw [ByteArray.size_append,show (pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray)
      1) 131072).size = 24 by decide]
    simp; omega
  have he : front = frontHeader π ++ body := expanded π front h
  have left : front.extract 0 840 = frontHeader π := by rw [he,← hs,ByteArray.extract_append]; simp
  have right : front.extract 840 7256 = body := by
    rw [← sz,he,← hs,ByteArray.size_append,show (frontHeader π).size = (frontHeader π).size+0 from rfl,Nat.add_assoc,ByteArray.extract_append_size_add]
    simp
  rw [slots,List.map_append,List.map_append,List.map_append,concatBytes_append,concatBytes_append,
    concatBytes_append,header_eq _ (by omega),raw_eq π 778 17 (by omega),raw_eq π 795 1487 (by omega),
    virtualPrefix,left,right]

end Packed674.Machine.Chain

end ScopePackedExtChainExpand

section ScopePackedDrive


namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

variable {L : Log} (π : ByteArray)

def Tracks (L : Log) (f : NStep) : Prop :=
  ∀ s k, (f s k).runLog L = some true →
    ∃ t, (k t).runLog L = some true ∧ (Wire.Anchored L s.st → Wire.Anchored L t.st) ∧
      ∀ k' : NS → OProg Bool, (k' t).runLog L = some true → (f s k').runLog L = some true

theorem seq_tracks {f g : NStep} (hf : Tracks L f) (hg : Tracks L g) :
    Tracks L ((PN π []).seq f g) := by
  intro s k h
  obtain ⟨u,hu,ha,hr⟩ := hf s (fun t => g t k) h
  obtain ⟨v,hv,hb,hs⟩ := hg u k hu
  exact ⟨v,hv,hb ∘ ha,fun k' e => hr _ (hs k' e)⟩

theorem read_tracks (n : Nat) : Tracks L ((PN π []).rd n) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  · cases h
  next ok => exact ⟨_,h,id,fun _ e => by rwa [ite_eq_right ok]⟩

theorem draw_tracks (test upd) : Tracks L ((PN π []).draw test upd) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  next ok =>
    rw [OProg.runLog] at h
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at h
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at h
      split at h
      next check =>
        refine ⟨_,h,fun a => ⟨x.1,eq.symm ▸ a.extend _,hm⟩,?_⟩
        intro k' e
        simp only [ite_eq_left ok,OProg.runLog,he,Option.bind_some,ite_eq_left check]
        exact e
      next => cases h
  next => cases h

theorem rep_tracks {f : NStep} (h : Tracks L f) : ∀ n, Tracks L ((PN π []).rep f n)
  | 0 => fun s _ e => ⟨s,e,id,fun _ a => a⟩
  | n+1 => seq_tracks π h (rep_tracks h n)

def simple : V.Item → Bool
  | .E _ | .K _ | .G _ | .D _ | .B => true
  | _ => false

theorem item_tracks (it : V.Item) (hi : simple it) : Tracks L ((PN π []).item [] it) := by
  cases it with
  | E k => exact rep_tracks π (read_tracks π 16) k
  | K k => exact rep_tracks π (read_tracks π 8) k
  | G g => exact seq_tracks π (read_tracks π 8) (draw_tracks π (pw g) keepPs)
  | D k => exact rep_tracks π (draw_tracks π tt keepPs) k
  | B => exact draw_tracks π tt keepPs
  | _ => cases hi

theorem walk_tracks : ∀ items, items.all simple → Tracks L (driveN π [] items)
  | [],_ => fun s _ e => ⟨s,e,id,fun _ a => a⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_tracks π (item_tracks π i hi) (walk_tracks is hs)

theorem simple_schedule : schedule.all simple := by decide
end Packed674.Front

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000
variable {L : Log} {u : Wire.Cursor} {initial : Digest × Array Sample}

theorem finished {target : FE2} {dot : Dot7}
    (h : (finishFactored target dot u initial).runLog L = some true) :
    ∃ sizes eq t, Wire.Success L (Wire.opening target initial) u (sizes,eq) t ∧
      (projectWith dot eq == eq.required) = true := by
  unfold finishFactored at h
  obtain ⟨⟨o,t⟩,hp,hf⟩ := Wire.bind_inv h
  cases o with
  | none => cases hf
  | some v =>
    obtain ⟨sizes,eq⟩ := v
    exact ⟨sizes,eq,t,hp,Option.some.inj hf⟩

def startState (u : Wire.Cursor) : NS := ⟨840,u.pending,u.st,[],[],[],0⟩

theorem after_seed {front : ByteArray} (h : (afterSeed front u initial).runLog L = some true) :
    ∃ last : NS, ∃ target dot sizes eq t,
      (Wire.Anchored L u.st → Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ (projectWith dot eq == eq.required) = true := by
  unfold afterSeed at h
  obtain ⟨last,hk,ha,hr⟩ := walk_tracks front schedule simple_schedule (startState u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp at ok
    split at hk
    next target dot claim =>
      obtain ⟨sizes,eq,t,hp,hf⟩ := finished hk
      exact ⟨last,target,dot,sizes,eq,t,ha,hr,ok.1,ok.2,claim,hp,hf⟩
    next => cases hk

end Packed674.Front

end ScopePackedDrive

section ScopePackedBEEPFastEval



namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem prefix_spec (x : FK) :
    let b := kBasis (roots16.extract 0 8).toList x
    b.size = 132 ∧ ∀ i < 132, Quad.C b[i]!.toBF64 = atom (Quad.C x.toBF64) i := by
  obtain ⟨len,read,_⟩ := root_spec 16
  have size : roots16.size = 16 := by rw [roots_eq]; exact len
  let rs := (roots16.extract 0 8).toList
  have sl : rs.length = 8 := by simp [rs,size]
  have h (j : Nat) (hj : j < rs.length) : rs[j]!.toBF64 = vanishingAt j (basisVec j) := by
    have hj' : j < roots16.size := by omega
    rw [getElem!_pos rs j hj]
    unfold rs
    rw [Array.getElem_toList,Array.getElem_extract]
    simp only [Nat.zero_add]
    rw [← getElem!_pos roots16 j hj',roots_eq]
    exact read j (by omega)
  obtain ⟨length,_,values⟩ := k_spec x _ sl.le h
  rw [sl] at length
  have hl : (kBasis rs x).size = 132 := length
  exact ⟨hl,fun i hi => values i (by rw [show (rs.foldl kStep (#[1],x)).1.size = 132 from hl]; exact hi)⟩

theorem eval132_spec (x : FK) (poly : Array FE2) (hp : poly.size = 132) :
    (eval132 x poly).toE2 = (terminalPoly poly).eval (Quad.C x.toBF64) := by
  obtain ⟨len,read⟩ := prefix_spec x
  change (kRun (roots16.extract 0 8) x poly).toE2 = _
  rw [kRun_eq,zip_sum FE2.mulK (fun r => Quad.C r.toBF64) FE2.toE2_mulK _ _ 0
    (by rw [Array.length_toList,hp,len]),FE2.toE2_zero,zero_add,Array.length_toList,hp,terminalPoly,message_at]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Array.getElem!_toList,Nat.zero_add,read i (Finset.mem_range.mp hi)]

end Packed674.BEEP

end ScopePackedBEEPFastEval

section ScopePackedExtForward


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
def lowBase : Nat := 2^33+2^22
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The even stages reuse the low buffer. The odd stages use a second
buffer beyond the largest conversion window of 2^18 base-field words. -/
def bankAt (v : Nat) := if v%2 = 0 then lowBase else lowBase+2^19

theorem bank_limits (h v : Nat) (hh : h ≤ 17) :
    regs ≤ bankAt v ∧ lowBase ≤ bankAt v ∧ bankAt v ≤ lowBase+2^19 ∧
    bankAt v+2*2^h ≤ XB.mem6B := by
  have ha : regs ≤ lowBase := by decide
  have hb : lowBase+2^19+2*2^17 ≤ XB.mem6B := by decide
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split <;> omega

theorem bank_disjoint (h v : Nat) (hh : h ≤ 17) :
    bankAt v+2*2^h ≤ bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ bankAt v := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split_ifs <;> omega

theorem bank_windows (h v : Nat) (hh : h ≤ 17) :
    Windows (bankAt v) (bankAt (v+1)) (2*2^h) := by
  obtain ⟨hl,_,_,hu⟩ := bank_limits h v hh
  obtain ⟨hr,_,_,hb⟩ := bank_limits h (v+1) hh
  exact ⟨hl,hr,hu,hb,bank_disjoint h v hh⟩

theorem bank_target (l : Fin 3) (v : Nat) :
    RowFold.coeffBase + 2*RowFold.terms l ≤ bankAt v ∧
    bankAt v + 2*RowFold.terms l ≤ XB.mem6B := by
  obtain ⟨_,hl,_,hb⟩ := bank_limits 17 v le_rfl
  have ha : RowFold.coeffBase + 2*RowFold.terms l ≤ lowBase := by fin_cases l <;> decide
  have := (RowFold.terms_bound l).1
  exact ⟨ha.trans hl,by omega⟩

def layers (x : Nat → Nat → Nat → XIR) (h : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (layers x h n) (x n (bankAt n) (bankAt (n+1)))

def LayerOk (x : Nat → Nat → Nat → XIR) (h : Nat) : Prop :=
  ∀ v < h, ∀ (I : Array Word) (s : St) (a : Nat → E2), Inv s.M → XB.mem6B ≤ s.M.size →
    Layer s.M (bankAt v) h v a →
    let t := semXIR I (x v (bankAt v) (bankAt (v+1))) s
    Inv t.M ∧ Layer t.M (bankAt (v+1)) h (v+1) a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) → rd t.M z = rd s.M z

theorem layers_static (x : Nat → Nat → Nat → XIR) (h n : Nat) {D C : Nat} (hn : n ≤ h)
    (hx : ∀ v < h, let p := x v (bankAt v) (bankAt (v+1))
      WF p ∧ NoLoopT p ∧ hasOut p = false ∧ sizeIR p ≤ D ∧ ∀ t, cost p t ≤ C) :
    WF (layers x h n) ∧ NoLoopT (layers x h n) ∧ hasOut (layers x h n) = false ∧
    sizeIR (layers x h n) ≤ 1+n*(D+1) ∧ ∀ t, cost (layers x h n) t ≤ 1+n*(C+1) := by
  induction n with
  | zero => simp [layers,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc⟩ := ih (by omega)
    obtain ⟨aw,al,ao,az,ac⟩ := hx n hn
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_⟩
    · simp [layers,hasOut,ho,ao]
    · rw [layers,sizeIR,Nat.succ_mul]; omega
    · intro t
      have := hc t
      have := ac t
      rw [layers,cost,Nat.succ_mul]; omega

theorem layers_sem (x : Nat → Nat → Nat → XIR) (h n : Nat) (hn : n ≤ h)
    (hx : LayerOk x h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (a : Nat → E2) (read : ∀ i < 2^h, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (layers x h n) s
    Inv t.M ∧ Layer t.M (bankAt n) h n a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (∀ v < n, z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) →
      rd t.M z = rd s.M z := by
  induction n with
  | zero => exact ⟨hs,Layer.zero read,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := semXIR I (layers x h n) s
    obtain ⟨hi,hl,ho,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    obtain ⟨ht,he,hr,hg⟩ := hx n hn I u a hi size hl
    exact ⟨ht,he,hr.trans ho,fun z hz' hout => (hg z hz' (hout n (by omega))).trans
      (hf z hz' (fun v hv => hout v (by omega)))⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem block_ok (v : Nat) (hv : v < 17) : BlockOk v (passes v (v+1)) := by
  obtain ⟨hw,hl,ho,_,_,hf⟩ := passes_static v (v+1) hv
  refine ⟨hw,hl,ho,hf,?_⟩
  intro I s hs hz p q hp hq ls ld bs bd sep lo hi read upper empty
  have h := passes_sem v I s hs hz hp hq ⟨ls,ld,bs,bd,sep⟩ lo hi read upper empty _ le_rfl
  exact ⟨h.inv,h.state.finish,h.keep⟩

def forwardStage (h v src dst : Nat) : XIR :=
  .seq (Zero.clearTarget dst (2*2^h)) (stageWalk src dst h v (passes v (v+1)))

theorem passes_cost (h v t : Nat) (hh : h ≤ 17) (hv : v < h) :
    2^(h-(v+1)) * (cost (passes v (v+1)) t+9) ≤ 805*2^h := by
  have hv' : v < 17 := by omega
  have he := (passes_static v (v+1) hv').2.2.2.2.1 t
  have ha := Nat.mul_le_mul_right (19+35*(2*2^v)) (show v+1 ≤ 17 by omega)
  have hp : 0 < (2:Nat)^v := by positivity
  have hb : cost (passes v (v+1)) t+9 ≤ 805*2^(v+1) := by
    rw [pow_succ]; omega
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem forwardStage_static (h : Nat) (hh : h ≤ 17) (v : Nat) (hv : v < h) (src dst : Nat) :
    WF (forwardStage h v src dst) ∧ NoLoopT (forwardStage h v src dst) ∧
    hasOut (forwardStage h v src dst) = false ∧ sizeIR (forwardStage h v src dst) ≤ 1037 ∧
    ∀ t, cost (forwardStage h v src dst) t ≤ 29+823*2^h := by
  have hv' : v < 17 := by omega
  have hb : 2*2^h < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  obtain ⟨a,b,c,d,e,_⟩ := Zero.clearTarget_static dst _ hb
  obtain ⟨f,g,j,k,m,_⟩ := stageWalk_static src dst h v _ (block_ok v hv') hh
  have hs := (passes_static v (v+1) hv').2.2.2.1
  refine ⟨⟨a,f⟩,⟨b,g⟩,by simp [forwardStage,hasOut,c,j],?_,?_⟩
  · rw [forwardStage,sizeIR,d,k,hs]; omega
  · intro t
    have := passes_cost h v t hh hv
    rw [forwardStage,cost,e,m]; omega

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem forwardStage_ok (h : Nat) (hh : h ≤ 17) : LayerOk (forwardStage h) h := by
  intro v hv I s a hs hz read
  obtain ⟨ls,ld,bs,bd,sep⟩ := bank_windows h v hh
  let src := bankAt v
  let dst := bankAt (v+1)
  let u := semXIR I (Zero.clearTarget dst (2*2^h)) s
  have clear := Zero.clearTarget_words dst _ ld bd I s hs hz
  have size : XB.mem6B ≤ u.M.size := clear.size.symm ▸ hz
  have hu : Layer u.M src h v a := by
    intro b hb i hi
    have bound : b*2^v+i < 2^h := by
      have hh' := Nat.mul_le_mul_right (2^v) hb
      rw [Nat.succ_mul b,← pow_add,Nat.sub_add_cancel hv.le] at hh'
      omega
    rw [← read b hb i hi]
    have rg : 35 < regs := by decide
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    unfold src dst at *
    rw [clear.keep _ (by omega) (by omega),clear.keep _ (by omega) (by omega)]
  obtain ⟨ht,out,keep⟩ := stageWalk_sem src dst h v _ (block_ok v (by omega)) hh hv
    I u clear.inv size ls ld bs bd sep a hu clear.written
  have rg : 209 < regs := by decide
  refine ⟨ht,out,?_,?_⟩
  · exact (keep 209 (by decide) (.inl (by unfold dst; omega))).trans
      (clear.keep 209 (by decide) (.inl (by omega)))
  · intro z hr ho
    exact (keep z (by omega) ho).trans (clear.keep z (by omega) ho)

def convertTarget (h : Nat) : XIR := layers (forwardStage h) h h

theorem convertTarget_static (h : Nat) (hh : h ≤ 17) :
    WF (convertTarget h) ∧ NoLoopT (convertTarget h) ∧ hasOut (convertTarget h) = false ∧
    sizeIR (convertTarget h) ≤ 1+h*1038 ∧
    ∀ t, cost (convertTarget h) t ≤ 1+h*(29+823*2^h+1) :=
  layers_static (forwardStage h) h h (D := 1037) (C := 29+823*2^h) le_rfl
    (fun v hv => forwardStage_static h hh v hv _ _)

end Lvm6.Balanced.Basis

end ScopePackedExtForward

section ScopePackedExtStack



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def interleaved (l : Fin 3) (T : Tup E2 4) (u : Nat) : E2 :=
  ⟨gridValue l (decoded l T) (2*(u%16)) (u/16),
    gridValue l (decoded l T) (2*(u%16)+1) (u/16)⟩

def stackPacked (T : Tup E2 4) (i : Idx) := interleaved 0 T i.val

def stackOf (z : Idx → E2) : Stack :=
  fun i => if h : i < 2097152 then Packed674.decode z ⟨i,h⟩ else 0

theorem stackOf_low (z : Idx → E2) (i : Nat) : stackOf z i ∈ Lvm6.Subfield32.low := by
  unfold stackOf
  split
  · exact decode_low ..
  · exact zero_mem _

theorem stackOf_address (z : Idx → E2) (i : Idx) (k : Fin 4) :
    stackOf z (Packed674.address (i,k)).val = limbs (z i) k := by
  rw [stackOf,dite_eq_left (Packed674.address (i,k)).isLt]
  simp [Packed674.decode]

theorem stackOf_word (z : Idx → E2) (i : Idx) (k : Nat) (hk : k < 2) :
    unpackStack32 (stackOf z) (2*(8192*(i.val%64)+i.val/64)+k) =
      if k = 0 then (z i).re else (z i).im := by
  let a : Fin 4 := ⟨2*k,by omega⟩
  let b : Fin 4 := ⟨2*k+1,by omega⟩
  have ea := stackOf_address z i a
  have eb := stackOf_address z i b
  change stackOf z (4*(8192*(i.val%64)+i.val/64)+2*k) = _ at ea
  change stackOf z (4*(8192*(i.val%64)+i.val/64)+(2*k+1)) = _ at eb
  unfold unpackStack32
  rw [show 2*(2*(8192*(i.val%64)+i.val/64)+k) = 4*(8192*(i.val%64)+i.val/64)+2*k by omega,
    ea,Nat.add_assoc _ (2*k) 1,eb]
  dsimp only [a,b]
  rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp only [h]
  · exact (eq_lo32K_add_hi32K (z i).re).symm
  · exact (eq_lo32K_add_hi32K (z i).im).symm

theorem children_of_packed (T : Tup E2 4) : Children T (stackOf (stackPacked T)) := by
  intro i hi j hj
  let u : Idx := ⟨16*(4*j+3)+10+i/2,by omega⟩
  have e := stackOf_word (stackPacked T) u (i%2) (by omega)
  have a : u.val%64 = 58+i/2 := by unfold u; simp only; omega
  have b : u.val/64 = j := by unfold u; simp only; omega
  have c : u.val%16 = 10+i/2 := by unfold u; simp only; omega
  have d : u.val/16 = 4*j+3 := by unfold u; simp only; omega
  rw [a,b,show 2*(8192*(58+i/2)+j)+i%2 = 29*32768+i/2*16384+2*j+i%2 by omega] at e
  rw [e]
  simp only [stackPacked,interleaved,c,d]
  split <;> congr 1 <;> omega

end
end Packed674.Machine

end ScopePackedExtStack

section ScopePackedExtChainPatch


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

abbrev crossAddr := denseBase + 164
def crossRead : XIR := .seq (recoverWord (8*6104) 5 rE) (.blk [.const 211 (toWord crossAddr)])
def crossMix : XIR := .blk [.const 214 4,.op .mul rE 214 rE,.op .add rE 212 rE]
def patch : XIR :=
  .seq crossRead (.seq (.load 212 211) (.seq crossMix (.store 211 rE)))

theorem patch_static : WF patch ∧ NoLoopT patch ∧ hasOut patch = false ∧
    sizeIR patch ≤ 80 ∧ ∀ t, cost patch t ≤ 80 := by
  simp +decide [patch,crossRead,crossMix,WF,NoLoopT,cost,blkSteps,
    recoverWord,joinedWord,readAt,maskWord,rDenseTmp,rE,rA]

theorem patch_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : crossAddr < s.M.size) :
    let t := semXIR I patch s
    rd t.M crossAddr = rd s.M crossAddr + 4 * restoredValue I (8*6104) 5 ∧
    ∀ z, regs ≤ z → z ≠ crossAddr → rd t.M z = rd s.M z := by
  let a := semXIR I (recoverWord (8*6104) 5 rE) s
  let b := semXIR I crossRead s
  let d := semXIR I (.load 212 211) b
  let e := semXIR I crossMix d
  have ha : Inv a.M := inv_sem I (recoverWord_wf _ _ _ (by decide)) hs
  have hb : Inv b.M := inv_sem I patch_static.1.1 hs
  have ba : rd b.M 211 = toWord crossAddr ∧ rd b.M rE = restoredValue I (8*6104) 5 := by
    change rd (semXIR I (.blk [.const 211 (toWord crossAddr)]) a).M 211 = _ ∧
      rd (semXIR I (.blk [.const 211 (toWord crossAddr)]) a).M rE = _
    rw [kc_blk_rd (by simp [Prim.dst]) I a ha.1]
    simp only [kcEval]
    exact ⟨rfl,recoverWord_reads _ _ _ _ hs (by decide)⟩
  have frameB := hframeK I crossRead s
    (show LoK crossRead from ⟨recoverWord_lo ..,by simp [LoK,Prim.dst,regs]⟩)
  obtain ⟨value,fd,hd⟩ := load_sem I b hb (d := 212) (by decide) (by decide) ba.1 (by decide)
  have he : Inv e.M := inv_sem I patch_static.1.2.2.1 hd
  have addr : rd e.M 211 = toWord crossAddr :=
    (frame I crossMix d patch_static.1.2.2.1 hd 211 (by decide)
      (by simp [crossMix,Writes,Prim.dst,rE])).trans ((fd 211 (by decide)).trans ba.1)
  have result : rd e.M rE = rd s.M crossAddr + 4 * restoredValue I (8*6104) 5 := by
    have old : rd d.M 212 = rd s.M crossAddr := value.trans (frameB _ (by decide))
    have high : rd d.M rE = restoredValue I (8*6104) 5 := (fd _ (by decide)).trans ba.2
    unfold e crossMix
    rw [kc_blk_rd (by simp [Prim.dst,rE]) I d hd.1]
    simp [kcEval,kcStep,upd,XOp.eval,rE] at old high ⊢
    rw [old,high]
  have fit : crossAddr < e.M.size := by simp only [e,d,b,size_sem]; exact hz
  obtain ⟨put,fr,_⟩ := store_sem I e he (v := rE) (by decide) (by decide) addr (by decide)
    (by decide) fit
  refine ⟨put.trans result,?_⟩
  intro z hr hn
  exact (fr z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframeK I crossMix d (by simp [crossMix,LoK,Prim.dst,rE,regs]) z hr).trans
      ((fd z (by unfold regs at hr; omega)).trans (frameB z hr)))

end Packed674.Machine.Chain

end ScopePackedExtChainPatch

section ScopePackedSeedRun


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 5000
set_option maxHeartbeats 370000
variable {L : Log} {c t : Cursor}

theorem pure_ok {α : Type} {x y : α} (h : Success L (pure x) c y t) : y = x ∧ t = c := by
  change some (some x,c) = some (some y,t) at h
  cases h
  exact ⟨rfl,rfl⟩

theorem range_ok {α : Type} {init out : α} {n : Nat}
    {f : Nat → α → Read (ForInStep α)} (h : Success L (forIn [:n] init f) c out t)
    (inv : Nat → Cursor → Prop) (hi : inv 0 c)
    (step : ∀ i j x u v y, inv i u → Success L (f j x) u y v →
      (∃ z, y = .yield z) ∧ inv (i+1) v) : inv n t := by
  have aux (xs : List Nat) (i : Nat) (u : Cursor) (x : α) (hu : inv i u)
      (run : Success L (forIn xs x f) u out t) : inv (i+xs.length) t := by
    induction xs generalizing i u x with
    | nil =>
      rw [List.forIn_nil] at run
      rw [(pure_ok run).2]
      exact hu
    | cons j xs ih =>
      rw [List.forIn_cons] at run
      obtain ⟨y,v,hv,rest⟩ := success_bind run
      obtain ⟨⟨z,rfl⟩,ok⟩ := step i j x u v y hu hv
      rw [List.length_cons,show i + (xs.length+1) = i+1+xs.length by omega]
      exact ih _ v z ok rest
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  simpa [Std.Legacy.Range.size] using aux _ 0 c init hi h

theorem sample_run {z : FE2} {bits : Nat} {s : Sample} (h : Success L (sample z bits) c s t)
    (a : Anchored L c.st) (empty : c.pending = .empty) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun _ v => Anchored L v.st ∧ v.pi = c.pi ∧ v.k = c.k ∧ v.pending = .empty)
    ⟨a,rfl,rfl,empty⟩ ?_
  intro _ _ _ u v y hu run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  have ha := (advance_chain hu.1 hd).1
  rw [(advance_ok hd).2] at ha ⊢
  exact ⟨⟨_,rfl⟩,ha,hu.2.1,hu.2.2.1,rfl⟩

theorem seed_run {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧ t.pending.size = 96 := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,_,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  obtain ⟨hw,pw,kw,ew⟩ := sample_run hs ⟨_,a.extend _,hm⟩ he
  have start : Anchored L r.st ∧ r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun _ b => Anchored L b.st ∧ b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty)
      ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro _ _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨ha,_,empty⟩ := advance_chain hb.1 hd
    obtain ⟨hq,pq,kq,eq⟩ := sample_run hq ha empty
    rw [(advance_ok hd).2] at pq kq
    exact ⟨⟨_,rfl⟩,hq,pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Anchored L b.st ∧ b.pi = c.pi ∧
    b.k = c.k+(40+i*16) ∧ b.pending.size = i*16)
    ⟨start.1,start.2.1,start.2.2.1,by rw [start.2.2.2]; rfl⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp; rw [ByteArray.size_append,hb.2.2.2,(take_ok hq).2.2.1]; omega

end Packed674.Wire

end ScopePackedSeedRun
