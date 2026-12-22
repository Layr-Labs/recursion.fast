import PackedExtChainDense
import PackedBundle0320
import PackedCompletion
import PackedBundle0318
import PackedBundle0073
import PackedBundle0328

section ScopePackedExtChainScan


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
def lengthTest : XIR := .seq (readAt 222 4)
  (.blk [.const 223 (toWord 19288),.op .ltu 223 222 223])

theorem lengthTest_static : WF lengthTest ∧ Lo lengthTest ∧ NoLoopT lengthTest ∧
    hasOut lengthTest = false ∧ sizeIR lengthTest = 7 ∧ ∀ t, cost lengthTest t = 7 := by
  simp [lengthTest,readAt,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,regs,rA]

theorem lengthTest_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : π.size < 2^64) :
    let t := semXIR (crTape c π log) lengthTest s
    Inv t.M ∧ (rd t.M 223 = 0 ↔ 19288 ≤ π.size) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π log
  obtain ⟨hw,hl,_⟩ := lengthTest_static
  refine ⟨inv_sem _ hw hs,?_,hframe _ _ _ hl⟩
  obtain ⟨he,_,hz⟩ := kc_readAt I s hs.1 (d := 222) (pos := 4) (by decide) (by decide)
  have he' : I.getD 4 0 = toWord π.size := (getD_toArray _ _).trans (tape_getD4 c π log)
  rw [he'] at he
  rw [lengthTest,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hz,he]
  simp [kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord hp,
    toNat_toWord (by decide : 19288 < 2^64)]

def startReplay : XIR := .seq dynPLIR resetDenseB

theorem startReplay_sem (c : Digest) (π : Proof) (log : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π log) startReplay s
    Inv t.M ∧ rd t.M pLSlot = toWord (posL π.size) ∧ DenseScratchZero t ∧
    ∀ z, regs ≤ z → z ≠ pLSlot → rd t.M z = rd s.M z := by
  let I := crTape c π log
  have hp7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hi : I.getD 4 0 = toWord π.size := (getD_toArray _ _).trans (tape_getD4 c π log)
  obtain ⟨hv,_,_,fv⟩ := dynPLIR_sem I s hs (lt_of_lt_of_le (by decide) hz) hp7 hi
  let v := semXIR I dynPLIR s
  refine ⟨inv_sem I wf_resetDenseB hv,?_,resetScratchB I v hv,?_⟩
  · exact (resetHeapB I v _ (by decide : regs ≤ pLSlot)).trans (by simpa using fv pLSlot (by decide))
  · intro z hr hn
    exact (resetHeapB I v z hr).trans (by simpa only [ite_eq_right hn] using fv z hr)

def scanReplay (tab : List Word) : XIR :=
  .seq startReplay (Dense.denseChainDyn 336 tab sd6)

def guardedScan (tab : List Word) : XIR :=
  .seq lengthTest (.ite 223 (.blk []) (scanReplay tab))

theorem guarded_static (tab : List Word) (ht : tab.length = 1348) :
    WF (guardedScan tab) ∧ hasOut (guardedScan tab) = false ∧ sizeIR (guardedScan tab) ≤ 14200 ∧
    ∀ t, cost (guardedScan tab) t ≤ 12500 + 240*t := by
  obtain ⟨a,_,_,b,c,d⟩ := lengthTest_static
  have hw := Dense.wf_denseChainDyn 336 tab
  have hs := Dense.hasOut_denseChainDyn 336 tab
  have hz := Dense.size_denseChainDyn_le 336 tab
  refine ⟨⟨a,by simp [WF,scanReplay,startReplay,wf_dynPLIR,wf_resetDenseB,hw]⟩,?_,?_,?_⟩
  · simp [guardedScan,scanReplay,startReplay,hasOut,b,hasOut_dynPLIR,hasOut_resetDenseB,hs]
  · simp only [guardedScan,scanReplay,startReplay,sizeIR,c,sizeIR_dynPLIR,sizeIR_resetDenseB,
      blkSteps,List.length_nil,ite_true]; omega
  · intro t
    have := Dense.cost_denseChainDyn_le 336 tab t
    simp only [guardedScan,scanReplay,startReplay,cost,d,cost_dynPLIR,cost_resetDenseB,
      blkSteps,List.length_nil,ite_true]; omega

theorem guarded_safe (tab : List Word) (ht : tab.length = 1348) : SafeStage (guardedScan tab) := by
  refine ⟨(guarded_static tab ht).1,?_⟩
  intro c π log s hp hq htop hs hz
  let I := crTape c π log
  let u := semXIR I lengthTest s
  obtain ⟨hu,short,_⟩ := lengthTest_sem c π log s hs (by unfold outCap at hp; omega)
  rw [guardedScan,BoundsOk]
  refine ⟨boundsOk_of_noLoopT' lengthTest_static.2.2.1 _,?_⟩
  rw [BoundsOk]
  split
  next he =>
    have len : 19288 ≤ π.size := short.mp he
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
    obtain ⟨hv,off,zero,_⟩ := startReplay_sem c π log u hp hu size
    let v := semXIR I startReplay u
    have sz : chEnd ≤ v.M.size := by
      unfold v; rw [size_sem]; exact le_trans (by decide) size
    have nl : NoLoopT startReplay := ⟨noLoop_dynPLIR,noLoop_resetDenseB⟩
    exact ⟨boundsOk_of_noLoopT' nl _,
      Dense.bounds_denseChainDyn c π log 336 tab (by omega) len hq htop v
        (Dense.virtualOf_model c π log v len hv zero) sz off⟩
  next => trivial
end Packed674.Machine.Chain

end ScopePackedExtChainScan

section ScopePackedExtChainBits


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

theorem ofLE_drop (xs : List UInt8) (n : Nat) :
    ofLE (xs.drop n) = ofLE xs / 256 ^ n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_drop_div xs n h).symm
  have sm := lt_of_lt_of_le (ofLE_lt xs) (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ n))
  rw [List.drop_eq_nil_of_le (by omega), Nat.div_eq_of_lt sm]
  rfl

theorem ofLE_low (xs : List UInt8) (n : Nat) :
    ofLE (xs.take n) = ofLE xs % 256 ^ n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_take_mod xs n h).symm
  have sm := lt_of_lt_of_le (ofLE_lt xs) (Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ n))
  rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt sm]

theorem getLE64_total (p : Proof) (off : Nat) :
    getLE64Nat p off = ofLE p.data.toList / 256 ^ off % 2 ^ 64 := by
  have he (k : Nat) : ((p.data.toList.drop off).getD k 0).toNat = byteNatD p (off+k) := by
    unfold byteNatD
    split
    next h =>
      rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_drop]
      rfl
    next h => rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
  rw [← ofLE_drop,show 2^64 = (256:Nat)^8 by decide,← ofLE_low,ofLE_take]
  norm_num only [Finset.sum_range_succ,Nat.add_zero,he,getLE64Nat]
  omega

theorem div_low (x bit width top : Nat) (fit : bit + width ≤ top) :
    (x % 2 ^ top / 2 ^ bit) % 2 ^ width = (x / 2 ^ bit) % 2 ^ width := by
  have h : top = bit + (top-bit) := by omega
  rw [show 2 ^ top = 2 ^ bit * 2 ^ (top-bit) by rw [← Nat.pow_add,← h],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem join_limbs (x sh width : Nat) (hs : sh < 64) (hw : width ≤ 64) :
    (x % 2 ^ 64 / 2 ^ sh + 2 ^ (64-sh) * (x / 2 ^ 64 % 2 ^ 64)) % 2 ^ 64 % 2 ^ width =
      x / 2 ^ sh % 2 ^ width := by
  have h : x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64 % 2 ^ 64) = x % 2 ^ 128 := by
    have e := Nat.mod_add_div (x % (2^64 * 2^64)) (2^64)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at e
    exact e
  have h' := congrArg (· / 2 ^ sh) h
  have eq (z : Nat) : 2 ^ 64 * z = 2 ^ sh * (2 ^ (64-sh) * z) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  simp only [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ sh)] at h'
  rw [h',Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hw),div_low _ _ _ _ (by omega)]

theorem extract_all (p : Proof) (bit width : Nat) (hw : width ≤ 64) :
    extractBitsNat p bit width = ofLE p.data.toList / 2 ^ bit % 2 ^ width := by
  let k := bit / 64
  have pow (i : Nat) : (256 : Nat) ^ (8*i) = 2 ^ (64*i) := by
    rw [Nat.pow_mul, Nat.pow_mul]
  have next : (256 : Nat) ^ (8*(k+1)) = 256^(8*k) * 2^64 := by
    rw [Nat.mul_add,Nat.pow_add]; rfl
  change ((getLE64Nat p (8*k) / 2 ^ (bit%64) + 2 ^ (64-bit%64) * getLE64Nat p (8*(k+1))) %
    2^64) % 2^width = _
  rw [getLE64_total,getLE64_total,next,← Nat.div_div_eq_div_mul,
    join_limbs _ _ _ (Nat.mod_lt _ (by decide)) hw,pow,Nat.div_div_eq_div_mul,← Nat.pow_add,
    Nat.div_add_mod bit 64]

theorem extract_slice (p : Proof) (a b bit width : Nat) (hw : width ≤ 64) (fit : bit + width ≤ 8*(b-a)) :
    extractBitsNat (p.extract a b) bit width = extractBitsNat p (8*a+bit) width := by
  rw [extract_all _ _ _ hw,extract_all _ _ _ hw]
  simp only [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,ofLE_low,ofLE_drop]
  have pow (i : Nat) : (256 : Nat)^i = 2^(8*i) := by rw [Nat.pow_mul]
  rw [pow,pow,div_low _ _ _ _ fit,Nat.div_div_eq_div_mul,← Nat.pow_add]

def stream (π : Proof) := π.extract 1 7 ++ π.extract 6104 6224

theorem extract_stream (π : Proof) (hp : 6224 ≤ π.size)
    (bit width : Nat) (hw : width ≤ 64) (fit : bit + width ≤ 1008)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ width = 7) :
    extractBitsNat (stream π) bit width =
      if bit + width ≤ 48 then extractBitsNat π (8+bit) width
      else if 48 ≤ bit then extractBitsNat π (8*6104+(bit-48)) width
      else extractBitsNat π 54 2 + 4 * extractBitsNat π (8*6104) 5 := by
  let a := π.extract 1 7
  let b := π.extract 6104 6224
  have ha : a.data.toList.length = 6 := by simp [a]; omega
  have high : ofLE (stream π).data.toList / 2^48 = ofLE b.data.toList := by
    change ofLE (a ++ b).data.toList / 2^48 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^48 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_drop_div _ _ (by simp),List.drop_left]
  have low : ofLE (stream π).data.toList % 2^48 = ofLE a.data.toList := by
    change ofLE (a ++ b).data.toList % 2^48 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^48 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_take_mod _ _ (by simp),List.take_left]
  split
  next h =>
    rw [← extract_slice π 1 7 bit width hw h,extract_all _ _ _ hw,extract_all _ _ _ hw,
      ← low, div_low _ _ _ _ h]
  next h =>
    split
    next h' =>
      rw [← extract_slice π 6104 6224 (bit-48) width hw (by omega),extract_all _ _ _ hw,
        extract_all _ _ _ hw,← high,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le h']
    next h' =>
      obtain ⟨rfl,rfl⟩ : bit = 46 ∧ width = 7 := by omega
      change extractBitsNat (stream π) 46 7 =
        extractBitsNat π (8*1+46) 2 + 4 * extractBitsNat π (8*6104+0) 5
      rw [← extract_slice π 1 7 46 2 (by decide) (by decide),
        ← extract_slice π 6104 6224 0 5 (by decide) (by decide),
        extract_all _ _ _ (by decide),extract_all _ _ _ (by decide),extract_all _ _ _ (by decide),
        ← low,← high]
      omega

end Packed674.Machine.Chain

end ScopePackedExtChainBits

section ScopePackedSelection





namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning Finset
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

theorem collect_static (l : Fin 3) {test : XIR} (safe : SafeProbe test) :
    WF (collect l test) ∧ NoLoopT (collect l test) ∧ hasOut (collect l test) = false ∧
    sizeIR (collect l test) = sizeIR test + 90 ∧
    ∀ t, cost (collect l test) t = 21 + domainSize l * (cost test t + 52 + 10*quota l) := by
  obtain ⟨⟨hw,hn,ho,hc,_⟩,hs,ht⟩ := accept_safe l safe
  simp [collect,scanRows,resetRows,step,beginScan,advance,WF,NoLoopT,hasOut,Writes,Prim.dst,
    hw,hn,ho,hc,sizeIR,cost,blkSteps,hs,ht,cursor,cTmp,regs,toNat_toWord (count_lt l)]
  constructor
  · omega
  · intro t; ring

-- The scanner uses the logical cursor. Actual field coordinates may
-- repeat. Its stored prefix contains no duplicates.
theorem selected {l : Fin 3} (x : Position l → Word) (ok : Position l → Bool)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Position l)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota l + 15 + loss ≤ A.card) :
    let t := semXIR I (collect l test) s
    Inv t.M ∧ Outside s.M t.M ∧ rd t.M countAddr = toWord (quota l) ∧
    ∃ (pos : Fin (quota l) → Position l) (dom : Fin (quota l) ↪ K),
      ∀ j, ok (pos j) = true ∧ rd t.M (positions+j.val) = toWord (pos j).val ∧
        rd t.M (coords+j.val) = x (pos j) ∧ dom j = rdK t.M (coords+j.val) := by
  let xs := List.finRange (domainSize l)
  let ys := Select.pick x ok xs (quota l)
  obtain ⟨hv,ho,hs'⟩ := collect_run x ok I s hs hz safe good
  obtain ⟨hd,hq,ha⟩ := Select.pick_spec x ok xs (quota l)
    (Select.enough_visible x ok xs (quota l) loss hr A miss enough)
  have len : ys.length = quota l := hq
  let ix := fun j : Fin (quota l) => (⟨j.val,by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (quota l) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  refine ⟨hv,ho,hs'.1.trans (congrArg toWord hq),pos,dom,?_⟩
  intro j
  obtain ⟨hx,hp⟩ := hs'.2 j.val (ix j).isLt
  refine ⟨(ha _ (List.get_mem ys (ix j))).2,hp,hx,?_⟩
  exact congrArg wK hx.symm

end Lvm6.Balanced.Rows

end ScopePackedSelection

section ScopePackedList



namespace Lvm6.Balanced.PackedTable
open RecursionFast Lvm Lvm.X LeanVM.Parameters Polynomial Finset Packed674
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Adaptive.DensePruning LatePoint
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 5000

-- The marked-family theorem indexes lanes by Boolean strings. A
-- four-bit string is one of the sixteen packed extension elements.
def laneIndex : (Fin 4 → Bool) ≃ Fin 16 :=
  LeanVM.Protocol.Whir.bitsEquiv 4

def matchesAt {k : Fin 3} (x : Position k → Word) (rows : Position k → ByteArray)
    (P : Fin 16 → E2[X]) : Finset (Position k) :=
  univ.filter fun i => ∀ b, (P b).eval (embed (x i)) = Recovery.values rows b i

theorem packed_list {k : Fin 3} {x : Position k → Word} (hm : ¬ MarkedFamily x)
    (hr : ¬ Repeats 16 x) (rows : Position k → ByteArray)
    (C : Finset (Fin 16 → E2[X]))
    (good : ∀ P ∈ C, DegLE (Recovery.degree k) P ∧
      agreement k + 15 ≤ (matchesAt x rows P).card) :
    C.card ≤ 2^listBits k := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label k) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  let P : Label k ↪ Tup E2 4 :=
    ⟨fun t b => (pick t).val (laneIndex b),by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b,rfl⟩ := laneIndex.surjective a
      exact congrFun e b⟩
  let A (t : Label k) := matchesAt x rows (pick t).val
  have large (t : Label k) : agreement k ≤ (A t \ redundant x).card := by
    have hu := agreement_allowance x hr (A t)
    have hl : agreement k + 15 ≤ (A t).card := (good _ (pick t).property).2
    omega
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨4,by decide,P,fun b i => Recovery.values rows (laneIndex b) i,
    univ \ redundant x,S,?_,?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex b),?_,count t,?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex b)

attribute [local irreducible] risk
set_option linter.constructorNameAsVariable false in
theorem logged_lists {L : Log} (h : risk L < 1) :
    ∃ x : ∀ k, Position k → Word,
      (∀ k, ¬ Repeats 16 (x k)) ∧ (∀ k, ¬ MarkedFamily (x k)) ∧
      (∀ l : Layer, ∀ k : Fin 3, k.val = l.idx → ∀ i : Position k, ∀ v,
        (l.point i.val).runLog L = some v → (x k i).toNat = v) ∧
      ∀ k (rows : Position k → ByteArray) (C : Finset (Fin 16 → E2[X])),
        (∀ P ∈ C, DegLE (Recovery.degree k) P ∧
          agreement k + 15 ≤ (matchesAt (x k) rows P).card) → C.card ≤ 2^listBits k := by
  obtain ⟨z,hz,read⟩ := good_completion (L := L) h
  exact ⟨fun k => iid k (block k z),fun k => (hz k).2,fun k => (hz k).1,read,
    fun k => packed_list (hz k).1 (hz k).2⟩

end
end Lvm6.Balanced.PackedTable

end ScopePackedList

section ScopePackedRoute



namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000

def offset (base : Nat) : XIR := .blk [
  .const crK (toWord base),.op .add crP crK cursor]

def prepare (l : Layer) : XIR :=
  .seq (.blk [.const crOk 1,.const crK (toWord l.deep),.op .ltu crB cursor crK])
    (.ite crB (offset (2^l.height)) (offset (l.count - l.deep)))

def route (l : Layer) (body : Nat → XIR) : XIR :=
  .seq l.prepare (.ite crB (body l.height) (body (l.height-1)))

theorem prepare_static (l : Layer) (t : Nat) :
    WF l.prepare ∧ LoK l.prepare ∧ NoLoopT l.prepare ∧ hasOut l.prepare = false ∧
    sizeIR l.prepare = 13 ∧ cost l.prepare t = 10 ∧
    ∀ x, x ≠ crP → x ≠ crOk → x ≠ crK → x ≠ crB → ¬ Writes l.prepare x := by
  simp +decide [prepare,offset,WF,LoK,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,
    crK,crOk,crB,crP,regs]
  grind

theorem prepare_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M) (p : Nat)
    (hp : p < l.count) (hj : rd s.M cursor = toWord p) :
    let v := semXIR I l.prepare s
    rd v.M crP = toWord (l.leaf p) ∧ rd v.M crOk = 1 ∧
    rd v.M crB = (if p < l.deep then 1 else 0) := by
  let a := XIR.blk [.const crOk 1,.const crK (toWord l.deep),.op .ltu crB cursor crK]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crOk,crK,crB]) hs
  have he : l.deep ≤ l.count := by cases l <;> decide
  have hc : l.count < 2^64 := by cases l <;> decide
  have cmp : (toWord p < toWord l.deep) ↔ p < l.deep := by
    rw [BitVec.lt_def,toNat_toWord (lt_trans hp hc),toNat_toWord (lt_of_le_of_lt he hc)]
  have flag : rd u.M crB = if p < l.deep then 1 else 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    change (if rd s.M cursor < toWord l.deep then (1:Word) else 0) = _
    simp only [hj,cmp]
  have put (b : Nat) :
      let v := semXIR I (offset b) u
      rd v.M crP = toWord (b+p) ∧ rd v.M crOk = 1 ∧
        rd v.M crB = if p < l.deep then 1 else 0 := by
    dsimp only
    rw [offset,kc_blk_rd (by simp [Prim.dst,crK,crP]) I u hm.1]
    change XOp.add.eval (toWord b) (rd u.M cursor) = _ ∧ rd u.M crOk = 1 ∧ rd u.M crB = _
    refine ⟨?_,?_,flag⟩ <;> unfold u a <;>
      rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    · change XOp.add.eval (toWord b) (rd s.M cursor) = _
      rw [hj,add_toWord]
    · rfl
  change let v := semXIR I (.ite crB (offset (2^l.height)) (offset (l.count-l.deep))) u
         rd v.M crP = _ ∧ rd v.M crOk = 1 ∧ rd v.M crB = _
  dsimp only
  rw [semXIR_ite,flag,leaf]
  by_cases h : p < l.deep
  · simpa only [ite_eq_left h,ite_eq_right (by decide : (1:Word) ≠ 0)] using put (2^l.height)
  · simpa only [ite_eq_right h,ite_true,show l.count+p-l.deep = l.count-l.deep+p by omega]
      using put (l.count-l.deep)

theorem route_sem (l : Layer) (body : Nat → XIR) (I : Array Word) (s : St)
    (hs : Inv s.M) (p : Nat) (hp : p < l.count) (hj : rd s.M cursor = toWord p) :
    semXIR I (l.route body) s =
    semXIR I (body (if p < l.deep then l.height else l.height-1)) (semXIR I l.prepare s) := by
  rw [route,semXIR_seq,semXIR_ite,(prepare_sem l I s hs p hp hj).2.2]
  split <;> simp

end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
variable {c : Digest} {π : Proof} {L : Log}
set_option maxRecDepth 5000

structure Primed (r : Reader c π L) (root : Digest) (p : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base+a) = r.index a
  position : rd s.M cursor = toWord p
  digest : target s = lanes root

theorem prepared (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat)
    (s : St) (h : Primed r root p s) (hp : p < l.count) :
    let v := semXIR (crTape c π L) l.prepare s
    Ready r (l.leaf p) v ∧ target v = lanes root ∧ rd v.M crWA = rd s.M crWA := by
  let I := crTape c π L
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := prepare_static l 0
  have high := hframeK I _ s lo
  have low : ∀ z ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], rd (semXIR I l.prepare s).M z = rd s.M z := by
    intro z hz
    apply frame I _ s wf h.inv
    · exact (by decide : ∀ j ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], j < regs) z hz
    · apply nw <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pos,ok,_⟩ := prepare_sem l I s h.inv p hp h.position
  refine ⟨⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low _ (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),pos,ok⟩,
    ?_,low _ (by simp)⟩
  change target (semXIR I l.prepare s) = _
  unfold target
  rw [low rQ0 (by simp),low rQ1 (by simp),low rQ2 (by simp),low rQ3 (by simp)]
  exact h.digest

def routedRead (l : Layer) (b slot : Nat) := l.route (l.readRow b slot)

theorem routed_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (row : ByteArray) (op : l.Reads r root p row)
    (s : St) (h : Primed r root p s)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let u := semXIR (crTape c π L) (l.routedRead r.base r.slot) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  obtain ⟨hr,ht,hw'⟩ := prepared l r root p s h op.range
  obtain ⟨hu,hn,hv,hf⟩ := l.read_row_sem r p root row op _ hr ht dst ha ha'
    (by rw [size_sem]; exact hsz) (hw'.trans hw)
  dsimp only
  rw [routedRead,route_sem _ _ _ _ h.inv p op.range h.position]
  exact ⟨hu,hn,hv,fun y hy ho =>
    (hf y hy ho).trans (hframeK I _ s (prepare_static l 0).2.1 y hy)⟩

theorem path_frame (l : Layer) (b slot depth z : Nat) (hz : 186 ≤ z) :
    ¬ Writes (l.path b slot depth) z := by
  have f (shift st : Nat) (tag : UInt8) : ¬ Writes (l.fetch shift tag st b slot) z := by
    have low : ∀ x ∈ [crK,rHdr,crAd,crX,crQn,crOk], x ≠ z := by
      intro x hx
      exact ne_of_lt (lt_of_lt_of_le ((by decide : ∀ j ∈ [crK,rHdr,crAd,crX,crQn,crOk], j < 186) x hx) hz)
    have h1 := (address_static l shift tag 0).2.2.2.2.2 z (low _ (by simp)).symm (low _ (by simp)).symm
    have h2 := nw_lookMchgDyn st b slot (r := z) (by omega)
      (by unfold rHa; omega) (by unfold rMkM; omega)
    simp only [fetch,seek,Writes,not_or]
    refine ⟨⟨h1,h2⟩,?_⟩
    simp [crGet,Writes,Prim.dst,crK,crAd,crX,crQn,crOk]; omega
  have w (shift d : Nat) : ¬ Writes (l.walk b slot shift d) z := by
    induction d generalizing shift with
    | zero => simp [walk,Writes]
    | succ d ih =>
      rw [walk]
      refine not_or.mpr ⟨ih _,not_or.mpr ⟨f _ _ _,?_⟩⟩
      simp [half,crChildPs,crLd4,Writes,Prim.dst,crHc,crB,crK,crTA,rQ0,rQ1,rQ2,rQ3]; omega
  exact not_or.mpr ⟨w _ _,f _ _ _⟩

theorem routed_static (l : Layer) (b slot t : Nat) :
    let a := l.routedRead b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 20515 ∧ cost a t ≤ 185200 ∧
      ∀ z, 186 ≤ z → ¬ Writes a z := by
  obtain ⟨w,_,n,o,s,c,f⟩ := prepare_static l t
  obtain ⟨w1,n1,o1,s1,c1⟩ := row_static l b slot l.height t
  obtain ⟨w2,n2,o2,s2,c2⟩ := row_static l b slot (l.height-1) t
  have hh : l.height ≤ 23 := by cases l <;> decide
  refine ⟨⟨w,w1,w2⟩,⟨n,n1,n2⟩,?_,?_,?_,?_⟩
  · simp [routedRead,route,hasOut,o,o1,o2]
  · simp only [routedRead,route,sizeIR,s]; omega
  · simp only [routedRead,route,cost,c]; omega
  · intro z hz
    have h0 := f z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    have cp : ¬ Writes copyRow z := by
      simp [copyRow,crCopyG,crZeroG,crZeroBody,crCopyBody,Writes,Prim.dst,crQe,crCw,crNw,
        crV,crK,crMk,cr8,crWA,crTA,cTmp]; omega
    simp [routedRead,route,readRow,Writes,h0,cp,path_frame l b slot _ z hz]

end Packed674.Layer

end ScopePackedRoute

section ScopePackedGather


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 4000
set_option maxHeartbeats 250000

-- Keep the committed root in registers outside the reader's scratch
-- area. crWA advances by 32 on each successful copy.
def savedRoot (M : Mem) := [rd M 212, rd M 213, rd M 214, rd M 215]

def loadCursor : XIR := .seq (.load cursor 197) (.blk [
  .op .add 197 197 cOne, .op .or rQ0 212 212, .op .or rQ1 213 213,
  .op .or rQ2 214 214, .op .or rQ3 215 215])

def batchStart (k : Fin 3) : XIR := .blk [
  .const crWA (toWord Samples.base), .const 197 (toWord Rows.positions),
  .const 198 (toWord (Rows.quota k))]

def batch (l : Layer) (k : Fin 3) (b slot : Nat) : XIR :=
  .seq (batchStart k) (.loopK 196 198 (toWord (Rows.quota k))
    (.seq loadCursor (l.routedRead b slot)))

theorem recall_static : WF loadCursor ∧ LoK loadCursor ∧ NoLoopT loadCursor ∧ hasOut loadCursor = false ∧
    ∀ x, x = crWA ∨ (186 ≤ x ∧ x ≠ cursor ∧ x ≠ 197) → ¬ Writes loadCursor x := by
  simp +decide [loadCursor,WF,LoK,NoLoopT,Writes,Prim.dst,crWA,rQ0,rQ1,rQ2,rQ3,cursor]
  grind

theorem batch_static (l : Layer) (k : Fin 3) (b slot t : Nat) :
    let a := l.batch k b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 20544 ∧
      cost a t ≤ 14 + Rows.quota k * 185215 := by
  obtain ⟨wf,nl,ho,sz,ct,nw⟩ := routed_static l b slot t
  obtain ⟨wr,_,nr,hr,fr⟩ := recall_static
  have hn := nw 196 (by decide)
  have hc := fr 196 (.inr (by decide))
  have hk : Rows.quota k < 2^64 := by have := Rows.quota_bound k; omega
  simp [batch,batchStart,WF,NoLoopT,hasOut,Writes,wf,nl,ho,wr,nr,hr,hn,hc,crWA,
    Prim.dst,regs,sizeIR,cost,blkSteps,toNat_toWord hk]
  have hs : sizeIR loadCursor = 11 := by decide
  have ht : cost loadCursor t = 11 := by simp [loadCursor,cost,blkSteps]
  refine ⟨?_,?_,?_⟩
  · decide
  · omega
  · rw [← Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 13 < 14) (Nat.mul_le_mul_left _ (by omega))

theorem recall_sem (I : Array Word) (s : St) (hs : Inv s.M) (a : Nat) (ha : a < 2^64)
    (hp : rd s.M 197 = toWord a) :
    let t := semXIR I loadCursor s
    rd t.M cursor = rd s.M a ∧ rd t.M 197 = toWord (a+1) ∧ target t = savedRoot s.M := by
  let u := semXIR I (.load cursor 197) s
  obtain ⟨hv,hf,hm⟩ := load_sem I s hs (d := cursor) (by decide) (by decide) hp ha
  have one : rd u.M cOne = 1 := hm.2 0 (by decide)
  dsimp only
  rw [loadCursor,semXIR_seq,target,kc_blk_rd (by simp [Prim.dst,rQ0,rQ1,rQ2,rQ3]) I u hm.1]
  change rd u.M cursor = _ ∧ XOp.add.eval (rd u.M 197) (rd u.M cOne) = _ ∧
    [XOp.or.eval (rd u.M 212) (rd u.M 212),XOp.or.eval (rd u.M 213) (rd u.M 213),
     XOp.or.eval (rd u.M 214) (rd u.M 214),XOp.or.eval (rd u.M 215) (rd u.M 215)] = _
  rw [one]
  unfold u
  rw [hv,hf 197 (by decide),hp,add_one_toWord,hf 212 (by decide),hf 213 (by decide),
    hf 214 (by decide),hf 215 (by decide)]
  simp only [or_self_eval,savedRoot,and_self]

variable {c : Digest} {π : Proof} {L : Log}

structure BatchInput (l : Layer) (k : Fin 3) (r : Reader c π L) (root : Digest)
    (pos : Fin (Rows.quota k) → Nat) (rows : Fin (Rows.quota k) → ByteArray) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  ptr : rd M r.slot = toWord r.start
  slot : r.slot < Samples.base
  base : XB.mem6B ≤ r.base
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M crSep = toWord (posE4 r.start L r.cutoff)
  rootWords : savedRoot M = lanes root
  positions : ∀ j, rd M (Rows.positions+j.val) = toWord (pos j)
  reads : ∀ j, l.Reads r root (pos j) (rows j)

structure BatchState (k : Fin 3) (rows : Fin (Rows.quota k) → ByteArray)
    (M : Mem) (n : Nat) (v : St) : Prop where
  inv : Inv v.M
  size : v.M.size = M.size
  regsEq : ∀ z ∈ [crSep,212,213,214,215], rd v.M z = rd M z
  pos : rd v.M 197 = toWord (Rows.positions+n)
  dst : rd v.M crWA = toWord (Samples.start k n)
  outside : ∀ z, regs ≤ z → (z < Samples.base ∨ Samples.start k n ≤ z) → rd v.M z = rd M z
  data : ∀ j : Fin (Rows.quota k), j.val < n → ∀ i < 32,
    rd v.M (Samples.start k j.val+i) = (little (rows j) (8*i) 8).toUInt64.toBitVec

theorem batch_initial (k : Fin 3) (rows : Fin (Rows.quota k) → ByteArray)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let u := semXIR I (batchStart k) s
    rd u.M 198 = toWord (Rows.quota k) ∧
    BatchState k rows s.M 0 ⟨entryK 196 198 (toWord (Rows.quota k)) u.M,u.o⟩ := by
  let u := semXIR I (batchStart k) s
  have hw : WF (batchStart k) := by simp [batchStart,WF,Prim.dst,crWA]
  have hm : Inv u.M := inv_sem I hw hs
  have he := fun {i : Nat} => entryK_frame (i := i) (c := 196) (n := 198) (K := toWord (Rows.quota k)) u.M
  have hr : rd u.M 198 = toWord (Rows.quota k) ∧ rd u.M 197 = toWord Rows.positions ∧
      rd u.M crWA = toWord Samples.base := by
    unfold u batchStart
    rw [kc_blk_rd (by simp [Prim.dst,crWA]) I s hs.1]
    simp [kcEval,kcStep,upd,crWA]
  dsimp only
  have hsize : u.M.size = s.M.size := size_sem ..
  change rd u.M 198 = _ ∧ BatchState k rows s.M 0 ⟨entryK 196 198 (toWord (Rows.quota k)) u.M,u.o⟩
  refine And.intro ?_ ?_
  · exact hr.1
  constructor <;> dsimp only
  · exact inv_entryK (c := 196) (n := 198) (K := toWord (Rows.quota k)) hm (by decide)
  · exact (size_entryK ..).trans hsize
  · intro z hz
    refine (he (i := z) ?_ ?_).trans (frame I _ s hw hs z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp +decide [batchStart,Writes,Prim.dst]
  · rw [Nat.add_zero]
    refine (he (i := 197) (by decide) (by decide)).trans ?_
    exact hr.2.1
  · refine (he (i := crWA) (by decide) (by decide)).trans ?_
    simpa [Samples.start] using hr.2.2
  · intro z hz _
    refine (he (i := z) ?_ ?_).trans (hframe I (batchStart k) s (by simp [batchStart,Lo,Prim.dst,regs,crWA]) z hz) <;>
      unfold regs at hz <;> simp [cTmp] <;> omega
  · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)

variable {l : Layer} {k : Fin 3} {r : Reader c π L} {root : Digest}
  {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray} {M : Mem}

theorem batch_step (h : l.BatchInput k r root pos rows M)
    (j : Nat) (s : St) (hj : j < Rows.quota k) (v : BatchState k rows M j s) :
    BatchState k rows M (j+1) (decS 196 (semXIR (crTape c π L)
      (.seq loadCursor (l.routedRead r.base r.slot)) s)) := by
  let I := crTape c π L
  let u := semXIR I loadCursor s
  let a := l.routedRead r.base r.slot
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
  obtain ⟨ht,hd,words,fr⟩ := l.routed_sem r _ root _ (h.reads ⟨j,hj⟩) u hu
    (Samples.start k j) (hb.trans first) (by omega) (by have := h.mem; omega)
    ((low crWA (by decide) (nw _ (.inl rfl))).trans v.dst)
  obtain ⟨wa,_,_,_,_,fa⟩ := l.routed_static r.base r.slot 0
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

theorem batch_sem (h : l.BatchInput k r root pos rows M) (s : St) (hs : Inv s.M) (hm : s.M = M) :
    BatchState k rows M (Rows.quota k)
      (semXIR (crTape c π L) (l.batch k r.base r.slot) s) := by
  subst M
  let I := crTape c π L
  obtain ⟨hn,h0⟩ := batch_initial k rows I s hs
  rw [batch,semXIR_seq]
  exact loopK_run I _ (BatchState k rows s.M) _ (inv_sem I (by simp [batchStart,WF,Prim.dst,crWA]) hs)
    (by decide) (by decide) (by decide) hn (by have := Rows.quota_bound k; omega) h0 (batch_step h)

open Lvm LeanVM.Parameters Polynomial Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Recovery

-- Keep the separator, challenge, domain and sorted index regions live across decoding.
def Persistent (z : Nat) : Prop :=
  regs ≤ z ∧ (z < Rows.countAddr ∨ Rows.positions+65554 ≤ z) ∧
    (z < Samples.base ∨ XB.mem6B ≤ z)

def Retains (M N : Mem) : Prop := ∀ z, Persistent z → rd N z = rd M z

theorem batch_decode (h : l.BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (P : Fin 16 → E2[X]) (ht : DegLE (Recovery.degree k) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR (crTape c π L) (.seq (l.batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ Retains s.M t.M ∧ ∀ n < 32, ∀ j ≤ Recovery.degree k,
      rdK t.M (Decoder.destination k n+j) = Samples.project k n ((P (Recovery.slot n)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (l.batch k r.base r.slot) s
  have b := batch_sem h s hs hm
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

end Packed674.Layer

end ScopePackedGather

section ScopePackedLift



namespace Packed674.Layer
open RecursionFast Lvm Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Packed674.Recovery PackedTable
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def lanesWord {n : Nat} (rows : Fin n → ByteArray) : Wd E2 n 4 :=
  fun b => values rows (laneIndex b)

def lanesPoly (T : Tup E2 4) (i : Fin 16) := T (laneIndex.symm i)

theorem lanes_agree {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray) (T : Tup E2 4) :
    agree dom (lanesPoly T) (values rows) = agree dom T (lanesWord rows) := by
  ext i
  rw [mem_agree,mem_agree]
  constructor
  · intro h b
    simpa only [lanesPoly,lanesWord,Equiv.symm_apply_apply] using h (laneIndex b)
  · intro h b
    simpa only [lanesPoly,lanesWord,Equiv.apply_symm_apply] using h (laneIndex.symm b)

theorem batch_lift {c : Digest} {π : Proof} {L : Log} {l : Layer} {k : Fin 3}
    {r : Reader c π L} {root : Digest} {M : Mem}
    {pos : Fin (Rows.quota k) → Nat} {rows : Fin (Rows.quota k) → ByteArray}
    (h : l.BatchInput k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (Rows.quota k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (B : Tup E2 4 → Prop) (Q : Wd E2 (Rows.quota k) 0) (bad : Tup E2 0 → Prop)
    (lift : Locate.Lift (extension dom) (lanesWord rows) (Recovery.degree k) B Q bad 4)
    (U : Tup E2 0) (hd : DegLE (Recovery.degree k) U) (good : ¬ bad U)
    (matchAll : ∀ i, i ∈ agree (extension dom) U Q) :
    let t := semXIR (crTape c π L) (.seq (l.batch k r.base r.slot) (Decoder.columns k)) s
    Inv t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ n < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k n+j) =
        Samples.project k n ((lanesPoly T (Recovery.slot n)).coeff j) := by
  have sub : univ ⊆ agree (extension dom) U Q := fun i _ => matchAll i
  obtain ⟨T,ht,miss,hb⟩ := lift U univ 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add,← lanes_agree] at miss
  obtain ⟨hv,_,hy⟩ := batch_decode h s hs hm dom hx (lanesPoly T)
    (fun b => ht (laneIndex.symm b)) miss
  exact ⟨hv,T,ht,hb,hy⟩

end
end Packed674.Layer

end ScopePackedLift

section ScopePackedLoad



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning PackedTable
open scoped NNReal
set_option maxRecDepth 5000

def tree : Fin 3 → Layer | 0 => .first | 1 => .middle | 2 => .last

-- The staging code between passes restores the commitment and cutoff.
def load (probe restore : Fin 3 → XIR) (k : Fin 3) : XIR :=
  .seq (Rows.collect k (probe k)) (.seq (restore k) ((tree k).batch k XB.mem6B pLSlot))

def work (probe restore : Fin 3 → XIR) (k : Fin 3) (t : Nat) :=
  domainSize k * cost (probe k) t + cost (restore k) t

theorem load_static (probe restore : Fin 3 → XIR) (k : Fin 3)
    (hp : Rows.SafeProbe (probe k)) (hr : SafeStage (restore k)) (ho : hasOut (restore k) = false) :
    SafeStage (load probe restore k) ∧ hasOut (load probe restore k) = false ∧
    sizeIR (load probe restore k) ≤ sizeIR (probe k) + sizeIR (restore k) + 20636 ∧
    ∀ t, cost (load probe restore k) t ≤ work probe restore k t +
      (37 + domainSize k * (52 + 10*Rows.quota k) + Rows.quota k * 185215) := by
  obtain ⟨w,n,o,sz,ct⟩ := Rows.collect_static k hp
  obtain ⟨w',n',o',sz',_⟩ := Layer.batch_static (tree k) k XB.mem6B pLSlot 0
  have a : SafeStage (Rows.collect k (probe k)) :=
    ⟨w,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n s⟩
  have b : SafeStage ((tree k).batch k XB.mem6B pLSlot) :=
    ⟨w',fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n' s⟩
  refine ⟨a.seq (hr.seq b),?_,?_,?_⟩
  · simp only [load,hasOut,o,ho,o',Bool.or_self]
  · simp only [load,sizeIR,sz]; omega
  · intro t
    have hu := (Layer.batch_static (tree k) k XB.mem6B pLSlot t).2.2.2.2
    simp only [load,cost,ct,work,Nat.mul_add]
    omega

theorem certificate_of_load (probe restore : Fin 3 → XIR) (finish : XIR)
    (hp : ∀ i, Rows.SafeProbe (probe i)) (hr : ∀ i, SafeStage (restore i))
    (ho : ∀ i, hasOut (restore i) = false) (hf : SafeStage finish)
    (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (probe 0) + sizeIR (restore 0) + sizeIR (probe 1) + sizeIR (restore 1) +
      sizeIR (probe 2) + sizeIR (restore 2) + sizeIR finish ≤ 691384)
    (hc : ∀ t, work probe restore 0 t + work probe restore 1 t + work probe restore 2 t +
      cost finish t ≤ 271187528753727 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed (load probe restore) finish)
      (withDomain risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (load probe restore) finish)) := by
  have h (k : Fin 3) := load_static probe restore k (hp k) (hr k) (ho k)
  refine certificate_with_domain _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_ pot law extract
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [domainSize,Rows.quota,Recovery.quota] at a b c
    omega

end Packed674.Machine

end ScopePackedLoad

section ScopePackedRestore


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer
set_option maxRecDepth 5000

def headerAddr (k : Fin 3) := 2^33 + 2^20 + 8*k.val

theorem header_bounds (k : Fin 3) :
    Rows.positions + 65554 ≤ headerAddr k ∧ headerAddr k + 5 ≤ RowFold.coeffBase ∧
    headerAddr k + 5 < 2^64 ∧ regs ≤ headerAddr k := by fin_cases k <;> decide

def reload (a d : Nat) : XIR := .seq (.blk [.const 210 (toWord a)]) (.load d 210)

def restore (k : Fin 3) : XIR :=
  .seq (reload (headerAddr k) crSep)
  (.seq (reload (headerAddr k+1) 212)
  (.seq (reload (headerAddr k+2) 213)
  (.seq (reload (headerAddr k+3) 214) (reload (headerAddr k+4) 215))))

theorem restore_static (k : Fin 3) :
    SafeStage (restore k) ∧ hasOut (restore k) = false ∧
    sizeIR (restore k) ≤ 40 ∧ ∀ t, cost (restore k) t ≤ 40 := by
  have hw : WF (restore k) ∧ NoLoopT (restore k) := by
    simp [restore,reload,WF,NoLoopT,Prim.dst,crSep]
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [restore,reload,hasOut,sizeIR,cost,blkSteps]

theorem reload_sem (I : Array Word) (s : St) (hs : Inv s.M)
    (a d : Nat) (ha : a < 2^64) (hb : regs ≤ a) (h1 : 4 ≤ d) (h2 : d < regs) :
    let t := semXIR I (reload a d) s
    Inv t.M ∧ ∀ z, z ≠ 210 → rd t.M z = if z = d then rd s.M a else rd s.M z := by
  let b := XIR.blk [.const 210 (toWord a)]
  let u := semXIR I b s
  have wf : WF b := by simp [b,WF,Prim.dst]
  have addr : rd u.M 210 = toWord a := by
    unfold u b
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  obtain ⟨he,hf,hv⟩ := load_sem I u (inv_sem I wf hs) h1 h2 addr ha
  have fr (z : Nat) (hz : z ≠ 210) : rd u.M z = rd s.M z := by
    unfold u b
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,hz]
  rw [reload,semXIR_seq]
  refine ⟨hv,?_⟩
  intro z hz
  split
  · subst z; exact he.trans (fr a (by unfold regs at hb; omega))
  · exact (hf z (by assumption)).trans (fr z hz)

def storedRoot (k : Fin 3) (M : Mem) :=
  [rd M (headerAddr k+1),rd M (headerAddr k+2),rd M (headerAddr k+3),rd M (headerAddr k+4)]

theorem restore_sem (k : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (restore k) s
    Inv t.M ∧ rd t.M crSep = rd s.M (headerAddr k) ∧ savedRoot t.M = storedRoot k s.M ∧
      ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  obtain ⟨_,_,ha,hb⟩ := header_bounds k
  let a := headerAddr k
  let u := semXIR I (reload a crSep) s
  let v := semXIR I (reload (a+1) 212) u
  let w := semXIR I (reload (a+2) 213) v
  let x := semXIR I (reload (a+3) 214) w
  have upper (j : Nat) : regs ≤ a+j := hb.trans (Nat.le_add_right ..)
  obtain ⟨hu,fu⟩ := reload_sem I s hs a crSep (by unfold a; omega) hb (by decide) (by decide)
  obtain ⟨hv,fv⟩ := reload_sem I u hu (a+1) 212 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hw,fw⟩ := reload_sem I v hv (a+2) 213 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hx,fx⟩ := reload_sem I w hw (a+3) 214 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hy,fy⟩ := reload_sem I x hx (a+4) 215 (by unfold a; omega) (upper _) (by decide) (by decide)
  have mem (v : St) (d b : Nat) (hd : d < regs) (j : Nat) :
      rd (semXIR I (reload b d) v).M (a+j) = rd v.M (a+j) :=
    hframe I _ v (by simp [reload,Lo,Prim.dst,hd,show 210 < regs by decide]) _ (upper j)
  refine ⟨inv_sem I (restore_static k).1.wf hs,?_,?_,hframe I _ s
    (by simp [restore,reload,Lo,Prim.dst,crSep,regs])⟩
  · simp only [restore,semXIR_seq]
    rw [fy crSep (by decide),ite_eq_right (by decide),fx crSep (by decide),ite_eq_right (by decide),
      fw crSep (by decide),ite_eq_right (by decide),fv crSep (by decide),ite_eq_right (by decide),
      fu crSep (by decide),ite_eq_left rfl]
  · simp only [restore,semXIR_seq,savedRoot,storedRoot,List.cons.injEq,and_true]
    refine ⟨?_,?_,?_,?_⟩
    · rw [fy 212 (by decide),
        ite_eq_right (by decide),
        fx 212 (by decide),
        ite_eq_right (by decide),
        fw 212 (by decide),
        ite_eq_right (by decide),
        fv 212 (by decide),
        ite_eq_left rfl,
        mem s crSep _ (by decide) 1]
    · rw [fy 213 (by decide),
        ite_eq_right (by decide),
        fx 213 (by decide),
        ite_eq_right (by decide),
        fw 213 (by decide),
        ite_eq_left rfl,
        mem u 212 _ (by decide) 2,
        mem s crSep _ (by decide) 2]
    · rw [fy 214 (by decide),
        ite_eq_right (by decide),
        fx 214 (by decide),
        ite_eq_left rfl,
        mem v 213 _ (by decide) 3,
        mem u 212 _ (by decide) 3,
        mem s crSep _ (by decide) 3]
    · rw [fy 215 (by decide),
        ite_eq_left rfl,
        mem w 214 _ (by decide) 4,
        mem v 213 _ (by decide) 4,
        mem u 212 _ (by decide) 4,
        mem s crSep _ (by decide) 4]

open Adaptive.DensePruning Finset
open LeanVM.Parameters (K)
variable {c : Digest} {π : Proof} {L : Log}

structure Staged (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M (headerAddr k) = toWord (posE4 r.start L r.cutoff)
  rootWords : storedRoot k M = Multiproof.TruncatedMerkle.lanes root

theorem select_batch (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Position k → Word) (ok : Position k → Bool) (data : Position k → ByteArray)
    (test : XIR) (safe : Rows.SafeProbe test) (good : Rows.ProbeOk x ok (crTape c π L) s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Position k)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ A.card)
    (opened : ∀ i, ok i = true →
      (tree k).Reads r root i.val (data i)) :
    let t := semXIR (crTape c π L) (.seq (Rows.collect k test) (restore k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ (pos : Fin (Rows.quota k) → Position k) (dom : Fin (Rows.quota k) ↪ K),
      (∀ j, ok (pos j) = true ∧ dom j = rdK t.M (Rows.coords + j.val) ∧ dom j = wK (x (pos j))) ∧
      (tree k).BatchInput k r root (fun j => (pos j).val) (fun j => data (pos j)) t.M := by
  let I := crTape c π L
  let u := semXIR I (Rows.collect k test) s
  let v := semXIR I (restore k) u
  obtain ⟨hu,out,_,pos,dom,hp⟩ := Rows.selected x ok I s hs stage.mem safe good hr A loss miss enough
  obtain ⟨hv,sep,dig,fr⟩ := restore_sem k I u hu
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd u.M (headerAddr k+j) = rd s.M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  rw [semXIR_seq]
  refine ⟨hv,?_,pos,dom,?_,?_⟩
  · exact fun z hz => (fr z hz.1).trans (out.2.2 z hz.1 hz.2.1)
  · intro j
    obtain ⟨ho,_,hx,hd⟩ := hp j
    have hc : regs ≤ Rows.coords + j.val := le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    exact ⟨ho,hd.trans (congrArg wK (fr _ hc).symm),hd.trans (congrArg wK hx)⟩
  · constructor
    · exact stage.mem.trans_eq (Eq.trans (size_sem ..) out.1).symm
    · exact (fr _ r.hs).trans ((out.2.2 _ r.hs (.inl (by rw [stage.slot]; decide))).trans stage.ptr)
    · rw [stage.slot]; decide
    · exact stage.base.ge
    · intro a ha
      have hh := r.hb.trans (Nat.le_add_right r.base a)
      have hi : Rows.positions + 65554 ≤ r.base := by rw [stage.base]; decide
      exact (fr _ hh).trans ((out.2.2 _ hh (.inr (hi.trans (Nat.le_add_right ..)))).trans (stage.index a ha))
    · exact sep.trans ((he 0).trans stage.sep)
    · refine dig.trans (Eq.trans ?_ stage.rootWords)
      simp only [storedRoot,he]
    · intro j
      exact (fr _ (le_trans (by decide : regs ≤ Rows.positions) (Nat.le_add_right ..))).trans (hp j).2.1
    · exact fun j => opened _ (hp j).1

end Packed674.Machine

end ScopePackedRestore
