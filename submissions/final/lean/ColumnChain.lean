import ColumnWire
import PackedExtChain

/-! ## Chain -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters
open Machine.Chain (Span initialSpans frontSpans four bridge validSpan piece lengthTest
  guardedScan startReplay startReplay_sem lengthTest_sem scanReplay virtual_eq Outside delta digest_field)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

/-- The first batch carries 16 rows and uses two continuation draws.
All subsequent byte offsets decrease by 256 and challenge indices by one.
The fixed scanner has one spare entry after the last requested pair. -/
def schedule : List Span := initialSpans ++ frontSpans ++ [(6984,56)] ++
  four 7040 ++ bridge 7856 2 4096 ++ four 12168 ++ bridge 12984 2 2816 ++ four 16016

theorem lengths : schedule.length = 325 := by decide +kernel
theorem aligned : schedule.all (fun m => decide (validSpan m)) := by decide +kernel

attribute [local irreducible] schedule

def span (p : Nat) := schedule.getD p (0,0)

theorem span_valid (p : Nat) : validSpan (span p) := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span p)

def replayEntry (p : Nat) : List Word :=
  [toWord (32+(span p).2),toWord (5+(span p).1/8),0,0]

def replayTab : List Word := (List.range 327).flatMap replayEntry

theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl

theorem replayTab_length : replayTab.length = 1308 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 327

theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) (hv : 17888 ≤ v.size) :
    TabW (crTape c v L) (target v) 326 replayTab := by
  refine ⟨replayTab_length,fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 327 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + (span p).1 / 8) at addr
  obtain ⟨a,b,e⟩ := span_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 327 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (32 + (span p).2) at len
  have sz : (target v p st).size = 32 + (span p).2 := by
    rw [target, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray,piece,extract_size v (e.trans hv)]
  rw [len,sz]
  refine ⟨rfl, by omega,fun j hj => ?_⟩
  rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl,packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span p) =
        v.extract (8*((span p).1/8)) (8*((span p).1/8)+8*((span p).2/8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape,getD_toArray,Nat.add_assoc,tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0,eq,extract_words v (by omega) (by omega)]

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
  ∀ p < 326, ∀ a, fmAns (target v) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB + 4*p + m) = (packBytes a.toList).getD m 0

theorem scanned (c : Digest) (π : Proof) (L : Log) (s : St)
    (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (Dense.denseChainDyn 326 replayTab sd6) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L hv).trans_le ht
  have model := Dense.virtualOf_model c π L s len hInv hScratch
  have heq := Dense.denseChainDyn_exact _ _ s _ 326 replayTab (by decide)
    (by rw [replayTab_length]; decide) model hsz hPL
  dsimp only [crTape]
  rw [heq]
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hv]; rfl
  have tab := replayTab_spec c v L (by omega)
  have seed : SeedOK sd6 (crTape c v L) (target v 0 zeroDL) := seedOK_sd6 _
  obtain ⟨_,hans,hheap⟩ := chainIR_sem c v L hpLv hq hVt (by decide : 326 < 2^11)
    tab seed rfl s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_,hheap⟩
  have hsc := scanC_answers (N := 326) (st₀ := zeroDL) (chain_state v) hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := 326) (st₀ := zeroDL) (L := L) (chain_state v) hS).1
  have hpl : p < (scanC (target v) 326 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [hans p hpl m hm,List.getD_eq_getElem?_getD (l := (scanC (target v) 326 zeroDL L).2.2),hsc,Option.getD_some]

theorem guarded_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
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

def startAt : Fin 3 → Nat | 0 => 204 | 1 => 256 | 2 => 308
def atPair (k : Fin 3) (j : Nat) := startAt k + delta j

def pairCopies (k : Fin 3) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair k j
  let a := challenge k j
  [(true,ansB+4*p,a),(true,ansB+4*p+1,a+1),
   (true,ansB+4*(p+1),a+2),(true,ansB+4*(p+1)+1,a+2+1)]

def copies := [0,1,2].flatMap fun k : Fin 3 => (List.range 4).flatMap (pairCopies k)

theorem copies_static : copies.length = 48 ∧ copies.all (cpOK (challenge 0 0) XB.mem6B) ∧
    (copies.map fun e => e.2.2).Nodup := by decide +kernel

theorem copies_member (k : Fin 3) (j : Nat) (hj : j < 4) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies k j) : e ∈ copies := by
  have hk : k ∈ ([0,1,2] : List (Fin 3)) := by fin_cases k <;> decide
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩⟩

theorem outside_copy {z : Nat} (h : Outside z) : z ∉ copies.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [challenge] at h <;> omega

def Queried (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) :=
  ∃ a b, fmAns (target v) zeroDL L p = some a ∧ fmAns (target v) zeroDL L (p+1) = some b ∧
    Wire.fieldOf a = ab.1.toE2 ∧ Wire.fieldOf b = ab.2.toE2

def Captured (L : Log) (v : Proof) (p : Nat) (cs : Array (FE2 × FE2)) :=
  cs.size = 4 ∧ ∀ j : Fin 4, Queried L v (p+delta j.val) cs[j.val]!

variable {L : Log} {v : Proof} {s : St} {I : Array Word}

theorem copied_level {k : Fin 3} {cs : Array (FE2 × FE2)}
    (answers : Answers L v s.M) (h : Captured L v (startAt k) cs)
    (put : ∀ e ∈ copies, rd (semXIR I (cpsIR copies) s).M e.2.2 = cpV I s.M e) :
    Challenges k cs (semXIR I (cpsIR copies) s).M := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 ⟨j,hj⟩
  let p := atPair k j
  have bound : p+1 < 325 := by
    have d : delta j ≤ 15 := by unfold delta; split <;> decide
    have top : startAt k ≤ 308 := by fin_cases k <;> decide
    unfold p atPair; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p+1) (by omega) b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies k j) := put e (copies_member k j hj e he)
  have x := each (true,ansB+4*p,challenge k j) (by simp [pairCopies,p])
  have y := each (true,ansB+4*p+1,challenge k j+1) (by simp [pairCopies,p])
  have z := each (true,ansB+4*(p+1),challenge k j+2) (by simp [pairCopies,p])
  have w := each (true,ansB+4*(p+1)+1,challenge k j+2+1) (by simp [pairCopies,p])
  simp only [cpV,ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩


def stage : XIR := .seq Extractor.plan14.code (.seq (guardedScan replayTab) (cpsIR copies))

theorem stage_static : SafeStage stage ∧ hasOut stage = false ∧ sizeIR stage ≤ 88000 ∧
    ∀ t, cost stage t ≤ 113000 + 240*t :=
  chain_static_of_parts _ _ _ Extractor.resources replayTab_length copies_static.1

end Packed674.Columns14.Transcript

end

/-! ## ChainRun -/

section
namespace Packed674.Columns14.Extractor
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem read_size (p : Proof) (s : Slot) : (plan14.read p s).size = 8 := by
  unfold Plan.read
  split
  · rfl
  · apply inflateWord_size

theorem tape_size (p : Proof) : (tape p).size = 17888 := by
  have n (xs : List Slot) : (concatBytes (xs.map (plan14.read p))).size = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (plan14.read p x ++ concatBytes (xs.map (plan14.read p))).size = _
      rw [ByteArray.size_append,read_size,ih,List.length_cons]; omega
  rw [tape,n,fields_length]

def virtual14 (p : Proof) := tape p ++ p.extract 17888 p.size

attribute [local irreducible] fields

theorem recover_sem (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2236 ≤ s.M.size) :
    let v := semXIR (extractorInput c p L).toArray plan14.code s
    Dense.virtualOf p v = virtual14 p ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2236 ≤ z) → rd v.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let v := semXIR I plan14.code s
  have len := tape_size p
  have he : Dense.prefixWords v = packBytes (tape p).data.toList := by
    apply List.ext_getElem
    · rw [Dense.prefixWords_length,packBytes_length,Array.length_toList,ByteArray.size_data,len]
    intro j hj hk
    rw [Dense.prefixWords_length] at hj
    change j < 2236 at hj
    rw [← List.getD_eq_getElem _ 0 hk,alignedWord _ (by omega),tape,extract_slots _ (read_size p) _ (by rw [fields_length]; exact hj)]
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
    exact read_word c p L s hp hs hz hj
  constructor
  · change Dense.virtualOf p v = _
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [Dense.virtualOf,he,VTw.wordsBytes_packBytes,VTw.eB]
    have hpad : VTw.pad8 (tape p).data.toList.length -
        (tape p).data.toList.length = 0 := by
      rw [Array.length_toList,ByteArray.size_data,len]; decide
    simp only [hpad,List.replicate_zero,List.append_nil,bArr,List.toList_toArray,virtual14,
      ByteArray.data_append,Array.toList_append,ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop,Dense.logicalFrontB]
    rw [List.take_of_length_le (by simp)]
  · intro z hr hn
    rw [Plan.code,semXIR_seq]
    let t := semXIR I (recoverList fields.zipIdx) s
    have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
    have fit : crossAddr < t.M.size := by unfold t; rw [size_sem]; unfold crossAddr; omega
    refine ((patchAt_sem 709 (by decide) I t ht fit).2 z hr (by unfold crossAddr; omega)).trans ?_
    apply recoverList_other I fields.zipIdx s hs (plan14.fits _ hz) z hr
    intro e he
    rw [List.mem_zipIdx_iff_getElem?] at he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rw [fields_length] at hi
    omega

end Packed674.Columns14.Extractor

namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold Extractor
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

attribute [local irreducible] plan14 copies replayTab semXIR

theorem stage_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (cs : Fin 3 → Array (FE2 × FE2))
    (history : ∀ k, Captured L (virtual14 π) (startAt k) (cs k)) :
    let t := semXIR (crTape c π L) stage s
    X.Inv t.M ∧ (∀ k, Challenges k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I plan14.code s
  let v := semXIR I (Machine.Chain.guardedScan replayTab) u
  have hu : X.Inv u.M := inv_sem I resources.1 hs
  have hv : X.Inv v.M := inv_sem I (Machine.Chain.guarded_safe _ replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨eq,fu⟩ := recover_sem c π L s len hs (le_trans (by decide) hz)
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  obtain ⟨ans,fv⟩ := guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = virtual14 π at eq
  rw [eq] at ans
  obtain ⟨put,fr,_⟩ := cpsIR_sem I _ _ copies v hv zv copies_static.2.1 copies_static.2.2
  have inv := inv_sem I stage_static.1.wf hs
  dsimp only
  rw [stage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,fun k => copied_level ans (history k) put,fun z hr hc hd ho =>
    (fr z hr (outside_copy ho)).trans ((fv z hr hc).trans (fu z hr hd))⟩

end Packed674.Columns14.Transcript

end

/-! ## Prefix -/

section
namespace Packed674.Columns14.Extractor
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.CompactB Machine.Chain
set_option autoImplicit false

/-- Build the same prefix as the extractor in one forward pass. -/
def replayPrefix (pi : Proof) : ByteArray :=
  fields.foldl (fun acc slot => acc ++ plan14.read pi slot) ByteArray.empty

private theorem append_slots (pi : Proof) (xs : List Slot) (acc : ByteArray) :
    xs.foldl (fun a slot => a ++ plan14.read pi slot) acc =
    acc ++ concatBytes (xs.map (plan14.read pi)) := by
  induction xs generalizing acc with
  | nil => simp [concatBytes]
  | cons h t ih =>
    rw [List.foldl_cons,ih,ByteArray.append_assoc]
    rfl

theorem prefix_eq (pi : Proof) : replayPrefix pi = tape pi := by
  rw [replayPrefix,append_slots,ByteArray.empty_append,tape]

end Packed674.Columns14.Extractor

namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.CompactB Machine.Chain Extractor
set_option autoImplicit false

theorem target_eq {pi logical front : Proof} (same : replayPrefix pi = virtualPrefix logical front) :
    target (virtual14 pi) = target (virtual logical front) := by
  rw [prefix_eq] at same
  funext p d
  have bound : (span p).1 + (span p).2 ≤ (tape pi).size := by
    rw [tape_size]
    exact (span_valid p).2.2
  unfold target
  split
  · rfl
  · rw [piece,piece,virtual14,virtual,← same,
    ByteArray.extract_append_left_exact _ _ _ _ bound,
    ByteArray.extract_append_left_exact _ _ _ _ bound]

end Packed674.Columns14.Transcript

end

/-! ## Route -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans
  draws four bridge delta Buffered read_one read_many restCount payload on_disk)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- Specialize the packed chain replay lemmas to the 325-query schedule.
variable {L : Log} {v : Proof} {p : Nat} {s t u : Digest} {xs ys : List Span}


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

end Packed674.Columns14.Transcript

end
