-- Pure-Leaf_16 (`P17L`, version `0x04`) extractor front:
-- tag-0 228-bit `idxIR4T` + `chainLeaf` (784 targets) + `readsIRLeaf` (2 levels: ht = [21, 19],
-- lv = [2, 2], occ = [64, 128]) + `fillIRLeaf` (1,096 word copies), bipartite `.tag228` history
-- (`front_hist_leaf_bip`), machine semantics (`front_sem_leaf`, `fill_sem_leaf`), and `FrontSegLeaf`.
import Lvm6LeafAsm
import BipartiteBridge
import Lvm6XInd18
import Lvm6XFrontIn
import Lvm6XFillG
import Lvm6LenP18

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm6.Leaf.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Bip Lvm6 Lvm6.X Lvm6.Whir Lvm6.Leaf Lvm6.Leaf.Dep
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.BipBridge (notStateHit_of_notFullBad trunBip_ret trunBip_fail trunBip_read trunBip_sample
  trunBip_commit_tag228 trunBip_query openAllBip_rest capEntP17)

/-! ## 1. Pure-Leaf_16 extractor front constants and chain -/

/-- Exact raw proof size of Pure-Leaf_16 (`140,624` bytes). -/
def pzLeaf : ℕ := 140624

/-- Tape word of the log count on a Pure-Leaf_16 proof (`posL 140624 = 17,583`). -/
def pLLeaf : ℕ := 17583

/-- Log index base (`2^31`, matching `bX6`). -/
def bXLeaf : ℕ := 2147483648

theorem pzLeaf_eq : pzLeaf = piLenOfL P17L := piLen_P17L.symm
theorem pLLeaf_eq : pLLeaf = posL pzLeaf := rfl

/-- Level `i`'s tree height (`21, 19`). -/
def htL : ℕ → ℕ
  | 0 => 21
  | _ => 19

/-- Level `i`'s cap level (`2, 2`). -/
def lvL : ℕ → ℕ
  | _ => 2

/-- Level `i`'s occupied words (`64, 128`). -/
def occL : ℕ → ℕ
  | 0 => 64
  | _ => 128

/-- Level `i`'s zero-prefix words (`0, 0`). -/
def zpL : ℕ → ℕ
  | _ => 0

/-- Level `i`'s cap tape word (`5 + off / 8`: `108, 6403`). -/
def capWLeaf : ℕ → ℕ
  | 0 => 108
  | _ => 6403

/-- Level `i`'s committed row base (`2^27`, `2^28`). -/
def wBL : ℕ → ℕ
  | 0 => 134217728
  | _ => 268435456

/-- Level `i`'s opening count (`38, 24`). -/
def tPLeaf : ℕ → ℕ
  | 0 => 38
  | 1 => 24
  | _ => 0

/-- The chain's messages at Pure-Leaf_16: seed (`HDR`), then `sched6L P17L`'s draws. -/
def msgsLeaf : List (ℕ × ℕ) := seedMsg6 P17L :: msgsAux P17L.levs (sched6L P17L) (hdrLen P17L) 0

/-- The message of chain position `p ≥ 1`. -/
def msgLeaf (p : ℕ) : ℕ × ℕ := msgsLeaf.getD (p - 1) (0, 0)

/-- The scan's targets (`q₀` and one per message: `784`). -/
def nChLeaf : ℕ := msgsLeaf.length + 1

/-- Query of chain position `p` at Pure-Leaf_16. -/
def fsQLeaf (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msgLeaf p).1 ((msgLeaf p).1 + (msgLeaf p).2)

/-- Message well-formedness for `pzLeaf`. -/
def msgOkLeaf (m : ℕ × ℕ) : Bool :=
  m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzLeaf && 32 + m.2 ≤ queryCap

/-- One table entry of `chainLeaf`. -/
def tabEntLeaf (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgLeaf p).2), toWord (5 + (msgLeaf p).1 / 8), 0, 0]

/-- The scan table (`nChLeaf + 1` entries). -/
def tabLeaf : List Word := (List.range (nChLeaf + 1)).flatMap tabEntLeaf

/-- The Fiat-Shamir chain scan program for Pure-Leaf_16. -/
def chainLeaf : XIR := chainIR pLLeaf nChLeaf tabLeaf sd6

/-- Static facts of `msgsLeaf` and `nChLeaf`. -/
theorem chainOKLeaf : msgsLeaf.all msgOkLeaf = true ∧ nChLeaf = 784 ∧ pzLeaf < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsLeaf msgOkLeaf; decide +kernel
  · unfold nChLeaf msgsLeaf; decide +kernel

theorem tabEntLeaf_length (p : ℕ) : (tabEntLeaf p).length = 4 := by
  unfold tabEntLeaf; split <;> rfl

theorem tabLeaf_length : tabLeaf.length = 4 * (nChLeaf + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap tabEntLeaf).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [tabEntLeaf_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tabLeaf_getD {p k : ℕ} (hp : p ≤ nChLeaf) (hk : k < 4) :
    tabLeaf.getD (4 * p + k) 0 = (tabEntLeaf p).getD k 0 :=
  getD_flatMap4 tabEntLeaf tabEntLeaf_length _ p k (by omega) hk

theorem msgLeaf_ok {p : ℕ} (hp0 : 0 < p) (hpN : p < nChLeaf) :
    (msgLeaf p).1 % 8 = 0 ∧ (msgLeaf p).2 % 8 = 0 ∧ (msgLeaf p).1 + (msgLeaf p).2 ≤ pzLeaf ∧
      32 + (msgLeaf p).2 ≤ queryCap := by
  have hl : p - 1 < msgsLeaf.length := by simp only [nChLeaf] at hpN; omega
  have h := List.all_eq_true.mp chainOKLeaf.1 _ (List.getElem_mem hl)
  rw [msgLeaf, List.getD_eq_getElem _ _ hl]
  simp only [msgOkLeaf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgLeaf_cap (p : ℕ) : 32 + (msgLeaf p).2 ≤ queryCap := by
  rw [msgLeaf]
  by_cases h : p - 1 < msgsLeaf.length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp chainOKLeaf.1 _ (List.getElem_mem h)
    simp only [msgOkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQLeaf_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQLeaf π p d).data.toList =
      d.toList ++ (π.extract (msgLeaf p).1 ((msgLeaf p).1 + (msgLeaf p).2)).data.toList := by
  rw [fsQLeaf, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQLeaf (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQLeaf π p d) = some d := by
  have hc := msgLeaf_cap p
  have hd := fsQLeaf_data (π := π) p hp0 d
  have hz : (fsQLeaf π p d).size = 32 + (π.extract (msgLeaf p).1 ((msgLeaf p).1 + (msgLeaf p).2)).size := by
    rw [fsQLeaf, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgLeaf p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by rw [ByteArray.size_extract]; omega
  generalize fsQLeaf π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

theorem tabWLeaf (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzLeaf) :
    TabW (extractorInput c π L).toArray (fsQLeaf π) nChLeaf tabLeaf := by
  have hpz := chainOKLeaf.2.2
  refine ⟨tabLeaf_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tabLeaf_getD hpN (by norm_num), tabEntLeaf, if_neg (by omega)]
    show (toWord (5 + (msgLeaf p).1 / 8)).toNat < 2 ^ 62
    have : (msgLeaf p).1 ≤ pzLeaf := by
      by_cases hp : p < nChLeaf
      · have := (msgLeaf_ok hp0 hp).2.2.1; omega
      · rw [msgLeaf, List.getD_eq_default _ _ (by simp only [nChLeaf] at hp hpN; omega)]; exact Nat.zero_le _
    generalize msgLeaf p = m at this
    rw [toNat_toWord (by omega)]; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msgLeaf_ok hp0 hpN'
    have e0 := tabLeaf_getD hpN (k := 0) (by norm_num)
    have e1 := tabLeaf_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEntLeaf, if_neg (by omega)]
    have hz : (fsQLeaf π p d).size = 32 + (msgLeaf p).2 := by
      rw [fsQLeaf, if_neg (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQLeaf_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD
      ((toWord (5 + (msgLeaf p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · generalize msgLeaf p = m at ho hl hol hj ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [toNat_toWord (by omega), getD_toArray,
        show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
        tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0,
        extract_words π (by omega) (by omega)]

theorem chainLeaf_sem (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (∀ p < nChLeaf, ∀ d, fmAns (fsQLeaf π) zeroDL L p = some d →
      ∀ m < 4, rd (semXIR (extractorInput c π L).toArray chainLeaf s).M (ansB + 4 * p + m) =
        (packBytes d.toList).getD m 0) ∧
    Inv (semXIR (extractorInput c π L).toArray chainLeaf s).M ∧
    ∀ x, regs ≤ x → (x < chB ∨ chEnd ≤ x) →
      rd (semXIR (extractorInput c π L).toArray chainLeaf s).M x = rd s.M x := by
  have hn := chainOKLeaf.2.1
  have hT : ∀ p d, 0 < p → stateIn (fsQLeaf π p d) = some d := fun p d hp0 => stateIn_fsQLeaf π hp0 d
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := pLLeaf) c π L (hs_posL hs) hq ht (N := nChLeaf)
    (by omega) (tabWLeaf c π L hs) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [fsQLeaf, ite_eq_left rfl]; rfl) s hM hsz
  refine ⟨fun p hpN a ha m hm => ?_, inv_sem _ (wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))) hM,
    hheap⟩
  have hsc := scanC_answers (N := nChLeaf) (st₀ := zeroDL) hT nh hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChLeaf) (st₀ := zeroDL) (L := L) (T := fsQLeaf π) hT nh).1
  have hpl : p < (scanC (fsQLeaf π) nChLeaf zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQLeaf π) nChLeaf zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chainLeaf, hans p hpl m hm, hg]

/-! ## 2. Tag-0 228-bit Merkle readers and front program -/

/-- Tag-0 228-bit level-`i` Merkle column reader for Pure-Leaf_16. -/
def readLeafIRT (i : ℕ) : XIR :=
  projectedReadIRT bXLeaf pLLeaf (capWLeaf i) (wBL i) (2 ^ htL i) (htL i - lvL i) 0 (occL i)

/-- Tag-0 228-bit level-`i` rows of Pure-Leaf_16. -/
def rowsLeafT (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List K :=
  projectedRowT (htL i) (lvL i) 0 (occL i) L cap p

/-- Both Merkle column inversions of Pure-Leaf_16 (`ht = [21, 19]`, `occ = [64, 128]`). -/
def readsIRLeaf : XIR := .seq (readLeafIRT 0) (readLeafIRT 1)

/-- Full front of Pure-Leaf_16: tagged log index, chain scan, both Merkle inversions. -/
def frontIRLeaf : XIR := .seq (idxIR4T bXLeaf pLLeaf) (.seq chainLeaf readsIRLeaf)

theorem wf_readLeafIRT (i : ℕ) : WF (readLeafIRT i) := wf_projectedReadIRT ..
theorem noLoopT_readLeafIRT (i : ℕ) : NoLoopT (readLeafIRT i) := noLoop_projectedReadIRT ..
theorem outs_readLeafIRT (i t : ℕ) : outs (readLeafIRT i) t = 0 := outs_projectedReadIRT ..
theorem hasOut_readLeafIRT (i : ℕ) : hasOut (readLeafIRT i) = false := hasOut_projectedReadIRT ..

theorem wf_readsIRLeaf : WF readsIRLeaf := ⟨wf_readLeafIRT 0, wf_readLeafIRT 1⟩
theorem noLoopT_readsIRLeaf : NoLoopT readsIRLeaf := ⟨noLoopT_readLeafIRT 0, noLoopT_readLeafIRT 1⟩
theorem outs_readsIRLeaf (t : ℕ) : outs readsIRLeaf t = 0 := by simp [readsIRLeaf, outs, outs_readLeafIRT]
theorem hasOut_readsIRLeaf : hasOut readsIRLeaf = false := by simp [readsIRLeaf, hasOut, hasOut_readLeafIRT]

theorem wf_chainLeaf : WF chainLeaf :=
  wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_frontIRLeaf : WF frontIRLeaf := ⟨wf_idxIR4T .., wf_chainLeaf, wf_readsIRLeaf⟩

theorem hasOut_frontIRLeaf : hasOut frontIRLeaf = false := by
  simp only [frontIRLeaf, hasOut, hasOut_idxIR4T, chainLeaf, chainIR, hasOut_storesIR, hasOut_readsIRLeaf]
  decide

theorem outs_frontIRLeaf (t : ℕ) : outs frontIRLeaf t = 0 := by
  simp only [frontIRLeaf, outs, outs_idxIR4T, chainLeaf, outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]),
    outs_readsIRLeaf]

theorem sizeIR_readsIRLeaf_le : sizeIR readsIRLeaf ≤ 18000 := by
  simp only [readsIRLeaf, readLeafIRT, sizeIR, size_projectedReadIRT, htL, lvL]
  decide +kernel

theorem sizeIR_idxIRLeaf : sizeIR (idxIR4T bXLeaf pLLeaf) ≤ 1000 := by
  rw [sizeIR_idxIR4T_val]; decide +kernel

theorem sizeIR_frontIRLeaf_le : sizeIR frontIRLeaf ≤ 52000 := by
  have hn := chainOKLeaf.2.1
  have hc : sizeIR chainLeaf ≤ 32500 := by
    rw [chainLeaf, sizeIR_chainIR, tabLeaf_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    generalize sizeIR sd6 = D at hs ⊢
    omega
  have hsz : sizeIR frontIRLeaf = sizeIR (idxIR4T bXLeaf pLLeaf) + (sizeIR chainLeaf + sizeIR readsIRLeaf + 1) + 1 := by
    unfold frontIRLeaf; simp only [sizeIR]
  have hi := sizeIR_idxIRLeaf
  have hr := sizeIR_readsIRLeaf_le
  generalize sizeIR (idxIR4T bXLeaf pLLeaf) = I at hi hsz
  generalize sizeIR chainLeaf = C at hc hsz
  generalize sizeIR readsIRLeaf = R at hr hsz
  omega

theorem cost_readsIRLeaf_le (t : ℕ) : cost readsIRLeaf t ≤ 750000000000 := by
  have h0 := cost_projectedReadIRT bXLeaf pLLeaf (capWLeaf 0) (wBL 0) (2 ^ 21) 19 0 64 t
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := cost_projectedReadIRT bXLeaf pLLeaf (capWLeaf 1) (wBL 1) (2 ^ 19) 17 0 128 t
    (by norm_num) (by norm_num) (by norm_num)
  have e0 : readLeafIRT 0 = projectedReadIRT bXLeaf pLLeaf (capWLeaf 0) (wBL 0) (2 ^ 21) 19 0 64 := rfl
  have e1 : readLeafIRT 1 = projectedReadIRT bXLeaf pLLeaf (capWLeaf 1) (wBL 1) (2 ^ 19) 17 0 128 := rfl
  change cost (readLeafIRT 0) t + cost (readLeafIRT 1) t + 1 ≤ 750000000000
  rw [e0, e1, h0, h1]
  decide +kernel

theorem cost_chainLeaf (t : ℕ) :
    cost chainLeaf t = 34 + 36 * (nChLeaf + 1) + cost sd6 t + t / 5 * 24 + t * 168 := by
  rw [chainLeaf, cost_chainIR, tabLeaf_length]; ring

theorem cost_frontIRLeaf_le (t : ℕ) : cost frontIRLeaf t ≤ 800000000000 + 8000 * t := by
  have hc := cost_chainLeaf t
  rw [cost_sd6, chainOKLeaf.2.1] at hc
  have h1 := cost_idxIR4T bXLeaf pLLeaf t
  have h2 := cost_readsIRLeaf_le t
  have e : cost frontIRLeaf t = cost (idxIR4T bXLeaf pLLeaf) t + (cost chainLeaf t + cost readsIRLeaf t + 1) + 1 := rfl
  rw [e, hc]
  omega

theorem safe_frontIRLeaf (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length frontIRLeaf := by
  refine .seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIRLeaf))
  · exact safe_idxIR4T _ _ (by simp only [pLLeaf]; norm_num) (tape_count_le4 c π L (hs_posL hs) ht)
  · exact safe_chainIR c π L (hs_posL hs) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
      (nw_sd6 _ (by decide) (by decide) (by decide))

/-! ## 3. Fill block (`fillIRLeaf`: 24 challenge scalars + 6 high scalars + 518 final scalars) -/

/-- Opening's first event index in the Pure-Leaf_16 history (`4840 - 681 = 4159`). -/
def NDLeaf : ℕ := 4159

/-- Level `i`'s fold rounds (`6, 6`). -/
def rndL : ℕ → ℕ
  | _ => 6

/-- Level `i`'s start event inside the opening log (`0, 78`). -/
def baseL : ℕ → ℕ
  | 0 => 0
  | _ => 78

/-- Front cells for Pure-Leaf_16 (in `[2^25, 2^26)`, disjoint from `colB6` and `wBL`). -/
def FDepLeaf : FrontA :=
  ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-- Event sources of `sched6L P17L`. -/
def srcsLeaf : List Src :=
  srcsOp (V.capOfL P17L.levs) (V.occL P17L.levs) tPLeaf [] (V.widths (sched6L P17L)) (hdrLen P17L) 1
    (opsOf P17L.levs (sched6L P17L))

/-- Segment 1 of `reqsLeaf`: 2 levels' challenge pairs. -/
def reqsLeaf1 : List (ℕ × ℕ) :=
  (List.range 2).flatMap fun i ↦ (List.range 6).flatMap fun k ↦
    [(NDLeaf + baseL i + 7 * k + 5, FDepLeaf.ch i k), (NDLeaf + baseL i + 7 * k + 6, FDepLeaf.ch i k + 2)]

/-- Segment 2 of `reqsLeaf`: level 0 high parts. -/
def reqsLeaf2 : List (ℕ × ℕ) :=
  (List.range 6).map fun k ↦ (NDLeaf + 42 + k, FDepLeaf.hi 0 + 2 * k)

/-- Segment 3 of `reqsLeaf`: 518 final scalars. -/
def reqsLeaf3 : List (ℕ × ℕ) :=
  (List.range 518).map fun k ↦ (NDLeaf + 78 + 42 + k, FDepLeaf.s + 2 * k)

/-- Opening requests `(event index, heap cell)` for Pure-Leaf_16. -/
def reqsLeaf : List (ℕ × ℕ) := reqsLeaf1 ++ reqsLeaf2 ++ reqsLeaf3

/-- Word copies of the fill block (`1,096` words). -/
def fillTabLeaf : List (Bool × ℕ × ℕ) := reqsLeaf.flatMap fun r ↦ cpOf (srcsLeaf.getD r.1 default) r.2

/-- The fill block program (`cpsIR fillTabLeaf`). -/
def fillIRLeaf : XIR := cpsIR fillTabLeaf

/-- Request source check for `pzLeaf` and `nChLeaf`. -/
def reqOKLeaf (r : ℕ × ℕ) : Bool := srcOKAt pzLeaf nChLeaf (srcsLeaf.getD r.1 default)

/-- Exact opening-slice sources (`srcsLeaf.drop 4159`, length `681`). -/
def fillSourcesLeaf : List Src := [
  .rd 50656 16, .rd 50672 16, .rd 50688 16, .rd 50704 16, .rd 50720 8, .smp 721,
  .smp 722, .rd 50728 16, .rd 50744 16, .rd 50760 16, .rd 50776 16, .rd 50792 8,
  .smp 723, .smp 724, .rd 50800 16, .rd 50816 16, .rd 50832 16, .rd 50848 16,
  .rd 50864 8, .smp 725, .smp 726, .rd 50872 16, .rd 50888 16, .rd 50904 16,
  .rd 50920 16, .rd 50936 8, .smp 727, .smp 728, .rd 50944 16, .rd 50960 16,
  .rd 50976 16, .rd 50992 16, .rd 51008 8, .smp 729, .smp 730, .rd 51016 16,
  .rd 51032 16, .rd 51048 16, .rd 51064 16, .rd 51080 8, .smp 731, .smp 732,
  .rd 51088 16, .rd 51104 16, .rd 51120 16, .rd 51136 16, .rd 51152 16, .rd 51168 16,
  .smp 733, .cap, .smp 734, .rd 51312 8, .smp 735, .smp 736,
  .smp 737, .smp 738, .smp 739, .smp 740, .smp 741, .smp 742,
  .smp 743, .smp 744, .smp 745, .smp 746, .smp 747, .smp 748,
  .smp 749, .rd 51320 16, .rd 51336 8, .smp 750, .smp 751, .smp 752,
  .smp 753, .smp 754, .smp 755, .smp 756, .smp 757, .opn,
  .rd 93904 16, .rd 93920 16, .rd 93936 16, .rd 93952 16, .rd 93968 8, .smp 758,
  .smp 759, .rd 93976 16, .rd 93992 16, .rd 94008 16, .rd 94024 16, .rd 94040 8,
  .smp 760, .smp 761, .rd 94048 16, .rd 94064 16, .rd 94080 16, .rd 94096 16,
  .rd 94112 8, .smp 762, .smp 763, .rd 94120 16, .rd 94136 16, .rd 94152 16,
  .rd 94168 16, .rd 94184 8, .smp 764, .smp 765, .rd 94192 16, .rd 94208 16,
  .rd 94224 16, .rd 94240 16, .rd 94256 8, .smp 766, .smp 767, .rd 94264 16,
  .rd 94280 16, .rd 94296 16, .rd 94312 16, .rd 94328 8, .smp 768, .smp 769
] ++ ((List.range 518).map fun k ↦ .rd (94336 + 16 * k) 16) ++ [
  .smp 770, .rd 102624 8, .smp 771, .smp 772, .smp 773, .smp 774, .opn,
  .rd 140264 16, .rd 140280 16, .rd 140296 8, .smp 775,
  .rd 140304 16, .rd 140320 16, .rd 140336 8, .smp 776,
  .rd 140344 16, .rd 140360 16, .rd 140376 8, .smp 777,
  .rd 140384 16, .rd 140400 16, .rd 140416 8, .smp 778,
  .rd 140424 16, .rd 140440 16, .rd 140456 8, .smp 779,
  .rd 140464 16, .rd 140480 16, .rd 140496 8, .smp 780,
  .rd 140504 16, .rd 140520 16, .rd 140536 8, .smp 781,
  .rd 140544 16, .rd 140560 16, .rd 140576 8, .smp 782,
  .rd 140584 16, .rd 140600 16, .rd 140616 8, .smp 783
]

theorem fillSourcesLeaf_eq : srcsLeaf.drop 4159 = fillSourcesLeaf := by
  unfold srcsLeaf fillSourcesLeaf
  decide +kernel

theorem reqsLeaf_ge : reqsLeaf.all (fun r => decide (4159 ≤ r.1)) = true := by decide +kernel

theorem NDLeaf_eq : NDLeaf = (opsOf P17L.levs (sched6L P17L)).length - opsLeafOpen.length := by
  decide +kernel

private theorem reqsLeaf_mono :
    idxMono 4159 reqsLeaf1 = true ∧ idxMono 4159 reqsLeaf2 = true ∧ idxMono 4159 reqsLeaf3 = true := by
  decide +kernel

private theorem checkResolvedLeaf :
    checkResolved pzLeaf 784 1096 (resolve3 fillSourcesLeaf 4159 reqsLeaf1 reqsLeaf2 reqsLeaf3) = true := by
  decide +kernel

theorem fillTabLeaf_facts : fillTabLeaf.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabLeaf.map fun e ↦ e.2.2) = true ∧ reqsLeaf.all reqOKLeaf = true ∧
    fillTabLeaf.length = 1096 ∧ 0 < opsLeafOpen.length ∧
    opsLeafOpen.length ≤ (opsOf P17L.levs (sched6L P17L)).length := by
  obtain ⟨hm1, hm2, hm3⟩ := reqsLeaf_mono
  obtain ⟨h1, h2, h3, h4⟩ := checkResolved_spec fillSourcesLeaf_eq hm1 hm2 hm3 checkResolvedLeaf
  have hND := NDLeaf_eq
  have hNDv : NDLeaf = 4159 := rfl
  have hopsPos : 0 < opsLeafOpen.length := by decide +kernel
  have hreq : reqsLeaf.all reqOKLeaf = true := by
    change reqsLeaf.all (fun r => srcOKAt pzLeaf nChLeaf (srcsLeaf.getD r.1 default)) = true
    rw [chainOKLeaf.2.1]; exact h3
  exact ⟨h1, h2, hreq, h4, hopsPos, by omega⟩

theorem fill_ok_leaf : fillTabLeaf.all (cpOK 33554432 67108864) = true ∧
    (fillTabLeaf.map fun e ↦ e.2.2).Nodup ∧ reqsLeaf.all reqOKLeaf = true ∧
    srcsLeaf.length = (opsOf P17L.levs (sched6L P17L)).length ∧
    0 < opsLeafOpen.length ∧ opsLeafOpen.length ≤ (opsOf P17L.levs (sched6L P17L)).length ∧
    fillTabLeaf.length = 1096 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTabLeaf_facts
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRLeaf : WF fillIRLeaf := by unfold fillIRLeaf; generalize fillTabLeaf = t; exact wf_cpsIR t
theorem noLoopT_fillIRLeaf : NoLoopT fillIRLeaf := by unfold fillIRLeaf; generalize fillTabLeaf = t; exact noLoopT_cpsIR t
theorem outs_fillIRLeaf (t : ℕ) : outs fillIRLeaf t = 0 := by unfold fillIRLeaf; exact outs_cpsIR t fillTabLeaf
theorem hasOut_fillIRLeaf : hasOut fillIRLeaf = false := by unfold fillIRLeaf; exact hasOut_cpsIR fillTabLeaf

theorem cost_fillIRLeaf (t : ℕ) : cost fillIRLeaf t ≤ 23020 := by
  have h := cost_cpsIR t fillTabLeaf
  rw [fill_ok_leaf.2.2.2.2.2.2] at h
  exact h

theorem sizeIR_fillIRLeaf : sizeIR fillIRLeaf ≤ 23020 := by
  have h := sizeIR_cpsIR fillTabLeaf
  rw [fill_ok_leaf.2.2.2.2.2.2] at h
  exact h

theorem partOk_fillIRLeaf : PartOk fillIRLeaf 23020 :=
  ⟨wf_fillIRLeaf, noLoopT_fillIRLeaf, outs_fillIRLeaf, cost_fillIRLeaf⟩

theorem notin_dstsLeaf {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) :
    y ∉ fillTabLeaf.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp fill_ok_leaf.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

/-! ## 4. Bipartite `.tag228` replay history for `schemeLeaf` -/

/-- Static walk facts of `sched6L P17L`. -/
theorem frontDLeaf :
    msgsLeaf.drop 1 = msgsOp (V.capOfL P17L.levs) (V.occL P17L.levs) tPLeaf [] (V.widths (sched6L P17L))
      (hdrLen P17L) 0 (opsOf P17L.levs (sched6L P17L)) ∧
    contigOp (V.capOfL P17L.levs) [] (V.widths (sched6L P17L)) 0 (opsOf P17L.levs (sched6L P17L)) = true ∧
    capsOp (V.capOfL P17L.levs) (V.occL P17L.levs) tPLeaf [] (V.widths (sched6L P17L)) (hdrLen P17L)
      (opsOf P17L.levs (sched6L P17L)) = (List.range 2).map (fun i => (htL i, zpL i + occL i, 8 * (capWLeaf i - 5))) ∧
    (List.range 2).all (fun i => V.capOfL P17L.levs (htL i) (zpL i + occL i) == lvL i &&
      V.occL P17L.levs (htL i) (zpL i + occL i) == occL i && 5 ≤ capWLeaf i) = true := by
  unfold msgsLeaf
  decide +kernel

theorem levDLeaf {i : ℕ} (hi : i < 2) :
    V.capOfL P17L.levs (htL i) (zpL i + occL i) = lvL i ∧
    V.occL P17L.levs (htL i) (zpL i + occL i) = occL i ∧ 5 ≤ capWLeaf i := by
  have h := List.all_eq_true.mp frontDLeaf.2.2.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Level `i`'s cap as `π` carries it for Pure-Leaf_16. -/
def capLeaf (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWLeaf i - 5)) (lvL i)

/-- Replay invariant against `msgsLeaf`. -/
structure RSLeaf (π : Proof) (L : Log) (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  body : body = π.data.toList.drop o
  buf : buf = (π.data.toList.drop (o - b)).take b
  bo : b ≤ o
  fm : fmAns (fsQLeaf π) zeroDL L p = some st
  len : (samples h).length + 1 = p
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQLeaf π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

theorem RSLeaf.absorb {π : Proof} {L : Log} {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RSLeaf π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RSLeaf π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgs_consLeaf {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : msgsLeaf.drop p = m :: M) :
    msgLeaf (p + 1) = m ∧ msgsLeaf.drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgLeaf, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0]; rfl
  · rw [← List.drop_drop, hm]; rfl

theorem fsQLeaf_msg (π : Proof) {p u n : ℕ} (hm : msgLeaf (p + 1) = (u, n)) (a : Digest) :
    fsQLeaf π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQLeaf, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- Event source relation for Pure-Leaf_16. -/
def EvSrcLeaf (S : Scheme) (π : Proof) (L : Log) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQLeaf π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False

/-- Chain-history predicate for Pure-Leaf_16. -/
def ChainHistLeaf (π : Proof) (L : Log) (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQLeaf π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nChLeaf

theorem trunBip_frontLeaf (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof)
    (L : Log) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RSLeaf π L P o b st buf body h → P ≤ msgsLeaf.length →
    msgsLeaf.drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunBip S .tag228 L p st buf caps body h = some (true, h') →
    ChainHistLeaf π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntP17 S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrcLeaf S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF; subst hos
    have hH := trunBip_ret S .tag228 L hT; subst hH
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nChLeaf]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trunBip_fail S .tag228 L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trunBip_read S .tag228 L hT
      have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
      rw [h0] at hT'
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) = ws.tail.getD j 8 := by
        intro j; rw [Len.getD_tail, ← hw (j + 1), Lvm.FS.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
      have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) (samples_read _ _)
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
        (by rw [hm]; rfl) (by rw [← hct]; rfl) hT'
      refine ⟨e1, ?_, Ev.read (S.decE (body.take (ws.getD 0 8))) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ?_ e4⟩
      · rw [e2, commits_snoc]; simp [commits, capsOp]
      · show _ = _; rw [hR.body]
  | sample k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .smp := by simpa using h1
      subst ho
      obtain ⟨e, he, hT'⟩ := trunBip_sample S .tag228 L hT
      obtain ⟨hm1, hm2⟩ := msgs_consLeaf hm
      have hfm : fmAns (fsQLeaf π) zeroDL L (P + 1) = some e.2 := by
        show (fmAns (fsQLeaf π) zeroDL L P).bind _ = some e.2
        rw [hR.fm, Option.bind_some, fsQLeaf_msg π hm1, ← hR.buf]
        have he' : L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) = some e := he
        rw [he', Option.map_some]
      have hP' : P + 1 ≤ msgsLeaf.length := by
        by_contra hlt; have : msgsLeaf.drop P = [] := List.drop_eq_nil_of_le (by omega); rw [this] at hm; cases hm
      have hR' : RSLeaf π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
        refine ⟨hR.body, by simp, Nat.zero_le _, hfm, by rw [samples_sample, List.length_append]; simp [hR.len],
          fun j hj => ?_⟩
        have hj' : j < (samples h ++ [S.chal e.2]).length := by rwa [← samples_sample]
        have hget : (samples (h ++ [Ev.sample (S.chal e.2)]))[j] = (samples h ++ [S.chal e.2])[j] := by
          simp only [samples_sample]
        rw [hget]
        by_cases hlt : j < (samples h).length
        · rw [List.getElem_append_left hlt]; exact hR.hist j hlt
        · have hje : j = (samples h).length := by simp at hj'; omega
          subst hje
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact ⟨e.2, by rw [show (samples h).length + 2 = P + 1 by have := hR.len; omega]; exact hfm, hc e.2⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.sample (S.chal e.2)]) + j) = ws.getD j 8 := fun j => by
        rw [Lvm.FS.nReads_sample]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR' hP' hm2 hct hT'
      refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ⟨e.2, hfm, hc e.2⟩ e4⟩
      rw [e2, commits_snoc]; simp [commits, capsOp]
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      have hT' := trunBip_commit_tag228 S L hT
      have hR' := hR.absorb (S.capBytes ht w) (h ++ [.commit ht w (wordOfP17 S L (S.capI ht w body))]) (samples_commit _ _ _ _)
      have hw' : ∀ j, S.rw (nReads (h ++ [.commit ht w (wordOfP17 S L (S.capI ht w body))]) + j) = ws.getD j 8 := fun j => by
        rw [Lvm.FS.nReads_commit]; exact hw j
      have hsh : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
        rw [List.map_append]; rfl
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ (caps ++ [S.capI ht w body]) _ _ h' h2 hQ hw' hR' hP
        (by rw [hm, hsh]; rfl) (by rw [← hct, hsh]; rfl) hT'
      rw [hsh] at e4
      refine ⟨e1, ?_, .commit ht w (wordOfP17 S L (S.capI ht w body)) :: evs,
        by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc, hsh, hR.body]; simp [commits, capsOp, capEntP17, Scheme.capBytes]
  | query i ps k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .opn i := by simpa using h1
      subst ho
      obtain ⟨hq1, hq2⟩ := hQ
      simp only [contigOp, Bool.and_eq_true, beq_iff_eq] at hct
      obtain ⟨hb, hct⟩ := hct
      subst hb
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trunBip_query S .tag228 L hT
      have hrest := openAllBip_rest S .tag228 L i ci ps body rest rows ho
      have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by
        rw [List.getElem?_map, hci]; rfl
      have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
        rw [opnB, hm', hq1]; rfl
      have hbuf : buf = [] := by rw [hR.buf]; simp
      have hR' : RSLeaf π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

theorem capEntLeaf_bip (vk : Digest) {L : Log} (hnd : (L.map Prod.snd).Nodup) (π : Proof) {i : ℕ} (hi : i < 2) :
    capEntP17 (schemeLeaf vk) L π (htL i, zpL i + occL i, 8 * (capWLeaf i - 5)) =
      (htL i, zpL i + occL i, fun p => List.replicate (zpL i) 0 ++ rowsLeafT i L (capLeaf π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDLeaf hi
  have hcO' : (schemeLeaf vk).capOf (htL i) (zpL i + occL i) = lvL i := hcO
  have hoc' : (schemeLeaf vk).occ (htL i) (zpL i + occL i) = occL i := hoc
  have hlt : lvL i < htL i := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  have hci : (schemeLeaf vk).capI (htL i) (zpL i + occL i) (π.data.toList.drop (8 * (capWLeaf i - 5))) =
      ⟨htL i, zpL i + occL i, lvL i, capLeaf π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntP17, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, (schemeLeaf vk).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [Lvm6.X.kOfBytes_decLE, List.take_take, Nat.min_self]
  rw [← projectedRowT_eq_wordOfP17 (schemeLeaf vk) hnd hdec hlt hoc',
    rowsLeafT, projectedRowT, projectedRowT, List.replicate_zero, List.nil_append]

theorem fmAnsLeaf_zero (π : Proof) (L : Log) :
    fmAns (fsQLeaf π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQLeaf, if_pos]

theorem fsQLeaf_one (π : Proof) (a : Digest) :
    fsQLeaf π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (hdrLen P17L)) := by
  have hm : msgLeaf 1 = (0, hdrLen P17L) := rfl
  rw [fsQLeaf, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

theorem exBip_runLeaf {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeLeaf vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (hdrLen P17L) ∧ ∃ a₁, fmAns (fsQLeaf π) zeroDL L 1 = some a₁ ∧
      trunBip (schemeLeaf vk) .tag228 L (progLeaf x) a₁ [] [] (π.data.toList.drop (hdrLen P17L)) [] =
        some (true, h) := by
  unfold ExBip at hE
  have hh : (schemeLeaf vk).hdr π = V.hdr6 (toVL P17L) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toVL P17L) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1; subst hb
    refine ⟨rfl, e₁.2, ?_, hr⟩
    show ((fmAns (fsQLeaf π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQLeaf π 1 st).map Prod.snd) = _
    rw [fmAnsLeaf_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQLeaf_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take (hdrLen P17L)))) =
        some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem qlen_whirPLeaf (cl : StackClaim6) : QLen tPLeaf (whirPLeaf cl) := by
  unfold whirPLeaf ladLeaf
  refine qlen_ladP_mid midLeaf0 _ (by rw [midLeaf0_eq]; rfl) (fun w σ ↦ ?_) _ _
  rw [finLeaf_eq]
  exact qlen_ladP_finE plLeaf 1 9 6 19 3 24 6 18 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl w σ

theorem noOpn_partsLeaf :
    noOpnB (opsOf P17L.levs P17L.commitPart) = true ∧
    noOpnB (opsOf P17L.levs P17L.treePart) = true ∧
    noOpnB (opsOf P17L.levs (ringPartL P17L)) = true := by
  decide +kernel

theorem qlen_progLeaf (x : List UInt8) : QLen tPLeaf (progLeaf x) := by
  obtain ⟨n1, n2, n3⟩ := noOpn_partsLeaf
  unfold progLeaf restLeaf
  exact QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows commitLeaf_follows (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (treePhLeaf_follows _) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (qlen_of_follows (ringPhLeaf_follows _ _) (noOpn_of _ n3)) fun cl ↦ qlen_whirPLeaf cl

theorem front_hist_leaf_bip {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hnd : (L.map Prod.snd).Nodup)
    (hE : ExBip (schemeLeaf vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistLeaf π L h ∧
      commits h = (List.range 2).map (fun i =>
        (htL i, zpL i + occL i, fun p => List.replicate (zpL i) 0 ++ rowsLeafT i L (capLeaf π i) p)) ∧
      List.Forall₂ (EvSrcLeaf (schemeLeaf vk) π L) srcsLeaf h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exBip_runLeaf hE
  have hR : RSLeaf π L 1 (hdrLen P17L) 0 a₁ [] (π.data.toList.drop (hdrLen P17L)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDLeaf
  have hw : ∀ k, (schemeLeaf vk).rw (Lvm.FS.nReads [] + k) = (V.widths (sched6L P17L)).getD k 8 := fun k => by
    rw [Lvm.FS.nReads_nil, Nat.zero_add]; rfl
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunBip_frontLeaf (schemeLeaf vk) (fun _ => rfl) π L tPLeaf
    (progLeaf x) (opsOf P17L.levs (sched6L P17L)) (V.widths (sched6L P17L))
    1 (hdrLen P17L) 0 a₁ [] [] _ [] h (progLeaf_follows x) (qlen_progLeaf x) hw hR (by simp [msgsLeaf]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeLeaf vk).capOf (schemeLeaf vk).occ tPLeaf
      (([] : List CapI).map shp) (V.widths (sched6L P17L)) (hdrLen P17L) (opsOf P17L.levs (sched6L P17L)) =
      (List.range 2).map (fun i => (htL i, zpL i + occL i, 8 * (capWLeaf i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => capEntLeaf_bip vk hnd π (List.mem_range.mp hi)

/-! ## 5. Front & fill machine semantics on `mem` heap (`≥ 2^31`) -/

/-- State after `frontIRLeaf` from an arbitrary `s₀` (so it works under `extXU4C`'s dispatch). -/
def frontStLeafAt (I : Array Word) (s₀ : St) : St := semXIR I frontIRLeaf s₀

/-- State after `frontIRLeaf ; fillIRLeaf` from `s₀`. -/
def fillStLeafAt (I : Array Word) (s₀ : St) : St := semXIR I fillIRLeaf (frontStLeafAt I s₀)

theorem readLeaf_step {c : Digest} {π : Proof} {L : Log}
    (hlabels : P17ProjInj L) (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bXLeaf + L.length + L.length ≤ s.M.size)
    {i : ℕ} (hi : i < 2) (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXLeaf + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bXLeaf pLLeaf) s).M (bXLeaf + a)) :
    (∀ p < 2 ^ htL i, ∀ t < occL i,
      rdK (semXIR (extractorInput c π L).toArray (readLeafIRT i) s₂).M (wBL i + occL i * p + t) =
        (rowsLeafT i L (capLeaf π i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBL i ∨ wBL i + occL i * 2 ^ htL i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readLeafIRT i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readLeafIRT i) s₂).M (bXLeaf + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bXLeaf pLLeaf) s).M (bXLeaf + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readLeafIRT i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readLeafIRT i) s₂).M.size = s.M.size := by
  have hnum : 8 * (capWLeaf i - 5) + 32 * 2 ^ lvL i ≤ pzLeaf ∧ capWLeaf i + 4 * 2 ^ lvL i < 2 ^ 62 ∧
      regs ≤ wBL i ∧ wBL i + occL i * 2 ^ htL i ≤ bXLeaf ∧ 2 ^ htL i < 2 ^ 62 ∧ htL i - lvL i < 64 ∧
      occL i < 2 ^ 60 ∧ lvL i ≤ htL i ∧ 5 ≤ capWLeaf i := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [capWLeaf, lvL, htL, occL, wBL, bXLeaf, pzLeaf, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hnum
  have hcl : (capLeaf π i).length = 2 ^ lvL i := capOf6_length π _ _
  have hcl' : ∀ q < 2 ^ htL i, q / 2 ^ (htL i - lvL i) < (capLeaf π i).length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' n8]; exact hq
  have hcap : ∀ e (he : e < (capLeaf π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capWLeaf i + 4 * e + m) 0 =
        (packBytes (capLeaf π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capWLeaf i - 5) (lv := lvL i) (by rw [hs]; exact n1) e he m hm
    rw [show capWLeaf i = 5 + (capWLeaf i - 5) by omega]
    exact this
  have hSX := idxIR4T_sorted (bX := bXLeaf) (pL := pLLeaf) (by simp [regs, bXLeaf]) (by simp [bXLeaf])
    (by simp [pLLeaf]) c π L (hs_posL hs) hq ht s hM hsz
  obtain ⟨w1, w2, w3⟩ := projectedReadIRT_sem4 (bX := bXLeaf) (pL := pLLeaf) (z := 0) (occ := occL i)
    (by simp [regs, bXLeaf]) (by simp [bXLeaf]) (by simp [pLLeaf]) hlabels ⟨hs_posL hs, hq, ht⟩ hSX s₂ hM₂ hX₂
    hcl' (by rw [hcl]; exact n2) n5 n6 n7 hcap n3 (by simpa using n4) (by rw [hsz₂]; omega)
  refine ⟨fun p hp t htt => ?_, fun y hy hy' => w2 y hy (by simpa using hy'),
    fun a ha => (w2 _ (by simp only [regs, bXLeaf] at *; omega) (Or.inr (by rw [Nat.zero_add]; omega))).trans (hX₂ a ha),
    w3, (size_sem ..).trans hsz₂⟩
  unfold readLeafIRT rowsLeafT rdK
  have h1 := w1 p hp t (by omega)
  rw [Nat.zero_add] at h1
  exact (congrArg wK h1).trans (projectedRowT_word L (capLeaf π i) hp (by omega))

theorem front_sem_leaf {c : Digest} {π : Proof} {L : Log}
    (hlabels : P17ProjInj L) (hs : π.size = pzLeaf)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L) (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[])
    (hsz₀ : bXLeaf + L.length + L.length ≤ s₀.M.size) :
    let sf := frontStLeafAt (extractorInput c π L).toArray s₀
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ i < 2, ∀ p < 2 ^ htL i, ∀ t < occL i,
      rdK sf.M (wBL i + occL i * p + t) = (rowsLeafT i L (capLeaf π i) p).getD t 0) ∧
    (∀ p < nChLeaf, ∀ d, fmAns (fsQLeaf π) zeroDL L p = some d → ∀ m < 4,
      rd sf.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0) := by
  set I := (extractorInput c π L).toArray
  have hs0 : Inv (semXIR I (idxIR4T bXLeaf pLLeaf) s₀).M := inv_sem I (wf_idxIR4T ..) hM₀
  have hz0 : (semXIR I (idxIR4T bXLeaf pLLeaf) s₀).M.size = s₀.M.size := size_sem ..
  set s1 := semXIR I (idxIR4T bXLeaf pLLeaf) s₀
  have hchSz : chEnd ≤ s1.M.size := by
    simp only [chEnd, bXLeaf, s1] at *; omega
  obtain ⟨c1, c2, c3⟩ := chainLeaf_sem c π L hs hq ht nh s1 hs0 hchSz
  set s2 := semXIR I chainLeaf s1
  have hz2 : s2.M.size = s₀.M.size := (size_sem ..).trans hz0
  have hX2 : ∀ a < L.length, rd s2.M (bXLeaf + a) = rd s1.M (bXLeaf + a) := fun a _ =>
    c3 _ (by simp only [regs, bXLeaf]; omega) (Or.inr (by simp only [chEnd, bXLeaf]; omega))
  obtain ⟨r0a, r0b, r0c, r0d, r0e⟩ := readLeaf_step hlabels hs hq ht s₀ hM₀ hsz₀ (i := 0) (by decide) s2 c2 hz2 hX2
  set s3 := semXIR I (readLeafIRT 0) s2
  obtain ⟨r1a, r1b, -, r1d, r1e⟩ := readLeaf_step hlabels hs hq ht s₀ hM₀ hsz₀ (i := 1) (by decide) s3 r0d r0e r0c
  have hsf : frontStLeafAt I s₀ = semXIR I (readLeafIRT 1) s3 := by
    simp only [frontStLeafAt, frontIRLeaf, readsIRLeaf, semXIR_seq, s3, s2, s1]
  rw [hsf]
  refine ⟨r1d, (sem_o I frontIRLeaf s₀ hasOut_frontIRLeaf).trans hO₀, r1e, fun i hi p hp t htt => ?_, fun p hp d hd m hm => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hkeep : rd (semXIR I (readLeafIRT 1) s3).M (wBL 0 + occL 0 * p + t) = rd s3.M (wBL 0 + occL 0 * p + t) :=
        r1b _ (by simp only [regs, wBL]; omega) (Or.inl (by
          simp only [wBL, occL, htL] at hp htt ⊢; omega))
      unfold rdK; rw [hkeep]; exact r0a p hp t htt
    · exact r1a p hp t htt
  · have hn := chainOKLeaf.2.1
    have hlt0 : ansB + 4 * p + m < wBL 0 := by simp only [ansB, wBL]; omega
    have hlt1 : ansB + 4 * p + m < wBL 1 := by simp only [ansB, wBL]; omega
    rw [r1b _ (by simp only [regs, ansB]; omega) (Or.inl hlt1),
      r0b _ (by simp only [regs, ansB]; omega) (Or.inl hlt0)]
    exact c1 p hp d hd m hm

/-! ## 6. `FrontSegLeaf`, `RowsDLeaf`, `n0_eq_leaf`, and `frontSeg_of_leaf` -/

/-- Level `i`'s challenge pairs (`6` rounds each at Pure-Leaf_16). -/
def ChFLeaf (M : Mem) (i : ℕ) (rs : List (Lvm6.Whir.Rnd E2)) : Prop :=
  ∀ k < 6, Lvm6.X.rdE2 M (FDepLeaf.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    Lvm6.X.rdE2 M (FDepLeaf.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level 0's high parts (`6` scalars). -/
def HiFLeaf (M : Mem) (hi : List E2) : Prop := ∀ k < 6, Lvm6.X.rdE2 M (FDepLeaf.hi 0 + 2 * k) = hi.getD k 0

/-- Final scalars (`518` scalars). -/
def SFLeaf (M : Mem) (sc : List E2) : Prop := ∀ k < 518, Lvm6.X.rdE2 M (FDepLeaf.s + 2 * k) = sc.getD k 0

/-- The front's cells on every decomposition of Pure-Leaf_16's opening log `h.drop NDLeaf`. -/
def FrontSegLeaf (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 sc,
    RunMidE midLeaf0 (h.drop NDLeaf) rs0 o0 l1 → RunFinE finLeaf l1 rs1 sc →
    ChFLeaf M 0 rs0 ∧ ChFLeaf M 1 rs1 ∧ HiFLeaf M o0.hi ∧ SFLeaf M sc

/-- The committed rows of Pure-Leaf_16 at `wBL 0`, `wBL 1`. -/
def RowsDLeaf (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 2 ∧
    ∀ i < 2, ((commits h).getD i default).1 = htL i ∧ ((commits h).getD i default).2.1 = zpL i + occL i ∧
      (∀ p, ∀ t < zpL i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htL i, ∀ t < occL i, rdK M (wBL i + occL i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpL i + t) 0

theorem ev_at_leaf {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcLeaf S π L) srcsLeaf h) {n : ℕ} {e : Ev} (he : h[n]? = some e) :
    EvSrcLeaf S π L (srcsLeaf.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

theorem n0_eq_leaf {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcLeaf S π L) srcsLeaf h) {cl : StackClaim6} {N₀ : ℕ} {b : Bool}
    (hN : (whirPLeaf cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDLeaf := by
  have h1 := after_length _ (whirPLeaf_follows cl) hN
  rw [opsLeafOpen_eq] at h1
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_ok_leaf
  rw [List.length_drop] at h1
  rw [NDLeaf_eq]
  omega

theorem req_smp_leaf {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}
    (hI : I = (extractorInput c π L).toArray) (hf : List.Forall₂ (EvSrcLeaf S π L) srcsLeaf h)
    (hfill : ∀ e ∈ fillTabLeaf, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChLeaf, ∀ a, fmAns (fsQLeaf π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsLeaf) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_at_leaf hf he
  have hok := List.all_eq_true.mp fill_ok_leaf.2.2.1 _ hr
  unfold reqOKLeaf srcOKAt at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsLeaf.getD n default) dst, e ∈ fillTabLeaf := fun e he' =>
    List.mem_flatMap.mpr ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsLeaf.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, ite_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd _ _ => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rd_leaf {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}
    (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pzLeaf)
    (hf : List.Forall₂ (EvSrcLeaf S π L) srcsLeaf h) (hfill : ∀ e ∈ fillTabLeaf, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsLeaf) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_at_leaf hf he
  have hok := List.all_eq_true.mp fill_ok_leaf.2.2.1 _ hr
  unfold reqOKLeaf srcOKAt at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsLeaf.getD n default) dst, e ∈ fillTabLeaf := fun e he' =>
    List.mem_flatMap.mpr ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsLeaf.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, ite_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1; simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp _ => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem fin_seg_leaf {h : List Ev} {N : ℕ} {rs : List (Lvm6.Whir.Rnd E2)} {sc : List E2}
    (hR : RunFinE finLeaf (h.drop N) rs sc) :
    rs.length = 6 ∧
    (∀ k < 6, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 518, ∃ x, h[N + 7 * 6 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 42 := (after_length _ (follows_roundsP finLeaf.g 6) h1).trans (length_rounds 6)
  obtain ⟨hlen, hr⟩ := roundsP_run 6 h1
  have hnf : finLeaf.Fv.nf = 518 := rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 518 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 6 + k = N + (42 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
    exact b1

theorem mem_ch_leaf {i k : ℕ} (hi : i < 2) (hk : k < 6) :
    (NDLeaf + baseL i + 7 * k + 5, FDepLeaf.ch i k) ∈ reqsLeaf ∧
    (NDLeaf + baseL i + 7 * k + 6, FDepLeaf.ch i k + 2) ∈ reqsLeaf := by
  unfold reqsLeaf
  constructor <;>
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩⟩))))

theorem mem_hi_leaf {k : ℕ} (hk : k < 6) : (NDLeaf + 42 + k, FDepLeaf.hi 0 + 2 * k) ∈ reqsLeaf := by
  unfold reqsLeaf
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))

theorem mem_s_leaf {k : ℕ} (hk : k < 518) : (NDLeaf + 78 + 42 + k, FDepLeaf.s + 2 * k) ∈ reqsLeaf := by
  unfold reqsLeaf
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem frontSeg_of_leaf {M : Mem} {h : List Ev}
    (hsmp : ∀ {n dst}, (n, dst) ∈ reqsLeaf → ∀ {cc : E}, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
    (hrd : ∀ {n dst}, (n, dst) ∈ reqsLeaf → ∀ {x : E}, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x) :
    FrontSegLeaf M h := by
  intro rs0 o0 l1 rs1 sc r0 r1
  obtain ⟨e1, hl0, c0, hi0⟩ := mid_seg midLeaf0 r0
  have htl0 : (tailOps midLeaf0.L.nh midLeaf0.ht midLeaf0.wd midLeaf0.L.ko midLeaf0.L.kq midLeaf0.i).length = 36 := by
    rw [midLeaf0_eq]; decide
  rw [htl0, show NDLeaf + 7 * 6 + 36 = NDLeaf + 78 by omega] at e1
  rw [e1] at r1
  obtain ⟨hl1, c1, s1⟩ := fin_seg_leaf r1
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨a, b, ha, hb, ea, eb⟩ := c0 k hk
    have hm := mem_ch_leaf (i := 0) (by decide) hk
    have hg : ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      rw [List.getD_eq_getElem _ _ (by simp [hl0]; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    rw [hg]
    exact ⟨(hsmp hm.1 (by simpa [baseL] using ha)).trans ea.symm,
           (hsmp hm.2 (by simpa [baseL] using hb)).trans eb.symm⟩
  · obtain ⟨a, b, ha, hb, ea, eb⟩ := c1 k hk
    have hm := mem_ch_leaf (i := 1) (by decide) hk
    have hg : ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs1.getD k default).α, (rs1.getD k default).β) := by
      rw [List.getD_eq_getElem _ _ (by simp [hl1]; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    rw [hg]
    exact ⟨(hsmp hm.1 (by simpa [baseL] using ha)).trans ea.symm,
           (hsmp hm.2 (by simpa [baseL] using hb)).trans eb.symm⟩
  · obtain ⟨x, hx, ex⟩ := hi0 k hk
    exact (hrd (mem_hi_leaf hk) (by simpa using hx)).trans ex.symm
  · obtain ⟨x, hx, ex⟩ := s1 k hk
    exact (hrd (mem_s_leaf hk) (by simpa [Nat.add_assoc] using hx)).trans ex.symm

end Lvm6.Leaf.X

