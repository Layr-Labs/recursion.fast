-- Adapted from A3b bdf611d. Raw layout, dense tape and Fiat-Shamir chain.
import FocusExtractor
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
def FrontMatches (front raw : ByteArray) : Prop :=
  front.size = frontBytes ∧ raw.size = pzB ∧
    ∀ r ∈ regions, raw.extract r.1 r.2.1 = front.extract r.2.2 (r.2.2 + (r.2.1 - r.1))

/-- `raw` agrees with `ops` on all 3 opening frames. -/
def FramesMatch (ops : Array ByteArray) (raw : ByteArray) : Prop :=
  ops.toList.map ByteArray.size = frameSizes ∧
    ∀ i < 3, ∀ f, frames[i]? = some f → raw.extract f.1 (f.1 + f.2) = ops[i]!

/-! ### ByteArray `extract` helpers -/

theorem digestBytes_size' (d : Digest) : (Lvm.digestBytes d).size = 32 := d.size_toArray

theorem ByteArray.extract_extract (b : ByteArray) (a c d e : Nat) (h : c + e ≤ d - a) (h2 : d ≤ b.size) :
    (b.extract a d).extract c (c + e) = b.extract (a + c) (a + c + e) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hm : min (c + e - c) (d - a - c) = e := by omega
  rw [hm, List.drop_drop]
  have ha : a + c + e - (a + c) = e := by omega
  rw [ha]

theorem ByteArray.extract_append_left_exact (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rcases le_or_gt s a.data.toList.length with hle | hgt
  · rw [List.drop_append_of_le_length hle, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have hze : e - s = 0 := by omega
    rw [hze, List.take_zero, List.take_zero]

theorem ByteArray.extract_append_right_exact (a b : ByteArray) (s e : Nat) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rw [List.drop_append]
  have hnil : a.data.toList.drop s = [] := List.drop_eq_nil_of_le (by omega)
  rw [hnil, List.nil_append, hal]
  have hd : e - s = (e - a.size) - (s - a.size) := by omega
  rw [hd]

theorem ByteArray.extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext'
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem ByteArray.append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'
  simp [ByteArray.data_append, Array.toList_append, List.append_assoc]

theorem ByteArray.extract_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  rw [ByteArray.extract_append_left_exact (pre ++ mid) suf _ _ (by simp [ByteArray.size_append])]
  rw [ByteArray.extract_append_right_exact pre mid _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem ByteArray.extract_prefix (pre suf : ByteArray) :
    (pre ++ suf).extract 0 pre.size = pre := by
  rw [ByteArray.extract_append_left_exact pre suf 0 pre.size (le_refl _), ByteArray.extract_self]

theorem ByteArray.extract_suffix (pre suf : ByteArray) :
    (pre ++ suf).extract pre.size (pre.size + suf.size) = suf := by
  rw [ByteArray.extract_append_right_exact pre suf _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem weave_matches (front : ByteArray) (ops : Array ByteArray)
    (hf : front.size = frontBytes) (ho : ops.toList.map ByteArray.size = frameSizes) :
    FrontMatches front (weave front ops) ∧ FramesMatch ops (weave front ops) := by
  have hlen : ops.size = 3 := by
    have := congrArg List.length ho
    simpa [frameSizes] using this
  have hsz : ∀ i (hi : i < 3), (ops.getD i ByteArray.empty).size = frameSizes.getD i 0 := fun i hi => by
    have hi' := congrArg (fun l => l[i]?) ho
    have he : ops[i]? = some (ops.getD i ByteArray.empty) := by
      simp [Array.getD, hi, hlen]
    rw [List.getElem?_map, Array.getElem?_toList, he] at hi'
    have hf' : frameSizes[i]? = some (frameSizes.getD i 0) := by
      interval_cases i <;> rfl
    rw [hf'] at hi'
    simpa using hi'
  set f0 := front.extract 0 8200
  set f1 := front.extract 8200 14016
  set f2 := front.extract 14016 22576
  set f3 := front.extract 22576 22576
  set o0 := ops.getD 0 ByteArray.empty
  set o1 := ops.getD 1 ByteArray.empty
  set o2 := ops.getD 2 ByteArray.empty
  have sf0 : f0.size = 8200 := by simp [f0, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf1 : f1.size = 5816 := by simp [f1, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf2 : f2.size = 8560 := by simp [f2, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf3 : f3.size = 0 := by simp [f3, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have so0 : o0.size = 22848 := hsz 0 (by decide)
  have so1 : o1.size = 16896 := hsz 1 (by decide)
  have so2 : o2.size = 14336 := hsz 2 (by decide)
  have hw : weave front ops = f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 := rfl
  have hwsz : (weave front ops).size = pzB := by
    rw [hw]
    simp only [ByteArray.size_append, sf0, sf1, sf2, sf3, so0, so1, so2]
    rfl
  have hget : ∀ i < 3, ops[i]! = ops.getD i ByteArray.empty := fun i hi => by
    have hi' : i < ops.size := by omega
    simp [getElem!_pos ops i hi', Array.getD, hi']
  refine ⟨⟨hf, hwsz, fun r hr => ?_⟩, ⟨ho, fun i hi f hf' => ?_⟩⟩
  · simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have ha : weave front ops = f0 ++ (o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      conv_lhs => rw [ha, show (8200 : Nat) = f0.size from sf0.symm, ByteArray.extract_prefix]
      rfl
    · have ha : weave front ops = (f0 ++ o0) ++ f1 ++ (o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0).size = 31048 := by simp only [ByteArray.size_append, sf0, so0]
      have hm : (f0 ++ o0).size + f1.size = 36864 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1) ++ f2 ++ (o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1).size = 53760 := by simp only [ByteArray.size_append, sf0, so0, sf1, so1]
      have hm : (f0 ++ o0 ++ f1 ++ o1).size + f2.size = 62320 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size = 76656 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2]
      have hm : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size + f3.size = 76656 := by omega
      dsimp only
      rw [hw]
      conv_lhs => arg 2; rw [← hp]
      conv_lhs => arg 3; rw [← hm]
      exact ByteArray.extract_suffix _ _
  · rw [hget i hi]
    interval_cases i
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = f0 ++ o0 ++ (f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      rw [ha, show (8200 : Nat) = f0.size from sf0.symm, show (22848 : Nat) = o0.size from so0.symm,
          ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1) ++ o1 ++ (f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1).size = 36864 := by simp only [ByteArray.size_append, sf0, so0, sf1]
      rw [ha, ← hp, show (16896 : Nat) = o1.size from so1.symm, ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1 ++ f2) ++ o2 ++ f3 := hw
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2).size = 62320 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2]
      rw [ha, ← hp, show (14336 : Nat) = o2.size from so2.symm, ByteArray.extract_mid]

theorem readField_eq_raw {front raw : ByteArray} (hM : FrontMatches front raw) {off size : Nat} {bs : ByteArray}
    (hr : readField front off size = some bs) :
    off + size ≤ raw.size ∧ raw.extract off (off + size) = bs := by
  unfold readField at hr
  cases hfind : regions.find? (fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop)) with
  | none => rw [hfind] at hr; cases hr
  | some reg =>
    obtain ⟨start, stop, dest⟩ := reg
    rw [hfind] at hr
    dsimp only at hr
    split at hr
    · rename_i hpos
      cases hr
      have hmem : (start, stop, dest) ∈ regions := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have hstop : stop ≤ pzB := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have heq := hM.2.2 (start, stop, dest) hmem
      have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
        have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
        simpa [Nat.add_sub_of_le hpred.1] using this
      have hdest : dest + (stop - start) ≤ frontBytes := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
          front.extract (dest + (off - start)) (dest + (off - start) + size) := by
        have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
          (by omega) (by rw [hM.1]; exact hdest)
        simpa [Nat.add_assoc] using this
      exact ⟨by rw [hM.2.1]; omega, by rw [← hex1, heq, hex2]⟩
    · cases hr

theorem digestAt_eq_of_extract {b : ByteArray} {off : Nat} {d : Digest}
    (hsz : off + 32 ≤ b.size) (heq : b.extract off (off + 32) = Lvm.digestBytes d) :
    Lvm.digestAt b off = d := by
  apply Vector.ext
  intro i hi
  have h1 : (b.extract off (off + 32)).data.toList[i]! = (Lvm.digestBytes d).data.toList[i]! := by
    rw [heq]
  have h2 : (b.extract off (off + 32)).data.toList[i]! = b.get! (off + i) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!]
    rw [getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_drop,
        getElem!_pos b.data (off + i) (by rw [ByteArray.size] at hsz; omega)]
    rfl
  have h3 : (Lvm.digestBytes d).data.toList[i]! = d[i] := by
    show d.toArray.toList[i]! = d[i]
    rw [getElem!_pos d.toArray.toList i (by simp [d.size_toArray]; omega)]
    rfl
  rw [Lvm.digestAt, Vector.getElem_ofFn, ← h2, h1, h3]

theorem capHit_of_capHitFront {front raw : ByteArray} (hM : FrontMatches front raw)
    {co ht lv p : Nat} {top : Digest} (hc : capHitFront front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHitFront at hc
  dsimp only at hc
  split at hc
  · rename_i hlt
    cases hr : readField front (co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))) 32 with
    | none => simp [hr] at hc
    | some bs =>
      rw [hr] at hc
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hsz, hex⟩ := readField_eq_raw hM hr
      rw [hc] at hex
      have hd := digestAt_eq_of_extract hsz hex
      unfold Lvm6.V.capHit
      simp [hlt, hd]
  · cases hc

def fsQB (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)

abbrev ChainOKB : Prop := msgsB.all msgOkB = true ∧ nChB = 353 ∧ pzB < 2 ^ 32

theorem msgB_ok (hok : ChainOKB) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChB) :
    (msgB p).1 % 8 = 0 ∧ (msgB p).2 % 8 = 0 ∧ (msgB p).1 + (msgB p).2 ≤ pzB ∧
      32 + (msgB p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsB).length := by simp only [nChB] at hpN; omega
  have h := List.all_eq_true.mp hok.1 _ (List.getElem_mem hl)
  rw [msgB, List.getD_eq_getElem _ _ hl]
  simp only [msgOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgB_cap (hok : ChainOKB) (p : ℕ) : 32 + (msgB p).2 ≤ queryCap := by
  rw [msgB]
  by_cases h : p - 1 < (msgsB).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.1 _ (List.getElem_mem h)
    simp only [msgOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQB_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQB π p d).data.toList =
      d.toList ++ (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).data.toList := by
  rw [fsQB, ite_eq_right (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQB (hok : ChainOKB) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQB π p d) = some d := by
  have hc := msgB_cap hok p
  have hd := fsQB_data (π := π) p hp0 d
  have hz : (fsQB π p d).size = 32 + (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).size := by
    rw [fsQB, ite_eq_right (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgB p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQB π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, ite_eq_left ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

theorem tabBC_getD {p k : Nat} (hp : p ≤ nChB) (hk : k < 4) :
    tabBC.getD (4 * p + k) 0 = (tabEntBC p).getD k 0 :=
  getD_flatMap4 tabEntBC tabEntBC_length _ p k (by omega) hk

/-! ## Logical front-to-raw extraction bridge -/

theorem mapRawOff_spec_pos {off size : Nat} (h : inRegion8 off size = true) (hpos : 0 < size) :
    ∃ r ∈ regions, r.1 ≤ off ∧ off + size ≤ r.2.1 ∧ off % 8 = 0 ∧ size % 8 = 0 ∧
      mapRawOff off = r.2.2 + (off - r.1) ∧ mapRawOff off % 8 = 0 ∧
      mapRawOff off + size ≤ frontBytes := by
  unfold inRegion8 at h
  obtain ⟨r, hmem, hp⟩ := List.any_eq_true.mp h
  obtain ⟨start, stop, dest⟩ := r
  simp only [decide_eq_true_eq] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hlt : off < stop := by omega
  have hdisj : ∀ r' ∈ regions, r'.1 ≤ off → off < r'.2.1 → r' = (start, stop, dest) := by
    intro ⟨s', e', d'⟩ hr' a b
    dsimp only at a b
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem hr'
    rcases hmem with hE | hE | hE | hE <;> cases hE <;>
    rcases hr' with hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
  have hdest : dest % 8 = 0 ∧ start % 8 = 0 ∧ dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hfind : regions.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) = some (start, stop, dest) := by
    cases hf : regions.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (start, stop, dest) hmem
      simp [h1, hlt] at hnone
    | some r' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rw [hdisj r' hm' hp'.1 hp'.2]
  have hmap : mapRawOff off = dest + (off - start) := by unfold mapRawOff; rw [hfind]
  refine ⟨(start, stop, dest), hmem, h1, h2, h3, h4, hmap, ?_, ?_⟩
  · rw [hmap]; omega
  · rw [hmap]; unfold frontBytes logicalFrontB at *; omega

theorem extract_eq_of_front {front raw : Proof} (hM : FrontMatches front raw) {off size : Nat}
    (hreg : inRegion8 off size = true) (hpos : 0 < size) :
    front.extract (mapRawOff off) (mapRawOff off + size) = raw.extract off (off + size) := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, -, -, hmap, -, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hdest : dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have heq := hM.2.2 (start, stop, dest) hmem
  have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
    have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
    simpa [Nat.add_sub_of_le h1] using this
  have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
      front.extract (dest + (off - start)) (dest + (off - start) + size) := by
    have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
      (by omega) (by rw [hM.1]; exact hdest)
    simpa [Nat.add_assoc] using this
  rw [hmap, ← hex2, ← heq, hex1]

theorem front_word_eq_raw {front raw : Proof} (hM : FrontMatches front raw)
    {off size : Nat} (hreg : inRegion8 off size = true) (hpos : 0 < size)
    {k : Nat} (hk : 8 * k < size) :
    (packBytes front.data.toList).getD (mapRawOff off / 8 + k) 0 =
      (packBytes raw.data.toList).getD (off / 8 + k) 0 := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, ho8, hs8, hmap, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hex := extract_eq_of_front hM hreg hpos
  have hf8 : 8 * (mapRawOff off / 8 + k) + 8 ≤ front.size := by rw [hM.1]; omega
  have hr8 : 8 * (off / 8 + k) + 8 ≤ raw.size := by rw [hM.2.1]; omega
  rw [alignedWord front hf8, alignedWord raw hr8]
  have hL := ByteArray.extract_extract front (mapRawOff off) (8 * k) (mapRawOff off + size) 8
    (by omega) (by rw [hM.1]; exact hfb)
  have hR := ByteArray.extract_extract raw off (8 * k) (off + size) 8
    (by omega) (by rw [hM.2.1]; omega)
  have eL : mapRawOff off + 8 * k = 8 * (mapRawOff off / 8 + k) := by omega
  have eR : off + 8 * k = 8 * (off / 8 + k) := by omega
  rw [eL] at hL
  rw [eR] at hR
  rw [← hL, hex, hR]

/-! ## Compact front semantics -/

theorem tabWBC (c : Digest) (v front raw : Proof) (L : Log)
    (hv : logicalFrontB ≤ v.size) (hM : FrontMatches front raw)
    (hread : ∀ j < denseWordsB, (packBytes v.data.toList).getD j 0 = (packBytes front.data.toList).getD j 0) :
    TabW (extractorInput c v L).toArray (fsQB raw) nChB tabBC := by
  have hok := chainOKB
  refine ⟨tabBC_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tabBC_getD hpN (by norm_num), tabEntBC, ite_eq_right (by omega)]
    show (toWord (5 + mapRawOff (msgB p).1 / 8)).toNat < 2 ^ 62
    have hm : mapRawOff (msgB p).1 ≤ pzB := by
      unfold mapRawOff
      cases hf : regions.find? (fun (s, e, _) => decide (s ≤ (msgB p).1 ∧ (msgB p).1 < e)) with
      | none =>
        dsimp only
        by_cases hp : p < nChB
        · have := (msgB_ok hok hp0 hp).2.2.1; omega
        · have hp' : p - 1 = msgsB.length := by simp only [nChB] at hp hpN; omega
          rw [msgB, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      | some reg =>
        obtain ⟨s, e, dest⟩ := reg
        dsimp only
        have hm' := List.mem_of_find?_eq_some hf
        have hp' := List.find?_some hf
        simp only [decide_eq_true_eq] at hp'
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hE | hE | hE | hE <;> cases hE <;> unfold pzB <;> omega
    rw [toNat_toWord (by unfold pzB at hm; omega)]; unfold pzB at hm; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msgB_ok hok hp0 hpN'
    have hreg : inRegion8 (msgB p).1 (msgB p).2 = true := by
      have hl' : p - 1 < msgsB.length := by simp only [nChB] at hpN'; omega
      have ha := List.all_eq_true.mp msgsB_inRegion _ (List.getElem_mem hl')
      rw [msgB, List.getD_eq_getElem _ _ hl']
      exact ha
    have e0 := tabBC_getD hpN (k := 0) (by norm_num)
    have e1 := tabBC_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEntBC, ite_eq_right (by omega)]
    have hz : (fsQB raw p d).size = 32 + (msgB p).2 := by
      rw [fsQB, ite_eq_right (by omega), ByteArray.size_append, extract_size raw (by rw [hM.2.1]; omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQB_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c v L).toArray.getD
      ((toWord (5 + mapRawOff (msgB p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · have hpos : 0 < (msgB p).2 := by omega
      obtain ⟨_, _, _, _, _, _, _, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
      have hidx : mapRawOff (msgB p).1 / 8 + (j - 4) < denseWordsB := by
        unfold frontBytes logicalFrontB at hfb
        unfold denseWordsB
        omega
      have hvFit : mapRawOff (msgB p).1 / 8 + (j - 4) < (v.size + 7) / 8 := by
        unfold logicalFrontB denseWordsB at *; omega
      rw [toNat_toWord (by unfold frontBytes logicalFrontB at hfb; omega),
        show 5 + mapRawOff (msgB p).1 / 8 + (j - 4) = 5 + (mapRawOff (msgB p).1 / 8 + (j - 4)) by omega,
        getD_toArray, tape_getD_proof c v L hvFit, ← List.getD_eq_getElem _ 0,
        hread _ hidx, front_word_eq_raw hM hreg hpos (k := j - 4) (by omega)]
      obtain ⟨a, ha⟩ : ∃ a, (msgB p).1 = 8 * a := ⟨(msgB p).1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, (msgB p).2 = 8 * n := ⟨(msgB p).2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [show 8 * a / 8 = a by omega]
      exact extract_words raw (by rw [hM.2.1]; exact hol) (by omega)

theorem chainBC_sem (c : Digest) (π front raw : Proof) (L : Log)
    (hπ : SizeBC π.size) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size))
    (hdense : ∀ j < denseWordsB, rd s.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < nChB, ∀ a, fmAns (fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray chainBCDyn s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray chainBCDyn s).M y = rd s.M y) := by
  have henough : logicalFrontB ≤ π.size := hπ.1
  let v := virtualOf π s
  have hvsz : v.size = π.size := virtualOf_size s henough
  have hread : ∀ j < denseWordsB, (packBytes v.data.toList).getD j 0 = (packBytes front.data.toList).getD j 0 := by
    intro j hj
    rw [virtualOf_word henough hj, hdense j hj]
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L (virtualOf_size s henough)).trans_le ht
  have hmodel := virtualOf_model c π L s henough hInv hScratch
  have hn : nChB < 2 ^ 11 := by rw [chainOKB.2.1]; norm_num
  have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
  have heq : semXIR (extractorInput c π L).toArray chainBCDyn s =
      semXIR (extractorInput c v L).toArray (chainIR (posL π.size) nChB tabBC sd6) s :=
    denseChainDyn_exact _ _ s (posL π.size) nChB tabBC hn htabLen hmodel hsz hPL
  rw [heq]
  have hT : ∀ p d, 0 < p → stateIn (fsQB raw p d) = some d :=
    fun p d hp0 => stateIn_fsQB chainOKB raw hp0 d
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hvsz]; rfl
  have hvfit : logicalFrontB ≤ v.size := by rw [hvsz]; exact henough
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := posL π.size) c v L hpLv hq hVt (N := nChB)
    hn (tabWBC c v front raw L hvfit hM hread) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [fsQB, ite_eq_left rfl]; rfl) s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nChB) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChB) (st₀ := zeroDL) (L := L) (T := fsQB raw) hT hS).1
  have hpl : p < (scanC (fsQB raw) nChB zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQB raw) nChB zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans p hpl m hm, hg]


#print axioms weave_matches
#print axioms front_word_eq_raw
#print axioms chainBC_sem
end Lvm6.FocusWire
