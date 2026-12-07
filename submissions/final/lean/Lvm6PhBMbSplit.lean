-- New for H6 (shape B): the doubled mini-bus's tables and the per-copy reads-read-seeds fact (SPEC-B v1 §3.4).
-- V checks ONE grand product over both copies' tables; a copy's read can only be matched by a seed carrying the
-- same separator (coordinate 0 of the key), so copy A (`g^3`) reads copy A's seeds and copy B (`g^5`) copy B's.
import Lvm6NodeMbR

/-!
# The doubled mini-bus and its split per copy

* `withSep s t`: every key's separator set to `s` (degrees unchanged).
* `seedArrS P so i q`: `seedArr6` with the stream window at word `so` (P17: `so = 33·2^18`, `QD.streamIdx`).
* **`mbTBOf PA PB soA soB waA wvA waB wvB`**: copy A's tables (seeds then reads, separator `g^3`), then copy B's
  (separator `g^5`), SPEC-B §3.4's order.
* **`mbRead_seededS`** (generic in the tables): under `LayOk` and `M3Holds`, a row of a read table with separator
  `s` reads a seed row of a seed table with separator `s` (via `mem_lookup` and the key's coordinate 0).
* **`mbRead_seededB`**: at `mbTBOf`, copy `t`'s read rows read copy `t`'s seeds (`t = 0`: `PA`, `soA`, `waA`, `wvA`;
  `t = 1`: `PB`, `soB`, `waB`, `wvB`) — `mbRead_seeded6`'s conclusion per copy, with the copy's stream window.
-/

set_option autoImplicit false

namespace Lvm6.MbB

open Lvm Lvm.M3 Lvm.Loop LeanVM.Protocol LeanVM.Parameters Lvm6.Mb Lvm6.Node.Mb

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-- Every key's separator set to `s`. -/
def withSep (s : FK) (t : Tab) : Tab where
  τ := t.τ
  cols := t.cols
  cons := t.cons
  reads := t.reads.map fun r => (⟨s, r.1.addr, r.1.val⟩, r.2)
  seeds := t.seeds.map fun r => (⟨s, r.1.addr, r.1.val⟩, r.2)
  deg := ⟨t.deg.1, fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact t.deg.2.1 r0 h0,
    fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact t.deg.2.2 r0 h0⟩

/-- **Seed array `i`** over block `q`, stream window at word `so`. -/
def seedArrS (P : MbPar) (so i q : ℕ) : InArr :=
  ⟨.K, mbBlk6, P.sb + 2 ^ mbBlk6 * q, 1, [(false, so + 2 ^ mbBlk6 * q)], (false, fin6 P i), none⟩

/-- The seed tables, stream window at `so`. -/
def seedTabsS (P : MbPar) (so : ℕ) : List Tab := seedBlocks6.zipIdx.map fun x => (seedArrS P so x.2 x.1).tab

/-- One copy's tables: the seeds (stream window `so`), then the reads. -/
def mbTOfS (P : MbPar) (so : ℕ) (wa wv : ℕ → ℕ) : List Tab := seedTabsS P so ++ readTabs6 P wa wv

/-- Copy A's separator (`g^3`, P17's `sep .K`). -/
abbrev sepA : FK := FK.x ^ 3

/-- Copy B's separator (`g^5`). -/
abbrev sepB : FK := FK.x ^ 5

/-- **Shape B's doubled mini-bus tables** (SPEC-B §3.4): copy A's (separator `g^3`), then copy B's (`g^5`). -/
def mbTBOf (PA PB : MbPar) (soA soB : ℕ) (waA wvA waB wvB : ℕ → ℕ) : List Tab :=
  (mbTOfS PA soA waA wvA).map (withSep sepA) ++ (mbTOfS PB soB waB wvB).map (withSep sepB)

theorem sepA_ne_sepB : FK.toBF64 sepA ≠ FK.toBF64 sepB := by
  rw [Ne, FK.toBF64_inj]
  decide

/-! ## Generic: a read with separator `s` reads a seed with separator `s` -/

section Gen

variable {L : Lay} {ts : List Tab} {hτ : ∀ t ∈ ts, t.τ ≤ L.μ}

theorem evalV_vec_zero {w : ℕ} (r : Fin w → K) (k : Key) (cnt : CPoly) :
    (evalV r (k.vec w cnt))[0] = FK.toBF64 k.sep := by
  simp [evalV, Key.vec]

theorem mem_readTuples_rowK (L : Lay) (ts : List Tab) (hτ : ∀ t ∈ ts, t.τ ≤ L.μ) (q : Column L.μ) {j : ℕ}
    (hj : j < ts.length) {x : ℕ} (hxj : x < 2 ^ (ts.get ⟨j, hj⟩).τ) {rk : Key × ℕ}
    (hrd : rk ∈ (ts.get ⟨j, hj⟩).reads) :
    evalV ((inst L ts hτ).row q ⟨j, hj⟩ ⟨x, hxj⟩) ((ts.get ⟨j, hj⟩).readVec rk) ∈ readTuples L ts hτ q := by
  simp only [readTuples, partT, List.mem_flatMap, List.mem_map]
  refine ⟨⟨_, hj⟩, List.mem_finRange _, _, ⟨_, hrd, rfl⟩, ⟨x, hxj⟩, ?_, rfl⟩
  simp only [M3Instance.executed_eq, List.mem_map, List.mem_finRange, true_and]
  exact ⟨⟨x, by simpa [inst] using hxj⟩, rfl⟩

/-- **A read with separator `s` reads a seed with separator `s`** (generic in the tables): row `x` of a read
table (address, value columns at `a`, `v`) with separator `s` has the address and value of row `x'` of seed
array `i` (stream window `so`), whenever every table with an `s`-seed is such a seed array. -/
theorem mbRead_seededS (P : MbPar) (s : FK) (so : ℕ) (L : Lay) (ts : List Tab) (hτ : ∀ t ∈ ts, t.τ ≤ L.μ)
    (qm : Column L.nuMain) (qr : Column L.nuRec) (hlay : LayOk L ts)
    (hM : M3Holds (inst L ts hτ) () (stackOf L qm qr)) {j τ a v c x : ℕ}
    (hg0 : ts[j]? = some (withSep s (QTyped.readTab τ a v c))) (hx : x < 2 ^ τ)
    (hin : ∀ t ∈ ts, ∀ r ∈ t.reads, r.2 < t.w) (hlen : nReads ts < 2 ^ 64 - 1)
    (hseedT : ∀ {j : ℕ} (hj : j < ts.length), ∀ sd ∈ (ts[j]'hj).seeds, FK.toBF64 sd.1.sep = FK.toBF64 s →
      ∃ i, ∃ hi : i < seedBlocks6.length, ts[j]'hj = withSep s (seedArrS P so i (seedBlocks6[i]'hi)).tab) :
    ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
      comCellG L qm qr false (a + x) = FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
      comCellG L qm qr false (v + x) = comCellG L qm qr false (so + 2 ^ mbBlk6 * seedBlocks6[i] + x') := by
  obtain ⟨hj, hget0⟩ := List.getElem?_eq_some_iff.mp hg0
  have hget : ts.get ⟨_, hj⟩ = withSep s (QTyped.readTab τ a v c) := by
    simp only [List.get_eq_getElem]; exact hget0
  have hτj : (ts.get ⟨_, hj⟩).τ = τ := by rw [hget]; rfl
  have hxj : x < 2 ^ (ts.get ⟨_, hj⟩).τ := lt_of_lt_of_eq hx (by rw [hτj])
  have hrd : ((⟨s, CPoly.var 0, [CPoly.var 1]⟩ : Key), 2) ∈ (ts.get ⟨_, hj⟩).reads := by
    rw [hget]; simp [withSep, QTyped.readTab, QTyped.readKey]
  have hu := mem_readTuples_rowK L ts hτ (stackOf L qm qr) hj hxj hrd
  obtain ⟨s0, hs, hks⟩ := List.mem_map.mp (mem_lookup L ts hτ (stackOf L qm qr) hM.2.1 hM.2.2.1 hin hlen _ hu)
  simp only [seedTuples, partT, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨⟨jv, hjv⟩, -, w, ⟨sd, hsd, rfl⟩, x', -, rfl⟩ := hs
  have hsd0 : sd ∈ ts[jv].seeds := by simpa [List.get_eq_getElem] using hsd
  have h0 := keyT_coord hks 0 (by norm_num) (by norm_num)
  simp only [Tab.seedVec, Tab.readVec] at h0
  rw [evalV_vec_zero, evalV_vec_zero] at h0
  obtain ⟨i, hib, hta⟩ := hseedT hjv sd hsd0 h0
  have hgetS : ts.get ⟨jv, hjv⟩ = withSep s (seedArrS P so i seedBlocks6[i]).tab := by
    simp only [List.get_eq_getElem]; exact hta
  have hsd' : sd = (⟨s, CPoly.var 2, [CPoly.var 0]⟩, 1) := by
    rw [hta] at hsd0
    simpa [InArr.tab, seedArrS, withSep] using hsd0
  have hτs : (ts.get ⟨jv, hjv⟩).τ = mbBlk6 := by rw [hgetS]; rfl
  have hx'τ : x'.val < 2 ^ mbBlk6 := lt_of_lt_of_eq x'.isLt (by rw [hτs])
  refine ⟨i, hib, x'.val, hx'τ, ?_, ?_⟩
  · have h1 := keyT_coord hks 1 (by norm_num) (by norm_num)
    simp only [Tab.seedVec, Tab.readVec] at h1
    rw [evalV_vec_one, evalV_vec_one, hsd'] at h1
    simp only [Node.Mb.evalB_var, CPoly.ext] at h1
    have hw0 : 0 < (ts.get ⟨_, hj⟩).w := by rw [hget]; simp [withSep, QTyped.readTab, Tab.w]
    have hw2 : 2 < (ts.get ⟨jv, hjv⟩).w := by
      rw [hgetS]; simp [withSep, InArr.tab, Tab.w, InArr.vcols, seedArrS]
    rw [dif_pos hw2, dif_pos hw0] at h1
    have ec : (ts.get ⟨_, hj⟩).cols[0]? = some (.com false a) := by rw [hget]; rfl
    have ef : (ts.get ⟨jv, hjv⟩).fixedOf 2 =
        some (fun y ↦ FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * y)) := by
      rw [hgetS]; rfl
    rw [row_fixed6 _ _ x' ⟨2, hw2⟩ ef, row_com6 hlay qm qr _ _ ⟨0, hw0⟩ ec] at h1
    exact h1.symm
  · have h3 := keyT_coord hks 3 (by norm_num) (by norm_num)
    simp only [Tab.seedVec, Tab.readVec] at h3
    rw [evalV_vec_three, evalV_vec_three, hsd'] at h3
    simp only [List.getD_cons_zero, Node.Mb.evalB_var, CPoly.ext] at h3
    have hw1 : 1 < (ts.get ⟨_, hj⟩).w := by rw [hget]; simp [withSep, QTyped.readTab, Tab.w]
    have hw0 : 0 < (ts.get ⟨jv, hjv⟩).w := by
      rw [hgetS]; simp [withSep, InArr.tab, Tab.w, InArr.vcols, seedArrS]
    rw [dif_pos hw0, dif_pos hw1] at h3
    have ec : (ts.get ⟨_, hj⟩).cols[1]? = some (.com false v) := by rw [hget]; rfl
    have es : (ts.get ⟨jv, hjv⟩).cols[0]? = some (.com false (so + 2 ^ mbBlk6 * seedBlocks6[i])) := by
      rw [hgetS]; rfl
    rw [row_com6 hlay qm qr _ _ ⟨0, hw0⟩ es, row_com6 hlay qm qr _ _ ⟨1, hw1⟩ ec] at h3
    exact h3.symm

end Gen

/-! ## The doubled tables' indices and static facts -/

section Idx

variable (P : MbPar) (so : ℕ) (wa wv : ℕ → ℕ)

theorem seedTabsS_length : (seedTabsS P so).length = seedBlocks6.length := by simp [seedTabsS]

theorem readTabs6_length : (readTabs6 P wa wv).length = capTaus6.length := by simp [readTabs6]

theorem mbTOfS_length : (mbTOfS P so wa wv).length = seedBlocks6.length + capTaus6.length := by
  rw [mbTOfS, List.length_append, seedTabsS_length, readTabs6_length]

theorem mbTOfS_get_seed {i : ℕ} (hi : i < seedBlocks6.length) :
    (mbTOfS P so wa wv)[i]? = some (seedArrS P so i seedBlocks6[i]).tab := by
  rw [mbTOfS, List.getElem?_append_left (by rw [seedTabsS_length]; exact hi)]
  simp [seedTabsS, List.getElem?_zipIdx, hi]

theorem mbTOfS_get_read {k : ℕ} (hk : k < capTaus6.length) :
    (mbTOfS P so wa wv)[seedBlocks6.length + k]? = some (QTyped.readTab capTaus6[k]
      (alignW P capTaus6[k] (wa k)) (alignW P capTaus6[k] (wv k)) (cnt6 P k)) := by
  rw [mbTOfS, List.getElem?_append_right (by rw [seedTabsS_length]; omega), seedTabsS_length,
    Nat.add_sub_cancel_left]
  simp [readTabs6, List.getElem?_zipIdx, hk]

theorem mem_mbTOfS {t : Tab} (ht : t ∈ mbTOfS P so wa wv) :
    (∃ i q, t = (seedArrS P so i q).tab ∧ i < seedBlocks6.length ∧ q ∈ seedBlocks6) ∨
      ∃ τ k, t = QTyped.readTab τ (alignW P τ (wa k)) (alignW P τ (wv k)) (cnt6 P k) ∧ τ ∈ capTaus6 ∧
        k < capTaus6.length := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have hi := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hi
    exact Or.inl ⟨_, _, rfl, hi, List.fst_mem_of_mem_zipIdx hx⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have hk := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hk
    exact Or.inr ⟨_, _, rfl, List.fst_mem_of_mem_zipIdx hx, hk⟩

/-- In one copy, a table with a seed is a seed array (at its own index). -/
theorem mbTOfS_seed_tab {j : ℕ} (hj : j < (mbTOfS P so wa wv).length)
    (hs : ((mbTOfS P so wa wv)[j]'hj).seeds ≠ []) :
    ∃ hi : j < seedBlocks6.length, (mbTOfS P so wa wv)[j]'hj = (seedArrS P so j (seedBlocks6[j]'hi)).tab := by
  rcases Nat.lt_or_ge j seedBlocks6.length with h | h
  · refine ⟨h, ?_⟩
    have e := mbTOfS_get_seed P so wa wv h
    rw [List.getElem?_eq_getElem hj] at e
    exact Option.some.inj e
  · exfalso
    have hk : j - seedBlocks6.length < capTaus6.length := by
      have := hj; rw [mbTOfS_length] at this; omega
    have e := mbTOfS_get_read P so wa wv hk
    rw [Nat.add_sub_cancel' h, List.getElem?_eq_getElem hj] at e
    apply hs
    rw [Option.some.inj e]
    rfl

theorem nReads_withSep (s : FK) (ts : List Tab) : nReads (ts.map (withSep s)) = nReads ts := by
  simp only [nReads, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [withSep]

theorem nReads_append (l₁ l₂ : List Tab) : nReads (l₁ ++ l₂) = nReads l₁ + nReads l₂ := by
  simp [nReads, List.map_append, List.sum_append]

theorem nReads_mbTOfS : nReads (mbTOfS P so wa wv) = 1152 := by
  have hs : ((seedTabsS P so).map fun t ↦ t.reads.length * 2 ^ t.τ) = List.replicate seedBlocks6.length 0 := by
    simp only [seedTabsS, List.map_map]
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    simp [InArr.tab]
  have hr : ((readTabs6 P wa wv).map fun t ↦ t.reads.length * 2 ^ t.τ) = capTaus6.map (2 ^ ·) := by
    simp only [readTabs6, List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 capTaus6]
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp [QTyped.readTab]
  rw [nReads, mbTOfS, List.map_append, List.sum_append, hs, hr, mbStatic6.readLeaves, sum_replicate_zero,
    Nat.zero_add]

theorem mbTOfS_reads_in : ∀ t ∈ mbTOfS P so wa wv, ∀ r ∈ t.reads, r.2 < t.w := by
  intro t ht r hr
  rcases mem_mbTOfS P so wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · simp [InArr.tab] at hr
  · simp only [QTyped.readTab, List.mem_singleton] at hr
    subst hr
    simp only [Tab.w, QTyped.readTab, List.length_cons, List.length_nil]
    omega

end Idx

section Doubled

variable (PA PB : MbPar) (soA soB : ℕ) (waA wvA waB wvB : ℕ → ℕ)

/-- Copy A's table count (seeds and reads). -/
abbrev nTA : ℕ := seedBlocks6.length + capTaus6.length

theorem nTA_eq : nTA = seedBlocks6.length + capTaus6.length := rfl

theorem mbTBOf_length : (mbTBOf PA PB soA soB waA wvA waB wvB).length = nTA + nTA := by
  simp only [mbTBOf, List.length_append, List.length_map, mbTOfS_length]

theorem mbTBOf_nReads : nReads (mbTBOf PA PB soA soB waA wvA waB wvB) = 2304 := by
  rw [mbTBOf, nReads_append, nReads_withSep, nReads_withSep, nReads_mbTOfS, nReads_mbTOfS]

theorem mbTBOf_reads_in : ∀ t ∈ mbTBOf PA PB soA soB waA wvA waB wvB, ∀ r ∈ t.reads, r.2 < t.w := by
  intro t ht r hr
  rcases List.mem_append.mp ht with h | h <;> obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp h <;>
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  · exact mbTOfS_reads_in PA soA waA wvA t0 h0 r0 hr0
  · exact mbTOfS_reads_in PB soB waB wvB t0 h0 r0 hr0

theorem mbTBOf_get_readA {k : ℕ} (hk : k < capTaus6.length) :
    (mbTBOf PA PB soA soB waA wvA waB wvB)[seedBlocks6.length + k]? = some (withSep sepA (QTyped.readTab
      capTaus6[k] (alignW PA capTaus6[k] (waA k)) (alignW PA capTaus6[k] (wvA k)) (cnt6 PA k))) := by
  rw [mbTBOf, List.getElem?_append_left (by rw [List.length_map, mbTOfS_length]; have := nTA_eq; omega), List.getElem?_map,
    mbTOfS_get_read PA soA waA wvA hk]
  rfl

theorem mbTBOf_get_readB {k : ℕ} (hk : k < capTaus6.length) :
    (mbTBOf PA PB soA soB waA wvA waB wvB)[nTA + (seedBlocks6.length + k)]? = some (withSep sepB (QTyped.readTab
      capTaus6[k] (alignW PB capTaus6[k] (waB k)) (alignW PB capTaus6[k] (wvB k)) (cnt6 PB k))) := by
  rw [mbTBOf, List.getElem?_append_right (by rw [List.length_map, mbTOfS_length]; have := nTA_eq; omega), List.length_map,
    mbTOfS_length, Nat.add_sub_cancel_left, List.getElem?_map, mbTOfS_get_read PB soB waB wvB hk]
  rfl

theorem seeds_withSep (s : FK) (t : Tab) : ∀ sd ∈ (withSep s t).seeds, sd.1.sep = s := by
  intro sd hsd
  obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hsd
  rfl

/-- Copy A's seeds: a table of the doubled list with a `g^3` seed is copy A's seed array at its index. -/
theorem mbTBOf_seedA : ∀ {j : ℕ} (hj : j < (mbTBOf PA PB soA soB waA wvA waB wvB).length),
    ∀ sd ∈ ((mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj).seeds, FK.toBF64 sd.1.sep = FK.toBF64 sepA →
      ∃ i, ∃ hi : i < seedBlocks6.length,
        (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj = withSep sepA (seedArrS PA soA i (seedBlocks6[i]'hi)).tab := by
  intro j hj sd hsd hsep
  have hlA : ((mbTOfS PA soA waA wvA).map (withSep sepA)).length = nTA := by
    rw [List.length_map, mbTOfS_length]
  rcases Nat.lt_or_ge j nTA with h | h
  · have e : (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj =
        withSep sepA ((mbTOfS PA soA waA wvA)[j]'(by rw [mbTOfS_length]; exact h)) := by
      simp only [mbTBOf]
      rw [List.getElem_append_left (by rw [hlA]; exact h), List.getElem_map]
    rw [e] at hsd ⊢
    have hs0 : ((mbTOfS PA soA waA wvA)[j]'(by rw [mbTOfS_length]; exact h)).seeds ≠ [] := by
      intro hn; simp [withSep, hn] at hsd
    obtain ⟨hi, ht⟩ := mbTOfS_seed_tab PA soA waA wvA _ hs0
    exact ⟨j, hi, by rw [ht]⟩
  · exfalso
    have e : (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj =
        withSep sepB ((mbTOfS PB soB waB wvB)[j - nTA]'(by
          have := hj; rw [mbTBOf_length] at this; rw [mbTOfS_length]; have := nTA_eq; omega)) := by
      simp only [mbTBOf]
      rw [List.getElem_append_right (by rw [hlA]; exact h), List.getElem_map]
      simp only [hlA]
    rw [e] at hsd
    rw [seeds_withSep _ _ sd hsd] at hsep
    exact sepA_ne_sepB hsep.symm

/-- Copy B's seeds: a table of the doubled list with a `g^5` seed is copy B's seed array. -/
theorem mbTBOf_seedB : ∀ {j : ℕ} (hj : j < (mbTBOf PA PB soA soB waA wvA waB wvB).length),
    ∀ sd ∈ ((mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj).seeds, FK.toBF64 sd.1.sep = FK.toBF64 sepB →
      ∃ i, ∃ hi : i < seedBlocks6.length,
        (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj = withSep sepB (seedArrS PB soB i (seedBlocks6[i]'hi)).tab := by
  intro j hj sd hsd hsep
  have hlA : ((mbTOfS PA soA waA wvA).map (withSep sepA)).length = nTA := by
    rw [List.length_map, mbTOfS_length]
  rcases Nat.lt_or_ge j nTA with h | h
  · exfalso
    have e : (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj =
        withSep sepA ((mbTOfS PA soA waA wvA)[j]'(by rw [mbTOfS_length]; exact h)) := by
      simp only [mbTBOf]
      rw [List.getElem_append_left (by rw [hlA]; exact h), List.getElem_map]
    rw [e] at hsd
    rw [seeds_withSep _ _ sd hsd] at hsep
    exact sepA_ne_sepB hsep
  · have hjB : j - nTA < (mbTOfS PB soB waB wvB).length := by
      have := hj; rw [mbTBOf_length] at this; rw [mbTOfS_length]; have := nTA_eq; omega
    have e : (mbTBOf PA PB soA soB waA wvA waB wvB)[j]'hj =
        withSep sepB ((mbTOfS PB soB waB wvB)[j - nTA]'hjB) := by
      simp only [mbTBOf]
      rw [List.getElem_append_right (by rw [hlA]; exact h), List.getElem_map]
      simp only [hlA]
    rw [e] at hsd ⊢
    have hs0 : ((mbTOfS PB soB waB wvB)[j - nTA]'hjB).seeds ≠ [] := by
      intro hn; simp [withSep, hn] at hsd
    obtain ⟨hi, ht⟩ := mbTOfS_seed_tab PB soB waB wvB _ hs0
    exact ⟨j - nTA, hi, by rw [ht]⟩

/-- **The doubled mini-bus split, copy A**: on a stack where the doubled relation holds, copy A's read row `x` of
cap read table `k` reads a copy-A seed row (stream window `soA`). -/
theorem mbRead_seededBA (L : Lay) (hτ : ∀ t ∈ mbTBOf PA PB soA soB waA wvA waB wvB, t.τ ≤ L.μ)
    (qm : Column L.nuMain) (qr : Column L.nuRec) (hlay : LayOk L (mbTBOf PA PB soA soB waA wvA waB wvB))
    (hM : M3Holds (inst L (mbTBOf PA PB soA soB waA wvA waB wvB) hτ) () (stackOf L qm qr))
    {k : ℕ} (hk : k < capTaus6.length) {x : ℕ} (hx : x < 2 ^ capTaus6[k]) :
    ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
      comCellG L qm qr false (alignW PA capTaus6[k] (waA k) + x) =
        FK.toBF64 (FK.x ^ (PA.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
      comCellG L qm qr false (alignW PA capTaus6[k] (wvA k) + x) =
        comCellG L qm qr false (soA + 2 ^ mbBlk6 * seedBlocks6[i] + x') :=
  mbRead_seededS PA sepA soA L _ hτ qm qr hlay hM (mbTBOf_get_readA PA PB soA soB waA wvA waB wvB hk) hx
    (mbTBOf_reads_in PA PB soA soB waA wvA waB wvB)
    (by rw [mbTBOf_nReads]; decide) (mbTBOf_seedA PA PB soA soB waA wvA waB wvB)

/-- **The doubled mini-bus split, copy B**: copy B's read rows read copy-B seed rows (stream window `soB`). -/
theorem mbRead_seededBB (L : Lay) (hτ : ∀ t ∈ mbTBOf PA PB soA soB waA wvA waB wvB, t.τ ≤ L.μ)
    (qm : Column L.nuMain) (qr : Column L.nuRec) (hlay : LayOk L (mbTBOf PA PB soA soB waA wvA waB wvB))
    (hM : M3Holds (inst L (mbTBOf PA PB soA soB waA wvA waB wvB) hτ) () (stackOf L qm qr))
    {k : ℕ} (hk : k < capTaus6.length) {x : ℕ} (hx : x < 2 ^ capTaus6[k]) :
    ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
      comCellG L qm qr false (alignW PB capTaus6[k] (waB k) + x) =
        FK.toBF64 (FK.x ^ (PB.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
      comCellG L qm qr false (alignW PB capTaus6[k] (wvB k) + x) =
        comCellG L qm qr false (soB + 2 ^ mbBlk6 * seedBlocks6[i] + x') :=
  mbRead_seededS PB sepB soB L _ hτ qm qr hlay hM (mbTBOf_get_readB PA PB soA soB waA wvA waB wvB hk) hx
    (mbTBOf_reads_in PA PB soA soB waA wvA waB wvB)
    (by rw [mbTBOf_nReads]; decide) (mbTBOf_seedB PA PB soA soB waA wvA waB wvB)

end Doubled

end Lvm6.MbB
