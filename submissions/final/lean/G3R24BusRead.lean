import G3R24BusFacts
import Lvm6NodeMbR
import Lvm6NodeAsmR

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.T24

open Lvm Lvm.M3 Lvm.Loop LeanVM.Protocol LeanVM.Parameters Lvm6.Mb Lvm6.Node.Mb

theorem mbTableCounts24 : seedBlocks24.length = seedBlocks6.length ∧ capTaus24.length = capTaus6.length := by
  exact ⟨checkedPlan24.2.2.1.1.trans mbStatic6.nSeeds.symm,
    congrArg List.length checkedPlan24.2.2.1.2⟩

theorem capReadLeaves24 : (capTaus24.map (2 ^ ·)).sum = 1152 := by
  rw [checkedPlan24.2.2.1.2]
  exact mbStatic6.readLeaves

attribute [local irreducible] seedBlocks24 capTaus24 seedBlocks6 capTaus6

def seedTabs24 (P : MbPar) : List Tab := seedBlocks24.zipIdx.map fun x => (seedArr24 P x.2 x.1).tab
def readTabs24 (P : MbPar) (wa wv : ℕ → ℕ) : List Tab :=
  capTaus24.zipIdx.map fun x => QTyped.readTab x.1 (alignW P x.1 (wa x.2)) (alignW P x.1 (wv x.2)) (cnt6 P x.2)

theorem mbTOf24_parts (P : MbPar) (wa wv : ℕ → ℕ) :
    mbTOf24 P wa wv = seedTabs24 P ++ readTabs24 P wa wv := rfl

section Idx
variable (P : MbPar) (wa wv : ℕ → ℕ)

theorem seedTabs24_length : (seedTabs24 P).length = seedBlocks24.length := by simp [seedTabs24]

theorem mbTOf24_get_seed {i : ℕ} (hi : i < seedBlocks24.length) :
    (mbTOf24 P wa wv)[i]? = some (seedArr24 P i seedBlocks24[i]).tab := by
  rw [mbTOf24_parts, List.getElem?_append_left (by rw [seedTabs24_length]; exact hi)]
  simp [seedTabs24, hi]

theorem mbTOf24_get_read {k : ℕ} (hk : k < capTaus24.length) :
    (mbTOf24 P wa wv)[seedBlocks24.length + k]? = some (QTyped.readTab capTaus24[k]
      (alignW P capTaus24[k] (wa k)) (alignW P capTaus24[k] (wv k)) (cnt6 P k)) := by
  rw [mbTOf24_parts, List.getElem?_append_right (by rw [seedTabs24_length]; omega), seedTabs24_length,
    Nat.add_sub_cancel_left]
  simp [readTabs24, hk]

/-- A table with a seed is a seed array. -/
theorem mbTOf24_seed_tab {j : ℕ} (hj : j < (mbTOf24 P wa wv).length) (hs : ((mbTOf24 P wa wv)[j]'hj).seeds ≠ []) :
    ∃ hi : j < seedBlocks24.length, (mbTOf24 P wa wv)[j]'hj = (seedArr24 P j (seedBlocks24[j]'hi)).tab := by
  rcases Nat.lt_or_ge j seedBlocks24.length with h | h
  · refine ⟨h, ?_⟩
    have e := mbTOf24_get_seed P wa wv h
    rw [List.getElem?_eq_getElem hj] at e
    exact Option.some.inj e
  · exfalso
    have hk : j - seedBlocks24.length < capTaus24.length := by
      have := hj; simp [mbTOf24_parts, seedTabs24, readTabs24] at this; omega
    have e := mbTOf24_get_read P wa wv hk
    rw [Nat.add_sub_cancel' h, List.getElem?_eq_getElem hj] at e
    apply hs
    rw [Option.some.inj e]
    rfl

theorem mbTOf24_reads_in : ∀ t ∈ mbTOf24 P wa wv, ∀ r ∈ t.reads, r.2 < t.w := by
  intro t ht r hr
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · simp [InArr.tab] at hr
  · simp only [QTyped.readTab, List.mem_singleton] at hr
    subst hr
    simp only [Tab.w, QTyped.readTab, List.length_cons, List.length_nil]
    omega

theorem nReads_mbTOf24 : nReads (mbTOf24 P wa wv) = 1152 := by
  have hs : ((seedTabs24 P).map fun t ↦ t.reads.length * 2 ^ t.τ) = List.replicate seedBlocks24.length 0 := by
    simp only [seedTabs24, List.map_map]
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    simp [InArr.tab]
  have hr : ((readTabs24 P wa wv).map fun t ↦ t.reads.length * 2 ^ t.τ) = capTaus24.map (2 ^ ·) := by
    simp only [readTabs24, List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 capTaus24]
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp [QTyped.readTab]
  rw [nReads, mbTOf24_parts, List.map_append, List.sum_append, hs, hr, capReadLeaves24, sum_replicate_zero,
    Nat.zero_add]

end Idx

/-! ## The bus half of `ReaddOk` -/

/-- `mbRead_seeded24` at any tables `ts` and table index `j` (KDN: checked with `ts`, `j` variables; at
`mbTOf24 P wa wv` and `seedBlocks24.length + k` the kernel evaluated `seedBlocks24`). -/
theorem mbRead_seeded24_aux (P : MbPar) (wa wv : ℕ → ℕ) (L : Lay) (ts : List Tab) (hτ : ∀ t ∈ ts, t.τ ≤ L.μ)
    (qm : Column L.nuMain) (qr : Column L.nuRec) (hlay : LayOk L ts)
    (hM : M3Holds (inst L ts hτ) () (stackOf L qm qr)) {k : ℕ} (hk : k < capTaus24.length)
    {x : ℕ} (hx : x < 2 ^ capTaus24[k]) {j : ℕ}
    (hg0 : ts[j]? = some (QTyped.readTab capTaus24[k] (alignW P capTaus24[k] (wa k)) (alignW P capTaus24[k] (wv k))
      (cnt6 P k)))
    (hin : ∀ t ∈ ts, ∀ r ∈ t.reads, r.2 < t.w) (hlen : nReads ts < 2 ^ 64 - 1)
    (hseedT : ∀ {j : ℕ} (hj : j < ts.length), (ts[j]'hj).seeds ≠ [] →
      ∃ hi : j < seedBlocks24.length, ts[j]'hj = (seedArr24 P j (seedBlocks24[j]'hi)).tab) :
    ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
      comCellG L qm qr false (alignW P capTaus24[k] (wa k) + x) =
        FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
      comCellG L qm qr false (alignW P capTaus24[k] (wv k) + x) =
        comCellG L qm qr false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x') := by
  obtain ⟨hj, hget0⟩ := List.getElem?_eq_some_iff.mp hg0
  have hget : ts.get ⟨_, hj⟩ = QTyped.readTab capTaus24[k] (alignW P capTaus24[k] (wa k))
      (alignW P capTaus24[k] (wv k)) (cnt6 P k) := by
    simp only [List.get_eq_getElem]; exact hget0
  have hτj : (ts.get ⟨_, hj⟩).τ = capTaus24[k] := by rw [hget]; rfl
  have hxj : x < 2 ^ (ts.get ⟨_, hj⟩).τ := lt_of_lt_of_eq hx (by rw [hτj])
  have hrd : (QTyped.readKey, 2) ∈ (ts.get ⟨_, hj⟩).reads := by rw [hget]; simp [QTyped.readTab]
  have hu := mem_readTuples_row L ts hτ (stackOf L qm qr) hj hxj hrd
  obtain ⟨s, hs, hks⟩ := List.mem_map.mp (mem_lookup L ts hτ (stackOf L qm qr) hM.2.1 hM.2.2.1 hin hlen _ hu)
  simp only [seedTuples, partT, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨⟨jv, hjv⟩, -, v, ⟨sd, hsd, rfl⟩, x', -, rfl⟩ := hs
  have hsd0 : sd ∈ ts[jv].seeds := by simpa [List.get_eq_getElem] using hsd
  obtain ⟨hjb, hta⟩ := hseedT hjv (List.ne_nil_of_mem hsd0)
  have hgetS : ts.get ⟨jv, hjv⟩ = (seedArr24 P jv seedBlocks24[jv]).tab := by
    simp only [List.get_eq_getElem]; exact hta
  have hsd' : sd = (⟨Lvm.Loop.sep .K, CPoly.var 2, [CPoly.var 0]⟩, 1) := by
    rw [hta] at hsd0
    simpa [InArr.tab, seedArr24] using hsd0
  have hτs : (ts.get ⟨jv, hjv⟩).τ = mbBlk6 := by rw [hgetS]; rfl
  have hx'τ : x'.val < 2 ^ mbBlk6 := lt_of_lt_of_eq x'.isLt (by rw [hτs])
  refine ⟨jv, hjb, x'.val, hx'τ, ?_, ?_⟩
  · have h1 := keyT_coord hks 1 (by norm_num) (by norm_num)
    simp only [Tab.seedVec, Tab.readVec] at h1
    rw [evalV_vec_one, evalV_vec_one, hsd'] at h1
    simp only [QTyped.readKey, Lvm6.Node.Mb.evalB_var, CPoly.ext] at h1
    have hw0 : 0 < (ts.get ⟨_, hj⟩).w := by rw [hget]; simp [QTyped.readTab, Tab.w]
    have hw2 : 2 < (ts.get ⟨jv, hjv⟩).w := by rw [hgetS]; simp [InArr.tab, Tab.w, InArr.vcols, seedArr24]
    rw [dite_eq_left hw2, dite_eq_left hw0] at h1
    have ec : (ts.get ⟨_, hj⟩).cols[0]? = some (.com false (alignW P capTaus24[k] (wa k))) := by
      rw [hget]; rfl
    have ef : (ts.get ⟨jv, hjv⟩).fixedOf 2 =
        some (fun y ↦ FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[jv] + 1 * y)) := by
      rw [hgetS]; rfl
    rw [row_fixed6 _ _ x' ⟨2, hw2⟩ ef, row_com6 hlay qm qr _ _ ⟨0, hw0⟩ ec] at h1
    exact h1.symm
  · have h3 := keyT_coord hks 3 (by norm_num) (by norm_num)
    simp only [Tab.seedVec, Tab.readVec] at h3
    rw [evalV_vec_three, evalV_vec_three, hsd'] at h3
    simp only [QTyped.readKey, List.getD_cons_zero, Lvm6.Node.Mb.evalB_var, CPoly.ext] at h3
    have hw1 : 1 < (ts.get ⟨_, hj⟩).w := by rw [hget]; simp [QTyped.readTab, Tab.w]
    have hw0 : 0 < (ts.get ⟨jv, hjv⟩).w := by rw [hgetS]; simp [InArr.tab, Tab.w, InArr.vcols, seedArr24]
    rw [dite_eq_left hw0, dite_eq_left hw1] at h3
    have ec : (ts.get ⟨_, hj⟩).cols[1]? = some (.com false (alignW P capTaus24[k] (wv k))) := by
      rw [hget]; rfl
    have es : (ts.get ⟨jv, hjv⟩).cols[0]? =
        some (.com false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[jv]))) := by
      rw [hgetS]; rfl
    rw [row_com6 hlay qm qr _ _ ⟨0, hw0⟩ es, row_com6 hlay qm qr _ _ ⟨1, hw1⟩ ec] at h3
    exact h3.symm

/-- **A mini-bus read row reads a seed**: on a stack where the mini-bus relation holds, row `x` of cap read table `k`
has the address `g^(sb + 16 q + x')` and the value of stream word `streamIdx (16 q) + x'`, for a seed block `q` and
`x' < 16` (season 1's `mbRead_seeded`, at stride 1). -/
theorem mbRead_seeded24 (P : MbPar) (wa wv : ℕ → ℕ) (L : Lay) (hτ : ∀ t ∈ mbTOf24 P wa wv, t.τ ≤ L.μ)
    (qm : Column L.nuMain) (qr : Column L.nuRec) (hlay : LayOk L (mbTOf24 P wa wv))
    (hM : M3Holds (inst L (mbTOf24 P wa wv) hτ) () (stackOf L qm qr)) {k : ℕ} (hk : k < capTaus24.length)
    {x : ℕ} (hx : x < 2 ^ capTaus24[k]) :
    ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
      comCellG L qm qr false (alignW P capTaus24[k] (wa k) + x) =
        FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
      comCellG L qm qr false (alignW P capTaus24[k] (wv k) + x) =
        comCellG L qm qr false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x') := by
  have hg0 := mbTOf24_get_read P wa wv hk
  have hin := mbTOf24_reads_in P wa wv
  have hlen : nReads (mbTOf24 P wa wv) < 2 ^ 64 - 1 := by rw [nReads_mbTOf24]; decide
  have hseedT : ∀ {j : ℕ} (hj : j < (mbTOf24 P wa wv).length), ((mbTOf24 P wa wv)[j]'hj).seeds ≠ [] →
      ∃ hi : j < seedBlocks24.length, (mbTOf24 P wa wv)[j]'hj = (seedArr24 P j (seedBlocks24[j]'hi)).tab :=
    fun hj hs ↦ mbTOf24_seed_tab P wa wv hj hs
  exact mbRead_seeded24_aux P wa wv L _ hτ qm qr hlay hM hk hx hg0 hin hlen hseedT


section Readd

open Lvm.Typed Lvm6.Node.Asm
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)

variable (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (qm : Column L.nuMain) (qr : Column L.nuRec)

theorem readdOk_of_chk24 (P : MbPar) (wa wv : ℕ → ℕ) (hT : Ti.mbT = mbTOf24 P wa wv) (hchk : readdChk6B Ti = true)
    (hbus : ∀ k (hk : k < capTaus24.length), ∀ x < 2 ^ capTaus24[k],
      ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
        comCell L qm qr false (alignW P capTaus24[k] (wa k) + x) =
          FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
        comCell L qm qr false (alignW P capTaus24[k] (wv k) + x) =
          comCell L qm qr false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x'))
    (hseed : ∀ i (hi : i < seedBlocks24.length), ∀ x' < 2 ^ mbBlk6,
      P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x' < Ti.Q.cells .K ∧
      (memOf Ti.lay (Ti.zOf L pw qm qr)).k (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x') =
        FK.ofBF64 (comCell L qm qr false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x')))
    (hlin : NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zOf L pw qm qr))) :
    ReaddOk Ti.Q (memOf Ti.lay (Ti.zOf L pw qm qr)) := by
  intro i hi lo m hop
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Ti.Q.mem_insts i).mp hi
  set M := memOf Ti.lay (Ti.zOf L pw qm qr) with hMdef
  have hB : Ti.Q.blk b = Ti.Q.blocks[b] := by simp [Program.blk, List.getD_eq_getElem?_getD, hb]
  have hrow : (Ti.Q.blk b).tpl.getD t default = (Ti.Q.blk b).tpl[t] := by
    simp [List.getD_eq_getElem?_getD, ht]
  have h1 := all_zipIdx6 hchk hb
  rw [← hB] at h1
  have h2 := all_zipIdx6 h1 ht
  have hop' : ((Ti.Q.blk b).tpl[t]).op = .readd lo m := by rw [← hrow]; exact hop
  simp only [rdRowB, hop'] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨hty, haty⟩, hj⟩ := h2
  set A := ((Ti.Q.blk b).tpl[t]).args.getD 0 default with hA
  have harg : (M.arg (Ti.Q.inst b jf t) 0).c₀ = M.k (A.at (unflat (Ti.Q.blk b).dims jf)) := by
    simp only [Mem.arg, Inst.arg, Program.inst, hrow, ← hA, haty, Mem.rd]; rfl
  have hres : M.res (Ti.Q.inst b jf t) = FE.ofK (M.k (Ti.Q.start .K b + (Ti.Q.blk b).tw .K * jf + (Ti.Q.blk b).rank .K t)) := by
    simp only [Mem.res, Program.inst, hrow, hty, Inst.clock, Mem.rd]
  unfold Program.RowDef
  simp only [Program.inst, hrow, hop', hty]
  simp only [Program.inst, hrow] at harg hres
  revert hj
  split
  · -- a static read: the layout's alias target
    rename_i tgt _
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hlen, hall⟩ := hj
    have hjt : jf < tgt.length := by rw [hlen]; exact hjf
    have hx := all_zipIdx6 hall hjt
    simp only [aliasInstB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hx
    obtain ⟨⟨⟨⟨he, hce⟩, hcc⟩, hw⟩, hadr⟩ := hx
    refine ⟨tgt[jf], he, ?_, ?_⟩
    · rw [harg]
      rcases hadr with hc | hl
      · rw [memOf_cst6 _ _ hc]; rfl
      · -- QLT's address row: `a = g^l·α`, `α = g^(e − l)` a constant
        simp only [linOk6B, List.any_eq_true] at hl
        obtain ⟨⟨r', t'⟩, hmem, hx⟩ := hl
        have hr' := List.mk_mem_zipIdx_iff_getElem?.mp hmem
        have ht' : t' < (Ti.Q.blk b).tpl.length := (List.getElem?_eq_some_iff.mp hr').1
        have hrw : (Ti.Q.blk b).tpl.getD t' default = r' := by
          simp [List.getD_eq_getElem?_getD, hr']
        rcases hop1 : r'.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo', m'⟩ <;>
          simp only [hop1, Bool.false_eq_true] at hx
        rcases hargs : r'.args with _ | ⟨α₀, _ | ⟨α₁, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [hargs, Bool.false_eq_true] at hx
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_cons, List.mem_nil_iff,
          or_false, decide_eq_true_eq] at hx
        obtain ⟨⟨⟨⟨⟨⟨hty', hk'⟩, h0⟩, h1⟩, hα⟩, hck⟩, l, -, ⟨hle, hkl⟩, hcα⟩ := hx
        have hi' : Ti.Q.inst b jf t' ∈ Ti.Q.insts := (Ti.Q.mem_insts _).mpr ⟨b, hb, jf, hjf, t', ht', rfl⟩
        have hop2 : ∀ lo m, (Ti.Q.inst b jf t').row.op ≠ .readd lo m := by
          intro lo m h; simp only [Program.inst, hrw, hop1] at h; cases h
        have hR := hlin _ hi' hop2
        unfold Program.RowDef at hR
        simp only [Program.inst, hrw, hop1, Mem.res, Mem.arg, Inst.arg, hargs, hty', Inst.clock, hck,
          List.getD_cons_zero, List.getD_cons_succ, h0, h1, Mem.rd, hα, hk'] at hR
        have hg : M.k (α₁.at (unflat (Ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := by
          rw [← hα]; exact memOf_cst6 _ _ hcα
        have hg0 : M.k (α₀.at (unflat (Ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := memOf_cst6 _ _ hcα
        rw [hg, hkl, ← Build.ofK_mul, ← Build.ofK_add, ← Build.ofK_add] at hR
        have hv := Build.ofK_inj hR
        try rw [hg0] at hv
        rw [Build.gpow_scale l (tgt[jf] - l), Nat.sub_add_cancel hle] at hv
        exact hv.symm
    · rw [hres]
      show FE.ofK (M.k _) = FE.ofK (M.k _)
      rw [memOf_k6, memOf_k6, hcc, hce, hw]
  · -- a cap read: the mini-bus
    intro hj
    simp only [List.all_eq_true, List.mem_range] at hj
    have hc := hj jf hjf
    simp only [capInstB, ← mbTableCounts24.1, ← mbTableCounts24.2, Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨⟨hca, hcc⟩, hsa⟩, hsc⟩, k, hk, hk'⟩ := hc
    rw [hT, mbTOf24_get_read P wa wv hk] at hk'
    simp only [QTyped.readTab, Bool.and_eq_true, decide_eq_true_eq] at hk'
    obtain ⟨hjτ, ha, hcv⟩ := hk'
    have hjτ' : jf < 2 ^ capTaus24[k] := by first | exact of_decide_eq_true hjτ | simpa using hjτ
    have ha' : Ti.comW (Ti.lay.wordK (A.at (unflat (Ti.Q.blk b).dims jf))) = alignW P capTaus24[k] (wa k) + jf := by
      first | exact of_decide_eq_true ha | simpa using ha | exact ha
    have hcv' : Ti.comW (Ti.lay.wordK (Ti.Q.start .K b + (Ti.Q.blk b).tw .K * jf + (Ti.Q.blk b).rank .K t)) =
        alignW P capTaus24[k] (wv k) + jf := by
      first | exact of_decide_eq_true hcv | simpa using hcv | exact hcv
    obtain ⟨q, hq, x', hx', hAd, hV⟩ := hbus k hk jf hjτ'
    obtain ⟨hlt, hse⟩ := hseed q hq x' hx'
    refine ⟨_, hlt, ?_, ?_⟩
    · rw [harg, comVal Ti L pw qm qr hca hsa, ha', hAd]
      -- the round trip by its lemma (KDN: `rfl` made the kernel unfold `FK.x ^ (… seedBlocks24[q] …)`)
      exact (FK.ofBF64_toBF64 _).symm
    · rw [hres]
      show FE.ofK (M.k _) = FE.ofK (M.k _)
      rw [comVal Ti L pw qm qr hcc hsc, hcv', hV, hse]

end Readd

#print axioms mbRead_seeded24
#print axioms readdOk_of_chk24

end Lvm6.Node.T24
