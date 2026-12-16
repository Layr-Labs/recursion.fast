import FocusPathLog
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

open Lvm6.FocusWire Lvm6.FocusWire.Frozen
open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)
open FocusTail
private theorem continuation_mono {tree m : ℕ} {L₁ L₂ : Log} {q : ByteArray}
    (hsub : ∀ e ∈ L₁, e ∈ L₂) (h : continuation tree L₁ m q) :
    continuation tree L₂ m q := by
  induction m generalizing q with
  | zero => exact h
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨e, he, hp, hq⟩ := h
      exact ⟨e, hsub e he, hp, hq⟩
    | succ m' =>
      obtain ⟨e, he, hprev, hq⟩ := h
      exact ⟨e, hsub e he, ih hprev, hq⟩
theorem openAllMchg_ansOK {S : Scheme} {modeX : S.Stmt → BipMode}
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hfb : ¬ FullBad L) {pin : Pins} (size : L.length ≤ logCap) (safe : ¬failed (pathLabel (rootsAt S modeX)) pin L)
    {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) (hInv : MchgNodeInv S modeX L j I)
    {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} (hIp : I.p = .query i ps k)
    {ci : CapI} (hci : I.caps[i]? = some ci) {body rest : Bytes} {rows : List (List K)}
    (hopen : (openAllBip S .mchg i ci ps body).runLog L = some (some (rows, rest))) :
    AnsOK I.h I.σs i ps rows := by
  obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hN
  have hP : (S.P I.x).after I.h = some (.query i ps k) := hIp ▸ hInv.hP
  obtain ⟨hi3, hi_com, hps_len, hcs_len, hpow0, hpos_eq⟩ :=
    hProg.hQueryShape I.x hvx hmx I.h I.σs i ps k hInv.hA hP
  obtain ⟨hht, hlv, hlb, hjle, hrb⟩ := hInv.hCaps.2.2 i ci hci
  obtain ⟨c_gjs, c_sig, c_last, c_each, c_step⟩ := hInv.hChain
  have hchal := hProg.hchal
  have hW_com : (commits I.h)[i]? = some (ci.ht, ci.wd, wordOfMchg S (L.take (I.jcs.getD i L.length)) i ci) := by
    rw [hInv.hAl, List.getElem?_map, List.getElem?_zipIdx, hci]; simp
  -- Show every draw `k_idx ≤ mchgDrawKq i` (`< I.gjs.length`) is either `powOK6T` (`k_idx = 0`) or `isPowCont` (`k_idx ≥ 1`)
  have hpow_chain : ∀ (k_idx : ℕ) (hk : k_idx < I.gjs.length), k_idx ≤ mchgDrawKq i →
      ∀ qk ak, L[I.gjs[k_idx]]? = some (qk, ak) →
        if k_idx = 0 then powOK6T (Lvm6.Focus.queryT.getD i 0) ak = true
        else continuation i (L.take I.gjs[k_idx]) k_idx qk := by
    intro k_idx
    induction k_idx with
    | zero =>
      intro hk _ q0 a0 hL0
      simp only [↓reduceIte]
      obtain ⟨_, _, ⟨q0', a0', hL0', hch0⟩, _, _⟩ := c_each 0 hk
      rw [hL0] at hL0'; simp only [Option.some.injEq, Prod.mk.injEq] at hL0'
      obtain ⟨_, rfl⟩ := hL0'
      rw [powOK6T_iff, ← hchal, hch0]
      exact hpow0
    | succ m ih =>
      intro hk hm_le q1 a1 hL1
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hm_lt : m < I.gjs.length := by omega
      obtain ⟨hlt_gj, q0, a0, q1', a1', hL0, hL1', hq1⟩ := c_step m hk
      rw [hL1] at hL1'; simp only [Option.some.injEq, Prod.mk.injEq] at hL1'
      obtain ⟨rfl, _⟩ := hL1'
      have hgj0_lt : I.gjs[m] < L.length := (List.getElem?_eq_some_iff.mp hL0).1
      have he0_in_take : (q0, a0) ∈ L.take I.gjs[m + 1] := by
        have ht1 : I.gjs[m] < (L.take I.gjs[m + 1]).length := by rw [List.length_take]; omega
        have hget : (L.take I.gjs[m + 1])[I.gjs[m]]'ht1 = (q0, a0) := by
          rw [List.getElem_take]
          exact (List.getElem?_eq_some_iff.mp hL0).2
        rw [← hget]; exact List.getElem_mem ht1
      have hprev := ih hm_lt (by omega) q0 a0 hL0
      cases m with
      | zero =>
        simp only [↓reduceIte] at hprev
        exact ⟨(q0, a0), he0_in_take, hprev, hq1⟩
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hprev
        have hprev_mono : continuation i (L.take I.gjs[m' + 2]) (m' + 1) q0 :=
          continuation_mono (fun e he => by
            have htk : L.take I.gjs[m' + 1] = (L.take I.gjs[m' + 2]).take I.gjs[m' + 1] := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt_gj)]
            rw [htk] at he; exact List.mem_of_mem_take he) hprev
        exact ⟨(q0, a0), he0_in_take, hprev_mono, hq1⟩
  -- Extract per-index `openOneBip` witness from `openAllBip`
  have hopen_elem : ∀ (ps' : List ℕ) (b' r' : Bytes) (rs' : List (List K)),
      (openAllBip S .mchg i ci ps' b').runLog L = some (some (rs', r')) →
      rs'.length = ps'.length ∧
      ∀ (r : ℕ) (hr : r < ps'.length),
        ∃ b1 r1, (openOneBip S .mchg i ci ps'[r] b1).runLog L = some (some (rs'.getD r [], r1)) := by
    intro ps'
    induction ps' with
    | nil =>
      intro b' r' rs' ho
      simp only [openAllBip, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, _⟩ := ho
      exact ⟨rfl, fun _ hr => by simp at hr⟩
    | cons p0 ps_t ih =>
      intro b' r' rs' ho
      simp only [openAllBip] at ho
      rw [OProgFacts.runLog_bind] at ho
      cases h1 : (openOneBip S .mchg i ci p0 b').runLog L with
      | none => rw [h1] at ho; simp at ho
      | some o1 =>
        rw [h1, Option.bind_some] at ho
        rcases o1 with _ | ⟨row0, b1⟩
        · simp [OProg.runLog] at ho
        · simp only at ho
          rw [OProgFacts.runLog_bind] at ho
          cases h2 : (openAllBip S .mchg i ci ps_t b1).runLog L with
          | none => rw [h2] at ho; simp at ho
          | some o2 =>
            rw [h2, Option.bind_some] at ho
            rcases o2 with _ | ⟨rs_t, b2⟩
            · simp [OProg.runLog] at ho
            · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at ho
              obtain ⟨rfl, _⟩ := ho
              obtain ⟨hlen_t, helem_t⟩ := ih b1 b2 rs_t h2
              refine ⟨by simp [hlen_t], fun r hr => ?_⟩
              cases r with
              | zero => exact ⟨b', b1, h1⟩
              | succ r' =>
                simp only [List.getElem_cons_succ, List.getD_cons_succ]
                exact helem_t r' (by simp at hr; omega)
  obtain ⟨hrows_len, hrows_each⟩ := hopen_elem ps body rest rows hopen
  refine ⟨ci.ht, ci.wd, wordOfMchg S (L.take (I.jcs.getD i L.length)) i ci, hW_com, hrows_len, fun r hr => ?_⟩
  have hc_pos : 0 < mchgDrawC i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
  set k_idx := r / mchgDrawC i
  have hk_le : k_idx ≤ mchgDrawKq i := by
    have : r < (mchgDrawKq i + 1) * mchgDrawC i := lt_of_lt_of_le hr hps_len
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc_pos).mpr this)
  have hk_lt : k_idx < I.gjs.length := by omega
  set gj := I.gjs[k_idx]'hk_lt
  obtain ⟨hgj_le, hgj_jcs, ⟨qk, ak, hLgk, hchk⟩, hsig_k, ⟨Ik, hIk, hIk_caps⟩⟩ := c_each k_idx hk_lt
  rw [hsig_k]
  have hgj_ltL : gj < L.length := (List.getElem?_eq_some_iff.mp hLgk).1
  obtain ⟨b1, r1, hopen1⟩ := hrows_each r hr
  obtain ⟨a,ha,ap,ac,ar⟩ := opening_log hi3 hht hlv hlb hopen1
  have hjc : I.jcs.getD i L.length ≤ gj := hgj_jcs i (List.getElem?_eq_some_iff.mp hci).1
  have pre : L.take (I.jcs.getD i L.length) <+: L.take gj := by
    have h := List.take_prefix (I.jcs.getD i L.length) (L.take gj)
    rwa [List.take_take,Nat.min_eq_left hjc] at h
  obtain ⟨B,hB⟩ := pre
  have hp : a.position < 2^(26-i) := by
    rw [ap,hht,show mchgTreeHt i = 26-i by interval_cases i <;> rfl]
    exact Nat.mod_lt _ (by positivity)
  have sample : Sample (L.take gj) (L.drop gj) i a.position := by
    refine ⟨qk,ak,L.drop (gj+1),r % mchgDrawC i,?_,?_,Nat.mod_lt r hc_pos,?_,?_⟩
    · rw [List.drop_eq_getElem_cons hgj_ltL,(List.getElem?_eq_some_iff.mp hLgk).2]
    · obtain ⟨e,he,tag⟩ := isNodeMchg_qTag3 hNoFS hIk
      rw [hLgk] at he
      obtain rfl := Option.some.inj he
      change qTag qk = 3 at tag
      simp only [relevant,Bool.or_eq_true,beq_iff_eq]
      rintro (h|h) <;> simp [qTag,qTagLen,h] at tag
    · rw [ap,hht,hpos_eq r hr,← hchk,hchal]
      rfl
    · have pow := hpow_chain k_idx hk_lt hk_le qk ak hLgk
      by_cases z : k_idx = 0
      · left; simpa [z] using pow
      · right
        exact ⟨k_idx,Nat.one_le_iff_ne_zero.mpr z,hk_le,by simpa [z] using pow⟩
  have ann := rootsAt_eq hfb hIk (i:=i) (by rw [hIk_caps,hci]) ac
  intro clean
  have read := sampled_frozen (C:=L.take (I.jcs.getD i L.length)) (B:=B) (D:=L.drop gj)
    (roots:=rootsAt S modeX) (pin:=pin) hi3 (by rwa [hB,List.take_append_drop])
    (by rwa [hB,List.take_append_drop]) hp (by rwa [hB]) (by rw [hB,ap];exact clean)
    (by rw [hB,List.take_append_drop];exact hrb _ ac)
    (by rw [hB,← List.take_add];exact ann.symm) (by rwa [hB,List.take_append_drop])
  have height : ci.ht = 26-i := by rw [hht]; interval_cases i <;> rfl
  have len : a.row.data.toList.length = S.lb ci := by
    rw [hlb,Array.length_toList,ByteArray.size_data,ha.1]
    interval_cases i <;> rfl
  rw [← height,ap] at read
  simp only [wordOfMchg,leafBytesMchg,Nat.mod_mod,ac,Option.bind_some,read,Option.getD_some]
  rw [leafInputMchg,ByteArray.data_append,Array.toList_append,padRow_append_suf S ci _ _ len]
  exact ar
#print axioms openAllMchg_ansOK
end Lvm.Bip
