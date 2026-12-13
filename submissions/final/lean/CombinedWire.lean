import Subfield32TwinVTwBFast
import Lvm6VBFin

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
namespace Lvm6.CombinedWire
open Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-! ## Compact layout constants for `P17B` (3-level B1: `D = 3, S = 8`, `lanes = 50`, `ks = [6,4,5]`, `lv = [0, 0, 0]`) -/

def VSBcompact := Lvm6.Subfield32.Compact.VSBcompact

theorem VSBcompact_off (h : ¬ V.guard6 = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : flagB = false := by
    unfold flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.Subfield32.Compact.VSBcompact Lvm6.Subfield32.Compact.VSBcompactRaw W.VSoff
  simp [hfl]

/-! ## 2. Query count bound (`≤ qVlvm`) -/

private theorem queries_rep_le (H : ByteArray → Digest) (P : Prims StepC)
    (hseq : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskip : P.skip = fun s k => k s)
    (f : StepC) (c : Nat) (hf : ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) → ((f s k).queries H).length ≤ c + B) :
    ∀ m s k B, (∀ s', ((k s').queries H).length ≤ B) → ((P.rep f m s k).queries H).length ≤ m * c + B
  | 0, s, k, B, hk => by
    simp only [Prims.rep, hskip, Nat.zero_mul, Nat.zero_add]; exact hk s
  | m + 1, s, k, B, hk => by
    simp only [Prims.rep, hseq]
    have h1 := hf s (fun s' => P.rep f m s' k) (m * c + B) (fun s' => queries_rep_le H P hseq hskip f c hf m s' k B hk)
    have h2 : c + (m * c + B) = (m + 1) * c + B := by ring
    omega

private theorem queries_draw_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((Lvm6.Subfield32.Compact.primsC front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [Lvm6.Subfield32.Compact.primsC]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [if_pos hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [if_neg hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((Lvm6.Subfield32.Compact.primsC front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [Lvm6.Subfield32.Compact.primsC, Nat.zero_add]
  cases readField front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((Lvm6.Subfield32.Compact.primsC front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, Lvm6.Subfield32.Compact.primsC, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (Lvm6.Subfield32.Compact.primsC front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_itemC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((Lvm6.Subfield32.Compact.primsC front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (Lvm6.Subfield32.Compact.primsC front levs) rfl rfl ((Lvm6.Subfield32.Compact.primsC front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (Lvm6.Subfield32.Compact.primsC front levs) rfl rfl ((Lvm6.Subfield32.Compact.primsC front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, Lvm6.Subfield32.Compact.primsC, qItemC, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, Lvm6.Subfield32.Compact.primsC, qItemC] using
      queries_rd_le H front levs 8 s (fun s' => (Lvm6.Subfield32.Compact.primsC front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (Lvm6.Subfield32.Compact.primsC front levs) rfl rfl ((Lvm6.Subfield32.Compact.primsC front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (Lvm6.Subfield32.Compact.primsC front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (Lvm6.Subfield32.Compact.primsC front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, Lvm6.Subfield32.Compact.primsC, qItemC]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 64 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 24 := by omega
          rw [Lvm6.CompactB.OProg.queries_bind]
          let tail := Lvm6.Subfield32.Compact.rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openCompressed_queries_le H (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressed (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressed (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
              0 tail.bytes tail.fill s.cursor.ps s.read) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · split
              · simp [OProg.queries]
              · exact hk _
            · simp [OProg.queries]

theorem queries_walkC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((Lvm6.Subfield32.Compact.primsC front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, Lvm6.Subfield32.Compact.primsC, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := Lvm6.CombinedWire.queries_itemC_le H front levs it s
      (fun s' => (Lvm6.Subfield32.Compact.primsC front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => Lvm6.CombinedWire.queries_walkC_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.Subfield32.Compact.VSBcompact Lvm6.Subfield32.Compact.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold Lvm6.Subfield32.Compact.verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := Lvm6.CombinedWire.queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((Lvm6.Subfield32.Compact.primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((Lvm6.Subfield32.Compact.primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

private theorem sim_rep (L : Log) (front : ByteArray) (P : Prims StepC) (Q : ByteArray → Prims NStep)
    (hseqP : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskipP : P.skip = fun s k => k s)
    (hseqQ : ∀ raw, (Q raw).seq = fun a b ns k => a ns fun ns' => b ns' k)
    (hskipQ : ∀ raw, (Q raw).skip = fun ns k => k ns)
    (fc : StepC) (fn : ByteArray → NStep)
    (hstep : ∀ kc kn, ContSim L front kc kn → ContSim L front (fun s => fc s kc) (fun raw ns => fn raw ns (kn raw))) :
    ∀ m kc kn, ContSim L front kc kn →
      ContSim L front (fun s => P.rep fc m s kc) (fun raw ns => (Q raw).rep (fn raw) m ns (kn raw))
  | 0, kc, kn, h => by simpa [Prims.rep, hskipP, hskipQ] using h
  | m + 1, kc, kn, h => by
    simp only [Prims.rep, hseqP, hseqQ]
    exact hstep _ _ (sim_rep L front P Q hseqP hskipP hseqQ hskipQ fc fn hstep m kc kn h)

private theorem sim_rd (L : Log) (front : ByteArray) (levs : List Lev) (w : Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (Lvm6.Subfield32.Compact.primsC front levs).rd w s kc)
      (fun raw ns => (PNT raw levs).rd w ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [Lvm6.Subfield32.Compact.primsC] at hrun
  cases hr : readField front s.cursor.off w with
  | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
  | some bs =>
    rw [hr] at hrun
    obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
    obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
    refine ⟨hFM, hFr, hPref, ?_⟩
    simp only [PNT, PN]
    rw [if_neg (by omega), hex]
    exact hkn

private theorem sim_draw (L : Log) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (Lvm6.Subfield32.Compact.primsC front levs).draw chk upd s kc)
      (fun raw ns => (PNT raw levs).draw chk upd ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [Lvm6.Subfield32.Compact.primsC] at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog, Option.bind_eq_some_iff] at hrun
    obtain ⟨e, he, hrest⟩ := hrun
    split at hrest
    · rename_i hchk
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrest
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [PNT, PN, if_pos hcap, OProg.runLog, he, Option.bind_some]
      rw [if_pos hchk]
      exact hkn
    · simp [OProg.runLog] at hrest
  · simp [OProg.runLog] at hrun

private theorem sim_posRest (L : Log) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ cs kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (Lvm6.Subfield32.Compact.primsC front levs).posRest ht cs s kc)
        (fun raw ns => (PNT raw levs).posRest ht cs ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.posRest, Lvm6.Subfield32.Compact.primsC, PNT, PN] using h
  | c :: cs, kc, kn, h => by
    simp only [Prims.posRest, Lvm6.Subfield32.Compact.primsC, PNT, PN]
    exact sim_draw L front levs tt (addPs ht c) _ _ (sim_posRest L front levs ht cs kc kn h)

private theorem sim_item (L : Log) (front : ByteArray) (levs : List Lev) (it : Item)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (Lvm6.Subfield32.Compact.primsC front levs).item levs it s kc)
      (fun raw ns => (PNT raw levs).item levs it ns (kn raw)) := by
  cases it with
  | E n =>
    exact sim_rep L front (Lvm6.Subfield32.Compact.primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((Lvm6.Subfield32.Compact.primsC front levs).rd 16) (fun raw => (PNT raw levs).rd 16)
      (sim_rd L front levs 16) n kc kn hk
  | K n =>
    exact sim_rep L front (Lvm6.Subfield32.Compact.primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((Lvm6.Subfield32.Compact.primsC front levs).rd 8) (fun raw => (PNT raw levs).rd 8)
      (sim_rd L front levs 8) n kc kn hk
  | cap i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, Lvm6.Subfield32.Compact.primsC] at hrun
    cases hr : readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
    | some bs =>
      rw [hr] at hrun
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
      obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [Prims.item, PNT, PN]
      rw [if_neg (by omega), hex]
      exact hkn
  | B => exact sim_draw L front levs tt keepPs kc kn hk
  | G g => exact sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) keepPs kc kn hk)
  | D n =>
    exact sim_rep L front (Lvm6.Subfield32.Compact.primsC front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((Lvm6.Subfield32.Compact.primsC front levs).draw tt keepPs) (fun raw => (PNT raw levs).draw tt keepPs)
      (sim_draw L front levs tt keepPs) n kc kn hk
  | pos i g =>
    simp only [Prims.item, Lvm6.Subfield32.Compact.primsC, PNT, PN]
    intro s raw opsAll acc hrun
    exact (sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) _ _ _ (sim_posRest L front levs _ _ kc kn hk)))
      { s with cursor := { s.cursor with ps := [] } } raw opsAll acc hrun
  | «open» i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, Lvm6.Subfield32.Compact.primsC] at hrun
    cases hc : s.cursor.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => rw [hc, hf] at hrun; simp [OProg.runLog] at hrun
      | some f =>
        rw [hc, hf] at hrun
        dsimp only at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hcond
          have hiEq : s.openings.size = i := by omega
          have hoffEq : s.cursor.off = f.1 := by omega
          rw [OProg.runLog_bind] at hrun
          obtain ⟨res, hopen, hcont⟩ := Option.bind_eq_some_iff.mp hrun
          cases res with
          | none => simp [OProg.runLog] at hcont
          | some pair =>
            obtain ⟨opened, next⟩ := pair
            dsimp only at hcont
            split at hcont
            · rename_i hallB
              rw [encodeOpeningsFast_eq] at hcont
              split at hcont
              · simp [OProg.runLog] at hcont
              · rename_i hszCond
                have hOutF : (encodeOpenings opened).size = f.2 := by omega
                have hOutRec : (encodeOpenings opened).size =
                    s.cursor.ps.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) := by omega
                obtain ⟨hFM, hFr, hPrefPush, hkn⟩ := hk _ raw opsAll acc hcont
                obtain ⟨hPref, hltAll, hOpsEq⟩ := IsPrefixArr.push_eq hPrefPush
                obtain ⟨hposEq, hOk⟩ := openCompressed_runLog_ok L (ht - capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) 0
                  (Lvm6.Subfield32.Compact.rowRecoveryOf front s.read.input s.cursor.acc i).bytes (Lvm6.Subfield32.Compact.rowRecoveryOf front s.read.input s.cursor.acc i).fill
                  s.cursor.ps s.read opened next hopen
                have hlt3 : i < 3 := by
                  have : opsAll.size = 3 := by
                    have := congrArg List.length hFr.1
                    simpa [frameSizes] using this
                  omega
                have hFrameRaw : raw.extract f.1 (f.1 + f.2) = encodeOpenings opened := by
                  rw [hFr.2 i hlt3 f hf, ← hiEq, hOpsEq]
                have hfBound : f.1 + f.2 ≤ raw.size := by
                  rw [hFM.2.1]
                  have : i < 3 := hlt3
                  interval_cases i <;> simp [frames] at hf <;> subst hf <;> decide
                have hall : ∀ o ∈ opened,
                    PrefixOk L (8 * min (occL levs ht wd) wd) (ht - capOfL levs ht wd) o ∧
                    o.position < 2 ^ ht ∧
                    capHitFront front co ht (capOfL levs ht wd) o.position o.current = true := by
                  intro o ho
                  have h1 := List.all_eq_true.mp hallB o ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact ⟨hOk o ho, h1.1.2, h1.2⟩
                refine ⟨hFM, hFr, hPref, ?_⟩
                simp only [Prims.item, PNT, hc]
                have hopenRun := openNT_of_prefixes L front raw hFM co ht (capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) opened f.1
                  (fun off' os => kn raw { s.cursor with
                    off := off'
                    acc := .rows i s.cursor.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd) os :: s.cursor.acc })
                  hall (by rw [hOutF]; exact hfBound) (by rw [hOutF]; exact hFrameRaw)
                rw [hposEq, ← hoffEq] at hopenRun
                rw [hopenRun]
                have hlenEq : opened.length = s.cursor.ps.length := by
                  have := congrArg List.length hposEq; simpa using this
                rw [hlenEq, ← hOutRec]
                exact hkn
            · simp [OProg.runLog] at hcont

theorem sim_walk (L : Log) (front : ByteArray) (levs : List Lev) :
    ∀ sched kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (Lvm6.Subfield32.Compact.primsC front levs).walk levs sched s kc)
        (fun raw ns => (PNT raw levs).walk levs sched ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.walk, Lvm6.Subfield32.Compact.primsC, PNT, PN] using h
  | it :: rest, kc, kn, h => by
    simp only [Prims.walk, Lvm6.Subfield32.Compact.primsC, PNT, PN]
    exact sim_item L front levs it _ _ (Lvm6.CombinedWire.sim_walk L front levs rest kc kn h)

/-- Helper: replay `Lvm6.Subfield32.Compact.verifyCompactWith` for an abstract decision function `F` (avoids unfolding `Lvm6.Subfield32.Fast.FBcB`). -/
theorem verifyCompactWith_replays (L : Log) (F : ByteArray → List NV → Bool) (vk c : Digest) (front payload : Proof)
    (dec : Decoded)
    (hfrontB1 : front.extract 8 16 = putLE64 1)
    (hver : (Lvm6.Subfield32.Compact.verifyCompactWith (toVB P17B) F vk c front payload).runLog L =
      some (some dec)) :
    let raw := dec.1
    isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
      FrontMatches front raw ∧
      (Lvm.u64At raw 8 == 1) = true ∧
      (VS6MT Cert.magicB (toVB P17B) F vk c raw).runLog L = some true := by
  obtain ⟨raw, opsAll, acc⟩ := dec
  unfold Lvm6.Subfield32.Compact.verifyCompactWith at hver
  split at hver
  · rename_i hfront
    dsimp only at hver
    split at hver
    · rename_i hhdr
      simp only [OProg.runLog, Option.bind_eq_some_iff] at hver
      obtain ⟨e₀, he₀, e₁, he₁, hwalk⟩ := hver
      have hfin : ContSim L front (finishC front F)
          (fun raw' ns => .ret (F raw' ns.acc && decide (raw'.size ≤ ns.off))) := by
        intro s raw' ops' acc' hrun
        unfold finishC at hrun
        rw [weaveFast_eq] at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hokF
          dsimp only at hrun
          simp only [OProg.runLog, Option.some.injEq] at hrun
          split at hrun
          · rename_i hFB
            have hEq : (weave front s.openings, s.openings, s.cursor.acc) = (raw', ops', acc') :=
              Option.some.inj hrun
            have hrw : raw' = weave front s.openings := (congrArg Prod.fst hEq).symm
            have hops : ops' = s.openings := (congrArg (fun x => x.2.1) hEq).symm
            have haccEq : acc' = s.cursor.acc := (congrArg (fun x => x.2.2) hEq).symm
            subst hops
            have hsizes : s.openings.toList.map ByteArray.size = frameSizes := by
              by_contra hne; exact hokF (Or.inl hne)
            have hoff : s.cursor.off = XB.pzB := by
              by_contra hne; exact hokF (Or.inr (Or.inl hne))
            obtain ⟨hFM, hFr⟩ := weave_matches front s.openings hfront.1 hsizes
            rw [hrw]
            refine ⟨hFM, hFr, ⟨le_refl _, fun _ _ => rfl⟩, ?_⟩
            simp [OProg.runLog, hFB, hFM.2.1, hoff]
          · cases hrun
      obtain ⟨hFM, -, -, hdrive⟩ := Lvm6.CombinedWire.sim_walk L front (toVB P17B).levs (toVB P17B).sched _ _ hfin
        _ raw opsAll acc hwalk
      have hreg0 : raw.extract 0 11192 = front.extract 0 11192 :=
        hFM.2.2 (0, 11192, 0) (by simp [regions])
      have hhl : V.hdrLen (toVB P17B) = 824 := rfl
      have hhdrRaw : raw.extract 0 (V.hdrLen (toVB P17B)) = front.extract 0 (V.hdrLen (toVB P17B)) := by
        have h1 := Lvm6.CompactB.ByteArray.extract_extract raw 0 0 11192 824 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := Lvm6.CompactB.ByteArray.extract_extract front 0 0 11192 824 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1 h2
        rw [hhl, ← h1, hreg0, h2]
      have hrawB1 : raw.extract 8 16 = putLE64 1 := by
        have h1 := Lvm6.CompactB.ByteArray.extract_extract raw 0 8 11192 8 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := Lvm6.CompactB.ByteArray.extract_extract front 0 8 11192 8 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.zero_add] at h1 h2
        rw [← h1, hreg0, h2, hfrontB1]
      have hbyteB1 : ∀ k < 8, raw.get! (8 + k) = (putLE64 1).get! k := fun k hk => by
        have h1 : (raw.extract 8 16).data.toList[k]! = (putLE64 1).data.toList[k]! := by rw [hrawB1]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!] at h1 ⊢
        have hrSz : raw.data.size = 95296 := hFM.2.1
        rw [getElem!_pos _ k (by simp [hrSz]; omega), List.getElem_take, List.getElem_drop,
            getElem!_pos (putLE64 1).data.toList k (by simp [putLE64]; omega)] at h1
        rw [getElem!_pos raw.data (8 + k) (by omega), getElem!_pos (putLE64 1).data k (by simp [putLE64]; omega)]
        simpa using h1
      have hb1Raw : (Lvm.u64At raw 8 == 1) = true := by
        unfold Lvm.u64At
        dsimp only
        rw [hbyteB1 0 (by decide), hbyteB1 1 (by decide), hbyteB1 2 (by decide), hbyteB1 3 (by decide),
            hbyteB1 4 (by decide), hbyteB1 5 (by decide), hbyteB1 6 (by decide), hbyteB1 7 (by decide)]
        decide
      have h7raw : raw.data.getD 7 0 = 0x03 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h7 := List.all_eq_true.mp hokRaw.1.1.1.1.1 7 (by decide)
        simp only [beq_iff_eq] at h7
        have hg := V.get7_extract raw 824 (by decide) (by rw [hFM.2.1]; decide)
        rw [hg] at h7
        simpa [Cert.magicB] using h7
      have h0raw : raw.data.getD 0 0 = 0x53 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h0 := List.all_eq_true.mp hokRaw.1.1.1.1.1 0 (by decide)
        simp only [beq_iff_eq] at h0
        have hg0 : (raw.extract 0 824).get! 0 = raw.data.getD 0 0 := by
          have hszR : raw.data.size = 95296 := hFM.2.1
          show (raw.extract 0 824).data[0]! = raw.data.getD 0 0
          rw [ByteArray.data_extract, getElem!_pos _ 0 (by simp [hszR]), Array.getElem_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
          rfl
        rw [hg0] at h0
        simpa [Cert.magicB] using h0
      have hSraw : isS raw = true := by unfold isS; rw [h0raw]; decide
      have hBraw : Cert.isB raw = true := by unfold Cert.isB; rw [h7raw]; decide
      refine ⟨hSraw, hBraw, hFM.2.1, hFM, hb1Raw, ?_⟩
      unfold VS6MT
      rw [if_pos (by rw [hFM.2.1, hhl]; decide), hhdrRaw, if_pos hhdr]
      simp only [OProg.runLog, he₀, Option.bind_some, he₁]
      exact hdrive
    · simp [OProg.runLog] at hver
  · simp [OProg.runLog] at hver

open Lvm.FST Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (hcap : PhBTab.capInB = true) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    VT (schemeBU Φ vk (Lvm6.Subfield32.SpecB.progB iBdep tyCdep) (Lvm6.VB.ok₂ vk)) (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB P17B) vk (Lvm6.Subfield32.SpecB.progB iBdep tyCdep)) (fun _ => true) c π := by
  refine V_schemeBU_T_gen Φ vk (Lvm6.Subfield32.SpecB.progB iBdep tyCdep) (Lvm6.VB.ok₂ vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, Lvm6.VB.u64At_take]
  unfold Lvm6.VB.ok₂
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

/-- **Main truncated replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `Lvm6.CombinedWire.VSBcompact` on log `L`
has one of the sizes `sizesBC` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.FST.VT (schemeBU ...)` on `L`. -/
theorem VSBcompact_replaysT (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    π.size ∈ sizesBC ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.FST.VT (Cert.schemeBU Φ vk (Lvm6.Subfield32.SpecB.progB iBdep tyCdep) (Lvm6.VB.ok₂ vk)) (fun _ => true) c raw).runLog L = some true := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.Subfield32.Compact.VSBcompact Lvm6.Subfield32.Compact.VSBcompactRaw at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := Lvm6.CombinedWire.verifyCompactWith_replays L (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && PhBTab.capInB && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep = Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
            rw [eval11_plans]
            have e1 : Lvm6.Subfield32.Fast.FBcB iBfast base6.P.eval8 tyFfastB pwSdep = Lvm6.Subfield32.Fast.FBc iBdep base6.P.eval8 tyFfast := by
              rw [Lvm6.Subfield32.Fast.FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) base6.P.eval8 (instOkB_dep hf'.1.1) tyFfast
              (fun x o => by rw [tyFfast, claimsBFF_eq base6.Ti (instOkB_dep hf'.1.1 x).str hf'.2]; exact tyFdep_dec x o) π' acc
          have hspec : (VS6MT Cert.magicB (toVB P17B) (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [VS6MT_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay ((Lvm6.Subfield32.SpecB.progB iBdep tyCdep) x) acc.reverse)
            (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [Lvm6.CombinedWire.combined_schemeBU_eq Φ vk hf'.1.2 c dec.1 h.2.2.2.2.1]
          exact replay_refinesMT Cert.magicB (toVB P17B) vk (Lvm6.Subfield32.SpecB.progB iBdep tyCdep) L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CombinedWire
