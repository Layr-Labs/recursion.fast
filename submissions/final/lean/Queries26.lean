import Candidate26
set_option autoImplicit false
set_option maxHeartbeats 1728000
set_option maxRecDepth 120000
namespace Wide.Queries
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
open Multiproof.TruncatedMerkle
def qItemCwide (levs : List Lev) : Lvm6.V.Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1728

def qSchedCwide (levs : List Lev) (s : List Lvm6.V.Item) : Nat :=
  (s.map (qItemCwide levs)).sum

theorem qSchedCwide_P17Bwide : 2 + qSchedCwide (levsB P17Bwide) (sched6B P17Bwide) ≤ qVlvm := by
  decide +kernel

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
    (((primsCwide front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [primsCwide]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [ite_eq_left hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [ite_eq_right hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsCwide front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [primsCwide, Nat.zero_add]
  cases readFieldwide front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsCwide front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, primsCwide, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (primsCwide front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_itemC_lewide (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Lvm6.V.Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsCwide front levs).item levs item s k).queries H).length ≤ qItemCwide levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemCwide] using
      queries_rep_le H (primsCwide front levs) rfl rfl ((primsCwide front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemCwide] using
      queries_rep_le H (primsCwide front levs) rfl rfl ((primsCwide front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, primsCwide, qItemCwide, Nat.zero_add]
    cases readFieldwide front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemCwide] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, primsCwide, qItemCwide] using
      queries_rd_le H front levs 8 s (fun s' => (primsCwide front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemCwide] using
      queries_rep_le H (primsCwide front levs) rfl rfl ((primsCwide front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemCwide]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (primsCwide front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (primsCwide front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, primsCwide, qItemCwide]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frameswide[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 64 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 26 := by omega
          rw [Lvm6.CompactB.OProg.queries_bind]
          let tail := rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openCompressed_queries_le H (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1728 := by nlinarith
          have hq1728 : (OProg.queries H (openCompressed (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1728 := hq.trans hmul
          apply Nat.add_le_add hq1728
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

theorem queries_walkC_lewide (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Lvm6.V.Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsCwide front levs).walk levs sched s k).queries H).length ≤ qSchedCwide levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, primsCwide, qSchedCwide, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedCwide, List.map_cons, List.sum_cons]
    have h1 := queries_itemC_lewide H front levs it s
      (fun s' => (primsCwide front levs).walk levs rest s' k) (qSchedCwide levs rest + B)
      (fun s' => queries_walkC_lewide H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedCwide, Nat.add_assoc])

theorem queries_VSBcompactwide (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBcompactRawwide vk c π).queries H).length ≤ qVlvm := by
  unfold VSBcompactRawwide
  generalize (FBcBwide iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWithwide
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_lewide H front (toVB P17Bwide).levs (toVB P17Bwide).sched
              ⟨⟨V.hdrLen (toVB P17Bwide), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17Bwide))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishCwide front F) 0
              (fun s' => by unfold finishCwide; split <;> simp [OProg.queries])
            have h2 := qSchedCwide_P17Bwide
            change ((primsCwide front (levsB P17Bwide)).walk (levsB P17Bwide) (sched6B P17Bwide) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsCwide front (levsB P17Bwide)).walk (levsB P17Bwide) (sched6B P17Bwide) _ _ |>.queries H).length ≤
                qSchedCwide (levsB P17Bwide) (sched6B P17Bwide) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]


theorem full_bound (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Wide.Front.vs vk c π).queries H).length ≤ qVlvm :=
  Lvm6.Cert.queries_VScU3 VSBcompactRawwide queries_VSBcompactwide H vk c π
end Wide.Queries
