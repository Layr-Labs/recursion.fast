import UnifiedReader
import UnifiedMachine

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 6000000

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.XSpec
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word

attribute [local irreducible] entryK storeM


open private Lvm6.Inner4Ary.XFront.tab4_length from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.tab4_getD from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.eOfBytes_rdE2 from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XFront.chalOf_rdE2 from Lvm6Inner4XFront
open private Lvm6.Inner4Ary.XSpec.forall₂_getElem4 from Lvm6Inner4XSpec

def proofSize := 166408
def chainSize := messages.length + 1
def sources := srcsAux4 shape.levels schedule headerBytes 1
def startEvent := 5676
def query (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (message p).1 ((message p).1 + (message p).2)

theorem chain_checked : messages.all (msgOk4 proofSize) = true ∧
    chainSize = 1182 ∧ proofSize < 2 ^ 32 := by decide +kernel

theorem chain_sem {pz pL nCh : ℕ} {msgs : List (ℕ × ℕ)} {msg : ℕ → ℕ × ℕ}
    {fsQ : Proof → ℕ → Digest → ByteArray}
    (hpL : pL = posL pz) (hnCh : nCh = msgs.length + 1) (hnLe : nCh < 2 ^ 11) (hpz : pz < 2 ^ 32)
    (hmsg : ∀ p, msg p = msgs.getD (p - 1) (0, 0))
    (hfsQ : ∀ π p a, fsQ π p a = if p = 0 then Lvm.FS.toQ V.q06
      else Lvm.digestBytes a ++ π.extract (msg p).1 ((msg p).1 + (msg p).2))
    (hok : msgs.all (msgOk4 pz) = true)
    (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    let s' := semXIR (extractorInput c π L).toArray (chainIR pL nCh (tab4 msg nCh) sd6) s
    (∀ p < nCh, ∀ d, fmAns (fsQ π) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < chB ∨ chEnd ≤ x) → rd s'.M x = rd s.M x := by
  have hmsgOk : ∀ {p}, 0 < p → p < nCh →
      (msg p).1 % 8 = 0 ∧ (msg p).2 % 8 = 0 ∧ (msg p).1 + (msg p).2 ≤ pz ∧ 32 + (msg p).2 ≤ queryCap := by
    intro p hp0 hpN
    have hl : p - 1 < msgs.length := by omega
    have h := List.all_eq_true.mp hok _ (List.getElem_mem hl)
    rw [hmsg p, List.getD_eq_getElem _ _ hl]
    simp only [msgOk4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hmsgCap : ∀ p, 32 + (msg p).2 ≤ queryCap := fun p => by
    rw [hmsg p]
    by_cases h : p - 1 < msgs.length
    · rw [List.getD_eq_getElem _ _ h]
      have h' := List.all_eq_true.mp hok _ (List.getElem_mem h)
      simp only [msgOk4, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.2
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  have hT : ∀ p d, 0 < p → stateIn (fsQ π p d) = some d := fun p d hp0 => by
    have hc := hmsgCap p
    have hd : (fsQ π p d).data.toList = d.toList ++ (π.extract (msg p).1 ((msg p).1 + (msg p).2)).data.toList := by
      rw [hfsQ, if_neg (by omega), ByteArray.data_append, Array.toList_append]; rfl
    have hz : (fsQ π p d).size = 32 + (π.extract (msg p).1 ((msg p).1 + (msg p).2)).size := by
      rw [hfsQ, if_neg (by omega), ByteArray.size_append, digestBytes_size]
    generalize msg p = m at hc hd hz
    have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by rw [ByteArray.size_extract]; omega
    generalize fsQ π p d = q at hd hz ⊢
    have hl : q.data.toList.length = q.size := Array.length_toList
    rw [stateIn, if_pos ⟨by omega, by omega⟩]
    refine congrArg some (Vector.ext fun i hi => ?_)
    rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
      List.getElem_append_left (by simp; omega), Vector.getElem_toList]
  have htabW : TabW (extractorInput c π L).toArray (fsQ π) nCh (tab4 msg nCh) := by
    refine ⟨Lvm6.Inner4Ary.XFront.tab4_length msg nCh, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
    · rw [Lvm6.Inner4Ary.XFront.tab4_getD msg nCh hpN (by norm_num), tabEnt4, if_neg (by omega)]
      show (toWord (5 + (msg p).1 / 8)).toNat < 2 ^ 62
      have : (msg p).1 ≤ pz := by
        by_cases hp : p < nCh
        · have := (hmsgOk hp0 hp).2.2.1; omega
        · rw [hmsg p, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      rw [toNat_toWord (by omega)]; omega
    · obtain ⟨ho, hl, hol, _⟩ := hmsgOk hp0 hpN'
      have e0 := Lvm6.Inner4Ary.XFront.tab4_getD msg nCh hpN (k := 0) (by norm_num)
      have e1 := Lvm6.Inner4Ary.XFront.tab4_getD msg nCh hpN (k := 1) (by norm_num)
      rw [Nat.add_zero] at e0
      rw [e0, e1, tabEnt4, if_neg (by omega)]
      have hz : (fsQ π p d).size = 32 + (msg p).2 := by
        rw [hfsQ, if_neg (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
      refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
      rw [hz] at hj
      have hdata : (fsQ π p d).data.toList = d.toList ++ (π.extract (msg p).1 ((msg p).1 + (msg p).2)).data.toList := by
        rw [hfsQ, if_neg (by omega), ByteArray.data_append, Array.toList_append]; rfl
      rw [hdata, packBytes_appendK _ _ (k := 4) (by simp)]
      show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD ((toWord (5 + (msg p).1 / 8)).toNat + (j - 4)) 0
      split_ifs with h4
      · rfl
      · generalize msg p = m at ho hl hol hj ⊢
        obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
        obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
        rw [ha] at hol ⊢; rw [hn] at hol hj ⊢
        rw [toNat_toWord (by omega), getD_toArray,
          show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
          tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0,
          extract_words π (by omega) (by omega)]
  have hwf := wf_chainIR pL nCh (tab4 msg nCh) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := pL) c π L (by rw [hpL]; exact hs_posL hs) hq ht (N := nCh)
    (by omega) htabW (by rw [hfsQ, if_pos rfl]; exact seedOK_sd6 _) (st₀ := zeroDL) (by rw [hfsQ, if_pos rfl]; rfl) s hM hsz
  have hhasOut_st : ∀ (a : ℕ) (ws : List Word), hasOut (storesIR a ws) = false := by
    intro a ws; induction ws generalizing a with
    | nil => rfl
    | cons w ws ih => simp [storesIR, hasOut, ih]
  refine ⟨fun p hpN a ha m hm => ?_, inv_sem _ hwf hM,
    sem_o _ _ s (by
      simp only [chainIR, cntIR, cntBody, readAt, wordIR, lenIR, qryIR, ansIR, lastIR, recIR,
        recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, hasOut, hhasOut_st, sd6,
        Bool.or_self, Bool.or_false, Bool.false_or]),
    size_sem .., hheap⟩
  have hsc := scanC_answers (N := nCh) (st₀ := zeroDL) hT nh hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nCh) (st₀ := zeroDL) (L := L) (T := fsQ π) hT nh).1
  have hpl : p < (scanC (fsQ π) nCh zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQ π) nCh zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans p hpl m hm, hg]

private theorem chain4_sem_exists {pz pL nCh n' : ℕ} (same : nCh = n') {msgs : List (ℕ × ℕ)} {msg : ℕ → ℕ × ℕ}
    {fsQ : Proof → ℕ → Digest → ByteArray}
    (hpL : pL = posL pz) (hnCh : nCh = msgs.length + 1) (hnLe : nCh < 2 ^ 11) (hpz : pz < 2 ^ 32)
    (hmsg : ∀ p, msg p = msgs.getD (p - 1) (0, 0))
    (hfsQ : ∀ π p a, fsQ π p a = if p = 0 then Lvm.FS.toQ V.q06
      else Lvm.digestBytes a ++ π.extract (msg p).1 ((msg p).1 + (msg p).2))
    (hok : msgs.all (msgOk4 pz) = true)
    (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    ∃ s' : St, semXIR (extractorInput c π L).toArray (chainIR pL nCh (tab4 msg nCh) sd6) s = s' ∧
    (∀ p < n', ∀ d, fmAns (fsQ π) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0) ∧
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    ∀ x, regs ≤ x → (x < chB ∨ chEnd ≤ x) → rd s'.M x = rd s.M x := by
  subst n'
  exact ⟨_, rfl, chain_sem hpL hnCh hnLe hpz hmsg hfsQ hok c π L hs hq ht nh s hM hsz⟩


private theorem wrap_chain {I : Array Word} {a b c d e f g : XIR} {s₀ s2 : St}
    (eq : semXIR I b (semXIR I a s₀) = s2) :
    semXIR I (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))) s₀ =
      semXIR I g (semXIR I f (semXIR I e (semXIR I d (semXIR I c s2)))) := by
  simp only [semXIR_seq, eq]

def copies (l0Smp l1Smp : ℕ) : List (Bool × ℕ × ℕ) :=
  ((List.range 8).flatMap fun k =>
    [(true, ansB + 4 * (l0Smp + 2 * k), FDep4.ch 0 k),
     (true, ansB + 4 * (l0Smp + 2 * k) + 1, FDep4.ch 0 k + 1),
     (true, ansB + 4 * (l0Smp + 2 * k + 1), FDep4.ch 0 k + 2),
     (true, ansB + 4 * (l0Smp + 2 * k + 1) + 1, FDep4.ch 0 k + 3)]) ++
  ((List.range 5).flatMap fun k =>
    [(true, ansB + 4 * (l1Smp + 2 * k), FDep4.ch 1 k),
     (true, ansB + 4 * (l1Smp + 2 * k) + 1, FDep4.ch 1 k + 1),
     (true, ansB + 4 * (l1Smp + 2 * k + 1), FDep4.ch 1 k + 2),
     (true, ansB + 4 * (l1Smp + 2 * k + 1) + 1, FDep4.ch 1 k + 3)])

theorem copies_facts (l0Smp l1Smp : ℕ) (hl0 : l0Smp < 1200) (hl1 : l1Smp < 1200) :
    (copies l0Smp l1Smp).length = 52 ∧
    (∀ e ∈ copies l0Smp l1Smp, e.1 = true ∧ chB ≤ e.2.1 ∧ e.2.1 < chEnd ∧
      33554432 ≤ e.2.2 ∧ e.2.2 < 33554688) ∧
    ((copies l0Smp l1Smp).map fun e => e.2.2).Nodup := by
  refine ⟨by simp [copies], ?_, ?_⟩
  · intro e he
    simp only [copies, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by simp only [ansB, chB]; omega, by simp only [ansB, chEnd]; omega,
      by simp only [FDep4]; omega, by simp only [FDep4]; omega⟩
  · have hdsts : (copies l0Smp l1Smp).map (fun e => e.2.2) =
        ((List.range 8).flatMap fun k => [FDep4.ch 0 k, FDep4.ch 0 k + 1, FDep4.ch 0 k + 2, FDep4.ch 0 k + 3]) ++
        ((List.range 5).flatMap fun k => [FDep4.ch 1 k, FDep4.ch 1 k + 1, FDep4.ch 1 k + 2, FDep4.ch 1 k + 3]) := by
      simp [copies, List.map_flatMap]
    rw [hdsts]; decide +kernel

private def capIdxOk4 (tgt : ℕ) : ℕ → List Src4 → Bool
  | _, [] => true
  | j, s :: r =>
    (match s with | .cap _ _ 20 _ => j == tgt | _ => true) && capIdxOk4 tgt (j + 1) r

private theorem capIdxOk4_spec (tgt : ℕ) :
    ∀ (base : ℕ) (xs : List Src4), capIdxOk4 tgt base xs = true →
      ∀ k (hk : k < xs.length), match xs[k] with | .cap _ _ 20 _ => base + k = tgt | _ => True
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, s :: r, h, 0, _ => by
      simp only [capIdxOk4, Bool.and_eq_true] at h
      cases s with
      | cap i co ht lb =>
        by_cases h20 : ht = 20
        · subst h20; simpa using h.1
        · cases ht with
          | zero => trivial
          | succ n =>
            match n with
            | 19 => exact absurd rfl h20
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 => trivial
      | rd _ _ | smp _ | open4 _ => trivial
  | base, _ :: r, h, k + 1, hk => by
      simp only [capIdxOk4, Bool.and_eq_true] at h
      have ih := capIdxOk4_spec tgt (base + 1) r h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem start_eq {π : Proof} {L : Log} {h : List Ev} {N₀ : ℕ} {w1 : LeanVM.Protocol.Compile.Word}
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    (hcap : h[N₀ + 65]? = some (.commit 20 64 w1)) : N₀ = startEvent := by
  have hall : capIdxOk4 5741 0 sources = true := by decide +kernel
  have hlt : N₀ + 65 < h.length := by
    cases lt_or_ge (N₀ + 65) h.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hcap
  have hlen : sources.length = h.length := hfor.length_eq
  have hrel := Lvm6.Inner4Ary.XSpec.forall₂_getElem4 hfor (N₀ + 65) (by omega) hlt
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcap
  rw [hcap] at hrel
  have hsp := capIdxOk4_spec 5741 0 sources hall (N₀ + 65) (by omega)
  cases hs : sources[N₀ + 65] with
  | cap i co ht lb =>
    rw [hs] at hrel hsp
    rcases hrel with ⟨hht, _⟩
    subst hht
    simp only [Nat.zero_add] at hsp
    unfold startEvent; omega
  | rd _ _ | smp _ | open4 _ => rw [hs] at hrel; exact False.elim hrel

private def checkSlice4 (f : ℕ → Src4 → Bool) : ℕ → List Src4 → Bool
  | _, [] => true
  | j, x :: r => f j x && checkSlice4 f (j + 1) r

private theorem checkSlice4_spec (f : ℕ → Src4 → Bool) :
    ∀ (base : ℕ) (xs : List Src4), checkSlice4 f base xs = true →
      ∀ k (hk : k < xs.length), f (base + k) xs[k] = true
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, _ :: _, h, 0, _ => by
      simp only [checkSlice4, Bool.and_eq_true] at h
      simpa using h.1
  | base, _ :: r, h, k + 1, hk => by
      simp only [checkSlice4, Bool.and_eq_true] at h
      have ih := checkSlice4_spec f (base + 1) r h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private def whirPred4 (l0Smp l1Smp hiOff sOff idx : ℕ) (s : Src4) : Bool :=
  if idx < 56 then
    if idx % 7 == 5 then s == .smp (l0Smp + 2 * (idx / 7))
    else if idx % 7 == 6 then s == .smp (l0Smp + 2 * (idx / 7) + 1)
    else true
  else if idx < 64 then
    s == .rd (hiOff + 16 * (idx - 56)) 16
  else if 106 ≤ idx && idx < 141 then
    if (idx - 106) % 7 == 5 then s == .smp (l1Smp + 2 * ((idx - 106) / 7))
    else if (idx - 106) % 7 == 6 then s == .smp (l1Smp + 2 * ((idx - 106) / 7) + 1)
    else true
  else if 141 ≤ idx && idx < 658 then
    s == .rd (sOff + 16 * (idx - 141)) 16
  else true

private theorem srcs_whir_of_check {xs : List Src4} {N0 l0Smp l1Smp hiOff sOff : ℕ}
    (hlen : 658 ≤ (xs.drop N0).length)
    (hchk : checkSlice4 (whirPred4 l0Smp l1Smp hiOff sOff) 0 (xs.drop N0) = true) :
    ((List.range 8).all fun k =>
      xs[N0 + 7 * k + 5]? == some (.smp (l0Smp + 2 * k)) &&
      xs[N0 + 7 * k + 6]? == some (.smp (l0Smp + 2 * k + 1))) &&
    ((List.range 8).all fun k =>
      xs[N0 + 56 + k]? == some (.rd (hiOff + 16 * k) 16)) &&
    ((List.range 5).all fun k =>
      xs[N0 + 106 + 7 * k + 5]? == some (.smp (l1Smp + 2 * k)) &&
      xs[N0 + 106 + 7 * k + 6]? == some (.smp (l1Smp + 2 * k + 1))) &&
    ((List.range 517).all fun k =>
      xs[N0 + 106 + 35 + k]? == some (.rd (sOff + 16 * k) 16)) = true := by
  have hat : ∀ j (hj : j < 658),
      ∃ s, xs[N0 + j]? = some s ∧ whirPred4 l0Smp l1Smp hiOff sOff j s = true := by
    intro j hj
    have hj' : j < (xs.drop N0).length := lt_of_lt_of_le hj hlen
    refine ⟨(xs.drop N0)[j]'hj', ?_, ?_⟩
    · rw [← List.getElem?_drop, List.getElem?_eq_getElem hj']
    · simpa using checkSlice4_spec (whirPred4 l0Smp l1Smp hiOff sOff) 0 (xs.drop N0) hchk j hj'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩, fun k hk => ?_⟩
  · constructor
    · obtain ⟨s, hs, hp⟩ := hat (7 * k + 5) (by omega)
      rw [show N0 + 7 * k + 5 = N0 + (7 * k + 5) by omega, hs]
      have hd : (7 * k + 5) / 7 = k := by omega
      have hm : (7 * k + 5) % 7 = 5 := by omega
      simp only [whirPred4, show 7 * k + 5 < 56 by omega, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (7 * k + 6) (by omega)
      rw [show N0 + 7 * k + 6 = N0 + (7 * k + 6) by omega, hs]
      have hd : (7 * k + 6) / 7 = k := by omega
      have hm : (7 * k + 6) % 7 = 6 := by omega
      simp only [whirPred4, show 7 * k + 6 < 56 by omega, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (56 + k) (by omega)
    rw [show N0 + 56 + k = N0 + (56 + k) by omega, hs]
    simp only [whirPred4, show ¬ (56 + k < 56) by omega, show 56 + k < 64 by omega,
      ↓reduceIte, show 56 + k - 56 = k by omega, beq_iff_eq] at hp
    rw [hp]
  · constructor
    · obtain ⟨s, hs, hp⟩ := hat (106 + 7 * k + 5) (by omega)
      rw [show N0 + 106 + 7 * k + 5 = N0 + (106 + 7 * k + 5) by omega, hs]
      have hd : (106 + 7 * k + 5 - 106) / 7 = k := by omega
      have hm : (106 + 7 * k + 5 - 106) % 7 = 5 := by omega
      simp only [whirPred4, show ¬ (106 + 7 * k + 5 < 56) by omega, show ¬ (106 + 7 * k + 5 < 64) by omega,
        show 106 ≤ 106 + 7 * k + 5 by omega, show 106 + 7 * k + 5 < 141 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (106 + 7 * k + 6) (by omega)
      rw [show N0 + 106 + 7 * k + 6 = N0 + (106 + 7 * k + 6) by omega, hs]
      have hd : (106 + 7 * k + 6 - 106) / 7 = k := by omega
      have hm : (106 + 7 * k + 6 - 106) % 7 = 6 := by omega
      simp only [whirPred4, show ¬ (106 + 7 * k + 6 < 56) by omega, show ¬ (106 + 7 * k + 6 < 64) by omega,
        show 106 ≤ 106 + 7 * k + 6 by omega, show 106 + 7 * k + 6 < 141 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (141 + k) (by omega)
    rw [show N0 + 106 + 35 + k = N0 + (141 + k) by omega, hs]
    simp only [whirPred4, show ¬ (141 + k < 56) by omega, show ¬ (141 + k < 64) by omega,
      show ¬ (141 + k < 141) by omega, show 141 ≤ 141 + k by omega, show 141 + k < 658 by omega,
      decide_true, decide_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      show 141 + k - 141 = k by omega, beq_iff_eq] at hp
    rw [hp]

private theorem sources_whir_ok :
    ((List.range 8).all fun k =>
      sources[startEvent + 7 * k + 5]? == some (.smp (1102 + 2 * k)) &&
      sources[startEvent + 7 * k + 6]? == some (.smp (1102 + 2 * k + 1))) &&
    ((List.range 8).all fun k =>
      sources[startEvent + 56 + k]? == some (.rd (68864 + 16 * k) 16)) &&
    ((List.range 5).all fun k =>
      sources[startEvent + 106 + 7 * k + 5]? == some (.smp (1158 + 2 * k)) &&
      sources[startEvent + 106 + 7 * k + 6]? == some (.smp (1158 + 2 * k + 1))) &&
    ((List.range 517).all fun k =>
      sources[startEvent + 106 + 35 + k]? == some (.rd (134088 + 16 * k) 16)) = true :=
  srcs_whir_of_check (by decide +kernel) (by decide +kernel)

theorem front_sem {c : Digest} {π : Proof} {L : Log} {h : List Ev}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 65]? = some (.commit 20 64 w1))
    (hrs0 : ∀ k < 8, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 8, ∃ x : E, h[N₀ + 56 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 5, ∃ c c' : E, h[N₀ + 106 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 106 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 517, ∃ x : E, h[N₀ + 106 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : logBase + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray front s₀
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 194, rdK sf.M (rows + 194 * p + t) = (word4Of L (π.extract 952 3000) 22 1552 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 68992 71040) 20 512 p).getD t 0) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  have hN0 : N₀ = startEvent := start_eq hfor hcap1
  subst hN0
  set I := (extractorInput c π L).toArray
  have hDom : RdDom logWord c π L := ⟨hs_posL hs, hq, ht⟩
  obtain ⟨hSrt, hCov, hAll⟩ := idxIR4_sorted (bX := logBase) (pL := logWord)
    (by decide) (by decide) (by decide) c π L (hs_posL hs) hq ht s₀ hM₀ hsz₀
  set s1 := semXIR I (idxIR4 logBase logWord) s₀
  let Xi : ℕ → Word := fun a => rd s1.M (logBase + a)
  have hSorted : Sorted4 logWord I L Xi := ⟨hSrt, hCov, hAll⟩
  have hXs1 : ∀ a < L.length, rd s1.M (logBase + a) = Xi a := fun _ _ => rfl
  have hM1 : Inv s1.M := inv_sem I (wf_idxIR4 ..) hM₀
  have hO1 : s1.o = #[] := (sem_o I _ s₀ (by
    simp [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, readAt, hasOut])).trans hO₀
  have hS1 : s1.M.size = s₀.M.size := size_sem ..
  obtain ⟨s2, hs2, hcAns, hM2, hO2, hS2, hfr2⟩ := chain4_sem_exists (msgs := messages) (fsQ := query) (nCh := chainSize) (msg := message) chain_checked.2.1 layout.1 rfl
    (by rw [chain_checked.2.1]; decide)
    chain_checked.2.2 (fun _ => rfl) (fun _ _ _ => rfl) chain_checked.1 c π L hs hq ht nh s1 hM1
    (by rw [hS1]; simp only [chEnd, logBase] at hsz₀ ⊢; omega)
  have hXs2 : ∀ a < L.length, rd s2.M (logBase + a) = Xi a := fun a ha =>
    (hfr2 _ (by simp only [logBase, regs]; omega) (Or.inr (by simp only [chEnd, logBase]; omega))).trans (hXs1 a ha)
  obtain ⟨hr0, hM3, hO3, hS3, hfr3⟩ := read_aligned (bX := logBase) (pL := logWord) (capW := 124)
    (wB := rows) (co := 952) (ht := 22) (lb := 1552)
    (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s2 hM2 (by rw [hS2, hS1]; omega) hXs2
  set s3 := semXIR I (read4IR logBase logWord (124) (rows) 22 1552) s2
  have hXs3 : ∀ a < L.length, rd s3.M (logBase + a) = Xi a := fun a ha =>
    (hfr3 _ (by simp only [logBase, regs]; omega) (Or.inr (by simp only [rows, logBase]; omega))).trans (hXs2 a ha)
  obtain ⟨hr1, hM4, hO4, hS4, hfr4⟩ := read4IR_sem (bX := logBase) (pL := logWord) (capW := 8629)
    (wB := wB4 1) (co := 68992) (ht := 20) (lb := 512)
    (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s3 hM3 (by rw [hS3, hS2, hS1]; omega) hXs3
  set s4 := semXIR I (read4IR logBase logWord (8629) (wB4 1) 20 512) s3
  obtain ⟨_, hftRange, hftNodup⟩ := copies_facts 1102 1158 (by decide) (by decide)
  obtain ⟨fc1, fc2, hM5, hO5, hS5⟩ := cpsIR_sem I 33554432 67108864 (copies 1102 1158) s4 hM4
    (by rw [hS4, hS3, hS2, hS1]; simp only [logBase] at hsz₀ ⊢; omega)
    (by decide +kernel)
    hftNodup
  set s5 := semXIR I (cpsIR (copies 1102 1158)) s4
  obtain ⟨th1, th2, hM6, hO6, hS6⟩ := tcpMemIR_sem I 8613 (FDep4.hi 0) 16 s5 hM5
    (by decide) (by decide) (by decide) (by rw [hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, logBase] at hsz₀ ⊢; omega)
  set s6 := semXIR I (tcpMemIR 8613 (FDep4.hi 0) 16) s5
  obtain ⟨ts1, ts2, hM7, hO7, hS7⟩ := tcpMemIR_sem I 16766 FDep4.s 1034 s6 hM6
    (by decide) (by decide) (by decide) (by rw [hS6, hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, logBase] at hsz₀ ⊢; omega)
  set s7 := semXIR I (tcpMemIR 16766 FDep4.s 1034) s6
  have hsfEq : semXIR I front s₀ = s7 := by
    exact wrap_chain (a := idxIR4 logBase logWord) (s₀ := s₀) hs2
  rw [hsfEq]
  have hnotIn : ∀ y, (y < 33554432 ∨ 33554688 ≤ y) → y ∉ (copies 1102 1158).map fun e => e.2.2 := by
    intro y hy hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, _, h4, h5⟩ := hftRange e he; omega
  have hfrCh : ∀ y, regs ≤ y → y < chEnd → rd s4.M y = rd s2.M y := fun y hy hyc => by
    rw [hfr4 y hy (Or.inl (by simp only [chEnd, wB4] at hyc ⊢; omega)),
        hfr3 y hy (Or.inl (by simp only [chEnd, rows] at hyc ⊢; omega))]
  have hwh := sources_whir_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hwh
  have hforAt : ∀ (j : ℕ) s e, sources[j]? = some s → h[j]? = some e → EvSrc4 query π L s e := by
    intro j s e hsj hej
    have hgen : ∀ {xs : List Src4} {ys : List Ev} (hf : List.Forall₂ (EvSrc4 query π L) xs ys)
        (k : ℕ) (a : Src4) (b : Ev), xs[k]? = some a → ys[k]? = some b → EvSrc4 query π L a b := by
      intro xs ys hf; induction hf with
      | nil => intro k _ _ ha; simp at ha
      | cons hr _ ih =>
        intro k a b ha hb
        cases k with
        | zero => simp at ha hb; rwa [← ha, ← hb]
        | succ k => exact ih k a b ha hb
    exact hgen hfor j s e hsj hej
  refine ⟨hM7, hO7.trans (hO6.trans (hO5.trans (hO4.trans (hO3.trans (hO2.trans hO1))))),
    hS7.trans (hS6.trans (hS5.trans (hS4.trans (hS3.trans (hS2.trans hS1))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp t ht'
    have haddr : rows + 194 * p + t ≥ 650000000 := by simp only [rows]; omega
    have hlt5 : rows + 194 * p + t ≥ wB4 1 + 64 * 2^20 := by simp only [wB4, rows]; omega
    rw [rdK, ts2 (rows + 194*p + t) (le_trans (by decide) haddr) (Or.inr (le_trans (by decide) haddr)),
      th2 (rows + 194*p + t) (le_trans (by decide) haddr) (Or.inr (le_trans (by decide) haddr)),
      fc2 (rows + 194*p + t) (le_trans (by decide) haddr) (hnotIn _ (Or.inr (le_trans (by decide) haddr))),
      hfr4 (rows + 194*p + t) (le_trans (by decide) haddr) (Or.inr hlt5)]
    exact hr0 p hp t ht'
  · intro p hp t ht'
    have haddr : wB4 1 + 64 * p + t ≥ 553648128 := by simp only [wB4]; omega
    rw [rdK, ts2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      th2 _ (by simp only [regs]; omega) (Or.inr (by simp only [FDep4]; omega)),
      fc2 _ (by simp only [regs]; omega) (hnotIn _ (Or.inr (by omega)))]
    exact hr1 p hp t ht'
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs0 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.1.1 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (1102 + 2 * k), FDep4.ch 0 k),
        (true, ansB + 4 * (1102 + 2 * k) + 1, FDep4.ch 0 k + 1),
        (true, ansB + 4 * (1102 + 2 * k + 1), FDep4.ch 0 k + 2),
        (true, ansB + 4 * (1102 + 2 * k + 1) + 1, FDep4.ch 0 k + 3)] → j ∈ copies 1102 1158 := by
      intro j hj; simp only [copies, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ copies 1102 1158 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, Lvm6.Inner4Ary.XFront.chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (1102 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1102 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1102 + 2 * k) = ansB + 4 * (1102 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, Lvm6.Inner4Ary.XFront.chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 by omega,
        hcell (ansB + 4 * (1102 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1102 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1102 + 2 * k + 1) = ansB + 4 * (1102 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hhi0 k hk
    have hrx := hforAt _ _ _ (hwh.1.1.2 k hk) hex
    rw [hxv, hrx, Lvm6.Inner4Ary.XFront.eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold proofSize; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK,
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      ts2 _ (by simp only [FDep4, regs]; omega) (Or.inl (by simp only [FDep4]; omega)),
      th1 (2 * k) (by omega), show FDep4.hi 0 + 2 * k + 1 = FDep4.hi 0 + (2 * k + 1) by omega,
      th1 (2 * k + 1) (by omega)]
    have e0 : 8613 + 2 * k = 5 + (68864 + 16 * k) / 8 := by omega
    have e1 : 8613 + (2 * k + 1) = 5 + (68864 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs1 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.2 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.2 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (1158 + 2 * k), FDep4.ch 1 k),
        (true, ansB + 4 * (1158 + 2 * k) + 1, FDep4.ch 1 k + 1),
        (true, ansB + 4 * (1158 + 2 * k + 1), FDep4.ch 1 k + 2),
        (true, ansB + 4 * (1158 + 2 * k + 1) + 1, FDep4.ch 1 k + 3)] → j ∈ copies 1102 1158 := by
      intro j hj; simp only [copies, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ copies 1102 1158 → rd s7.M dst = rd s2.M src := by
      intro src dst hm
      obtain ⟨_, h2, h3, h4, h5⟩ := hftRange _ hm
      dsimp only at h2 h3 h4 h5
      rw [ts2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          th2 dst (by simp only [regs]; omega) (Or.inl (by dsimp only [FDep4]; omega)),
          fc1 _ hm]
      simp only [cpV, ↓reduceIte]
      exact hfrCh src (by simp only [regs, chB] at h2 ⊢; omega) h3
    constructor
    · rw [ha1, hc1, Lvm6.Inner4Ary.XFront.chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        hcell (ansB + 4 * (1158 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1158 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1158 + 2 * k) = ansB + 4 * (1158 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, Lvm6.Inner4Ary.XFront.chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 by omega,
        hcell (ansB + 4 * (1158 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1158 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1158 + 2 * k + 1) = ansB + 4 * (1158 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hsc1 k hk
    have hrx := hforAt _ _ _ (hwh.2 k hk) hex
    rw [hxv, hrx, Lvm6.Inner4Ary.XFront.eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold proofSize; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK, ts1 (2 * k) (by omega),
      show FDep4.s + 2 * k + 1 = FDep4.s + (2 * k + 1) by omega, ts1 (2 * k + 1) (by omega)]
    have e0 : 16766 + 2 * k = 5 + (134088 + 16 * k) / 8 := by omega
    have e1 : 16766 + (2 * k + 1) = 5 + (134088 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]

end Packed674.Unified.Machine
