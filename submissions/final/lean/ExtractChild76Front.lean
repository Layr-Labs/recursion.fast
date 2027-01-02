import ExtractChild76Align
import UnifiedFront
namespace Packed674.ExtractChild76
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
def chainSize := messages.length + 1
def startEvent := 5676
theorem chain_checked : messages.all (msgOk4 proofSize) = true ∧
    chainSize = 1185 ∧ proofSize < 2 ^ 32 := by decide +kernel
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
  exact ⟨_, rfl, Unified.Machine.chain_sem hpL hnCh hnLe hpz hmsg hfsQ hok c π L hs hq ht nh s hM hsz⟩
private theorem wrap_chain {I : Array Word} {a b c d e f g : XIR} {s₀ s2 : St}
    (eq : semXIR I b (semXIR I a s₀) = s2) :
    semXIR I (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))) s₀ =
      semXIR I g (semXIR I f (semXIR I e (semXIR I d (semXIR I c s2)))) := by
  simp only [semXIR_seq, eq]
def copies (l0Smp l1Smp : ℕ) : List (Bool × ℕ × ℕ) :=
  ((List.range 7).flatMap fun k =>
    [(true, ansB + 4 * (l0Smp + 2 * k), FDep4.ch 0 k),
     (true, ansB + 4 * (l0Smp + 2 * k) + 1, FDep4.ch 0 k + 1),
     (true, ansB + 4 * (l0Smp + 2 * k + 1), FDep4.ch 0 k + 2),
     (true, ansB + 4 * (l0Smp + 2 * k + 1) + 1, FDep4.ch 0 k + 3)]) ++
  ((List.range 6).flatMap fun k =>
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
        ((List.range 7).flatMap fun k => [FDep4.ch 0 k, FDep4.ch 0 k + 1, FDep4.ch 0 k + 2, FDep4.ch 0 k + 3]) ++
        ((List.range 6).flatMap fun k => [FDep4.ch 1 k, FDep4.ch 1 k + 1, FDep4.ch 1 k + 2, FDep4.ch 1 k + 3]) := by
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
    (hcap : h[N₀ + 57]? = some (.commit 20 128 w1)) : N₀ = startEvent := by
  have hall : capIdxOk4 5733 0 sources = true := by decide +kernel
  have hlt : N₀ + 57 < h.length := by
    cases lt_or_ge (N₀ + 57) h.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hcap
  have hlen : sources.length = h.length := hfor.length_eq
  have hrel := Lvm6.Inner4Ary.XSpec.forall₂_getElem4 hfor (N₀ + 57) (by omega) hlt
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcap
  rw [hcap] at hrel
  have hsp := capIdxOk4_spec 5733 0 sources hall (N₀ + 57) (by omega)
  cases hs : sources[N₀ + 57] with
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
  if idx < 49 then
    if idx % 7 == 5 then s == .smp (l0Smp + 2 * (idx / 7))
    else if idx % 7 == 6 then s == .smp (l0Smp + 2 * (idx / 7) + 1)
    else true
  else if idx < 56 then
    s == .rd (hiOff + 16 * (idx - 49)) 16
  else if 101 ≤ idx && idx < 143 then
    if (idx - 101) % 7 == 5 then s == .smp (l1Smp + 2 * ((idx - 101) / 7))
    else if (idx - 101) % 7 == 6 then s == .smp (l1Smp + 2 * ((idx - 101) / 7) + 1)
    else true
  else if 143 ≤ idx && idx < 661 then
    s == .rd (sOff + 16 * (idx - 143)) 16
  else true
private theorem srcs_whir_of_check {xs : List Src4} {N0 l0Smp l1Smp hiOff sOff : ℕ}
    (hlen : 661 ≤ (xs.drop N0).length)
    (hchk : checkSlice4 (whirPred4 l0Smp l1Smp hiOff sOff) 0 (xs.drop N0) = true) :
    ((List.range 7).all fun k =>
      xs[N0 + 7 * k + 5]? == some (.smp (l0Smp + 2 * k)) &&
      xs[N0 + 7 * k + 6]? == some (.smp (l0Smp + 2 * k + 1))) &&
    ((List.range 7).all fun k =>
      xs[N0 + 49 + k]? == some (.rd (hiOff + 16 * k) 16)) &&
    ((List.range 6).all fun k =>
      xs[N0 + 101 + 7 * k + 5]? == some (.smp (l1Smp + 2 * k)) &&
      xs[N0 + 101 + 7 * k + 6]? == some (.smp (l1Smp + 2 * k + 1))) &&
    ((List.range 518).all fun k =>
      xs[N0 + 101 + 42 + k]? == some (.rd (sOff + 16 * k) 16)) = true := by
  have hat : ∀ j (hj : j < 661),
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
      simp only [whirPred4, show 7 * k + 5 < 49 by omega, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (7 * k + 6) (by omega)
      rw [show N0 + 7 * k + 6 = N0 + (7 * k + 6) by omega, hs]
      have hd : (7 * k + 6) / 7 = k := by omega
      have hm : (7 * k + 6) % 7 = 6 := by omega
      simp only [whirPred4, show 7 * k + 6 < 49 by omega, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (49 + k) (by omega)
    rw [show N0 + 49 + k = N0 + (49 + k) by omega, hs]
    simp only [whirPred4, show ¬ (49 + k < 49) by omega, show 49 + k < 56 by omega,
      ↓reduceIte, show 49 + k - 49 = k by omega, beq_iff_eq] at hp
    rw [hp]
  · constructor
    · obtain ⟨s, hs, hp⟩ := hat (101 + 7 * k + 5) (by omega)
      rw [show N0 + 101 + 7 * k + 5 = N0 + (101 + 7 * k + 5) by omega, hs]
      have hd : (101 + 7 * k + 5 - 101) / 7 = k := by omega
      have hm : (101 + 7 * k + 5 - 101) % 7 = 5 := by omega
      simp only [whirPred4, show ¬ (101 + 7 * k + 5 < 49) by omega, show ¬ (101 + 7 * k + 5 < 56) by omega,
        show 101 ≤ 101 + 7 * k + 5 by omega, show 101 + 7 * k + 5 < 143 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
    · obtain ⟨s, hs, hp⟩ := hat (101 + 7 * k + 6) (by omega)
      rw [show N0 + 101 + 7 * k + 6 = N0 + (101 + 7 * k + 6) by omega, hs]
      have hd : (101 + 7 * k + 6 - 101) / 7 = k := by omega
      have hm : (101 + 7 * k + 6 - 101) % 7 = 6 := by omega
      simp only [whirPred4, show ¬ (101 + 7 * k + 6 < 49) by omega, show ¬ (101 + 7 * k + 6 < 56) by omega,
        show 101 ≤ 101 + 7 * k + 6 by omega, show 101 + 7 * k + 6 < 143 by omega,
        decide_true, Bool.and_self, ↓reduceIte, hm, show (6 == 5) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, hd, beq_iff_eq] at hp
      rw [hp]
  · obtain ⟨s, hs, hp⟩ := hat (143 + k) (by omega)
    rw [show N0 + 101 + 42 + k = N0 + (143 + k) by omega, hs]
    simp only [whirPred4, show ¬ (143 + k < 49) by omega, show ¬ (143 + k < 56) by omega,
      show ¬ (143 + k < 143) by omega, show 143 ≤ 143 + k by omega, show 143 + k < 661 by omega,
      decide_true, decide_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      show 143 + k - 143 = k by omega, beq_iff_eq] at hp
    rw [hp]
private theorem sources_whir_ok :
    ((List.range 7).all fun k =>
      sources[startEvent + 7 * k + 5]? == some (.smp (1102 + 2 * k)) &&
      sources[startEvent + 7 * k + 6]? == some (.smp (1102 + 2 * k + 1))) &&
    ((List.range 7).all fun k =>
      sources[startEvent + 49 + k]? == some (.rd (68792 + 16 * k) 16)) &&
    ((List.range 6).all fun k =>
      sources[startEvent + 101 + 7 * k + 5]? == some (.smp (1159 + 2 * k)) &&
      sources[startEvent + 101 + 7 * k + 6]? == some (.smp (1159 + 2 * k + 1))) &&
    ((List.range 518).all fun k =>
      sources[startEvent + 101 + 42 + k]? == some (.rd (119296 + 16 * k) 16)) = true :=
  srcs_whir_of_check (by decide +kernel) (by decide +kernel)
theorem front_sem {c : Digest} {π : Proof} {L : Log} {h : List Ev}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 14 31 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 57]? = some (.commit 20 128 w1))
    (hrs0 : ∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 6, ∃ c c' : E, h[N₀ + 101 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 101 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 518, ∃ x : E, h[N₀ + 101 + 42 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : logBase + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray front s₀
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 97, rdK sf.M (rows + 97 * p + t) = (word4Of L (π.extract 952 3000) 22 776 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 128, rdK sf.M (wB4 1 + 128 * p + t) = (word4Of L (π.extract 68904 70952) 20 1024 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 6, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 518, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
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
  obtain ⟨hr0, hM3, hO3, hS3, hfr3⟩ := read4IR_sem (bX := logBase) (pL := logWord) (capW := 124)
    (wB := rows) (co := 952) (ht := 22) (lb := 776)
    (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s2 hM2 (by rw [hS2, hS1]; omega) hXs2
  set s3 := semXIR I (read4IR logBase logWord (124) (rows) 22 776) s2
  have hXs3 : ∀ a < L.length, rd s3.M (logBase + a) = Xi a := fun a ha =>
    (hfr3 _ (by simp only [logBase, regs]; omega) (Or.inr (by simp only [rows, logBase]; omega))).trans (hXs2 a ha)
  obtain ⟨hr1, hM4, hO4, hS4, hfr4⟩ := read4IR_sem (bX := logBase) (pL := logWord) (capW := 8618)
    (wB := wB4 1) (co := 68904) (ht := 20) (lb := 1024)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [hs]; decide) (by decide) hDom hSorted s3 hM3 (by rw [hS3, hS2, hS1]; omega) hXs3
  set s4 := semXIR I (read4IR logBase logWord (8618) (wB4 1) 20 1024) s3
  obtain ⟨_, hftRange, hftNodup⟩ := copies_facts 1102 1159 (by decide) (by decide)
  obtain ⟨fc1, fc2, hM5, hO5, hS5⟩ := cpsIR_sem I 33554432 67108864 (copies 1102 1159) s4 hM4
    (by rw [hS4, hS3, hS2, hS1]; simp only [logBase] at hsz₀ ⊢; omega)
    (by decide +kernel)
    hftNodup
  set s5 := semXIR I (cpsIR (copies 1102 1159)) s4
  obtain ⟨th1, th2, hM6, hO6, hS6⟩ := tcpMemIR_sem I 8604 (FDep4.hi 0) 14 s5 hM5
    (by decide) (by decide) (by decide) (by rw [hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, logBase] at hsz₀ ⊢; omega)
  set s6 := semXIR I (tcpMemIR 8604 (FDep4.hi 0) 14) s5
  obtain ⟨ts1, ts2, hM7, hO7, hS7⟩ := tcpMemIR_sem I 14917 FDep4.s 1036 s6 hM6
    (by decide) (by decide) (by decide) (by rw [hS6, hS5, hS4, hS3, hS2, hS1]; simp only [FDep4, logBase] at hsz₀ ⊢; omega)
  set s7 := semXIR I (tcpMemIR 14917 FDep4.s 1036) s6
  have hsfEq : semXIR I front s₀ = s7 := by
    exact wrap_chain (a := idxIR4 logBase logWord) (s₀ := s₀) hs2
  rw [hsfEq]
  have hnotIn : ∀ y, (y < 33554432 ∨ 33554688 ≤ y) → y ∉ (copies 1102 1159).map fun e => e.2.2 := by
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
    have haddr : rows + 97 * p + t ≥ 650000000 := by simp only [rows]; omega
    have hlt5 : rows + 97 * p + t ≥ wB4 1 + 128 * 2^20 := by simp only [wB4, rows]; omega
    rw [rdK, ts2 (rows + 97*p + t) (le_trans (by decide) haddr) (Or.inr (le_trans (by decide) haddr)),
      th2 (rows + 97*p + t) (le_trans (by decide) haddr) (Or.inr (le_trans (by decide) haddr)),
      fc2 (rows + 97*p + t) (le_trans (by decide) haddr) (hnotIn _ (Or.inr (le_trans (by decide) haddr))),
      hfr4 (rows + 97*p + t) (le_trans (by decide) haddr) (Or.inr hlt5)]
    exact hr0 p hp t ht'
  · intro p hp t ht'
    have haddr : wB4 1 + 128 * p + t ≥ 553648128 := by simp only [wB4]; omega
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
        (true, ansB + 4 * (1102 + 2 * k + 1) + 1, FDep4.ch 0 k + 3)] → j ∈ copies 1102 1159 := by
      intro j hj; simp only [copies, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ copies 1102 1159 → rd s7.M dst = rd s2.M src := by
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
    have e0 : 8604 + 2 * k = 5 + (68792 + 16 * k) / 8 := by omega
    have e1 : 8604 + (2 * k + 1) = 5 + (68792 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]
  · intro k hk
    obtain ⟨c1, c2, he1, he2, ha1, ha2⟩ := hrs1 k hk
    obtain ⟨a1, hfm1, hc1⟩ := hforAt _ _ _ (hwh.1.2 k hk).1 he1
    obtain ⟨a2, hfm2, hc2⟩ := hforAt _ _ _ (hwh.1.2 k hk).2 he2
    have hmem : ∀ j, j ∈ [(true, ansB + 4 * (1159 + 2 * k), FDep4.ch 1 k),
        (true, ansB + 4 * (1159 + 2 * k) + 1, FDep4.ch 1 k + 1),
        (true, ansB + 4 * (1159 + 2 * k + 1), FDep4.ch 1 k + 2),
        (true, ansB + 4 * (1159 + 2 * k + 1) + 1, FDep4.ch 1 k + 3)] → j ∈ copies 1102 1159 := by
      intro j hj; simp only [copies, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨k, hk, hj⟩
    have hcell : ∀ src dst, (true, src, dst) ∈ copies 1102 1159 → rd s7.M dst = rd s2.M src := by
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
        hcell (ansB + 4 * (1159 + 2 * k)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1159 + 2 * k) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1159 + 2 * k) = ansB + 4 * (1159 + 2 * k) + 0 by omega,
        hcAns _ (by omega) _ hfm1 0 (by decide),
        hcAns _ (by omega) _ hfm1 1 (by decide)]
    · rw [ha2, hc2, Lvm6.Inner4Ary.XFront.chalOf_rdE2, Lvm6.X.rdE2, rdK, rdK,
        show FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 by omega,
        hcell (ansB + 4 * (1159 + 2 * k + 1)) _ (hmem _ (by simp)),
        hcell (ansB + 4 * (1159 + 2 * k + 1) + 1) _ (hmem _ (by simp)),
        show ansB + 4 * (1159 + 2 * k + 1) = ansB + 4 * (1159 + 2 * k + 1) + 0 by omega,
        hcAns _ (by omega) _ hfm2 0 (by decide),
        hcAns _ (by omega) _ hfm2 1 (by decide)]
  · intro k hk
    obtain ⟨x, hex, hxv⟩ := hsc1 k hk
    have hrx := hforAt _ _ _ (hwh.2 k hk) hex
    rw [hxv, hrx, Lvm6.Inner4Ary.XFront.eOfBytes_rdE2 (c := c) (L := L) (by omega) (by rw [hs]; unfold proofSize; omega)]
    rw [Lvm6.X.rdE2, rdK, rdK, ts1 (2 * k) (by omega),
      show FDep4.s + 2 * k + 1 = FDep4.s + (2 * k + 1) by omega, ts1 (2 * k + 1) (by omega)]
    have e0 : 14917 + 2 * k = 5 + (119296 + 16 * k) / 8 := by omega
    have e1 : 14917 + (2 * k + 1) = 5 + (119296 + 16 * k) / 8 + 1 := by omega
    rw [e0, e1]
end Packed674.ExtractChild76
