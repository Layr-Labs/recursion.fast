import LvmXChainL

/-!
# The chain scan started in the middle of the chain

`chainIR` replays the Fiat–Shamir chain from its seed (position `0`). `chainIRK` is the same scan
loop, on the same table and the same memory layout (the answer of position `p` at `ansB + 4p`),
started at a position `P0` with the state digest in the header cells `hB … hB + 3` (written by the
seed block) and the first target's length `tl` and tape offset `off` given as constants.

* The pure half: `fmFrom` (the first-match chain from position `P0` and state `st₀`),
  `fmFrom_eq_fmAns` (it is `fmAns` once `fmAns` gives `st₀` at `P0 − 1`), `scanK_eq` (the scan
  fold started at `(P0, st₀, zs)` is `scanC` on the shifted targets) and `scanK_answers`.
* The machine half: `TabOKK`, `TabWK` (the table from position `P0 + 1` on), `scan_semK` (the loop
  lemma with that table), `SeedOKK`, `SeedOKKAt` (the seed block), `chainIRK_sem_at`,
  `chainIRK_sem`.
* Shape: `wf_chainIRK`, `cost_chainIRK`, `sizeIR_chainIRK`, `outs_chainIRK`, `safe_chainIRK`.
-/

namespace Lvm.X

open RecursionFast

/-! ## The pure half: the first-match chain from the middle -/

/-- **The first-match chain from position `P0`**: for `i ≥ P0`, the answer at position `i` when
the state before `P0` is `st₀` (the query at `P0` is `T P0 st₀`, the query at `i + 1` is
`T (i + 1) a_i`), every query answered by the first entry of `L` with that query. Below `P0` it is
the value at `P0`. -/
def fmFrom (T : ℕ → Digest → ByteArray) (P0 : ℕ) (st₀ : Digest) (L : Log) (i : ℕ) :
    Option Digest :=
  fmAns (fun k => T (P0 + k)) st₀ L (i - P0)

theorem fmFrom_start (T : ℕ → Digest → ByteArray) (P0 : ℕ) (st₀ : Digest) (L : Log) :
    fmFrom T P0 st₀ L P0 = (L.find? fun e => e.1 = T P0 st₀).map Prod.snd := by
  unfold fmFrom
  rw [Nat.sub_self]
  rfl

theorem fmFrom_succ (T : ℕ → Digest → ByteArray) (P0 : ℕ) (st₀ : Digest) (L : Log) {i : ℕ}
    (hi : P0 ≤ i) :
    fmFrom T P0 st₀ L (i + 1) =
      (fmFrom T P0 st₀ L i).bind fun st => (L.find? fun e => e.1 = T (i + 1) st).map Prod.snd := by
  unfold fmFrom
  have e : P0 + (i - P0 + 1) = i + 1 := by omega
  rw [Nat.succ_sub hi]
  simp only [fmAns, e]

/-- **From the middle is the chain's tail**: when the chain from the seed gives `st₀` at
`P0 − 1`, the chain from `(P0, st₀)` is the chain from the seed at every `i ≥ P0`. -/
theorem fmFrom_eq_fmAns {T : ℕ → Digest → ByteArray} {z st₀ : Digest} {L : Log} {P0 : ℕ}
    (hP : 0 < P0) (h : fmAns T z L (P0 - 1) = some st₀) :
    ∀ i, P0 ≤ i → fmFrom T P0 st₀ L i = fmAns T z L i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ : ∃ k, P0 = k + 1 := ⟨P0 - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h
    rw [fmFrom_start]
    simp only [fmAns]
    rw [h, Option.bind_some]
  | succ i hi ih =>
    rw [fmFrom_succ T P0 st₀ L hi, ih]
    rfl

/-- The scan fold from `(P0 + n, st, zs ++ acc)` is the fold on the shifted targets from
`(n, st, acc)`. -/
theorem foldl_scanStep_shift (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (zs : List Digest) :
    ∀ (L : Log) (n : ℕ) (st : Digest) (acc : List Digest),
      L.foldl (scanStep T N) (P0 + n, st, zs ++ acc) =
        (P0 + (L.foldl (scanStep (fun k => T (P0 + k)) (N - P0)) (n, st, acc)).1,
          (L.foldl (scanStep (fun k => T (P0 + k)) (N - P0)) (n, st, acc)).2.1,
          zs ++ (L.foldl (scanStep (fun k => T (P0 + k)) (N - P0)) (n, st, acc)).2.2)
  | [], _, _, _ => rfl
  | e :: L, n, st, acc => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hm : n < N - P0 ∧ e.1 = T (P0 + n) st
    · have hm' : P0 + n < N ∧ e.1 = T (P0 + n) st := ⟨by omega, hm.2⟩
      have e1 : scanStep T N (P0 + n, st, zs ++ acc) e = (P0 + (n + 1), e.2, zs ++ (acc ++ [e.2])) := by
        unfold scanStep
        rw [ite_eq_left hm', Nat.add_assoc, List.append_assoc]
      have e2 : scanStep (fun k => T (P0 + k)) (N - P0) (n, st, acc) e = (n + 1, e.2, acc ++ [e.2]) := by
        unfold scanStep
        rw [ite_eq_left hm]
      rw [e1, e2]
      exact foldl_scanStep_shift T N P0 zs L _ _ _
    · have hm' : ¬ (P0 + n < N ∧ e.1 = T (P0 + n) st) := fun h => hm ⟨by omega, h.2⟩
      have e1 : scanStep T N (P0 + n, st, zs ++ acc) e = (P0 + n, st, zs ++ acc) := by
        unfold scanStep
        rw [ite_eq_right hm']
      have e2 : scanStep (fun k => T (P0 + k)) (N - P0) (n, st, acc) e = (n, st, acc) := by
        unfold scanStep
        rw [ite_eq_right hm]
      rw [e1, e2]
      exact foldl_scanStep_shift T N P0 zs L _ _ _

/-- **The scan from the middle** is the scan from the seed of the shifted targets
`k ↦ T (P0 + k)`, `N − P0` of them. -/
theorem scanK_eq (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (st₀ : Digest) (zs : List Digest)
    (L : Log) :
    L.foldl (scanStep T N) (P0, st₀, zs) =
      (P0 + (scanC (fun k => T (P0 + k)) (N - P0) st₀ L).1,
        (scanC (fun k => T (P0 + k)) (N - P0) st₀ L).2.1,
        zs ++ (scanC (fun k => T (P0 + k)) (N - P0) st₀ L).2.2) := by
  have := foldl_scanStep_shift T N P0 zs L 0 st₀ []
  rwa [Nat.add_zero, List.append_nil] at this

/-- The scan from the middle never goes below its start. -/
theorem scanK_ge (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (st₀ : Digest) (zs : List Digest)
    (L : Log) : P0 ≤ (L.foldl (scanStep T N) (P0, st₀, zs)).1 := by
  rw [scanK_eq]
  exact Nat.le_add_right _ _

/-- The scan from the middle keeps the answers it started with. -/
theorem scanK_prefix (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (st₀ : Digest) (zs : List Digest)
    (L : Log) {q : ℕ} (hq : q < zs.length) :
    (L.foldl (scanStep T N) (P0, st₀, zs)).2.2.getD q default = zs.getD q default := by
  rw [scanK_eq]
  exact List.getD_append _ _ _ _ hq

/-- **The scan from the middle finds the first-match chain from the middle**: on a log with no
state hit, when every query after `P0` carries its state, an answer of `fmFrom` at `P0 ≤ i < N`
is the scan's answer at `i`. -/
theorem scanK_answers {T : ℕ → Digest → ByteArray} {N P0 : ℕ} {st₀ : Digest} {zs : List Digest}
    {L : Log} (hzs : zs.length = P0) (hT : ∀ i d, P0 < i → stateIn (T i d) = some d)
    (hS : ¬ StateHit L) {i : ℕ} (hi0 : P0 ≤ i) (hiN : i < N) {a : Digest}
    (ha : fmFrom T P0 st₀ L i = some a) :
    i < (L.foldl (scanStep T N) (P0, st₀, zs)).1 ∧
      (L.foldl (scanStep T N) (P0, st₀, zs)).2.2.getD i default = a := by
  have hT' : ∀ p st, 0 < p → stateIn ((fun k => T (P0 + k)) p st) = some st :=
    fun p st hp => hT (P0 + p) st (by omega)
  have hsc := scanC_answers (T := fun k => T (P0 + k)) (N := N - P0) (st₀ := st₀) hT' hS
    (p := i - P0) (by omega)
  have hlen := (scanC_fm (T := fun k => T (P0 + k)) (N := N - P0) (st₀ := st₀) (L := L) hT' hS).1
  unfold fmFrom at ha
  rw [ha] at hsc
  have hlt : i - P0 < (scanC (fun k => T (P0 + k)) (N - P0) st₀ L).1 := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [scanK_eq]
  refine ⟨by simp only; omega, ?_⟩
  simp only
  rw [List.getD_append_right _ _ _ _ (by omega), hzs, List.getD_eq_getElem?_getD, hsc,
    Option.getD_some]

/-! ## The program -/

/-- The registers at the start of a scan from position `P0`: the first word, `eo = 0`, `p = P0`,
the first target's length `tl` and tape offset `off`, `h = 4` (the state is in `H[0 … 3]`). -/
def startPsK (pL P0 tl off : ℕ) : List Prim :=
  [.const rWp (toWord (pL + 1)), .const rEo 0, .const rPi (toWord P0), .const rTl (toWord tl),
   .const rTh 4, .const rTo (toWord off), .const rMt 0]

/-- **The chain scan from position `P0`** for the targets `P0 … N − 1`: the count, the table `tab`
at `chB`, the seed block `sd` (which writes the state into `H[0 … 3]`), the start, then the loop
over the log's words. It is `chainIR` with `startPs pL` replaced by `startPsK pL P0 tl off`. -/
def chainIRK (pL N : ℕ) (tab : List Word) (sd : XIR) (P0 tl off : ℕ) : XIR :=
  .seq (.seq (cntIR pL) (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off)))))
    (.loopT rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))

/-! ## Well formed, cost, size, output, loop bounds -/

theorem wf_startPsK (pL P0 tl off : ℕ) : WF (.blk (startPsK pL P0 tl off)) := by
  simp +decide [startPsK, WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]

theorem wf_chainIRK (pL N : ℕ) (tab : List Word) {sd : XIR} (P0 tl off : ℕ) (hsd : WF sd)
    (_hc : ¬ Writes sd rCC) : WF (chainIRK pL N tab sd P0 tl off) :=
  ⟨⟨wf_cntIR pL, wf_storesIR _ _, hsd, wf_startPsK pL P0 tl off⟩, ⟨by decide, by decide, by decide⟩,
    by decide, not_writes_wordIR_rCC N, wf_wordIR N⟩

/-- The scan from the middle costs what the scan from the seed costs. -/
theorem cost_chainIRK_eq (pL N t : ℕ) (tab : List Word) (sd : XIR) (P0 tl off : ℕ) :
    cost (chainIRK pL N tab sd P0 tl off) t = cost (chainIR pL N tab sd) t := by
  simp only [chainIRK, chainIR, cost, startPsK, startPs, blkSteps, List.length_cons,
    List.length_nil]

theorem cost_chainIRK (pL N t : ℕ) (tab : List Word) (sd : XIR) (P0 tl off : ℕ) :
    cost (chainIRK pL N tab sd P0 tl off) t =
      34 + 9 * tab.length + cost sd t + t / 5 * 24 + t * 168 := by
  rw [cost_chainIRK_eq, cost_chainIR]

/-- The scan from the middle has the size of the scan from the seed. -/
theorem sizeIR_chainIRK_eq (pL N : ℕ) (tab : List Word) (sd : XIR) (P0 tl off : ℕ) :
    sizeIR (chainIRK pL N tab sd P0 tl off) = sizeIR (chainIR pL N tab sd) := by
  simp only [chainIRK, chainIR, sizeIR, startPsK, startPs, blkSteps, List.length_cons,
    List.length_nil]

theorem sizeIR_chainIRK (pL N : ℕ) (tab : List Word) (sd : XIR) (P0 tl off : ℕ) :
    sizeIR (chainIRK pL N tab sd P0 tl off) = 272 + 10 * tab.length + sizeIR sd := by
  rw [sizeIR_chainIRK_eq, sizeIR_chainIR]

theorem outs_chainIRK (pL N t : ℕ) (tab : List Word) {sd : XIR} (P0 tl off : ℕ)
    (hsd : outs sd t = 0) : outs (chainIRK pL N tab sd P0 tl off) t = 0 := by
  have h := outs_chainIR pL N t tab hsd
  simp only [chainIR, chainIRK, outs] at h ⊢
  exact h

theorem noLoopT_startPsK (pL P0 tl off : ℕ) : NoLoopT (.blk (startPsK pL P0 tl off)) := trivial

/-- **The loop bounds of the scan from the middle** on every SNARK tape: the walk's count is
`|L| ≤ t/5`, the scan's is the log's word count `≤ t`. -/
theorem safe_chainIRK {pL : ℕ} (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (N : ℕ)
    (tab : List Word) {sd : XIR} (P0 tl off : ℕ) (hsd : NoLoopT sd) (hwf : WF sd)
    (hw : ¬ Writes sd rCn5) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length
      (chainIRK pL N tab sd P0 tl off) := by
  set I := (extractorInput c π L).toArray
  have hc : Safe I (extractorInput c π L).length (cntIR pL) :=
    safe_cntIR pL (by have := tape_entries_end4 c π L hs; (clear * - ht this; omega))
      (tape_count_le4 c π L hs ht)
  refine .loopT (.seq hc (.seq (safe_of_noLoopT (noLoopT_storesIR _ _)) (.seq (safe_of_noLoopT hsd)
    (.blk _)))) (fun s hM => ?_) (safe_of_noLoopT (noLoopT_wordIR N))
  rw [semXIR_seq, semXIR_seq, semXIR_seq]
  have hM1 := inv_sem I (wf_cntIR pL) hM
  have c1 := cnt_sem c π L hs hq ht s hM
  generalize semXIR I (cntIR pL) s = s1 at hM1 c1
  have hM2 := inv_sem I (wf_storesIR chB tab) hM1
  have c2 := frame I (storesIR chB tab) s1 (wf_storesIR _ _) hM1 rCn5 (by decide)
    (lo_free_storesIR _ _ _ (by decide) (by decide) (by decide))
  generalize semXIR I (storesIR chB tab) s1 = s2 at hM2 c2
  have c3 := frame I sd s2 hwf hM2 rCn5 (by decide) hw
  have hM3 := inv_sem I hwf hM2
  generalize semXIR I sd s2 = s3 at hM3 c3
  have c4 := frame I (.blk (startPsK pL P0 tl off)) s3 (wf_startPsK pL P0 tl off) hM3 rCn5 (by decide)
    (by simp [Writes, startPsK, Prim.dst, rCn5, rWp, rEo, rPi, rTl, rTh, rTo, rMt])
  have hw := wordsOf_le c π L hs
  rw [c4, c3, c2, c1, toNat_toWord (by (clear * - ht hw; omega))]
  simp only [Aff.eval, Nat.zero_add, Nat.one_mul, Nat.div_one]
  (clear * - hw; omega)

/-! ## The table from position `P0 + 1` on -/

/-- **The table realises the targets** `T p st` for `P0 < p < N` (`TabOK` without the positions
up to `P0`, which a scan from `P0` never loads). Entry `N` has an offset below `2^62` too. -/
def TabOKK (I : Array Word) (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (M₀ : Mem) : Prop :=
  ∀ p, P0 < p → p ≤ N → (rd M₀ (chB + 4 * p + 1)).toNat < 2 ^ 62 ∧ (p < N → ∀ st : Digest,
    rd M₀ (chB + 4 * p) = toWord (T p st).size ∧ (T p st).size < 2 ^ 64 ∧
    ∀ j < ((T p st).size + 7) / 8, (packBytes (T p st).data.toList).getD j 0 =
      if j < 4 then (packBytes st.toList).getD j 0
      else I.getD ((rd M₀ (chB + 4 * p + 1)).toNat + (j - 4)) 0)

theorem TabOKK.mono {I : Array Word} {T : ℕ → Digest → ByteArray} {N P0 P1 : ℕ} {M₀ : Mem}
    (h : TabOKK I T N P0 M₀) (hP : P0 ≤ P1) : TabOKK I T N P1 M₀ :=
  fun p hp hpN => h p (Nat.lt_of_le_of_lt hP hp) hpN

theorem TabOK.toK {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem}
    (h : TabOK I T N M₀) (P0 : ℕ) : TabOKK I T N P0 M₀ :=
  fun p hp hpN => h p (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) hpN

/-- **The table words realise the targets** after `P0` (the list form of `TabOKK`; `TabW` with
`0 < p` replaced by `P0 < p`). -/
def TabWK (I : Array Word) (T : ℕ → Digest → ByteArray) (N P0 : ℕ) (tab : List Word) : Prop :=
  tab.length = 4 * (N + 1) ∧ ∀ p, P0 < p → p ≤ N → (tab.getD (4 * p + 1) 0).toNat < 2 ^ 62 ∧
    (p < N → ∀ st : Digest, tab.getD (4 * p) 0 = toWord (T p st).size ∧ (T p st).size < 2 ^ 64 ∧
      ∀ j < ((T p st).size + 7) / 8, (packBytes (T p st).data.toList).getD j 0 =
        if j < 4 then (packBytes st.toList).getD j 0
        else I.getD ((tab.getD (4 * p + 1) 0).toNat + (j - 4)) 0)

theorem TabW.toK {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {tab : List Word}
    (h : TabW I T N tab) (P0 : ℕ) : TabWK I T N P0 tab :=
  ⟨h.1, fun p hp hpN => h.2 p (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) hpN⟩

/-! ## The loop with the table from position `P0 + 1` on -/

/-- **The last answer word** (`word_last` with the table from position `p + 1` on): after it,
`eo = 0`, and the scan state advances iff `p < N` and the flag is set (the record), with the answer
`a` whose words are the four answer words. -/
theorem word_lastK {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) (hTab : TabOKK I T N x.1 M₀) (hN : N < 2 ^ 11) {pos qw : ℕ}
    {b : Bool} (hW : rd s.M rWp = toWord pos) (hpos : pos < 2 ^ 64) (hqw : qw < 2 ^ 62)
    (hE : rd s.M rEo = toWord (1 + qw + 3)) (hQ : rd s.M rQw = toWord qw)
    (hT : rd s.M rMt = bW b) (a : Digest)
    (hA : ∀ i < 4, (if i = 3 then I.getD pos 0 else rd s.M (rS0 + i)) =
      (packBytes a.toList).getD i 0) :
    rd (semXIR I (wordIR N) s).M rWp = toWord (pos + 1) ∧
    rd (semXIR I (wordIR N) s).M rEo = 0 ∧
    Stat I T N M₀ (if x.1 < N ∧ b = true then (x.1 + 1, a, x.2.2 ++ [a]) else x)
      (semXIR I (wordIR N) s) := by
  obtain ⟨s3, hM3, z3, hh3, hS3, hZ3, hr3, e⟩ := word_ans_path h hW hpos (m := 3) (by omega) hqw hE hQ
  rw [e, semXIR_ite, hZ3, decide_eq_true rfl, ite_eq_right (by decide)]
  have hp : x.1 ≤ N := h.pN
  have hP3 : rd s3.M rPi = toWord x.1 := by
    rw [hr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h.pi]
  have hT3 : rd s3.M rMt = bW b := by
    rw [hr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hT]
  obtain ⟨s₁, hM₁, z₁, f₁, e₁⟩ := lastIR_sem I s3 hM3 (N := N) (p := x.1) (b := b) (by (clear * - hN; omega))
    (by (clear * - hN hp; omega)) hP3 hT3
  rw [e₁]
  have w₁ : ∀ r, r ≠ rKd → r ≠ rZ → r < regs → r ≠ rWd → r ≠ rKj → r ≠ rMk5 → r ≠ rS0 → r ≠ rS1 →
      r ≠ rS2 → r ≠ rS3 → rd s₁.M r = rd s.M r := fun r a b c d e f g k l m => by
    rw [f₁ r a b, hr3 r c d a b e f g k l m]
  have hh₁ : ∀ y, regs ≤ y → rd s₁.M y = rd s.M y := fun y hy => by
    rw [f₁ y (by simp only [rKd, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rZ, regs] at hy ⊢; (clear * - hy; omega)),
      hh3 y hy]
  have hS₁ : ∀ i < 4, rd s₁.M (rS0 + i) = (packBytes a.toList).getD i 0 := fun i hi => by
    rw [f₁ _ (by simp only [rS0, rKd]; (clear * - hi; omega)) (by simp only [rS0, rZ]; (clear * - hi; omega)), hS3 i hi, ← hA i hi]
  by_cases hc : x.1 < N ∧ b = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := recIR_sem I s₁ hM₁ (p := x.1) (by (clear * - hN hc; omega))
      (by rw [w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h.pi]) (by rw [z₁, z3]; exact h.size)
    have z6 := size_sem I recIR s₁
    generalize semXIR I recIR s₁ = s6 at n1 n2 n3 n4 n5 n6 n7 z6
    have w6 : rd s6.M rWp = toWord pos := by
      rw [n6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hW]
    obtain ⟨t1, t2, t3, t4, t5⟩ := word_tail I s6 n7 w6
    generalize semXIR I (.blk incPs) (semXIR I (.blk [.const rEo 0]) s6) = s8 at t1 t2 t3 t4 t5
    -- the table entry `p + 1` is `M₀`'s
    have hM0 : ∀ k < 2, rd s₁.M (chB + 4 * (x.1 + 1) + k) = rd M₀ (chB + 4 * (x.1 + 1) + k) :=
      fun k hk => by
        rw [hh₁ _ (by simp only [chB_eq, regs]; (clear * - hN hc hk; omega)), h.heap _ (by simp only [chB_eq, regs]; (clear * - hN hc hk; omega))
          (.inl (by simp only [chB_eq, hB_eq]; (clear * - hN hc hk; omega))) (.inl (by simp only [chB_eq, ansB_eq]; (clear * - hN hc hk; omega)))]
    obtain ⟨hto, htg⟩ := hTab (x.1 + 1) (Nat.lt_succ_self _) (by (clear * - hc; omega))
    have r8 : ∀ r, r ≠ rWp → r ≠ rEo → rd s8.M r = rd s6.M r := t3
    refine ⟨t1, t2, ?_⟩
    have tl8 : rd s8.M rTl = rd M₀ (chB + 4 * (x.1 + 1)) := by
      rw [r8 _ (by decide) (by decide), n2]; exact hM0 0 (by norm_num)
    have to8 : rd s8.M rTo = rd M₀ (chB + 4 * (x.1 + 1) + 1) := by
      rw [r8 _ (by decide) (by decide), n3, hM0 1 (by norm_num)]
    have th8 : rd s8.M rTh = 4 := by rw [r8 _ (by decide) (by decide), n4]
    have heap8 : ∀ y, regs ≤ y → rd s8.M y =
        if ansB + 4 * x.1 ≤ y ∧ y < ansB + 4 * x.1 + 4 then (packBytes a.toList).getD
          (y - (ansB + 4 * x.1)) 0
        else if hB ≤ y ∧ y < hB + 4 then (packBytes a.toList).getD (y - hB) 0
        else rd s.M y := fun y hy => by
      rw [r8 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rEo, regs] at hy ⊢; (clear * - hy; omega)),
        n5 y hy]
      split_ifs with q1 q2
      · exact hS₁ _ (by (clear * - q1; omega))
      · exact hS₁ _ (by (clear * - q2; omega))
      · exact hh₁ y hy
    exact {
      inv := t4
      size := by rw [t5, z6, z₁, z3]; exact h.size
      pi := by rw [r8 _ (by decide) (by decide), n1]
      pN := by simp only; (clear * - hc; omega)
      len := by simp [h.len]
      th := by rw [th8]; decide
      tof := by rw [to8]; exact hto
      tg := fun hlt => by
        obtain ⟨g1, g2, g3⟩ := htg hlt a
        refine ⟨by rw [tl8, g1], g2, fun j hj => ?_⟩
        rw [g3 j hj, th8, to8, show (4 : Word).toNat = 4 from rfl, exW]
        by_cases hj4 : j < 4
        · rw [ite_eq_left hj4, ite_eq_left hj4, heap8 (hB + j) (by simp only [hB_eq, regs]; (clear * - hj4; omega)),
            ite_eq_right (show ¬ (ansB + 4 * x.1 ≤ hB + j ∧ hB + j < ansB + 4 * x.1 + 4) by
              simp only [hB_eq, ansB_eq]; (clear * - hN hlt hj4; omega)),
            ite_eq_left (show hB ≤ hB + j ∧ hB + j < hB + 4 by (clear * - hj4; omega)), show hB + j - hB = j by (clear * - hj4; omega)]
        · rw [ite_eq_right hj4, ite_eq_right hj4, show (rd M₀ (chB + 4 * (x.1 + 1) + 1)).toNat + j - 4 =
            (rd M₀ (chB + 4 * (x.1 + 1) + 1)).toNat + (j - 4) by (clear * - hto hj4; omega)]
      ans := fun q hq m hm => by
        simp only at hq ⊢
        rw [heap8 (ansB + 4 * q + m) (by simp only [ansB_eq, regs]; (clear * - hN hc hq hm; omega))]
        by_cases hqx : q = x.1
        · subst hqx
          rw [ite_eq_left (by (clear * - hm; omega)), show ansB + 4 * x.1 + m - (ansB + 4 * x.1) = m by (clear * - hm; omega),
            List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self]
          rfl
        · rw [ite_eq_right (by (clear * - hq hm hqx; omega)), ite_eq_right (by simp only [ansB_eq, hB_eq]; (clear * - hN hc hq hm; omega)),
            List.getD_append _ _ _ _ (by rw [h.len]; (clear * - hq hqx; omega))]
          exact h.ans q (by (clear * - hq hqx; omega)) m hm
      heap := fun y hy h1 h2 => by
        rw [heap8 y hy, ite_eq_right (by simp only [ansB_eq, chEnd] at h2 ⊢; (clear * - hN hc h2; omega)),
          ite_eq_right (by simp only [hB_eq] at h1 ⊢; (clear * - h1 h2; omega))]
        exact h.heap y hy h1 h2 }
  · rw [ite_eq_right hc, ite_eq_right hc]
    have w₁' : rd s₁.M rWp = toWord pos := by
      rw [w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hW]
    obtain ⟨t1, t2, t3, t4, t5⟩ := word_tail I s₁ hM₁ w₁'
    refine ⟨t1, t2, h.frame t4 (by rw [t5, z₁, z3]) (fun r hr => ?_) (fun y hy => ?_)⟩
    · rcases hr with rfl | rfl | rfl | rfl <;>
        rw [t3 _ (by decide) (by decide), w₁ _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [t3 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rEo, regs] at hy ⊢; (clear * - hy; omega)),
        hh₁ y hy]

/-- **One entry** (`entry_sem` with the table from position `p + 1` on): its `qWords e` words do
`scanStep` on the scan state. -/
theorem entry_semK {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) (hTab : TabOKK I T N x.1 M₀) (hN : N < 2 ^ 11) {pos : ℕ}
    {e : ByteArray × Digest} (hW : rd s.M rWp = toWord pos) (hE : rd s.M rEo = 0)
    (he : EntryAt I pos e) :
    Stat I T N M₀ (scanStep T N x e) (iterL (semXIR I (wordIR N)) rCC (qWords e) s) ∧
    rd (iterL (semXIR I (wordIR N)) rCC (qWords e) s).M rWp = toWord (pos + qWords e) ∧
    rd (iterL (semXIR I (wordIR N)) rCC (qWords e) s).M rEo = 0 := by
  have hfit := he.fit
  simp only [qWords] at hfit ⊢
  generalize hqw : (e.1.size + 7) / 8 = qw at hfit he
  have hqw62 : qw < 2 ^ 62 := by have := he.lt; (clear * - hqw this; omega)
  have hp6 : pos + 1 + qw + 1 + 1 + 1 < 2 ^ 64 := by (clear * - hfit; omega)
  rw [show 5 + qw = 1 + qw + 1 + 1 + 1 + 1 by omega, iterL_add, iterL_add, iterL_add, iterL_add,
    iterL_add, iterL_one, iterL_one, iterL_one, iterL_one, iterL_one]
  -- the length word
  obtain ⟨K1, h1, w1, e1, q1, t1⟩ := word_len (N := N) h hW (by (clear * - hqw hfit; omega)) hE
  rw [he.len, ceil8_toWord he.lt, hqw] at q1
  rw [he.len, eq_bW] at t1
  generalize semXIR I (wordIR N) s = s1 at K1 h1 w1 e1 q1 t1
  -- the query words
  obtain ⟨h2, K2, w2, e2, q2, t2⟩ := qry_loop (N := N) s (toWord e.1.size = rd s.M rTl) (pos := pos)
    hqw62 (by (clear * - hfit; omega)) qw 0 (Lvm.X.decS rCC s1) (by omega) h1.decS (K1.trans (keep_decS _))
    (by rw [rd_decS (by decide), w1, Nat.add_zero]) (by rw [rd_decS (by decide), e1]; rfl)
    (by rw [rd_decS (by decide), q1]) (by
      rw [rd_decS (by decide), t1]
      exact congrArg bW (decide_eq_decide.mpr ⟨fun h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun h => h.1⟩))
  generalize iterL (semXIR I (wordIR N)) rCC qw (Lvm.X.decS rCC s1) = s2 at h2 K2 w2 e2 q2 t2
  -- the flag means `q = T p st`
  set b := decide (toWord e.1.size = rd s.M rTl ∧ ∀ j' < qw, I.getD (pos + 1 + j') 0 =
    exW I s.M (rd s.M rTh).toNat (rd s.M rTo).toNat j') with hb
  have hbT : x.1 < N → (b = true ↔ e.1 = T x.1 x.2.1) := fun hx => by
    obtain ⟨g1, g2, g3⟩ := h.tg hx
    rw [hb, decide_eq_true_iff, g1]
    constructor
    · rintro ⟨hA, hall⟩
      have hs : e.1.size = (T x.1 x.2.1).size := by
        have := congrArg BitVec.toNat hA
        rwa [toNat_toWord he.lt, toNat_toWord g2] at this
      refine eq_of_packBytes hs fun j hj => ?_
      rw [← he.qry j (by (clear * - hj; omega)), hall j (by (clear * - hqw hj; omega)), g3 j (by (clear * - hqw hs hj; omega))]
    · intro hq
      refine ⟨by rw [hq], fun j' hj' => ?_⟩
      rw [he.qry j' (by (clear * - hqw hj'; omega)), ← g3 j' (by rw [← hq]; (clear * - hqw hj'; omega)), hq]
  -- the answer words
  obtain ⟨K3, h3, w3, e3, q3, t3, S3⟩ := word_ans (N := N) h2 w2 (by (clear * - hfit; omega)) (m := 0) (by omega)
    hqw62 (by rw [e2, Nat.add_zero]) q2
  generalize semXIR I (wordIR N) s2 = s3 at K3 h3 w3 e3 q3 t3 S3
  obtain ⟨K4, h4, w4, e4, q4, t4, S4⟩ := word_ans (N := N) h3.decS (pos := pos + 1 + qw + 1)
    (by rw [rd_decS (by decide), w3]) (by (clear * - hfit; omega)) (m := 1) (by omega) hqw62
    (by rw [rd_decS (by decide), e3]) (by rw [rd_decS (by decide), q3])
  generalize semXIR I (wordIR N) (Lvm.X.decS rCC s3) = s4 at K4 h4 w4 e4 q4 t4 S4
  obtain ⟨K5, h5, w5, e5, q5, t5, S5⟩ := word_ans (N := N) h4.decS (pos := pos + 1 + qw + 1 + 1)
    (by rw [rd_decS (by decide), w4]) (by (clear * - hfit; omega)) (m := 2) (by omega) hqw62
    (by rw [rd_decS (by decide), e4]) (by rw [rd_decS (by decide), q4])
  generalize semXIR I (wordIR N) (Lvm.X.decS rCC s4) = s5 at K5 h5 w5 e5 q5 t5 S5
  have hS : ∀ i < 4, (if i = 3 then I.getD (pos + 1 + qw + 1 + 1 + 1) 0
      else rd (Lvm.X.decS rCC s5).M (rS0 + i)) = (packBytes e.2.toList).getD i 0 := fun i hi => by
    have a0 := he.ans
    rw [hqw] at a0
    interval_cases i
    · rw [ite_eq_right (by omega), rd_decS (by decide), S5 0 (by (clear * - hi; omega)), ite_eq_right (by omega),
        rd_decS (by decide), S4 0 (by (clear * - hi; omega)), ite_eq_right (by omega), rd_decS (by decide), S3 0 (by (clear * - hi; omega)),
        ite_eq_left rfl, ← a0 0 (by (clear * - hi; omega))]
      rfl
    · rw [ite_eq_right (by omega), rd_decS (by decide), S5 1 (by (clear * - hi; omega)), ite_eq_right (by omega),
        rd_decS (by decide), S4 1 (by (clear * - hi; omega)), ite_eq_left rfl, ← a0 1 (by (clear * - hi; omega))]
    · rw [ite_eq_right (by omega), rd_decS (by decide), S5 2 (by (clear * - hi; omega)), ite_eq_left rfl, ← a0 2 (by (clear * - hi; omega)),
        show pos + 1 + qw + 1 + 1 = pos + 1 + qw + 2 by omega]
    · rw [ite_eq_left rfl, ← a0 3 (by (clear * - hi; omega)), show pos + 1 + qw + 1 + 1 + 1 = pos + 1 + qw + 3 by omega]
  have hT5 : rd (Lvm.X.decS rCC s5).M rMt = bW b := by
    rw [rd_decS (by decide), t5, rd_decS (by decide), t4, rd_decS (by decide), t3, t2]
  obtain ⟨w6, e6, h6⟩ := word_lastK (N := N) h5.decS hTab hN (pos := pos + 1 + qw + 1 + 1 + 1)
    (qw := qw) (b := b) (by rw [rd_decS (by decide), w5]) hp6 hqw62
    (by rw [rd_decS (by decide), e5]) (by rw [rd_decS (by decide), q5]) hT5 e.2 hS
  have hx : (if x.1 < N ∧ b = true then (x.1 + 1, e.2, x.2.2 ++ [e.2]) else x) =
      scanStep T N x e := by
    unfold scanStep
    by_cases hx : x.1 < N
    · by_cases hq : e.1 = T x.1 x.2.1
      · rw [ite_eq_left ⟨hx, (hbT hx).mpr hq⟩, ite_eq_left ⟨hx, hq⟩]
      · rw [ite_eq_right fun ⟨_, h⟩ => hq ((hbT hx).mp h), ite_eq_right fun ⟨_, h⟩ => hq h]
    · rw [ite_eq_right fun ⟨h, _⟩ => hx h, ite_eq_right fun ⟨h, _⟩ => hx h]
  rw [hx] at h6
  refine ⟨h6.decS, ?_, ?_⟩
  · rw [rd_decS (by decide), w6, show pos + 1 + qw + 1 + 1 + 1 + 1 = pos + (1 + qw + 1 + 1 + 1 + 1) by
      omega]
  · rw [rd_decS (by decide), e6]

theorem scanStep_ge (T : ℕ → Digest → ByteArray) (N : ℕ) (x : SS) (e : ByteArray × Digest) :
    x.1 ≤ (scanStep T N x e).1 := by
  unfold scanStep
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- **The loop over the log's words** runs the scan over its entries (`scan_sem` for a scan that
starts at a position `≥ P0`, with the table from `P0 + 1` on). -/
theorem scan_semK {I : Array Word} {T : ℕ → Digest → ByteArray} {N P0 : ℕ} {M₀ : Mem}
    (hTab : TabOKK I T N P0 M₀) (hN : N < 2 ^ 11) :
    ∀ (L : Log) (x : SS) (s : St) (pos : ℕ), P0 ≤ x.1 → Stat I T N M₀ x s →
      rd s.M rWp = toWord pos → rd s.M rEo = 0 → EntriesAt I pos L →
      Stat I T N M₀ (L.foldl (scanStep T N) x) (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s) ∧
      rd (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s).M rWp = toWord (pos + wordsOf L) ∧
      rd (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s).M rEo = 0
  | [], x, s, pos, _, h, hW, hE, _ => by
    simp only [wordsOf, List.map_nil, List.sum_nil, iterL, List.foldl_nil, Nat.add_zero]
    exact ⟨h, hW, hE⟩
  | e :: L, x, s, pos, hx, h, hW, hE, hL => by
    have hw : wordsOf (e :: L) = qWords e + wordsOf L := by simp [wordsOf]
    rw [hw, iterL_add, List.foldl_cons]
    obtain ⟨h1, w1, e1⟩ := entry_semK h (hTab.mono hx) hN hW hE hL.1
    obtain ⟨h2, w2, e2⟩ := scan_semK hTab hN L _ _ _
      (Nat.le_trans hx (scanStep_ge T N x e)) h1 w1 e1 hL.2
    exact ⟨h2, by rw [w2, Nat.add_assoc], e2⟩

/-! ## The answers already in memory -/

/-- The digest whose packed words are the 4 heap words at `ansB + 4q`. -/
def ansDigest (M : Mem) (q : ℕ) : Digest :=
  ⟨(wordsBytes ((List.range 4).map fun m => rd M (ansB + 4 * q + m))).toArray, by
    simp [wordsBytes_length]⟩

theorem ansDigest_words (M : Mem) (q : ℕ) {m : ℕ} (hm : m < 4) :
    (packBytes (ansDigest M q).toList).getD m 0 = rd M (ansB + 4 * q + m) := by
  have e : (ansDigest M q).toList = wordsBytes ((List.range 4).map fun m => rd M (ansB + 4 * q + m)) :=
    rfl
  rw [e, packBytes_wordsBytes, List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

/-- The digests at `ansB + 4q` for `q < P0`: the answers a scan from `P0` starts with. -/
def ansList (M : Mem) (P0 : ℕ) : List Digest := (List.range P0).map (ansDigest M)

theorem ansList_length (M : Mem) (P0 : ℕ) : (ansList M P0).length = P0 := by simp [ansList]

theorem ansList_words (M : Mem) (P0 : ℕ) {q : ℕ} (hq : q < P0) {m : ℕ} (hm : m < 4) :
    rd M (ansB + 4 * q + m) = (packBytes ((ansList M P0).getD q default).toList).getD m 0 := by
  have e : (ansList M P0).getD q default = ansDigest M q := by
    rw [List.getD_eq_getElem _ _ (by rw [ansList_length]; exact hq)]
    simp [ansList]
  rw [e, ansDigest_words M q hm]

/-! ## The whole scan from the middle -/

/-- **The seed block of a scan from the middle** writes the state's 4 packed words into
`H[0 … 3]`, keeps `rCn5` and the heap outside `H` (the mirror of `SeedOK`), from every state. -/
def SeedOKK (sd : XIR) (I : Array Word) (st : Digest) : Prop :=
  WF sd ∧ ¬ Writes sd rCC ∧ ∀ s : St, Inv s.M → chEnd ≤ s.M.size →
    (∀ m < 4, rd (semXIR I sd s).M (hB + m) = (packBytes st.toList).getD m 0) ∧
    rd (semXIR I sd s).M rCn5 = rd s.M rCn5 ∧
    (∀ y, regs ≤ y → (y < hB ∨ hB + 16 ≤ y) → rd (semXIR I sd s).M y = rd s.M y)

/-- **The seed block, relative to the state `s₀` the scan is run from**: as `SeedOKK`, on the
states the block can be run on, those of `s₀`'s size with `s₀`'s heap outside the table region
`[chB, hB)`. A block that copies the state from the heap (a state that depends on `s₀`) satisfies
this, not `SeedOKK`. -/
def SeedOKKAt (sd : XIR) (I : Array Word) (st : Digest) (s₀ : St) : Prop :=
  WF sd ∧ ¬ Writes sd rCC ∧ ∀ s : St, Inv s.M → s.M.size = s₀.M.size →
    (∀ y, regs ≤ y → (y < chB ∨ hB ≤ y) → rd s.M y = rd s₀.M y) →
    (∀ m < 4, rd (semXIR I sd s).M (hB + m) = (packBytes st.toList).getD m 0) ∧
    rd (semXIR I sd s).M rCn5 = rd s.M rCn5 ∧
    (∀ y, regs ≤ y → (y < hB ∨ hB + 16 ≤ y) → rd (semXIR I sd s).M y = rd s.M y)

theorem SeedOKK.at {sd : XIR} {I : Array Word} {st : Digest} (h : SeedOKK sd I st) {s₀ : St}
    (hsz : chEnd ≤ s₀.M.size) : SeedOKKAt sd I st s₀ :=
  ⟨h.1, h.2.1, fun s hM hs _ => h.2.2 s hM (hs ▸ hsz)⟩

theorem startPsK_vals (pL P0 tl off : ℕ) (M : Mem) (hs : regs ≤ M.size) :
    rd (runPrims (startPsK pL P0 tl off) M) rWp = toWord (pL + 1) ∧
    rd (runPrims (startPsK pL P0 tl off) M) rEo = 0 ∧
    rd (runPrims (startPsK pL P0 tl off) M) rPi = toWord P0 ∧
    rd (runPrims (startPsK pL P0 tl off) M) rTl = toWord tl ∧
    rd (runPrims (startPsK pL P0 tl off) M) rTh = 4 ∧
    rd (runPrims (startPsK pL P0 tl off) M) rTo = toWord off := by
  simp only [regs] at hs
  simp only [startPsK, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | omega | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption)) | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption)) only [rd_set_self, rd_set_ne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

theorem startPsK_frame (pL P0 tl off : ℕ) (M : Mem) {i : ℕ} (h : i ≠ rWp ∧ i ≠ rEo ∧ i ≠ rPi ∧
    i ≠ rTl ∧ i ≠ rTh ∧ i ≠ rTo ∧ i ≠ rMt) : rd (runPrims (startPsK pL P0 tl off) M) i = rd M i := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  apply rd_runPrims_of_not_writes
  simp only [startPsK, List.mem_cons, List.mem_nil_iff, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;>
    first | exact Ne.symm a | exact Ne.symm b | exact Ne.symm c | exact Ne.symm d |
      exact Ne.symm e | exact Ne.symm f | exact Ne.symm g

/-- **The chain scan from the middle, end to end**: on a domain tape of a SNARK proof, with a table
that realises the targets after `P0` (`TabWK`), a seed block that writes the state `st₀`
(`SeedOKKAt`), the first target `T P0 st₀` of `tl` bytes with its message at tape offset `off`, and
answers `zs` of the positions below `P0` at `ansB + 4q`: the answers at `ansB + 4q` are those of
the scan fold started at `(P0, st₀, zs)`; the heap outside `[chB, chEnd)` is kept. -/
theorem chainIRK_sem_at {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    {T : ℕ → Digest → ByteArray} {N : ℕ} (hN : N < 2 ^ 11) {tab : List Word} {sd : XIR}
    {P0 tl off : ℕ} (hP0 : P0 < N) {st₀ : Digest}
    (hT : TabWK (extractorInput c π L).toArray T N P0 tab)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size)
    (hsd : SeedOKKAt sd (extractorInput c π L).toArray st₀ s)
    (htl : toWord tl = toWord (T P0 st₀).size) (hsz0 : (T P0 st₀).size < 2 ^ 64)
    (hto : off < 2 ^ 62)
    (htg : ∀ j < ((T P0 st₀).size + 7) / 8, (packBytes (T P0 st₀).data.toList).getD j 0 =
      if j < 4 then (packBytes st₀.toList).getD j 0
      else (extractorInput c π L).toArray.getD (off + (j - 4)) 0)
    {zs : List Digest} (hzl : zs.length = P0)
    (hza : ∀ q < P0, ∀ m < 4,
      rd s.M (ansB + 4 * q + m) = (packBytes (zs.getD q default).toList).getD m 0) :
    (L.foldl (scanStep T N) (P0, st₀, zs)).1 ≤ N ∧
    (∀ q < (L.foldl (scanStep T N) (P0, st₀, zs)).1, ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M
          (ansB + 4 * q + m) =
        (packBytes ((L.foldl (scanStep T N) (P0, st₀, zs)).2.2.getD q default).toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M y =
        rd s.M y) := by
  set I := (extractorInput c π L).toArray with hI
  have hW : wordsOf L < 2 ^ 64 := by
    have := tape_entries_end4 c π L hs
    rw [entryOff_length] at this
    simp only [wordsOf]; (clear * - hs ht this; omega)
  have htab : tab.length = 4 * (N + 1) := hT.1
  -- the count
  have c1 := cnt_sem c π L hs hq ht s hM
  have hh1 : ∀ y, regs ≤ y → rd (semXIR I (cntIR pL) s).M y = rd s.M y :=
    fun y hy => cnt_heap pL I s hM hy
  have hM1 := inv_sem I (wf_cntIR pL) hM
  have z1 := size_sem I (cntIR pL) s
  rw [chainIRK, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  generalize semXIR I (cntIR pL) s = s1 at c1 hh1 hM1 z1
  -- the table
  obtain ⟨t1, t2, hM2, z2⟩ := storesIR_sem I tab chB s1 hM1 (by simp only [chB_eq, regs]; omega)
    (by rw [z1, htab]; simp only [chB_eq, chEnd] at hsz ⊢; (clear * - hN hsz z1; omega))
    (by rw [htab, chB_eq]; (clear * - hN; omega))
  generalize semXIR I (storesIR chB tab) s1 = s2 at t1 t2 hM2 z2
  have c2 : rd s2.M rCn5 = toWord (wordsOf L) := by
    rw [t2 _ (by decide) (by decide) (by decide) (.inl (by simp only [rCn5, chB_eq]; omega)), c1]
  have hh2 : ∀ y, regs ≤ y → (y < chB ∨ hB ≤ y) → rd s2.M y = rd s.M y := fun y hy hyc => by
    have hy' := hy
    simp only [regs] at hy'
    rw [t2 y (by simp only [cTmp]; (clear * - hy'; omega)) (by simp only [rAd4]; (clear * - hy'; omega))
      (by simp only [rKd]; (clear * - hy'; omega))
      (by rw [htab]; simp only [chB_eq, hB_eq] at hyc ⊢; (clear * - hN hyc; omega)), hh1 y hy]
  -- the seed
  obtain ⟨wsd, -, hsd⟩ := hsd
  obtain ⟨d1, d2, d3⟩ := hsd s2 hM2 (by rw [z2, z1]) hh2
  have hM3 := inv_sem I wsd hM2
  have z3 := size_sem I sd s2
  generalize semXIR I sd s2 = s3 at d1 d2 d3 hM3 z3
  -- the start
  have hs3 := hM3.1
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := startPsK_vals pL P0 tl off s3.M hs3
  have e4 : semXIR I (.blk (startPsK pL P0 tl off)) s3 =
      ⟨runPrims (startPsK pL P0 tl off) s3.M, s3.o⟩ := rfl
  rw [e4]
  have hM4 : Inv (runPrims (startPsK pL P0 tl off) s3.M) := inv_runPrims (by
    simp [startPsK, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]) hM3
  have hh4 : ∀ y, regs ≤ y → rd (runPrims (startPsK pL P0 tl off) s3.M) y = rd s3.M y :=
    fun y hy => startPsK_frame pL P0 tl off _ (by
      simp only [regs] at hy; simp only [rWp, rEo, rPi, rTl, rTh, rTo, rMt]; (clear * - hy; omega))
  have c4 : rd (runPrims (startPsK pL P0 tl off) s3.M) rCn5 = toWord (wordsOf L) := by
    rw [startPsK_frame pL P0 tl off _ (by decide), d2, c2]
  generalize hM4' : runPrims (startPsK pL P0 tl off) s3.M = M4 at v1 v2 v3 v4 v5 v6 hM4 hh4 c4
  -- the loop
  have hc : rCC < M4.size := by
    have := hM4.1; simp only [regs] at this; simp only [rCC]; (clear * - this; omega)
  have e5 : semXIR I (.loopT rCC rCn5 ⟨0, 1, 1⟩ (wordIR N)) ⟨M4, s3.o⟩ =
      iterL (semXIR I (wordIR N)) rCC (wordsOf L) ⟨entryT rCC rCn5 M4, s3.o⟩ := by
    simp only [semXIR, rd_entryT hc, c4, toNat_toWord hW]
  rw [e5]
  have hE : Inv (entryT rCC rCn5 M4) := inv_of_frame hM4 (size_entryT ..)
    fun i hi => entryT_frame _ (by simp only [rCC]; (clear * - hi; omega))
  have ef : ∀ i, i ≠ rCC → rd (entryT rCC rCn5 M4) i = rd M4 i := fun i hi => entryT_frame _
    (Ne.symm hi)
  have zE : (entryT rCC rCn5 M4).size = s.M.size := by
    rw [size_entryT, ← hM4', size_runPrims, z3, z2, z1]
  -- the heap at the loop's entry
  have hpE : ∀ y, regs ≤ y → rd (entryT rCC rCn5 M4) y = rd s3.M y := fun y hy => by
    rw [ef _ (by simp only [rCC, regs] at hy ⊢; (clear * - hy; omega)), hh4 y hy]
  have tabE : ∀ i < tab.length, rd (entryT rCC rCn5 M4) (chB + i) = tab.getD i 0 := fun i hi => by
    rw [hpE _ (by simp only [chB_eq, regs]; omega),
      d3 _ (by simp only [chB_eq, regs]; omega)
        (.inl (by rw [htab] at hi; simp only [chB_eq, hB_eq] at hi ⊢; (clear * - hN hi; omega))),
      t1 i hi]
  have hst : Stat I T N (entryT rCC rCn5 M4) (P0, st₀, zs) ⟨entryT rCC rCn5 M4, s3.o⟩ := {
    inv := hE
    size := by rw [zE]; exact hsz
    pi := by rw [ef _ (by decide), v3]
    pN := Nat.le_of_lt hP0
    len := hzl
    th := by rw [ef _ (by decide), v5]; decide
    tof := by
      rw [ef _ (by decide), v6, toNat_toWord (by (clear * - hto; omega))]
      exact hto
    tg := fun _ => by
      refine ⟨by rw [ef _ (by decide), v4]; exact htl, hsz0, fun j hj => ?_⟩
      have e1 : rd (entryT rCC rCn5 M4) rTh = 4 := by rw [ef _ (by decide), v5]
      have e2 : rd (entryT rCC rCn5 M4) rTo = toWord off := by rw [ef _ (by decide), v6]
      show (packBytes (T P0 st₀).data.toList).getD j 0 =
        exW I (entryT rCC rCn5 M4) (rd (entryT rCC rCn5 M4) rTh).toNat
          (rd (entryT rCC rCn5 M4) rTo).toNat j
      rw [htg j hj, e1, e2, toNat_toWord (by (clear * - hto; omega)),
        show (4 : Word).toNat = 4 from rfl, exW]
      by_cases hj4 : j < 4
      · rw [ite_eq_left hj4, ite_eq_left hj4, hpE _ (by simp only [hB_eq, regs]; omega), d1 j hj4]
      · rw [ite_eq_right hj4, ite_eq_right hj4,
          show off + j - 4 = off + (j - 4) by (clear * - hj4; omega)]
    ans := fun q hq m hm => by
      have hq' : q < P0 := hq
      rw [hpE _ (by simp only [ansB_eq, regs]; omega),
        d3 _ (by simp only [ansB_eq, regs]; omega)
          (.inr (by simp only [ansB_eq, hB_eq]; omega)),
        hh2 _ (by simp only [ansB_eq, regs]; omega) (.inr (by simp only [ansB_eq, hB_eq]; omega))]
      exact hza q hq' m hm
    heap := fun _ _ _ _ => rfl }
  have hTab : TabOKK I T N P0 (entryT rCC rCn5 M4) := fun p hp0 hpN => by
    obtain ⟨a1, a2⟩ := hT.2 p hp0 hpN
    have r : ∀ k < 2, rd (entryT rCC rCn5 M4) (chB + 4 * p + k) = tab.getD (4 * p + k) 0 :=
      fun k hk => by rw [Nat.add_assoc, tabE _ (by rw [htab]; (clear * - hpN hk; omega))]
    refine ⟨by rw [r 1 (by norm_num)]; exact a1, fun hpN' st => ?_⟩
    obtain ⟨b1, b2, b3⟩ := a2 hpN' st
    refine ⟨by rw [show chB + 4 * p = chB + 4 * p + 0 from rfl, r 0 (by norm_num)]; exact b1, b2,
      fun j hj => ?_⟩
    rw [b3 j hj, r 1 (by norm_num)]
  have hent := entriesAt_tape c π L hs hq ht 0 (Nat.zero_le _)
  simp only [entryOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
    List.drop_zero] at hent
  obtain ⟨g1, -, -⟩ := scan_semK hTab hN L (P0, st₀, zs) ⟨entryT rCC rCn5 M4, s3.o⟩ (pL + 1)
    (Nat.le_refl _) hst (by rw [ef _ (by decide), v1]) (by rw [ef _ (by decide), v2]) hent
  refine ⟨g1.pN, fun q hq m hm => g1.ans q hq m hm, fun y hy hyc => ?_⟩
  have y1 : y < hB ∨ hB + 16 ≤ y := by
    rcases hyc with h | h
    · left; simp only [chB_eq, hB_eq] at h ⊢; (clear * - h; omega)
    · right; simp only [chEnd, hB_eq] at h ⊢; (clear * - h; omega)
  have y2 : y < ansB ∨ chEnd ≤ y := by
    rcases hyc with h | h
    · left; simp only [chB_eq, ansB_eq] at h ⊢; (clear * - h; omega)
    · right; exact h
  have y3 : y < chB ∨ hB ≤ y := by
    rcases hyc with h | h
    · left; exact h
    · right; simp only [chEnd, hB_eq] at h ⊢; (clear * - h; omega)
  rw [g1.heap y hy y1 y2, hpE y hy, d3 y hy y1, hh2 y hy y3]

/-- **The chain scan from the middle, end to end**, for a seed block that writes the state from
every state (`SeedOKK`). -/
theorem chainIRK_sem {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    {T : ℕ → Digest → ByteArray} {N : ℕ} (hN : N < 2 ^ 11) {tab : List Word} {sd : XIR}
    {P0 tl off : ℕ} (hP0 : P0 < N) {st₀ : Digest}
    (hT : TabWK (extractorInput c π L).toArray T N P0 tab)
    (hsd : SeedOKK sd (extractorInput c π L).toArray st₀)
    (htl : toWord tl = toWord (T P0 st₀).size) (hsz0 : (T P0 st₀).size < 2 ^ 64)
    (hto : off < 2 ^ 62)
    (htg : ∀ j < ((T P0 st₀).size + 7) / 8, (packBytes (T P0 st₀).data.toList).getD j 0 =
      if j < 4 then (packBytes st₀.toList).getD j 0
      else (extractorInput c π L).toArray.getD (off + (j - 4)) 0)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size)
    {zs : List Digest} (hzl : zs.length = P0)
    (hza : ∀ q < P0, ∀ m < 4,
      rd s.M (ansB + 4 * q + m) = (packBytes (zs.getD q default).toList).getD m 0) :
    (L.foldl (scanStep T N) (P0, st₀, zs)).1 ≤ N ∧
    (∀ q < (L.foldl (scanStep T N) (P0, st₀, zs)).1, ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M
          (ansB + 4 * q + m) =
        (packBytes ((L.foldl (scanStep T N) (P0, st₀, zs)).2.2.getD q default).toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M y =
        rd s.M y) :=
  chainIRK_sem_at c π L hs hq ht hN hP0 hT s hM hsz (hsd.at hsz) htl hsz0 hto htg hzl hza

/-- **The chain from the middle, recovered**: with the hypotheses of `chainIRK_sem_at`, on a log
with no state hit, when every query after `P0` carries its state: an answer `a` of the first-match
chain from `(P0, st₀)` at a position `P0 ≤ i < N` is at `ansB + 4i`; the answer cells below
`ansB + 4 P0` and the heap outside `[chB, chEnd)` are kept. -/
theorem chainIRK_answers {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    {T : ℕ → Digest → ByteArray} {N : ℕ} (hN : N < 2 ^ 11) {tab : List Word} {sd : XIR}
    {P0 tl off : ℕ} (hP0 : P0 < N) {st₀ : Digest}
    (hT : TabWK (extractorInput c π L).toArray T N P0 tab)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size)
    (hsd : SeedOKKAt sd (extractorInput c π L).toArray st₀ s)
    (htl : toWord tl = toWord (T P0 st₀).size) (hsz0 : (T P0 st₀).size < 2 ^ 64)
    (hto : off < 2 ^ 62)
    (htg : ∀ j < ((T P0 st₀).size + 7) / 8, (packBytes (T P0 st₀).data.toList).getD j 0 =
      if j < 4 then (packBytes st₀.toList).getD j 0
      else (extractorInput c π L).toArray.getD (off + (j - 4)) 0)
    (hTs : ∀ i d, P0 < i → stateIn (T i d) = some d) (hS : ¬ StateHit L) :
    (∀ i, P0 ≤ i → i < N → ∀ a, fmFrom T P0 st₀ L i = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M
          (ansB + 4 * i + m) = (packBytes a.toList).getD m 0) ∧
    (∀ q < P0, ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M
          (ansB + 4 * q + m) = rd s.M (ansB + 4 * q + m)) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainIRK pL N tab sd P0 tl off) s).M y =
        rd s.M y) := by
  have hzl := ansList_length s.M P0
  obtain ⟨-, hans, hheap⟩ := chainIRK_sem_at c π L hs hq ht hN hP0 hT s hM hsz hsd htl hsz0 hto
    htg hzl (fun q hq m hm => ansList_words s.M P0 hq hm)
  refine ⟨fun i hi0 hiN a ha m hm => ?_, fun q hq m hm => ?_, hheap⟩
  · obtain ⟨good, answer⟩ := scanK_answers (N := N) hzl hTs hS hi0 hiN ha
    rw [hans i good m hm, answer]
  · rw [hans q (Nat.lt_of_lt_of_le hq (scanK_ge T N P0 st₀ _ L)) m hm,
      scanK_prefix T N P0 st₀ _ L (by rw [hzl]; exact hq), ← ansList_words s.M P0 hq hm]

end Lvm.X
