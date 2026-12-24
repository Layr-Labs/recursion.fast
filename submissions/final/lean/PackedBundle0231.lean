import PackedBundle0224Part1

section ScopeLvm6XDescSbL
-- lvm6 X8a (X7b §3 item 1): the agreement-set builder's lanes on the machine. A `loopK` whose count
-- register holds `m ≤ K` runs `m` times (`loopK_runLe`); one lane `q` of `sbIR` ORs `word(q, j) ⊕ enc_q(j)` into
-- flag `j` (`laneB_sem`), so after `q` lanes flag `j` is zero iff lanes `< q` agree at `j` (`FlagInv`). New.


/-!
# The builder's lanes

* **`entryK_min`**, **`loopK_runLe`**: the `loopK` counter is `min(M[n], K)`; with `M[n] = m ≤ K` the loop runs
  `m` times (the builder's lane loop: `occ ≤ K` lanes, `K` charged).
* **`cmpLoop_sem`**: the comparison loop of a lane, `flag[j] := flag[j] ||| (word[j] ⊕ row[j])`.
* **`laneB_sem`**: one lane (copy of the column's `d + 1` coefficients, zero pad, `fwdNIR`, comparison) keeps
  `SrcEq` (the heap outside `[sA B, fdEnd B ℓ)`), the basis table, and advances `FlagInv` from `q` to `q + 1`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-! ## `loopK` with a count below its bound -/

/-- The `loopK` counter when the count register holds `m ≤ K`. -/
theorem entryK_min {c n m K : ℕ} {M : Mem} (hM : Inv M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hnT : n ≠ cTmp) (hN : rd M n = toWord m) (hmK : m ≤ K) (hK : K < 2 ^ 64) :
    rd (entryK c n (toWord K) M) c = toWord m := by
  have hs := hM.1
  simp only [regs] at hs hcr
  have hm : m < 2 ^ 64 := lt_of_le_of_lt hmK hK
  unfold entryK; dsimp only
  have h1 : rd (M.setIfInBounds c (toWord K)) n = toWord m := by rw [rd_set_ne (Ne.symm hn), hN]
  have h2 : rd (M.setIfInBounds c (toWord K)) c = toWord K := rd_set_self (by omega)
  rw [h1, h2]
  have hsz : cTmp < (M.setIfInBounds c (toWord K)).size := by simp only [size_set, cTmp]; omega
  rcases Nat.lt_or_ge m K with h | h
  · have hl : XOp.ltu.eval (toWord m) (toWord K) = 1 := by
      simp only [XOp.eval, (toWord_lt_toWord hm hK).2 h, if_true]
    have h3 : rd ((M.setIfInBounds c (toWord K)).setIfInBounds cTmp 1) cTmp = 1 := rd_set_self hsz
    have h4 : rd ((M.setIfInBounds c (toWord K)).setIfInBounds cTmp 1) n = toWord m := by
      rw [rd_set_ne (by simp only [cTmp] at hnT ⊢; omega), h1]
    rw [hl, h3, if_neg (by decide), h4, rd_set_self (by simp only [size_set]; omega)]
    simp only [XOp.eval, BitVec.or_self]
  · have e : m = K := le_antisymm hmK h
    subst e
    have hl : XOp.ltu.eval (toWord m) (toWord m) = 0 := by simp [XOp.eval]
    rw [hl, rd_set_self hsz, if_pos rfl, rd_set_ne (by simp only [cTmp]; omega), h2]

attribute [local irreducible] entryK storeM

/-- **A `loopK` run `m ≤ K` times**: an invariant preserved by the body for `j < m` holds after the loop. -/
theorem loopK_runLe (I : Array Word) {c n m K : ℕ} (b : XIR) (P : ℕ → St → Prop) (s : St)
    (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hnT : n ≠ cTmp) (hN : rd s.M n = toWord m)
    (hmK : m ≤ K) (hK : K < 2 ^ 64) (h0 : P 0 ⟨entryK c n (toWord K) s.M, s.o⟩)
    (hstep : ∀ j s, j < m → P j s → P (j + 1) (decS c (semXIR I b s))) :
    P m (semXIR I (.loopK c n (toWord K) b) s) := by
  have e : semXIR I (.loopK c n (toWord K) b) s =
      iterL (semXIR I b) c m ⟨entryK c n (toWord K) s.M, s.o⟩ := by
    simp only [semXIR, entryK_min hM hc hcr hn hnT hN hmK hK, toNat_toWord (lt_of_le_of_lt hmK hK)]
  rw [e]
  simpa using iterL_ind P hstep m 0 _ (by omega) h0

/-! ## The kit: registers not written -/

theorem sRun_frame (H : ℕ → Word) : ∀ (os : List SOp) (f : ℕ → Word) (r : ℕ), (∀ o ∈ os, o.dst ≠ r) →
    sRun H os f r = f r
  | [], _, _, _ => rfl
  | o :: os, f, r, h => by
    rw [sRun, sRun_frame H os _ r (fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho'))]
    have := h o List.mem_cons_self
    cases o <;> simp only [SOp.step, SOp.dst] at this ⊢ <;> rw [Function.update_apply, if_neg (Ne.symm this)]

theorem trkB {r : ℕ} (h1 : 9 ≤ r) (h2 : r < 256) : Trk r := ⟨h2, Or.inr h1⟩

/-- A program writing only registers below `187` keeps the builder's registers. -/
theorem keepHi (I : Array Word) {P : XIR} (hw : WF P) (ha : AllBelow 187 P) (s : St) (hM : Inv s.M) {i : ℕ}
    (hi : 187 ≤ i) (hi2 : i < 256) : rd (semXIR I P s).M i = rd s.M i :=
  frame I P s hw hM i hi2 (nw_of_allBelow hi ha)

/-! ## The builder's state -/

/-- The heap outside the builder's scratch `[sA B, fdEnd B ℓ)` is `M₀`'s. -/
def SrcEq (M₀ : Mem) (B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ x, regs ≤ x → (x < sA B ∨ fdEnd B ℓ ≤ x) → rd M x = rd M₀ x

/-- A source address: a heap word outside the scratch. -/
def OutB (B ℓ x : ℕ) : Prop := regs ≤ x ∧ (x < sA B ∨ fdEnd B ℓ ≤ x)

/-- The basis table at `tbA' B ℓ`. -/
def TabOk (N B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ v < N, ∀ i < N, rdK M (tbA' B ℓ + N * v + i) = (wRow ptK N v).getD i 0

/-- **The flags after `q` lanes**: flag `j` is zero iff lanes `q' < q` agree with the word at `j`. -/
def FlagInv (M₀ : Mem) (N ℓ B colB str d tS r q : ℕ) (M : Mem) : Prop :=
  ∀ j < 2 ^ ℓ, (rd M (flA B ℓ + j) = 0 ↔
    ∀ q' < q, encRow M₀ N ℓ colB str d q' j = rdK M₀ (tbBase M₀ tS r + q' + tbOcc M₀ tS r * j))

/-! ## Pure runs of the lane's straight-line pieces -/

theorem lnPre_run (H f : ℕ → Word) {ℓ B colB str q : ℕ} (hQ : f bQ = toWord q) :
    let L : List SOp := [.cst bU (toWord str), .op .mul bT bQ bU, .cst bU (toWord colB), .op .add ySr bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))]
    sLd H L f ∧ sRun H L f ySr = toWord (q * str + colB) ∧ sRun H L f yStr = toWord 1 ∧
      sRun H L f yDs = toWord (rwA B ℓ) := by
  intro L
  replace hQ : f 194 = toWord q := hQ
  refine ⟨by simp [L, sLd, SOp.LdOk], ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, L, sRun, SOp.step, Function.update_apply, bU, bT, bQ, ySr, yStr,
      yDs, hQ, mul_toWord, add_toWord]

theorem cmpPre_run (H f : ℕ → Word) {ℓ B base q : ℕ} (hQ : f bQ = toWord q) (hB : f bBase = toWord base) :
    let L : List SOp := [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
      .cst bN2 (toWord (2 ^ ℓ))]
    sLd H L f ∧ sRun H L f bP = toWord (base + q) ∧ sRun H L f bF = toWord (flA B ℓ) ∧
      sRun H L f bR = toWord (rwA B ℓ) ∧ sRun H L f bN2 = toWord (2 ^ ℓ) := by
  intro L
  replace hQ : f 194 = toWord q := hQ
  replace hB : f 192 = toWord base := hB
  refine ⟨by simp [L, sLd, SOp.LdOk], ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, L, sRun, SOp.step, Function.update_apply, bP, bBase, bQ, bF, bR,
      bN2, hQ, hB, add_toWord]

/-- The comparison's loads and flag. -/
def cmpA : List SOp := [.ld bv bP, .ld be bR, .op .xor bv bv be, .ld bf bF, .op .or bf bf bv]

/-- The comparison's pointer steps. -/
def cmpB : List SOp := [.op .add bP bP bOcc, .op .add bR bR cOne, .op .add bF bF cOne]

theorem cmpBody_eq : cmpBody = .seq (sIR cmpA) (.seq (.store bF bf) (sIR cmpB)) := rfl

theorem cmpA_run (H f : ℕ → Word) {P R F : ℕ} (hP : f bP = toWord P) (hR : f bR = toWord R)
    (hF : f bF = toWord F) (hP2 : P < 2 ^ 64) (hR2 : R < 2 ^ 64) (hF2 : F < 2 ^ 64) (hPr : regs ≤ P)
    (hRr : regs ≤ R) (hFr : regs ≤ F) :
    sLd H cmpA f ∧ sRun H cmpA f bf = H F ||| (H P ^^^ H R) := by
  replace hP : f 195 = toWord P := hP
  replace hR : f 196 = toWord R := hR
  replace hF : f 197 = toWord F := hF
  simp only [regs] at hPr hRr hFr
  have t0 : (toWord P).toNat = P := toNat_toWord hP2
  have t1 : (toWord R).toNat = R := toNat_toWord hR2
  have t2 : (toWord F).toNat = F := toNat_toWord hF2
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, cmpA, SOp.LdOk, SOp.step, Function.update_apply, bv, bP, be,
      bR, bf, bF, hP, hR, hF, t0, t1, t2, regs]
    try simp
    try omega
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, cmpA, SOp.step, Function.update_apply, bv, bP, be, bR, bf,
      bF, hP, hR, hF, t0, t1, t2, XOp.eval]

theorem cmpB_run (H f : ℕ → Word) {P R F occ : ℕ} (hP : f bP = toWord P) (hR : f bR = toWord R)
    (hF : f bF = toWord F) (hO : f bOcc = toWord occ) (h1 : f cOne = 1) :
    sLd H cmpB f ∧ sRun H cmpB f bP = toWord (P + occ) ∧ sRun H cmpB f bR = toWord (R + 1) ∧
      sRun H cmpB f bF = toWord (F + 1) := by
  replace hP : f 195 = toWord P := hP
  replace hR : f 196 = toWord R := hR
  replace hF : f 197 = toWord F := hF
  replace hO : f 193 = toWord occ := hO
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, cmpB, SOp.LdOk], ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, cmpB, SOp.step, Function.update_apply, bP, bR, bF, bOcc, cOne,
      hP, hR, hF, hO, h1, add_toWord, add_one_toWord]

theorem ok_cmpA : ∀ o ∈ cmpA, o.Ok := by
  simp +decide [cmpA, SOp.Ok, Trk, regs, bv, bP, be, bR, bf, bF]

theorem ok_cmpB : ∀ o ∈ cmpB, o.Ok := by
  simp +decide [cmpB, SOp.Ok, Trk, regs, bP, bR, bF, bOcc, cOne]

/-! ## The comparison loop -/

/-- **A lane's comparison loop**: `flag[j] := flag[j] ||| (word[j] ⊕ row[j])` for `j < 2^ℓ`, the word at
`P0 + occ·j`, the row at `rwA B ℓ`; the rest of the heap and the lane registers kept. -/
theorem cmpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B P0 occ : ℕ} (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size) (hP0 : rd s.M bP = toWord P0)
    (hO : rd s.M bOcc = toWord occ) (hR0 : rd s.M bR = toWord (rwA B ℓ)) (hF0 : rd s.M bF = toWord (flA B ℓ))
    (hN2 : rd s.M bN2 = toWord (2 ^ ℓ))
    (hW : ∀ j < 2 ^ ℓ, regs ≤ P0 + occ * j ∧ P0 + occ * j < 2 ^ 64 ∧
      (P0 + occ * j < flA B ℓ ∨ flA B ℓ + 2 ^ ℓ ≤ P0 + occ * j)) :
    let s' := semXIR I (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧
      (∀ j < 2 ^ ℓ, rd s'.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) ||| (rd s.M (P0 + occ * j) ^^^
        rd s.M (rwA B ℓ + j))) ∧
      (∀ x, regs ≤ x → (x < flA B ℓ ∨ flA B ℓ + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
      rd s'.M bQ = rd s.M bQ ∧ rd s'.M bBase = rd s.M bBase ∧ rd s'.M bOcc = rd s.M bOcc := by
  intro s'
  have hs := hM.1
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  let Pinv : ℕ → St → Prop := fun j t ↦ Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M bP = toWord (P0 + occ * j) ∧ rd t.M bR = toWord (rwA B ℓ + j) ∧ rd t.M bF = toWord (flA B ℓ + j) ∧
    rd t.M bOcc = toWord occ ∧ rd t.M bQ = rd s.M bQ ∧ rd t.M bBase = rd s.M bBase ∧
    (∀ j' < j, rd t.M (flA B ℓ + j') = rd s.M (flA B ℓ + j') ||| (rd s.M (P0 + occ * j') ^^^
      rd s.M (rwA B ℓ + j'))) ∧
    (∀ x, regs ≤ x → (x < flA B ℓ ∨ flA B ℓ + j ≤ x) → rd t.M x = rd s.M x)
  have hE0 : ∀ i, i ≠ bC2 → i ≠ cTmp → rd (entryK bC2 bN2 (toWord (2 ^ ℓ)) s.M) i = rd s.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Pinv 0 ⟨entryK bC2 bN2 (toWord (2 ^ ℓ)) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hP0, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hR0, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hF0, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hO]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [bC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ j t, j < 2 ^ ℓ → Pinv j t → Pinv (j + 1) (decS bC2 (semXIR I cmpBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have ht := i1.1
    obtain ⟨w1, w2, w3⟩ := hW j hj
    simp only [regs] at w1 ht
    have hRj : rwA B ℓ + j < 2 ^ 64 := by omega
    have hFj : flA B ℓ + j < 2 ^ 64 := by omega
    obtain ⟨pr0, pr1⟩ := cmpA_run (rd t.M) (rd t.M) i3 i4 i5 w2 hRj hFj (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by simp only [regs]; omega)
    rw [cmpBody_eq, semXIR_seq]
    obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) cmpA t (rd t.M) i1 ok_cmpA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pr0
    have z1 := size_sIR I cmpA t
    generalize semXIR I (sIR cmpA) t = t1 at a1 a2 a3 z1
    have nA : ∀ r, Trk r → r ≠ bv → r ≠ be → r ≠ bf → rd t1.M r = rd t.M r := fun r hr h1 h2 h3 ↦ by
      rw [a1 r hr, sRun_frame _ _ _ _ (by simp [cmpA, SOp.dst]; omega)]
    rw [semXIR_seq]
    obtain ⟨c1, c2, hM2⟩ := store_sem I t1 a3 (p := bF) (v := bf) (x := flA B ℓ + j) (by decide) (by decide)
      ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i5)
      (by simp only [regs]; omega) hFj (by rw [z1, i2]; omega)
    have z2 := size_sem I (.store bF bf) t1
    generalize semXIR I (.store bF bf) t1 = t2 at c1 c2 hM2 z2
    have r2 : ∀ r, Trk r → r ≠ bv → r ≠ be → r ≠ bf → rd t2.M r = rd t.M r := fun r hr h1 h2 h3 ↦ by
      have := hr.1
      simp only [regs] at this
      rw [c2 r (by omega) (by rcases hr.2 with h | h <;> simp only [cTmp] <;> omega), nA r hr h1 h2 h3]
    obtain ⟨po0, po1, po2, po3⟩ := cmpB_run (rd t2.M) (rd t2.M) (P := P0 + occ * j) (R := rwA B ℓ + j)
      (F := flA B ℓ + j) (occ := occ)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i3)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i4)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i5)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i6)
      (hM2.2 0 (by decide))
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) cmpB t2 (rd t2.M) hM2 ok_cmpB (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      po0
    have z3 := size_sIR I cmpB t2
    generalize semXIR I (sIR cmpB) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ bC2 → rd (decS bC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ bP → r ≠ bR → r ≠ bF → rd t3.M r = rd t2.M r := fun r hr h1 h2 h3 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [cmpB, SOp.dst]; omega)]
    have hH : ∀ x, regs ≤ x → x ≠ flA B ℓ + j → rd (decS bC2 t3).M x = rd t.M x := fun x hx hx' ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [bC2]; omega), e2 x (by simp only [regs]; omega),
        c2 x hx' (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
    have v0 : rd (decS bC2 t3).M (flA B ℓ + j) = rd t.M (flA B ℓ + j) |||
        (rd t.M (P0 + occ * j) ^^^ rd t.M (rwA B ℓ + j)) := by
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), c1, a1 _ (trkB (by decide)
        (by decide)), pr1]
    have g1 : rd t.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    have g2 : rd t.M (P0 + occ * j) = rd s.M (P0 + occ * j) := i10 _ (by simp only [regs]; omega) (by omega)
    have g3 : rd t.M (rwA B ℓ + j) = rd s.M (rwA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po1]; congr 1; ring
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po2]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po3]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)),
        sRun_frame _ _ _ _ (by simp [cmpB, SOp.dst, bP, bR, bF, bOcc]),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i6]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i8]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [hH _ (by simp only [regs]; omega) (by omega), i9 j' hj']
      · rw [v0, g1, g2, g3]
    · rw [hH x hx (by omega), i10 x hx (by omega)]
  have hfin := loopK_run I cmpBody Pinv s hM (c := bC2) (n := bN2) (K := 2 ^ ℓ) (by decide) (by decide)
    (by decide) hN2 hL h0 hstep
  obtain ⟨f1, f2, -, -, -, f6, f7, f8, f9, f10⟩ := hfin
  exact ⟨f1, f2, f9, fun x hx hx' ↦ f10 x hx hx', f7, f8, f6.trans hO.symm⟩

/-! ## One lane -/

theorem keepC_of {r : ℕ} (h : 80 ≤ r) : KeepC r := by
  simp only [KeepC, yV, ySr, yDs, yC, yN, cTmp]; omega

/-- The flag update: `a ||| (w ⊕ v)` is zero iff `a` is and the values agree. -/
theorem flag_step {a w v : Word} {A : Prop} {e c : BF64} (ha : a = 0 ↔ A) (he : wK v = e) (hc : wK w = c) :
    (a ||| (w ^^^ v)) = 0 ↔ A ∧ e = c := by
  rw [show ((a ||| (w ^^^ v)) = 0) ↔ (a = 0 ∧ (w ^^^ v) = 0) from BitVec.or_eq_zero_iff,
    show ((w ^^^ v) = 0) ↔ w = v from BitVec.xor_eq_zero_iff, ha, ← he, ← hc, wK_inj]
  exact and_congr_right fun _ ↦ eq_comm

theorem forall_lt_succ' {P : ℕ → Prop} {q : ℕ} : ((∀ q' < q, P q') ∧ P q) ↔ ∀ q' < q + 1, P q' :=
  ⟨fun ⟨h1, h2⟩ q' hq' ↦ (Nat.lt_succ_iff_lt_or_eq.1 hq').elim (h1 q') (fun e ↦ e ▸ h2),
    fun h ↦ ⟨fun q' hq' ↦ h q' (by omega), h q (by omega)⟩⟩

/-- The lane's prologue. -/
def lnPre (ℓ B colB str : ℕ) : List SOp := [.cst bU (toWord str), .op .mul bT bQ bU, .cst bU (toWord colB),
  .op .add ySr bT bU, .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))]

/-- The comparison's prologue. -/
def cmpPre (ℓ B : ℕ) : List SOp := [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
  .cst bN2 (toWord (2 ^ ℓ))]

theorem laneB_eq (N ℓ B colB str d : ℕ) : laneB N ℓ B colB str d =
    .seq (sIR (lnPre ℓ B colB str)) (.seq (mcpLoop (d + 1)) (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
      (.seq (SOp.cst rA0 (toWord (rwA B ℓ))).ir (.seq (fwdNIR N ℓ (tbA' B ℓ)) (.seq (sIR (cmpPre ℓ B))
      (.seq (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) (sIR [.op .add bQ bQ cOne]))))))) := rfl

theorem ok_lnPre (ℓ B colB str : ℕ) : ∀ o ∈ lnPre ℓ B colB str, o.Ok := by
  simp +decide [lnPre, SOp.Ok, Trk, regs, bU, bT, bQ, ySr, yStr, yDs]

theorem ok_cmpPre (ℓ B : ℕ) : ∀ o ∈ cmpPre ℓ B, o.Ok := by
  simp +decide [cmpPre, SOp.Ok, Trk, regs, bP, bBase, bQ, bF, bR, bN2]

theorem ok_incQ : ∀ o ∈ [SOp.op .add bQ bQ cOne], o.Ok := by
  simp +decide [SOp.Ok, Trk, regs, bQ, cOne]

/-- **One lane `q`** of the builder: flags advance from `q` to `q + 1` lanes; sources, table, the word's base and
row stride kept; `q` incremented. -/
theorem laneB_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str d tS r q : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ x < d + 1, OutB B ℓ (colB + str * q + x)) (hC2 : colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd s.M bQ = toWord q) (hBa : rd s.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd s.M bOcc = toWord (tbOcc M₀ tS r))
    (hS : SrcEq M₀ B ℓ s.M) (hT : TabOk N B ℓ s.M) (hF : FlagInv M₀ N ℓ B colB str d tS r q s.M) :
    let s' := semXIR I (laneB N ℓ B colB str d) s
    Inv s'.M ∧ rd s'.M bQ = toWord (q + 1) ∧ rd s'.M bBase = rd s.M bBase ∧
      rd s'.M bOcc = rd s.M bOcc ∧ SrcEq M₀ B ℓ s'.M ∧ TabOk N B ℓ s'.M ∧
      FlagInv M₀ N ℓ B colB str d tS r (q + 1) s'.M := by
  intro s'
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have ec : q * str + colB = colB + str * q := by ring
  -- 1. the lane's prologue
  obtain ⟨p0, p1, p2, p3⟩ := lnPre_run (ℓ := ℓ) (B := B) (colB := colB) (str := str) (rd s.M) (rd s.M) hQ
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (lnPre ℓ B colB str) s (rd s.M) hM (ok_lnPre ℓ B colB str)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have r1 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ bT → rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M x =
      rd s.M x := fun x h1 h2 h3 h4 ↦ by
    rw [a1 x (trkB (by omega) h2), sRun_frame _ _ _ _ (by
      simp only [lnPre, SOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ySr, yStr, yDs]; omega)]
  have y1 : rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M ySr = toWord (colB + str * q) := by
    rw [a1 _ (trkB (by decide) (by decide))]; exact p1.trans (congrArg toWord ec)
  have y2 := (a1 _ (trkB (by decide) (by decide))).trans p2
  have y3 := (a1 _ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (lnPre ℓ B colB str) s
  simp only [s', laneB_eq, semXIR_seq]
  generalize semXIR I (sIR (lnPre ℓ B colB str)) s = s1 at a1 a2 a3 r1 y1 y2 y3 z1
  -- 2. the column's `d + 1` coefficients to the row
  have hcR : ∀ i < d + 1, regs ≤ colB + str * q + 1 * i ∧
      (colB + str * q + 1 * i < rwA B ℓ ∨ rwA B ℓ + (d + 1) ≤ colB + str * q + 1 * i) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hC i hi
    simp only [regs] at h1 ⊢
    omega
  obtain ⟨b1, b2, b3⟩ := mcpLoop_sem I s1 a3 (n := d + 1) (src := colB + str * q) (str := 1) (dst := rwA B ℓ)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ (hcR i hi).2)
    (fun i hi ↦ (hcR i hi).1) y1 y3 y2
  have z2 := size_sem I (mcpLoop (d + 1)) s1
  generalize semXIR I (mcpLoop (d + 1)) s1 = s2 at b1 b2 b3 z2
  -- 3. the zero pad
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 b3 (n := 2 ^ ℓ - (d + 1)) (dst := rwA B ℓ + (d + 1)) (by omega)
    (by simp only [regs]; omega) (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2).M x =
      rd s2.M x := fun x h1 h2 ↦
    keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 b3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2
  generalize semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2 = s3 at c1 c2 c3 k3 z3
  -- 4. the row pointer
  obtain ⟨d1, d2, d3, -⟩ := sOp_sem I s3 c3 (.cst rA0 (toWord (rwA B ℓ))) (by simp +decide [SOp.Ok, rA0, regs])
    (rd s3.M) (rd s3.M) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) trivial
  have z4 := size_sem I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3
  generalize semXIR I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3 = s4 at d1 d2 d3 z4
  have k4 : ∀ x, 190 ≤ x → x < 256 → rd s4.M x = rd s3.M x := fun x h1 h2 ↦ by
    rw [d1 x (trkB (by omega) h2)]
    simp only [SOp.step]
    rw [Function.update_apply, if_neg (by simp only [rA0]; omega)]
  have hA0 : rd s4.M rA0 = toWord (rwA B ℓ) := by
    rw [d1 _ (trkB (by decide) (by decide))]
    simp only [SOp.step, Function.update_self]
  -- the heap of `s4` outside the row is `s`'s
  have h4 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s4.M x = rd s.M x := fun x hx hx' ↦ by
    simp only [regs] at hx
    rw [d2 x (by simp only [regs]; omega), c2 x (by simp only [regs]; omega) (by omega),
      b2 x (keepC_of (by omega)) (by omega), a2 x (by simp only [regs]; omega)]
  have hY : ∀ i < 2 ^ ℓ, rdK s4.M (rwA B ℓ + i) =
      (fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) i := fun i hi ↦ by
    dsimp only
    by_cases hid : i < d + 1
    · rw [if_pos hid]
      obtain ⟨o1, o2⟩ := hC i hid
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), c2 _ (by simp only [regs]; omega) (by omega), b1 i hid,
        a2 _ (by simp only [regs] at o1 ⊢; omega), one_mul, hS _ o1 o2]
    · rw [if_neg hid]
      have e : rwA B ℓ + i = rwA B ℓ + (d + 1) + (i - (d + 1)) := by omega
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), e, c1 _ (by omega)]
      rfl
  -- 5. the encoding
  have hTab4 : ∀ v < N, ∀ i < N, rdK s4.M (tbA' B ℓ + N * v + i) = (wRow ptK N v).getD i 0 := fun v hv i hi ↦ by
    have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h4 _ (by simp only [regs]; omega) (by omega), this]
  obtain ⟨f1, f2, f3⟩ := fwdNIR_sem I s4 d3 hN (A := rwA B ℓ) (tb := tbA' B ℓ)
    (Y := fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) hℓN (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega) (Or.inr (by omega))
    hA0 hTab4 hY
  have k5 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (fwdNIR N ℓ (tbA' B ℓ)) s4).M x = rd s4.M x := fun x h1 h2 ↦
    keepHi I (wf_fwdNIR ..) (allBelow_fwdNIR ..) s4 d3 h1 h2
  have z5 := size_sem I (fwdNIR N ℓ (tbA' B ℓ)) s4
  generalize semXIR I (fwdNIR N ℓ (tbA' B ℓ)) s4 = s5 at f1 f2 f3 k5 z5
  -- the lane registers of `s5`
  have g5 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ bT → rd s5.M x = rd s.M x := fun x h1 h2 h3 h4' ↦ by
    rw [k5 x (by omega) h2, k4 x h1 h2, k3 x (by omega) h2, b2 x (keepC_of (by omega)) (Or.inl (by omega)),
      r1 x h1 h2 h3 h4']
  have q5 : rd s5.M bQ = toWord q := (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hQ
  have ba5 : rd s5.M bBase = toWord (tbBase M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hBa
  have oc5 : rd s5.M bOcc = toWord (tbOcc M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hO
  -- 6. the comparison's prologue
  obtain ⟨e0, e1, e2, e3, e4⟩ := cmpPre_run (ℓ := ℓ) (B := B) (rd s5.M) (rd s5.M) q5 ba5
  obtain ⟨m1, m2, m3, -⟩ := sIR_sem I (rd s5.M) (cmpPre ℓ B) s5 (rd s5.M) f3 (ok_cmpPre ℓ B) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) e0
  have z6 := size_sIR I (cmpPre ℓ B) s5
  have r6 : ∀ x, x = bQ ∨ x = bBase ∨ x = bOcc → rd (semXIR I (sIR (cmpPre ℓ B)) s5).M x = rd s5.M x :=
    fun x hx ↦ by
      rw [m1 x (by rcases hx with rfl | rfl | rfl <;> exact trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by
        rcases hx with rfl | rfl | rfl <;> simp +decide [cmpPre, SOp.dst, bP, bF, bR, bN2, bQ, bBase, bOcc])]
  have hP6 := (m1 _ (trkB (by decide) (by decide))).trans e1
  have hF6 := (m1 _ (trkB (by decide) (by decide))).trans e2
  have hR6 := (m1 _ (trkB (by decide) (by decide))).trans e3
  have hN6 := (m1 _ (trkB (by decide) (by decide))).trans e4
  generalize semXIR I (sIR (cmpPre ℓ B)) s5 = s6 at m1 m2 m3 z6 r6 hP6 hF6 hR6 hN6
  -- 7. the comparison loop
  obtain ⟨g1, -, g3, g4, g5', g6, g7⟩ := cmpLoop_sem I s6 m3 (ℓ := ℓ) (B := B) (P0 := tbBase M₀ tS r + q)
    (occ := tbOcc M₀ tS r) (by simp only [regs]; omega) hE (by omega) hP6 ((r6 _ (by simp)).trans oc5) hR6 hF6
    hN6 (fun j hj ↦ by
      obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
      simp only [regs] at o1 ⊢
      exact ⟨o1, o3, by omega⟩)
  generalize semXIR I (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) s6 = s7 at g1 g3 g4 g5' g6 g7
  -- 8. `q + 1`
  have hQ7 : rd s7.M bQ = toWord q := by rw [g5', r6 _ (by simp), q5]
  obtain ⟨n1, n2, n3, -⟩ := sIR_sem I (rd s7.M) [.op .add bQ bQ cOne] s7 (rd s7.M) g1 ok_incQ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  -- the heap of `s6` outside the row and the flags is `s`'s
  have h6 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s6.M x = rd s.M x := fun x hx hx' ↦ by
    rw [m2 x hx, f2 x hx (by omega), h4 x hx (by omega)]
  have h7 : ∀ x, regs ≤ x → (x < flA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) →
      rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M x = rd s.M x := fun x hx hx' ↦ by
    rw [n2 x hx, g4 x hx (by omega), h6 x hx (by omega)]
  refine ⟨n3, ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [n1 _ (trkB (by decide) (by decide))]
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, bQ, cOne]
    rw [show (194 : ℕ) = bQ from rfl, hQ7, show rd s7.M 0 = 1 from g1.2 0 (by decide)]
    exact add_one_toWord q
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bBase]),
      g6, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bOcc]),
      g7, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [h7 x hx (by omega), hS x hx hx']
  · have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h7 _ (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega), this]
  · obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
    have e7 : rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M (flA B ℓ + j) = rd s7.M (flA B ℓ + j) :=
      n2 _ (by simp only [regs]; omega)
    rw [e7, g3 j hj, h6 _ (by simp only [regs]; omega) (by omega), h6 _ o1 (by omega), m2 _ (by
      simp only [regs]; omega)]
    refine (flag_step (hF j hj) (f1 j hj) ?_).trans forall_lt_succ'
    simp only [rdK]
    rw [hS _ o1 o2]

end Lvm6.X

end ScopeLvm6XDescSbL

section ScopeLvm6XDescLoop
-- lvm6 X7a (F-X6b-4): the semantics of the descent's loops (`Lvm6XDescProg`): the lanes of a round (`lanesX_sem`),
-- a round (`roundL_sem`) and a group of rounds (`groupX_sem`), each loop by an invariant per iteration, with X6b's
-- `LoadOkB` per lane and `SbOk` per round, read at the lane and round registers. New. X8a: the builder obligation is
-- X7b's `SbOkW` (the builder may use the FD1 workspace `[sA B + |S|, fdEnd B ℓ)` as scratch, F-X7b-1).


/-!
# The loops on the machine

* **The parts in a loop**: one loader `ld` serves every lane and one builder `sb` every round of a group; they read
  the round and lane from `rRd`, `rLn`. Their obligations are X6b's specifications at those register values:
  `LoadOkB I (rRd, rLn := r, q ; ld) ℓ B M₀ (ys r q)` (`sem_setRQ`: on a state holding `r`, `q` this is `ld`'s run) and
  `SbOkW I sb B ℓ (S r) (Q r ∧ rRd = r)` (X8a; was `SbOk`), and they write no register from `rRd` on (`AllBelow rRd`).
* **`cpyX_sem`**: the copy addressed by `rDs`, then `rDs += rSt`, `rLn += 1`.
* **`lanesX_sem`**: the lane loop's invariant after `j` lanes: `rLn = j`, `rDs = colB + str·j`, lanes `q < j` decoded
  at `colB + str·q` (`fd1 N ℓ S (ys q)`), `LamOk`, `rRd`, and the heap below `B`, in `[fdEnd, colB)` and from
  `colB + str·j` kept. **`roundL_sem`**: the builder, `Λ`, the lanes: `RoundPost` and `rRd + 1`.
* **`groupX_sem`**: for a heap predicate `Q j` per round (`HeapPred`) carried by every round
  (`Q j s → RoundPost … (Ss j) (ys j) s s' → Q (j + 1) s'`), the rounds' loop ends in `Q nr`; `Inv`, the output, the
  heap below `B` kept, `rRd = r0 + nr`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem ne_of_regs {x c : ℕ} (hx : regs ≤ x) (hc : c < regs) : x ≠ c := (lt_of_lt_of_le hc hx).ne'

/-- **The register-indexed part**: on a state holding `r` in `rRd` and `q` in `rLn`, setting them is no step. -/
theorem sem_setRQ (I : Array Word) (ld : XIR) (s : St) {r q : ℕ} (hr : rd s.M rRd = toWord r)
    (hq : rd s.M rLn = toWord q) :
    semXIR I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) ld) s = semXIR I ld s := by
  have e : (⟨runPrims [.const rRd (toWord r), .const rLn (toWord q)] s.M, s.o⟩ : St) = s := by
    obtain ⟨M, o⟩ := s
    simp only at hr hq
    simp only [runPrims, List.foldl, Prim.run]
    rw [← hr, set_rd_self, ← hq, set_rd_self]
  rw [semXIR_seq, sem_blk', e]

/-- Registers from `rRd` on survive a part that does not name them. -/
theorem rd_low (I : Array Word) {P : XIR} (hw : WF P) (hl : AllBelow rRd P) (s : St) (hM : Inv s.M) {x : ℕ}
    (h1 : rRd ≤ x) (h2 : x < regs) : rd (semXIR I P s).M x = rd s.M x :=
  frame I P s hw hM x h2 (nw_of_allBelow h1 hl)

/-! ## The copy -/

/-- **The copy addressed by `rDs`**: `2^ℓ` words from `outA B ℓ` to `d`, then `rDs := d + k`, `rLn := j + 1`. -/
theorem cpyX_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B d k j : ℕ} (hB : regs ≤ B)
    (hd : outA B ℓ + 2 ^ ℓ ≤ d) (h64 : d + k < 2 ^ 64) (hk : 2 ^ ℓ ≤ k) (hsz : d + 2 ^ ℓ ≤ s.M.size)
    (hD : rd s.M rDs = toWord d) (hK : rd s.M rSt = toWord k) (hQ : rd s.M rLn = toWord j) :
    (∀ x < 2 ^ ℓ, rd (semXIR I (cpyX ℓ B) s).M (d + x) = rd s.M (outA B ℓ + x)) ∧
    (∀ x, regs ≤ x → (x < d ∨ d + 2 ^ ℓ ≤ x) → rd (semXIR I (cpyX ℓ B) s).M x = rd s.M x) ∧
    Inv (semXIR I (cpyX ℓ B) s).M ∧ (semXIR I (cpyX ℓ B) s).o = s.o ∧
    rd (semXIR I (cpyX ℓ B) s).M rDs = toWord (d + k) ∧ rd (semXIR I (cpyX ℓ B) s).M rLn = toWord (j + 1) ∧
    ∀ r, rRd ≤ r → r < regs → r ≠ rDs → r ≠ rLn → rd (semXIR I (cpyX ℓ B) s).M r = rd s.M r := by
  have hs := hM.1
  have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  simp only [regs] at hs hB
  rw [cpyX, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) := by
    simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M ySr =
        toWord (outA B ℓ) ∧
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M yDs =
        toWord d ∧
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M yStr =
        toWord 1 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; omega)) only [rd_set_self, rd_set_ne,
      or_self_eval, hD] <;> rfl
  have k0 : ∀ r, r ≠ ySr → r ≠ yStr → r ≠ yDs →
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M r =
        rd s.M r := fun r h1 h2 h3 ↦ by
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst] <;> exact Ne.symm (by assumption)
  have o0 : (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s = s0
    at hM0 z0 r0 k0 o0
  rw [semXIR_seq]
  have hp : 2 ^ ℓ < 2 ^ 64 := by omega
  obtain ⟨a1, a2, a3⟩ := mcpLoop_sem I s0 hM0 (n := 2 ^ ℓ) (src := outA B ℓ) (str := 1) (dst := d) hp
    (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ Or.inl (by omega))
    (fun i _ ↦ by simp only [regs]; omega) r0.1 r0.2.1 r0.2.2
  have a4 := sem_o I (mcpLoop (2 ^ ℓ)) s0 rfl
  have z1 := size_sem I (mcpLoop (2 ^ ℓ)) s0
  have kr : ∀ r, r < regs → KeepC r → rd (semXIR I (mcpLoop (2 ^ ℓ)) s0).M r = rd s0.M r := fun r hr hk ↦
    a2 r hk (Or.inl (by simp only [regs] at hr; omega))
  generalize semXIR I (mcpLoop (2 ^ ℓ)) s0 = s1 at a1 a2 a3 a4 z1 kr
  have kc : ∀ r, rRd ≤ r → r < regs → KeepC r := fun r h1 h2 ↦ by
    simp only [KeepC, rRd, regs, yV, ySr, yDs, yC, yN, cTmp] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have q1 : ∀ r, rRd ≤ r → r < regs → rd s1.M r = rd s.M r := fun r h1 h2 ↦ by
    rw [kr r h2 (kc r h1 h2), k0 r (by simp only [rRd, ySr] at h1 ⊢; omega) (by simp only [rRd, yStr] at h1 ⊢; omega)
      (by simp only [rRd, yDs] at h1 ⊢; omega)]
  have h1 : rd s1.M cOne = 1 := a3.2 0 (by decide)
  have ws : WF (.blk [.op .add rDs rDs rSt, .op .add rLn rLn cOne]) := by simp +decide [WF]
  refine ⟨fun x hx ↦ ?_, fun x hx hx' ↦ ?_, inv_sem I ws a3, a4.trans o0, ?_, ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst, rDs, rLn]; omega), a1 x hx, Nat.one_mul,
      k0 _ (by simp only [ySr]; omega) (by simp only [yStr]; omega) (by simp only [yDs]; omega)]
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst, rDs, rLn]; simp only [regs] at hx; omega),
      a2 x (keepC_of_regs hx) hx', k0 _ (by simp only [ySr, regs] at hx ⊢; omega) (by simp only [yStr, regs] at hx ⊢; omega)
        (by simp only [yDs, regs] at hx ⊢; omega)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rDs, rLn]; omega)) only [rd_set_self, rd_set_ne]
    rw [q1 rDs (by decide) (by decide), q1 rSt (by decide) (by decide), hD, hK, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rDs, rLn]; omega)) only [rd_set_self, rd_set_ne]
    rw [h1, q1 rLn (by decide) (by decide), hQ, add_one_toWord]
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; exact ⟨Ne.symm h3, Ne.symm h4⟩), q1 r h1 h2]

/-! ## The lanes of a round -/

/-- **The lanes of a round on the machine**, a loop over the lanes: lane `q`'s decoded word is at `colB + str·q`. -/
theorem lanesX_sem (I : Array Word) {N ℓ B colB str n r : ℕ} {S : List ℕ} (ld : XIR) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * n < 2 ^ 64)
    (hw : WF ld) (hl : AllBelow rRd ld)
    (hld : ∀ q < n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hL : LamOk N ℓ B S s.M) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * n ≤ s.M.size) (hR : rd s.M rRd = toWord r) (hQ : rd s.M rLn = toWord 0)
    (hD : rd s.M rDs = toWord colB) (hK : rd s.M rSt = toWord str) (hn : rd s.M nLn = toWord n) :
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (lanesX N ℓ S.length B ld n) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (lanesX N ℓ S.length B ld n) s).M ∧ (semXIR I (lanesX N ℓ S.length B ld n) s).o = s.o ∧
      (semXIR I (lanesX N ℓ S.length B ld n) s).M.size = s.M.size ∧
      LamOk N ℓ B S (semXIR I (lanesX N ℓ S.length B ld n) s).M ∧
      rd (semXIR I (lanesX N ℓ S.length B ld n) s).M rRd = toWord r ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) →
        rd (semXIR I (lanesX N ℓ S.length B ld n) s).M x = rd s.M x := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : n ≤ str * n := Nat.le_mul_of_pos_left n (by omega)
  have hn64 : n < 2 ^ 64 := by omega
  let P : ℕ → St → Prop := fun j s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧ LamOk N ℓ B S s'.M ∧
    rd s'.M rRd = toWord r ∧ rd s'.M rLn = toWord j ∧ rd s'.M rDs = toWord (colB + str * j) ∧
    rd s'.M rSt = toWord str ∧
    (∀ q < j, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * j ≤ x) → rd s'.M x = rd s.M x
  have hE : ∀ x, x ≠ cLn → x ≠ cTmp → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cLn nLn (toWord n) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), size_entryK .., rfl,
      lamOk_of_frame' hN64 hL (fun x hx _ _ ↦ hEr x hx) hB hm, ?_, ?_, ?_, ?_,
      fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun x hx _ ↦ hEr x hx⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), hR]
    · rw [hE rLn (by decide) (by decide), hQ]
    · rw [hE rDs (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE rSt (by decide) (by decide), hK]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS cLn (semXIR I (laneX N ℓ S.length B ld) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have hsj : colB + str * j + str ≤ colB + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by omega); rw [Nat.mul_succ] at this; omega
    have h0' : ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x := fun x hx hxB ↦ by
      rw [i10 x hx (Or.inl hxB), h0 x hx hxB]
    simp only [laneX, semXIR_seq]
    -- the loader
    obtain ⟨a1, a2, a3, a4⟩ := hld j hj s' i1 (by omega) h0'
    rw [sem_setRQ I ld s' i5 i6] at a1 a2 a3 a4
    have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I ld s').M x = rd s'.M x := fun x h1 h2 ↦
      rd_low I hw hl s' i1 h1 h2
    have z1 := size_sem I ld s'
    have L1 : LamOk N ℓ B S (semXIR I ld s').M := lamOk_of_frame' hN64 i4
      (fun x hx _ hx' ↦ a4 x hx (by omega)) hB hm
    generalize semXIR I ld s' = s1 at a1 a2 a3 a4 r1 z1 L1
    -- the lane
    obtain ⟨b1, b2, b3, b4⟩ := laneIR_sem I s1 a2 (y := ys j) hN hN64 hB (by omega) (by omega) hm hSn L1 a1
    have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (laneIR N ℓ S.length B) s1).M x = rd s1.M x :=
      fun x h1 h2 ↦ frame I _ s1 (wf_laneIR ..) a2 x h2 (nw_laneIR _ _ _ _ (by simp only [rRd] at h1; omega))
    have z2 := size_sem I (laneIR N ℓ S.length B) s1
    generalize semXIR I (laneIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 r2 z2
    -- the copy
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cpyX_sem I s2 b2 (ℓ := ℓ) (B := B) (d := colB + str * j) (k := str)
      (j := j) hB (by omega) (by omega) hstr (by omega)
      (by rw [r2 rDs (by decide) (by decide), r1 rDs (by decide) (by decide), i7])
      (by rw [r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8])
      (by rw [r2 rLn (by decide) (by decide), r1 rLn (by decide) (by decide), i6])
    have z3 := size_sem I (cpyX ℓ B) s2
    generalize semXIR I (cpyX ℓ B) s2 = s3 at c1 c2 c3 c4 c5 c6 c7 z3
    have dS : ∀ x, x ≠ cLn → rd (decS cLn s3).M x = rd s3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have e1 : str * (j + 1) = str * j + str := Nat.mul_succ str j
    refine ⟨inv_decS c3 (by decide), by rw [size_decS]; omega, c4.trans (b3.trans (a3.trans i3)),
      lamOk_of_frame' hN64 L1 (fun x hx hxE hx' ↦ by
        rw [dS x (ne_of_regs hx (by decide)), c2 x hx (Or.inl (by omega)), b4 x hx (by omega)]) hB hm,
      ?_, ?_, ?_, ?_, fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [dS rRd (by decide), c7 rRd (by decide) (by decide) (by decide) (by decide),
        r2 rRd (by decide) (by decide), r1 rRd (by decide) (by decide), i5]
    · rw [dS rLn (by decide), c6]
    · rw [dS rDs (by decide), c5, e1, Nat.add_assoc]
    · rw [dS rSt (by decide), c7 rSt (by decide) (by decide) (by decide) (by decide),
        r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8]
    · by_cases hqj : q = j
      · subst hqj
        rw [← b1 x hx]
        exact rdK_eq ((dS _ (ne_of_regs (by simp only [regs]; omega) (by decide))).trans (c1 x hx))
      · have hq' : q < j := by omega
        have hlt : colB + str * q + x < colB + str * j := by
          have := Nat.mul_le_mul_left str (show q + 1 ≤ j by omega); rw [Nat.mul_succ] at this; omega
        rw [← i9 q hq' x hx]
        refine rdK_eq ?_
        have hx0 : regs ≤ colB + str * q + x := by simp only [regs]; omega
        rw [dS _ (ne_of_regs hx0 (by decide)), c2 _ hx0 (Or.inl hlt), b4 _ hx0 (by omega), a4 _ hx0 (by omega)]
    · rw [e1] at hx'
      rw [dS x (ne_of_regs hx (by decide)), c2 x hx (by omega), b4 x hx (by omega), a4 x hx (by omega),
        i10 x hx (by omega)]
  have hfin := loopK_run I (laneX N ℓ S.length B ld) P s hM (by decide : 4 < cLn) (by decide : cLn < regs)
    (by decide : nLn ≠ cLn) hn hn64 hP0 hstep
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, f9, f10⟩ := hfin
  exact ⟨f9, f1, f3, f2, f4, f5, f10⟩

/-! ## A round -/

/-- What a round leaves: the lanes decoded against `S`, `Inv`, the output, the heap below `B`, in `[fdEnd, colB)`
and from `colB + str·n` kept. -/
def RoundPost (N ℓ B colB str n : ℕ) (S : List ℕ) (ys : ℕ → ℕ → BF64) (s s' : St) : Prop :=
  Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) → rd s'.M x = rd s.M x

/-- **A round on the machine**: the builder writes `S`, `Λ` is built, the lane loop decodes every lane; the round
index moves on. -/
theorem roundL_sem (I : Array Word) {N ℓ B colB str r : ℕ} (g : GroupX) {S : List ℕ} {Pre : St → Prop}
    (M₀ : Mem) (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64)
    (hmS : S.length = g.m) (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld)
    (hsb : SbOkW I g.sb B ℓ S Pre)
    (hld : ∀ q < g.n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hP : Pre s) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * g.n ≤ s.M.size) (hR : rd s.M rRd = toWord r) :
    RoundPost N ℓ B colB str g.n S ys s (semXIR I (roundL N ℓ B colB str g) s) ∧
      rd (semXIR I (roundL N ℓ B colB str g) s).M rRd = toWord (r + 1) := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : g.n ≤ str * g.n := Nat.le_mul_of_pos_left g.n (by omega)
  rw [roundL, ← hmS, semXIR_seq]
  -- the builder
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM (by omega)
  have z1 := size_sem I g.sb s
  have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I g.sb s).M x = rd s.M x := fun x h1 h2 ↦
    rd_low I hsw hsl s hM h1 h2
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I g.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  generalize semXIR I g.sb s = s1 at a1 a2 a3 a4 z1 r1 h01
  rw [semXIR_seq]
  -- `Λ`
  obtain ⟨b1, b2, b3, b4⟩ := lamIR_sem I s1 a2 hN hN64 hB (by omega) (by omega) hm hSn a1
  have z2 := size_sem I (lamIR N ℓ S.length B) s1
  have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (lamIR N ℓ S.length B) s1).M x = rd s1.M x :=
    fun x h1 h2 ↦ frame I _ s1 (wf_lamIR ..) a2 x h2 (nw_lamIR _ _ _ _ (by simp only [rRd] at h1; omega))
  have h02 : ∀ x, regs ≤ x → x < B → rd (semXIR I (lamIR N ℓ S.length B) s1).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [b4 x hx (Or.inl hxB), h01 x hx hxB]
  generalize semXIR I (lamIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 z2 r2 h02
  rw [semXIR_seq]
  -- the lane registers
  have hs2 : 256 ≤ s2.M.size := by have := b2.1; simpa only [regs] using this
  have w3 : WF (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str), .const nLn (toWord g.n)]) :=
    by simp +decide [WF, Prim.dst, rLn, rDs, rSt, nLn]
  have hM3 := inv_sem I w3 b2
  have z3 := size_sem I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2
  have v3 : rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rLn = toWord 0 ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rDs = toWord colB ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rSt = toWord str ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M nLn = toWord g.n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLn, rDs, rSt, nLn]; omega)) only [rd_set_self,
      rd_set_ne] <;> rfl
  have k3 : ∀ x, (x = rRd ∨ regs ≤ x) → rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB),
      .const rSt (toWord str), .const nLn (toWord g.n)]) s2).M x = rd s2.M x := fun x hx ↦ by
    refine rd_blk_of_not_dst I _ s2 ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;> rcases hx with rfl | hx <;>
      first | decide | (simp only [regs, rLn, rDs, rSt, nLn] at hx ⊢; omega)
  have o3 : (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2).o = s2.o := rfl
  generalize semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2 = s3 at hM3 z3 v3 k3 o3
  have L3 : LamOk N ℓ B S s3.M := lamOk_of_frame' hN64 b1 (fun x hx _ _ ↦ k3 x (Or.inr hx)) hB hm
  rw [semXIR_seq]
  -- the lanes
  obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := lanesX_sem I g.ld M₀ ys hN hN64 hB hm hSn hcol hstr h64 hw hl hld s3 hM3
    L3 (fun x hx hxB ↦ by rw [k3 x (Or.inr hx), h02 x hx hxB]) (by omega)
    (by rw [k3 rRd (Or.inl rfl), r2 rRd le_rfl (by decide), r1 rRd le_rfl (by decide), hR]) v3.1 v3.2.1 v3.2.2.1
    v3.2.2.2
  generalize semXIR I (lanesX N ℓ S.length B g.ld g.n) s3 = s4 at c1 c2 c3 c4 c6 c7
  -- the round index
  have h1 : rd s4.M cOne = 1 := c2.2 0 (by decide)
  have kb : ∀ x, regs ≤ x → rd (semXIR I (.blk [.op .add rRd rRd cOne]) s4).M x = rd s4.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s4 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  refine ⟨⟨inv_sem I (P := .blk [.op .add rRd rRd cOne]) (by simp +decide [WF, Prim.dst, rRd]) c2,
    by rw [size_sem]; omega, c3.trans (o3.trans (b3.trans a3)), fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩, ?_⟩
  · rw [← c1 q hq x hx]
    exact rdK_eq (kb _ (by simp only [regs]; omega))
  · rw [kb x hx, c7 x hx hx', k3 x (Or.inr hx), b4 x hx (by omega), a4 x hx (by omega)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega), h1, c6, add_one_toWord]

/-! ## A group of rounds -/

/-- A predicate of the heap (and the output): registers do not matter. -/
def HeapPred (Q : St → Prop) : Prop :=
  ∀ s s' : St, s'.M.size = s.M.size → s'.o = s.o → (∀ x, regs ≤ x → rd s'.M x = rd s.M x) → Q s → Q s'

/-- **A group of rounds on the machine**, a loop over the rounds: round `j` (index `r0 + j`) runs the builder of
`Ss j` and the lanes `ys j`; an invariant `Q` that every round carries holds after the group. -/
theorem groupX_sem (I : Array Word) {N ℓ B colB str r0 : ℕ} (g : GroupX) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64) (hr64 : r0 + g.nr < 2 ^ 64)
    (hmS : ∀ j < g.nr, (Ss j).length = g.m) (hm : g.m ≤ 2 ^ ℓ) (hSn : ∀ j < g.nr, ∀ x ∈ Ss j, x < 2 ^ ℓ)
    (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld) (hQ : ∀ j, HeapPred (Q j))
    (hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss j) (fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)))
    (hld : ∀ j < g.nr, ∀ q < g.n,
      LoadOkB I (.seq (.blk [.const rRd (toWord (r0 + j)), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys j q))
    (hstep : ∀ j < g.nr, ∀ s s', Q j s → RoundPost N ℓ B colB str g.n (Ss j) (ys j) s s' → Q (j + 1) s')
    (s : St) (hM : Inv s.M) (hQ0 : Q 0 s) (hR : rd s.M rRd = toWord r0)
    (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) (hsz : colB + str * g.n ≤ s.M.size) :
    Q g.nr (semXIR I (groupX N ℓ B colB str g) s) ∧ Inv (semXIR I (groupX N ℓ B colB str g) s).M ∧
      (semXIR I (groupX N ℓ B colB str g) s).o = s.o ∧
      (semXIR I (groupX N ℓ B colB str g) s).M.size = s.M.size ∧
      rd (semXIR I (groupX N ℓ B colB str g) s).M rRd = toWord (r0 + g.nr) ∧
      ∀ x, regs ≤ x → x < B → rd (semXIR I (groupX N ℓ B colB str g) s).M x = rd M₀ x := by
  have hs := hM.1
  simp only [regs] at hs
  rw [groupX, semXIR_seq]
  have w0 : WF (.blk [.const nRd (toWord g.nr)]) := by simp +decide [WF, Prim.dst, nRd]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const nRd (toWord g.nr)]) s
  have v0 : rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M nRd = toWord g.nr := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [nRd]; omega)]
  have k0 : ∀ x, x ≠ nRd → rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M x = rd s.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact Ne.symm hx)
  have Q0 : Q 0 (semXIR I (.blk [.const nRd (toWord g.nr)]) s) :=
    hQ 0 s _ z0 rfl (fun x hx ↦ k0 x (ne_of_regs hx (by decide))) hQ0
  have o0 : (semXIR I (.blk [.const nRd (toWord g.nr)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const nRd (toWord g.nr)]) s = s0 at hM0 z0 v0 k0 Q0 o0
  let P : ℕ → St → Prop := fun j s' ↦ Q j s' ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    rd s'.M rRd = toWord (r0 + j) ∧ ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x
  have hE : ∀ x, x ≠ cRd → x ≠ cTmp → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cRd nRd (toWord g.nr) s0.M, s0.o⟩ := by
    refine ⟨hQ 0 s0 _ (size_entryK ..) rfl hEr Q0, inv_entryK hM0 (by decide), o0, (size_entryK ..).trans z0,
      ?_, fun x hx hxB ↦ ?_⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), k0 rRd (by decide), hR, Nat.add_zero]
    · rw [hEr x hx, k0 x (ne_of_regs hx (by decide)), h0 x hx hxB]
  have hstep' : ∀ j s', j < g.nr → P j s' →
      P (j + 1) (decS cRd (semXIR I (roundL N ℓ B colB str g) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    obtain ⟨⟨p1, p2, p3, p4, p5⟩, p6⟩ := roundL_sem I g (S := Ss j)
      (Pre := fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)) M₀ (ys j) hN hN64 hB (by rw [hmS j hj]; exact hm)
      (hSn j hj) hcol hstr h64 (hmS j hj) hsw hsl hw hl (hsb j hj) (hld j hj) s' i2 ⟨i1, i5⟩ i6
      (by omega) i5
    have q1 := hstep j hj s' _ i1 ⟨p1, p2, p3, p4, p5⟩
    generalize semXIR I (roundL N ℓ B colB str g) s' = s'' at p1 p2 p3 p4 p5 p6 q1
    have dS : ∀ x, x ≠ cRd → rd (decS cRd s'').M x = rd s''.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    refine ⟨hQ (j + 1) s'' _ (size_decS ..) rfl (fun x hx ↦ dS x (ne_of_regs hx (by decide))) q1,
      inv_decS p1 (by decide), p3.trans i3, by rw [size_decS]; omega, ?_, fun x hx hxB ↦ ?_⟩
    · rw [dS rRd (by decide), p6, Nat.add_assoc]
    · rw [dS x (ne_of_regs hx (by decide)), p5 x hx (Or.inl hxB), i6 x hx hxB]
  have hfin := loopK_run I (roundL N ℓ B colB str g) P s0 hM0 (by decide : 4 < cRd) (by decide : cRd < regs)
    (by decide : nRd ≠ cRd) v0 (by omega) hP0 hstep'
  exact hfin

end Lvm6.X

end ScopeLvm6XDescLoop

section ScopeLvm6XDescSb
-- lvm6 X8a (X7b §3 items 1–2): toward `sbIR` meeting `SbOkW` with `S = sbSpec`: the
-- listing loop writes the first `d + 3` zero flags (`scanIR_sem`), the lane loop runs `occ ≤ K` lanes
-- (`loopK_runLe`, `laneB_sem`). New.


/-!
# The builder meets `SbOkW`

* **`take_filter_succ`**: the first `k` of a filtered range, one position further.
* **`scanIR_sem`**: from flags `flag[j] = 0 ↔ G j`, the listing loop writes `((range 2^ℓ).filter G).take (d + 3)`
  at `sA B` and no other heap word.
* **`PreB`**: the round register holds `r` and the heap outside the scratch `[sA B, fdEnd B ℓ)` is `M₀`'s; the
  pieces of `sbIR_okW` (`sbPro_run`, `sbSpec_eq`, the `of_heap` transfers); **`sbSpec_eq_agreeS`**. X8a's assembled
  `sbIR_okW` (prologue, table, flags, lane loop, listing) hit a `whnf` heartbeat timeout and is not in this module.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-! ## The listing -/

theorem take_filter_succ (g : ℕ → Bool) (k j : ℕ) :
    ((List.range (j + 1)).filter g).take k =
      if g j = true ∧ (((List.range j).filter g).take k).length < k then
        ((List.range j).filter g).take k ++ [j] else ((List.range j).filter g).take k := by
  rw [List.range_succ, List.filter_append, List.take_append]
  by_cases hg : g j = true
  · simp only [List.filter_cons, hg, ↓reduceIte, List.filter_nil, List.length_take, true_and]
    split_ifs with h
    · have e : k - ((List.range j).filter g).length = (k - ((List.range j).filter g).length - 1) + 1 := by omega
      rw [e, List.take_succ_cons, List.take_nil]
    · have e : k - ((List.range j).filter g).length = 0 := by omega
      rw [e, List.take_zero, List.append_nil]
  · simp [List.filter_cons, hg]

/-- The listing's prologue. -/
def scPre (ℓ B d : ℕ) : List SOp := [.cst bF (toWord (flA B ℓ)), .cst bJ (toWord 0), .cst bCnt (toWord 0),
  .cst bS (toWord (sA B)), .cst bDm (toWord (d + 3)), .cst bZ0 (toWord 0), .cst bN2 (toWord (2 ^ ℓ))]
/-- The test. -/
def scA : List SOp := [.ld bf bF, .op .eq bz bf bZ0, .op .ltu bl bCnt bDm, .op .and bz bz bl]
/-- The count step. -/
def scInc : List SOp := [.op .add bS bS cOne, .op .add bCnt bCnt cOne]
/-- The position step. -/
def scB : List SOp := [.op .add bF bF cOne, .op .add bJ bJ cOne]

theorem scanIR_eq (ℓ B d : ℕ) : scanIR ℓ B d = .seq (sIR (scPre ℓ B d)) (.loopK bC2 bN2 (toWord (2 ^ ℓ))
    (.seq (sIR scA) (.seq (.ite bz (.seq (.store bS bJ) (sIR scInc)) (.blk [])) (sIR scB)))) := rfl

theorem ok_scPre (ℓ B d : ℕ) : ∀ o ∈ scPre ℓ B d, o.Ok := by
  simp +decide [scPre, SOp.Ok, Trk, regs, bF, bJ, bCnt, bS, bDm, bZ0, bN2]
theorem ok_scA : ∀ o ∈ scA, o.Ok := by simp +decide [scA, SOp.Ok, Trk, regs, bf, bF, bz, bZ0, bl, bCnt, bDm]
theorem ok_scInc : ∀ o ∈ scInc, o.Ok := by simp +decide [scInc, SOp.Ok, Trk, regs, bS, bCnt, cOne]
theorem ok_scB : ∀ o ∈ scB, o.Ok := by simp +decide [scB, SOp.Ok, Trk, regs, bF, bJ, cOne]

theorem scPre_run (H f : ℕ → Word) (ℓ B d : ℕ) :
    sLd H (scPre ℓ B d) f ∧ sRun H (scPre ℓ B d) f bF = toWord (flA B ℓ) ∧ sRun H (scPre ℓ B d) f bJ = toWord 0 ∧
      sRun H (scPre ℓ B d) f bCnt = toWord 0 ∧ sRun H (scPre ℓ B d) f bS = toWord (sA B) ∧
      sRun H (scPre ℓ B d) f bDm = toWord (d + 3) ∧ sRun H (scPre ℓ B d) f bZ0 = toWord 0 ∧
      sRun H (scPre ℓ B d) f bN2 = toWord (2 ^ ℓ) := by
  refine ⟨by simp [scPre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, scPre, sRun, SOp.step, Function.update_apply, bF, bJ, bCnt, bS, bDm,
      bZ0, bN2]

/-- The test word: `(flag = 0) ∧ (cnt < d + 3)`. -/
theorem and01 (p q : Prop) [Decidable p] [Decidable q] :
    XOp.and.eval (if p then (1 : Word) else 0) (if q then 1 else 0) = 0 ↔ ¬ (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, XOp.eval] <;> decide

theorem scA_run (H f : ℕ → Word) {F c dm : ℕ} (hF : f bF = toWord F) (hZ : f bZ0 = toWord 0)
    (hC : f bCnt = toWord c) (hD : f bDm = toWord dm) (hF2 : F < 2 ^ 64) (hFr : regs ≤ F) (hc : c < 2 ^ 64)
    (hdm : dm < 2 ^ 64) :
    sLd H scA f ∧ (sRun H scA f bz = 0 ↔ ¬ (H F = 0 ∧ c < dm)) := by
  replace hF : f 197 = toWord F := hF
  replace hZ : f 207 = toWord 0 := hZ
  replace hC : f 205 = toWord c := hC
  replace hD : f 206 = toWord dm := hD
  have t0 : (toWord F).toNat = F := toNat_toWord hF2
  simp only [regs] at hFr
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, scA, SOp.LdOk, SOp.step, Function.update_apply, bf, bF, bz,
      bZ0, bl, bCnt, bDm, hF, t0, regs]
    try simp
    try omega
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scA, SOp.step, Function.update_apply, bf, bF, bz, bZ0, bl,
      bCnt, bDm, hF, hZ, hC, hD, t0]
    rw [show XOp.eq.eval (H F) (toWord 0) = if H F = 0 then 1 else 0 from rfl,
      show XOp.ltu.eval (toWord c) (toWord dm) = if c < dm then 1 else 0 by
        simp only [XOp.eval, toWord_lt_toWord hc hdm]]
    exact and01 _ _

theorem scInc_run (H f : ℕ → Word) {S c : ℕ} (hS : f bS = toWord S) (hC : f bCnt = toWord c) (h1 : f cOne = 1) :
    sLd H scInc f ∧ sRun H scInc f bS = toWord (S + 1) ∧ sRun H scInc f bCnt = toWord (c + 1) := by
  replace hS : f 203 = toWord S := hS
  replace hC : f 205 = toWord c := hC
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, scInc, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scInc, SOp.step, Function.update_apply, bS, bCnt, cOne, hS, hC,
      h1, add_one_toWord]

theorem scB_run (H f : ℕ → Word) {F j : ℕ} (hF : f bF = toWord F) (hJ : f bJ = toWord j) (h1 : f cOne = 1) :
    sLd H scB f ∧ sRun H scB f bF = toWord (F + 1) ∧ sRun H scB f bJ = toWord (j + 1) := by
  replace hF : f 197 = toWord F := hF
  replace hJ : f 204 = toWord j := hJ
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, scB, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scB, SOp.step, Function.update_apply, bF, bJ, cOne, hF, hJ,
      h1, add_one_toWord]

theorem getD_append_one (L : List ℕ) (j i : ℕ) (hi : i < L.length + 1) :
    (L ++ [j]).getD i 0 = if i < L.length then L.getD i 0 else j := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have e : i = L.length := by omega
    subst e
    simp [List.getD_eq_getElem?_getD]

/-- **The listing**: from flags `flag[j] = 0 ↔ G j`, it writes the first `d + 3` positions with `G` at `sA B`. -/
theorem scanIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B d : ℕ} (g : ℕ → Bool) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size) (hd : d + 3 ≤ 2 ^ ℓ)
    (hG : ∀ j < 2 ^ ℓ, rd s.M (flA B ℓ + j) = 0 ↔ g j = true) :
    let s' := semXIR I (scanIR ℓ B d) s
    let S := ((List.range (2 ^ ℓ)).filter g).take (d + 3)
    Inv s'.M ∧ (∀ i < S.length, rd s'.M (sA B + i) = toWord (S.getD i 0)) ∧
      ∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd s'.M x = rd s.M x := by
  intro s' S
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := scPre_run (rd s.M) (rd s.M) ℓ B d
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (scPre ℓ B d) s (rd s.M) hM (ok_scPre ℓ B d) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have z1 := size_sIR I (scPre ℓ B d) s
  simp only [s', scanIR_eq, semXIR_seq]
  generalize semXIR I (sIR (scPre ℓ B d)) s = s1 at a1 a2 a3 z1
  let L : ℕ → List ℕ := fun j ↦ ((List.range j).filter g).take (d + 3)
  have hLl : ∀ j, (L j).length ≤ d + 3 := fun j ↦ by simp only [L, List.length_take]; omega
  let Pinv : ℕ → St → Prop := fun j t ↦ Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M bF = toWord (flA B ℓ + j) ∧ rd t.M bJ = toWord j ∧ rd t.M bCnt = toWord (L j).length ∧
    rd t.M bS = toWord (sA B + (L j).length) ∧ rd t.M bDm = toWord (d + 3) ∧ rd t.M bZ0 = toWord 0 ∧
    (∀ i < (L j).length, rd t.M (sA B + i) = toWord ((L j).getD i 0)) ∧
    (∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd t.M x = rd s.M x)
  have hE0 : ∀ i, i ≠ bC2 → i ≠ cTmp → rd (entryK bC2 bN2 (toWord (2 ^ ℓ)) s1.M) i = rd s1.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hL0 : L 0 = [] := by simp [L]
  have h0 : Pinv 0 ⟨entryK bC2 bN2 (toWord (2 ^ ℓ)) s1.M, s1.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z1], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p1, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p2]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p3, hL0, List.length_nil]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p4, hL0, List.length_nil, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p5]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p6]
    · rw [hL0]; intro i hi; exact absurd hi (Nat.not_lt_zero _)
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [bC2]; omega) (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
  have hstep : ∀ j t, j < 2 ^ ℓ → Pinv j t → Pinv (j + 1) (decS bC2 (semXIR I
      (.seq (sIR scA) (.seq (.ite bz (.seq (.store bS bJ) (sIR scInc)) (.blk [])) (sIR scB))) t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have ht := i1.1
    have hc := hLl j
    obtain ⟨q0, q1⟩ := scA_run (rd t.M) (rd t.M) (F := flA B ℓ + j) (c := (L j).length) (dm := d + 3) i3 i8 i5
      i7 (by omega) (by simp only [regs]; omega) (by omega) (by omega)
    rw [semXIR_seq]
    obtain ⟨a1', a2', a3', -⟩ := sIR_sem I (rd t.M) scA t (rd t.M) i1 ok_scA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q0
    have z1' := size_sIR I scA t
    have rz := a1' bz (trkB (by decide) (by decide))
    have nA : ∀ r, Trk r → r ≠ bf → r ≠ bz → r ≠ bl → rd (semXIR I (sIR scA) t).M r = rd t.M r :=
      fun r hr h1 h2 h3 ↦ by rw [a1' r hr, sRun_frame _ _ _ _ (by simp [scA, SOp.dst]; omega)]
    -- the flag of `j` is `t`'s, which is `s`'s
    have hfl : rd t.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    generalize semXIR I (sIR scA) t = t1 at a1' a2' a3' z1' rz nA
    rw [semXIR_seq, semXIR_ite]
    have hLs := take_filter_succ g (d + 3) j
    have eL : L (j + 1) = ((List.range (j + 1)).filter g).take (d + 3) := rfl
    have eLj : L j = ((List.range j).filter g).take (d + 3) := rfl
    rw [← eL, ← eLj] at hLs
    -- after the branch: `t2`, with the count, the list and the heap
    obtain ⟨t2, ht2, hM2, z2, r2, c2, s2, l2, f2⟩ : ∃ t2, (if rd t1.M bz = 0 then semXIR I (.blk []) t1 else
        semXIR I (.seq (.store bS bJ) (sIR scInc)) t1) = t2 ∧ Inv t2.M ∧ t2.M.size = s.M.size ∧
        (∀ r, Trk r → r ≠ bS → r ≠ bCnt → rd t2.M r = rd t1.M r) ∧
        rd t2.M bCnt = toWord (L (j + 1)).length ∧ rd t2.M bS = toWord (sA B + (L (j + 1)).length) ∧
        (∀ i < (L (j + 1)).length, rd t2.M (sA B + i) = toWord ((L (j + 1)).getD i 0)) ∧
        (∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd t2.M x = rd s.M x) := by
      refine ⟨_, rfl, ?_⟩
      have hgj : rd s.M (flA B ℓ + j) = 0 ↔ g j = true := hG j hj
      by_cases hz : rd t1.M bz = 0
      · rw [if_pos hz]
        have hn : ¬ (g j = true ∧ (L j).length < d + 3) := by
          rw [rz, q1, hfl] at hz; rwa [← hgj]
        rw [if_neg hn] at hLs
        refine ⟨a3', by rw [show semXIR I (.blk []) t1 = t1 from rfl, z1', i2], fun r _ _ _ ↦ rfl, ?_, ?_,
          fun i hi ↦ ?_, fun x hx hx' ↦ ?_⟩ <;> rw [show semXIR I (.blk []) t1 = t1 from rfl]
        · rw [hLs, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i5]
        · rw [hLs, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i6]
        · rw [hLs] at hi ⊢; rw [a2' _ (by simp only [regs]; omega), i9 i hi]
        · rw [a2' x hx, i10 x hx hx']
      · rw [if_neg hz]
        have hy : g j = true ∧ (L j).length < d + 3 := by
          rw [rz, q1, hfl] at hz; push_neg at hz; rwa [← hgj]
        rw [if_pos hy] at hLs
        have hlen : (L (j + 1)).length = (L j).length + 1 := by rw [hLs]; simp
        have hy2 := hy.2
        rw [semXIR_seq]
        obtain ⟨w1, w2, w3⟩ := store_sem I t1 a3' (p := bS) (v := bJ) (x := sA B + (L j).length) (by decide)
          (by decide) ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i6)
          (by simp only [regs]; omega) (by omega) (by rw [z1', i2]; omega)
        have zw := size_sem I (.store bS bJ) t1
        generalize semXIR I (.store bS bJ) t1 = tw at w1 w2 w3 zw
        have rw' : ∀ r, Trk r → rd tw.M r = rd t1.M r := fun r hr ↦ by
          have := hr.1
          simp only [regs] at this
          exact w2 r (by omega) (by rcases hr.2 with h | h <;> simp only [cTmp] <;> omega)
        obtain ⟨u0, u1, u2⟩ := scInc_run (rd tw.M) (rd tw.M) (S := sA B + (L j).length) (c := (L j).length)
          ((rw' _ (trkB (by decide) (by decide))).trans ((nA _ (trkB (by decide) (by decide)) (by decide)
            (by decide) (by decide)).trans i6))
          ((rw' _ (trkB (by decide) (by decide))).trans ((nA _ (trkB (by decide) (by decide)) (by decide)
            (by decide) (by decide)).trans i5)) (w3.2 0 (by decide))
        obtain ⟨v1, v2, v3, -⟩ := sIR_sem I (rd tw.M) scInc tw (rd tw.M) w3 ok_scInc (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) u0
        refine ⟨v3, by rw [size_sIR, zw, z1', i2], fun r hr h1 h2 ↦ ?_, ?_, ?_, fun i hi ↦ ?_,
          fun x hx hx' ↦ ?_⟩
        · rw [v1 r hr, sRun_frame _ _ _ _ (by simp [scInc, SOp.dst]; omega), rw' r hr]
        · rw [v1 _ (trkB (by decide) (by decide)), u2, hlen]
        · rw [v1 _ (trkB (by decide) (by decide)), u1, hlen, Nat.add_assoc]
        · rw [v2 _ (by simp only [regs]; omega)]
          rw [hlen] at hi
          rw [hLs, getD_append_one (L j) j i (by omega)]
          split_ifs with h
          · rw [w2 _ (by omega) (by simp only [cTmp]; omega), a2' _ (by simp only [regs]; omega), i9 i h]
          · have e : i = (L j).length := by omega
            subst e
            rw [w1, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i4]
        · rw [v2 x hx, w2 x (by omega) (by simp only [regs] at hx; simp only [cTmp]; omega), a2' x hx,
            i10 x hx hx']
    rw [ht2]
    obtain ⟨b0, b1, b2⟩ := scB_run (rd t2.M) (rd t2.M) (F := flA B ℓ + j) (j := j)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans
        ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i3))
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans
        ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i4)) (hM2.2 0 (by decide))
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) scB t2 (rd t2.M) hM2 ok_scB (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b0
    have z3 := size_sIR I scB t2
    generalize semXIR I (sIR scB) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ bC2 → rd (decS bC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ bF → r ≠ bJ → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [scB, SOp.dst]; omega)]
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2], ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), b1, Nat.add_assoc]
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), b2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide), c2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide), s2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide),
        nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide),
        nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i8]
    · have := hLl (j + 1)
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), l2 i hi]
    · simp only [regs] at hx
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), f2 x (by simp only [regs]; omega) hx']
  have hfin := loopK_run I _ Pinv s1 a3 (c := bC2) (n := bN2) (K := 2 ^ ℓ) (by decide) (by decide) (by decide)
    ((a1 _ (trkB (by decide) (by decide))).trans p7) hL h0 hstep
  obtain ⟨f1, -, -, -, -, -, -, -, f9, f10⟩ := hfin
  exact ⟨f1, f9, f10⟩

/-! ## The builder -/

/-- **The builder's precondition**: the round register holds `r`, the heap outside the scratch is `M₀`'s. -/
def PreB (M₀ : Mem) (B ℓ r : ℕ) (s : St) : Prop := rd s.M xR = toWord r ∧ SrcEq M₀ B ℓ s.M

theorem ok_sbPro (tS : ℕ) : ∀ o ∈ sbPro tS, o.Ok := by
  simp +decide [sbPro, SOp.Ok, Trk, regs, bT, bU, bBase, bOcc, bQ, xR, cOne]

theorem sbPro_run (H f : ℕ → Word) {tS r : ℕ} (hR : f xR = toWord r) (h1 : f cOne = 1)
    (hT : r + r + tS + 1 < 2 ^ 64) (hTr : regs ≤ r + r + tS) :
    sLd H (sbPro tS) f ∧ sRun H (sbPro tS) f bBase = H (r + r + tS) ∧
      sRun H (sbPro tS) f bOcc = H (r + r + tS + 1) ∧ sRun H (sbPro tS) f bQ = toWord 0 := by
  replace hR : f 248 = toWord r := hR
  replace h1 : f 0 = 1 := h1
  simp only [regs] at hTr
  have t0 : (toWord (r + r + tS)).toNat = r + r + tS := toNat_toWord (by omega)
  have t1 : (toWord (r + r + tS + 1)).toNat = r + r + tS + 1 := toNat_toWord hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, sbPro, SOp.LdOk, SOp.step, Function.update_apply, bT, bU, bBase,
      bOcc, bQ, xR, cOne, hR, h1, add_toWord, add_one_toWord, t0, t1, regs]
    try simp
    try omega
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, sbPro, SOp.step, Function.update_apply, bT, bU, bBase,
    bOcc, bQ, xR, cOne, hR, h1, add_toWord, add_one_toWord, t0, t1]

theorem SrcEq.of_heap {M₀ M M' : Mem} {B ℓ : ℕ} (h : SrcEq M₀ B ℓ M) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) :
    SrcEq M₀ B ℓ M' := fun x hx hx' ↦ (hh x hx).trans (h x hx hx')

theorem TabOk.of_heap {N B ℓ : ℕ} {M M' : Mem} (h : TabOk N B ℓ M) (hB : regs ≤ B)
    (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : TabOk N B ℓ M' := fun v hv i hi ↦ by
  have := h v hv i hi
  simp only [rdK] at this ⊢
  rw [hh _ (le_trans hB (by simp only [tbA', yA]; omega)), this]

theorem FlagInv.of_heap {M₀ M M' : Mem} {N ℓ B colB str d tS r q : ℕ} (h : FlagInv M₀ N ℓ B colB str d tS r q M)
    (hB : regs ≤ B) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : FlagInv M₀ N ℓ B colB str d tS r q M' :=
  fun j hj ↦ by rw [hh _ (le_trans hB (by simp only [flA, yA]; omega))]; exact h j hj

theorem hasOut_wtabNIR' (N tb : ℕ) : hasOut (wtabNIR N tb) = false := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, Lvm.X.mulK, Lvm.X.invK, hasOut]

theorem hasOut_fwdNIR' (N ℓ tb : ℕ) : hasOut (fwdNIR N ℓ tb) = false := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, Lvm.X.addK, Lvm.X.mulK, hasOut]

open Classical in
/-- `sbSpec` is the listing of the flags' predicate. -/
theorem sbSpec_eq (M₀ : Mem) (N ℓ colB str d tS r : ℕ) :
    sbSpec M₀ N ℓ colB str d tS r =
      ((List.range (2 ^ ℓ)).filter fun j ↦ decide (GoodB M₀ N ℓ colB str d tS r j)).take (d + 3) := by
  unfold sbSpec
  exact congrArg (List.take (d + 3)) (List.filter_congr fun j _ ↦ decide_eq_decide.2 Iff.rfl)

open Classical in
/-- **The bridge to X6b's extractor**: `sbSpec` is `agreeS ℓ (d + 1) good` for any `good` that agrees with `GoodB`
below `2^ℓ` (for the descent, `goodAt d Tc W` once the columns hold `Tc` and the table names `W`). -/
theorem sbSpec_eq_agreeS (M : Mem) (N ℓ colB str d tS r : ℕ) {good : ℕ → Prop}
    (hg : ∀ j < 2 ^ ℓ, GoodB M N ℓ colB str d tS r j ↔ good j) :
    sbSpec M N ℓ colB str d tS r = agreeS ℓ (d + 1) good := by
  classical
  rw [sbSpec_eq, agreeS]
  congr 1
  exact List.filter_congr fun j hj ↦ decide_eq_decide.2 (hg j (List.mem_range.1 hj))

end Lvm6.X

end ScopeLvm6XDescSb

section ScopeLvm6XDescGroups
-- lvm6 X8a (X7a's open item): a level's groups of rounds chained (`groupsX_sem`): group `k` starts at the level-wide
-- round `r` = the earlier groups' round count, its invariant and obligations are the level's at `r + j`; and a
-- level (`levelX_sem`): the transition, `rRd := 0`, the groups. New.


/-!
# A level's groups on the machine

* **`GroupSem … sz g r`**: group `g`'s obligations when its first round is the level's round `r` (X7a's
  `groupX_sem` hypotheses at `Ss (r + j)`, `ys (r + j)`, `Q (r + j)`; the copies fit a heap of `sz` words).
  **`GroupsSem`**: every group of the list at its offset (`r`, then `r + nr`, …).
* **`groupsX_sem`**: the groups run in order; the level's invariant `Q` holds at round `r + Σ nr`, `rRd = r + Σ nr`,
  `Inv`, the output, the size and the heap below `B` kept.
* **`levelX_sem`**: `levelX i L` = `L.tr ; rRd := 0 ; groups`: from a transition whose end state satisfies `Q 0`
  (and keeps the heap below `B` equal to `M₀`), the level ends in `Q (Σ nr)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- **Group `g`'s obligations** as the level's rounds `r, …, r + nr − 1`, the copies within `sz` words. -/
structure GroupSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (sz : ℕ) (g : GroupX) (r : ℕ) : Prop where
  h64 : colB + str * g.n < 2 ^ 64
  hsz : colB + str * g.n ≤ sz
  hr64 : r + g.nr < 2 ^ 64
  hmS : ∀ j < g.nr, (Ss (r + j)).length = g.m
  hm : g.m ≤ 2 ^ ℓ
  hSn : ∀ j < g.nr, ∀ x ∈ Ss (r + j), x < 2 ^ ℓ
  hsw : WF g.sb
  hsl : AllBelow rRd g.sb
  hw : WF g.ld
  hl : AllBelow rRd g.ld
  hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss (r + j)) (fun s ↦ Q (r + j) s ∧ rd s.M rRd = toWord (r + j))
  hld : ∀ j < g.nr, ∀ q < g.n,
    LoadOkB I (.seq (.blk [.const rRd (toWord (r + j)), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys (r + j) q)
  hstep : ∀ j < g.nr, ∀ s s', Q (r + j) s → RoundPost N ℓ B colB str g.n (Ss (r + j)) (ys (r + j)) s s' →
    Q (r + (j + 1)) s'

/-- **Every group's obligations**, group `k` starting at the round count of the groups before it. -/
def GroupsSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (sz : ℕ) : List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GroupSem I N ℓ B colB str M₀ Ss ys Q sz g r ∧ GroupsSem I N ℓ B colB str M₀ Ss ys Q sz gs (r + g.nr)

/-- **A level's groups on the machine**, chained: the invariant moves from round `r` to `r + Σ nr`. -/
theorem groupsX_sem (I : Array Word) {N ℓ B colB str : ℕ} (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (hQ : ∀ j, HeapPred (Q j)) :
    ∀ (gs : List GroupX) (r : ℕ) (s : St), GroupsSem I N ℓ B colB str M₀ Ss ys Q s.M.size gs r → Inv s.M →
      Q r s → rd s.M rRd = toWord r → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      Q (r + (gs.map GroupX.nr).sum) (semXIR I (groupsX N ℓ B colB str gs) s) ∧
        Inv (semXIR I (groupsX N ℓ B colB str gs) s).M ∧ (semXIR I (groupsX N ℓ B colB str gs) s).o = s.o ∧
        (semXIR I (groupsX N ℓ B colB str gs) s).M.size = s.M.size ∧
        rd (semXIR I (groupsX N ℓ B colB str gs) s).M rRd = toWord (r + (gs.map GroupX.nr).sum) ∧
        ∀ x, regs ≤ x → x < B → rd (semXIR I (groupsX N ℓ B colB str gs) s).M x = rd M₀ x
  | [], r, s, _, hM, hQ0, hR, h0 => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hQ0, hM, rfl, rfl, hR, h0⟩
  | g :: gs, r, s, ⟨hg, hgs⟩, hM, hQ0, hR, h0 => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := groupX_sem I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str)
      (r0 := r) g M₀ (fun j ↦ Ss (r + j)) (fun j ↦ ys (r + j)) (fun j ↦ Q (r + j)) hN hN64 hB hcol hstr hg.h64
      hg.hr64 hg.hmS hg.hm hg.hSn hg.hsw hg.hsl hg.hw hg.hl (fun j ↦ hQ (r + j)) hg.hsb hg.hld hg.hstep s hM
      (by simpa only [Nat.add_zero] using hQ0) hR h0 hg.hsz
    rw [groupsX, semXIR_seq]
    generalize semXIR I (groupX N ℓ B colB str g) s = s1 at a1 a2 a3 a4 a5 a6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := groupsX_sem I M₀ Ss ys Q hN hN64 hB hcol hstr hQ gs (r + g.nr) s1
      (by rw [a4]; exact hgs) a2 a1 a5 a6
    have e : r + g.nr + (gs.map GroupX.nr).sum = r + ((g :: gs).map GroupX.nr).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [e] at b1 b5
    exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5, b6⟩

/-- **A level on the machine**: the transition `L.tr`, then `rRd := 0`, then the groups; from a transition whose
end state satisfies `Q 0` with the heap below `B` equal to `M₀`, the level ends in `Q (Σ nr)`. -/
theorem levelX_sem (I : Array Word) (i : ℕ) (L : LevelX) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St)
    (htr : Inv (semXIR I L.tr s).M ∧ Q 0 (semXIR I L.tr s) ∧
      (∀ x, regs ≤ x → x < L.B → rd (semXIR I L.tr s).M x = rd M₀ x))
    (hgs : GroupsSem I (ht6 i + 1) (ht6 i) L.B L.colB L.str M₀ Ss ys Q (semXIR I L.tr s).M.size L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd M₀ x := by
  obtain ⟨t1, t2, t3⟩ := htr
  rw [levelX, semXIR_seq, semXIR_seq]
  generalize semXIR I L.tr s = s1 at t1 t2 t3 hgs
  have hs := t1.1
  simp only [regs] at hs
  have w0 : WF (.blk [.const rRd 0]) := by simp +decide [WF, Prim.dst, rRd]
  have hM0 := inv_sem I w0 t1
  have z0 := size_sem I (.blk [.const rRd 0]) s1
  have v0 : rd (semXIR I (.blk [.const rRd 0]) s1).M rRd = toWord 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega)]; rfl
  have k0 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rRd 0]) s1).M x = rd s1.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  have q0 : Q 0 (semXIR I (.blk [.const rRd 0]) s1) := hQ 0 s1 _ z0 rfl k0 t2
  have o0 : (semXIR I (.blk [.const rRd 0]) s1).o = s1.o := rfl
  generalize semXIR I (.blk [.const rRd 0]) s1 = s2 at hM0 z0 v0 k0 q0 o0
  obtain ⟨b1, b2, b3, -, -, b6⟩ := groupsX_sem I M₀ Ss ys Q (Nat.le_refl _) hN64 hB hcol hstr hQ L.gs 0 s2
    (by rw [z0]; exact hgs) hM0 q0 v0 (fun x hx hxB ↦ by rw [k0 x hx, t3 x hx hxB])
  rw [Nat.zero_add] at b1
  exact ⟨b1, b2, b3.trans o0, b6⟩

end Lvm6.X

end ScopeLvm6XDescGroups
