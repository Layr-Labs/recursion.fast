import LvmMPXNtt4
import PackedBundle0111Part1
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.NTT
open RecursionFast Finset Lvm.Nb Lvm.X Lvm6.Subfield32.Machine
variable {N : Nat}
attribute [local irreducible] entryK storeM
def rowFirst : XIR := .seq (.blk [.op .shl fG cOne uI]) (basisCode fG gates)

theorem rowFirst_low : Lo rowFirst :=
  ⟨by simp +decide [Lo, Prim.dst, regs, fG], basis_low fG (by decide) gates⟩

theorem rowFirst_wf : WF rowFirst :=
  ⟨by simp +decide [WF, Prim.dst, fG], basis_wf fG (by decide) gates⟩

theorem rowFirst_get (I : Array Word) (s : St) (hM : Inv s.M) (r : Nat) (hr : r < regs)
    (hG : r ≠ fG) (h7 : r ≠ 7) (h8 : r ≠ 8) : rd (semXIR I rowFirst s).M r = rd s.M r := by
  apply frame I _ s rowFirst_wf hM r hr
  simp only [rowFirst, Writes, List.mem_cons, List.mem_nil_iff, or_false,
    exists_eq_left, Prim.dst, not_or]
  exact ⟨hG.symm, basis_no_write fG r hG h7 h8 gates⟩

theorem rowFirst_value (I : Array Word) (s : St) (hM : Inv s.M) (i : Nat) (hi : i < 64)
    (hv : rd s.M uI = toWord i) : rd (semXIR I rowFirst s).M fG = toWord (encode (2^i)) := by
  have hpow : 2^i < 2^64 := Nat.pow_lt_pow_right (by decide) hi
  rw [rowFirst, semXIR_seq, basis_sem fG (by decide) (by decide) gates gates_bounded I _
    (inv_sem I rowFirst_wf.1 hM), Lvm6.FD.semBlk]
  simp only [runPrims, List.foldl, Prim.run]
  rw [rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) hM.1), hv,
    show rd s.M cOne = toWord 1 from hM.2 0 (by decide),
    shl_toWord hi (by simpa only [Nat.one_mul] using hpow), Nat.one_mul, toNat_toWord hpow]
  rfl

def row0Body : XIR :=
  .seq rowFirst (.seq (.store rTa fG)
    (.blk [.op .add rTa rTa cOne, .op .add uI uI cOne]))

def row0NIR (N : ℕ) : XIR :=
  .seq (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) (.loopK rC2 rN2 (toWord N) row0Body)

def wtabNIR (N tb : ℕ) : XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq (row0NIR N) (.seq (.blk [.const rLv 0, .const rN3 (toWord (N - 1))])
    (.loopK rC3 rN3 (toWord (N - 1)) (rowNIR N))))

theorem wf_row0Body : WF row0Body :=
  ⟨rowFirst_wf, by simp +decide [WF, Prim.dst, cTmp, rTa, uI]⟩

theorem wRow_zero_getDN {i : ℕ} (hi : i < N) : (wRow point N 0).getD i 0 = point (2 ^ i) := by
  simp [wRow, hi, List.getD_eq_getElem?_getD, point_zero, point_one]

theorem wRow_succ_getDN (v : ℕ) {i : ℕ} (hi : i < N) : (wRow point N (v + 1)).getD i 0 =
    (wRow point N v).getD i 0 * ((wRow point N v).getD i 0 + 1) *
      ((wRow point N v).getD (v + 1) 0 * ((wRow point N v).getD (v + 1) 0 + 1))⁻¹ := by
  rw [wRow]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, wRow_length]; exact hi), List.getElem_map,
    ← List.getD_eq_getElem _ 0]
  rfl

theorem row0Body_semN (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {tb i : ℕ} (hi : i < N)
    (htb : regs ≤ tb) (htb2 : tb + N < 2 ^ 64) (hsz : tb + N ≤ s.M.size)
    (hI : rd s.M uI = toWord i) (hTa : rd s.M rTa = toWord (tb + i)) :
    rdK (semXIR I row0Body s).M (tb + i) = point (2 ^ i) ∧
    (∀ x, regs ≤ x → x ≠ tb + i → rd (semXIR I row0Body s).M x = rd s.M x) ∧
    rd (semXIR I row0Body s).M uI = toWord (i + 1) ∧
    rd (semXIR I row0Body s).M rTa = toWord (tb + (i + 1)) ∧
    rd (semXIR I row0Body s).M rTr = rd s.M rTr := by
  have hs := hM.1
  simp only [regs] at hs htb
  have hM1 := inv_sem I rowFirst_wf hM
  have hH1 := hframe I rowFirst s rowFirst_low
  have r1 : rd (semXIR I rowFirst s).M fG = toWord (encode (2^i)) ∧
      rd (semXIR I rowFirst s).M rTa = toWord (tb + i) ∧
      rd (semXIR I rowFirst s).M uI = toWord i ∧
      rd (semXIR I rowFirst s).M rTr = rd s.M rTr :=
    ⟨rowFirst_value I s hM i (by omega) hI,
      (rowFirst_get I s hM rTa (by decide) (by decide) (by decide) (by decide)).trans hTa,
      (rowFirst_get I s hM uI (by decide) (by decide) (by decide) (by decide)).trans hI,
      rowFirst_get I s hM rTr (by decide) (by decide) (by decide) (by decide)⟩
  rw [row0Body, semXIR_seq]
  have z1 := size_sem I rowFirst s
  generalize semXIR I rowFirst s = s1 at hM1 hH1 r1 z1
  obtain ⟨g1, a1, i1, t1⟩ := r1
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := rTa) (v := fG) (x := tb + i) (by decide)
    (by decide) a1 (by simp only [regs]; (clear * - htb; omega)) (by (clear * - hi htb2; omega)) (by (clear * - hi hsz z1; omega))
  rw [semXIR_seq]
  generalize semXIR I (.store rTa fG) s1 = s2 at c1 c2 hM2
  have hT4 : cTmp = 4 := rfl
  have hr2 : ∀ r, r < 256 → r ≠ cTmp → rd s2.M r = rd s1.M r := fun r hr h2 =>
    c2 r (by (clear * - hN hi htb htb2 hr; omega)) h2
  have hb : ∀ x, x ≠ rTa → x ≠ uI → rd (semXIR I (.blk [.op .add rTa rTa cOne,
      .op .add uI uI cOne]) s2).M x = rd s2.M x := fun x h1 h2 =>
    rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have hs2 := hM2.1
  simp only [regs] at hs2
  refine ⟨?_, fun x hx x1 => ?_, ?_, ?_, ?_⟩
  · rw [rdK_eq (hb _ (by simp only [rTa]; (clear * - htb; omega)) (by simp only [uI]; (clear * - htb; omega))), rdK_eq c1, rdK, g1]
    rfl
  · simp only [regs] at hx
    rw [hb _ (by simp only [rTa]; (clear * - hx; omega)) (by simp only [uI]; (clear * - hx; omega)), c2 _ x1 (by (clear * - hT4 hx; omega)),
      hH1 x (by simp only [regs]; (clear * - hx; omega))]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rTa, uI]; (clear * - s2 N s tb i s1 hs2; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hr2 _ (by decide) (by decide), i1, hr2 _ (by decide) (by decide),
      show rd s1.M cOne = 1 from hM1.2 0 (by decide), add_one_toWord]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rTa, uI]; (clear * - s2 N s tb i s1 hs2; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hr2 _ (by decide) (by decide), a1, hr2 _ (by decide) (by decide),
      show rd s1.M cOne = 1 from hM1.2 0 (by decide), add_one_toWord]
    rfl
  · rw [hb _ (by decide) (by decide), hr2 _ (by decide) (by decide), t1]

theorem row0NIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {tb : ℕ} (htb : regs ≤ tb)
    (htb2 : tb + N < 2 ^ 64) (hsz : tb + N ≤ s.M.size) (hTr : rd s.M rTr = toWord tb) :
    (∀ i < N, rdK (semXIR I (row0NIR N) s).M (tb + i) = point (2 ^ i)) ∧
    (∀ x, regs ≤ x → (x < tb ∨ tb + N ≤ x) → rd (semXIR I (row0NIR N) s).M x = rd s.M x) ∧
    rd (semXIR I (row0NIR N) s).M rTr = toWord tb ∧ Lvm.X.Inv (semXIR I (row0NIR N) s).M ∧
    (semXIR I (row0NIR N) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs htb
  have w0 : WF (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) := by
    simp +decide [WF, Prim.dst, uI, rTa, rN2]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s
  have hH0 := hframe I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s
    (by simp +decide [Lo, Prim.dst, regs, uI, rTa, rN2])
  have r0 : rd (semXIR I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s).M uI =
        toWord 0 ∧
      rd (semXIR I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s).M rTa =
        toWord (tb + 0) ∧
      rd (semXIR I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s).M rN2 = toWord N ∧
      rd (semXIR I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s).M rTr =
        toWord tb := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, uI, rTa, rN2]; (clear * - s N I tb hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hTr, or_self_eval]; rfl
    · exact hTr
  rw [row0NIR, semXIR_seq]
  generalize semXIR I (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) s = s0
    at hM0 z0 hH0 r0
  obtain ⟨i0, a0, n0, t0⟩ := r0
  rw [loopK_eq I row0Body s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord (show N < 2 ^ 64 by (clear * - hN; omega))]
  have hE : ∀ i, i ≠ rC2 → i ≠ cTmp → rd (entryK rC2 rN2 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC2) (n := rN2) (K := toWord N) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M uI = toWord j ∧ rd s'.M rTa = toWord (tb + j) ∧ rd s'.M rTr = toWord tb ∧
    (∀ x, regs ≤ x → (x < tb ∨ tb + j ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < j, rdK s'.M (tb + i) = point (2 ^ i)
  have step : ∀ j s', j < N → P j s' → P (j + 1) (decS rC2 (semXIR I row0Body s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := row0Body_semN (hN := hN) I s' i1 hj (by simp only [regs]; (clear * - htb; omega)) htb2
      (by (clear * - hsz z0 i2; omega)) i3 i4
    have hd : ∀ x, x ≠ rC2 → rd (decS rC2 (semXIR I row0Body s')).M x =
        rd (semXIR I row0Body s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I wf_row0Body i1) (by decide), by rw [size_decS, size_sem, i2],
      by rw [hd _ (by decide), e3], by rw [hd _ (by decide), e4], by rw [hd _ (by decide), e5, i5],
      fun x hx hx2 => ?_, fun i hi => ?_⟩
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC2]; (clear * - hx; omega)), e2 x (by simp only [regs]; omega) (by (clear * - hx2; omega)),
        i6 x (by simp only [regs]; (clear * - hx; omega)) (by (clear * - hx2; omega))]
    · rw [rdK_eq (hd _ (by simp only [rC2]; (clear * - htb; omega)))]
      by_cases h : i = j
      · subst h; exact e1
      · rw [rdK_eq (e2 _ (by simp only [regs]; (clear * - htb; omega)) (by (clear * - h; omega))), i7 i (by (clear * - hi h; omega))]
  have hP0 : P 0 ⟨entryK rC2 rN2 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, fun x hx _ => ?_,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · dsimp only; rw [hE _ (by decide) (by decide), i0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only
      rw [hE _ (by simp only [rC2, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
  have := iterL_ind (f := semXIR I row0Body) (c := rC2) (m := N) P step N 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - N; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨f1, f2, -, -, f5, f6, f7⟩ := this
  exact ⟨f7, fun x hx hx2 => f6 x hx (by (clear * - hx2; omega)), f5, f1, f2⟩

theorem wtabNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) (hN1 : 1 ≤ N) {tb : ℕ} (htb : regs ≤ tb)
    (htb2 : tb + N * N < 2 ^ 64) (hsz : tb + N * N ≤ s.M.size) :
    (∀ v < N, ∀ i < N, rdK (semXIR I ((wtabNIR N tb)) s).M (tb + N * v + i) =
      (wRow point N v).getD i 0) ∧
    (∀ x, regs ≤ x → (x < tb ∨ tb + N * N ≤ x) → rd (semXIR I ((wtabNIR N tb)) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I ((wtabNIR N tb)) s).M ∧ (semXIR I ((wtabNIR N tb)) s).M.size = s.M.size := by
  have hNN : N ≤ N * N := Nat.le_mul_self N
  have hs := hM.1
  simp only [regs] at hs htb
  have hT4 : cTmp = 4 := rfl
  have w0 : WF (.blk [.const rTr (toWord tb)]) := by simp +decide [WF, Prim.dst, rTr,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rTr (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rTr (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs,
    rTr, List.mem_cons, List.mem_nil_iff, forall_eq, or_false])
  have t0 : rd (semXIR I (.blk [.const rTr (toWord tb)]) s).M rTr = toWord tb := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [rTr]; (clear * - hs z0; omega))
  rw [wtabNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rTr (toWord tb)]) s = s0 at hM0 z0 hH0 t0
  obtain ⟨o1, o2, o3, hM1, z1⟩ := row0NIR_sem (hN := hN) I s0 hM0 (by simp only [regs]; (clear * - htb; omega)) (by (clear * - htb2 hNN; omega))
    (by (clear * - hsz hNN z0; omega)) t0
  rw [semXIR_seq]
  generalize semXIR I (row0NIR N) s0 = s1 at o1 o2 o3 hM1 z1
  have r2 : rd (semXIR I (.blk [.const rLv 0, .const rN3 (toWord (N - 1))]) s1).M rLv = toWord 0 ∧
      rd (semXIR I (.blk [.const rLv 0, .const rN3 (toWord (N - 1))]) s1).M rN3 = toWord (N - 1) := by
    have := hM1.1; simp only [regs] at this
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLv, rN3]; (clear * - s1 N s tb hs s0 z0 z1; omega))) only
      [rd_set_self, rd_set_ne] <;> rfl
  have b2 : ∀ x, x ≠ rLv → x ≠ rN3 → rd (semXIR I (.blk [.const rLv 0, .const rN3 (toWord (N - 1))]) s1).M x =
      rd s1.M x := fun x h1 h2 =>
    rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have hM2 := inv_sem I (P := .blk [.const rLv 0, .const rN3 (toWord (N - 1))]) (by simp +decide [WF,
    Prim.dst, rLv, rN3]) hM1
  have z2 := size_sem I (.blk [.const rLv 0, .const rN3 (toWord (N - 1))]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const rLv 0, .const rN3 (toWord (N - 1))]) s1 = s2 at r2 b2 hM2 z2
  obtain ⟨l2, n2⟩ := r2
  rw [loopK_eq I (rowNIR N) s2 hM2 (by decide) (by decide) (by decide) n2,
    toNat_toWord (show N - 1 < 2 ^ 64 by (clear * - hN hN1; omega))]
  have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord (N - 1)) s2.M) i = rd s2.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC3) (n := rN3) (K := toWord (N - 1)) hM2 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rLv = toWord j ∧ rd s'.M rTr = toWord (tb + N * j) ∧
    (∀ v ≤ j, ∀ i < N, rdK s'.M (tb + N * v + i) = (wRow point N v).getD i 0) ∧
    (∀ x, regs ≤ x → (x < tb ∨ tb + N * (j + 1) ≤ x) → rd s'.M x = rd s.M x)
  have step : ∀ j s', j < N - 1 → P j s' → P (j + 1) (decS rC3 (semXIR I (rowNIR N) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    have hjN : N * j + 2 * N ≤ N * N := by
      rw [show N * j + 2 * N = N * (j + 2) by ring]; exact Nat.mul_le_mul_left N (by (clear * - hN hN1 hj; omega))
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rowNIR_sem (hN := hN) I s' i1 (ta := tb + N * j)
      (R := fun i => (wRow point N j).getD i 0) (by (clear * - hN hN1 hj; omega)) (by simp only [regs]; (clear * - htb; omega))
      (by (clear * - htb2 hjN; omega)) (by (clear * - hsz z0 z1 z2 i2 hjN; omega)) i3 i4 (fun i hi => i5 j le_rfl i hi)
    have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (rowNIR N) s')).M x =
        rd (semXIR I (rowNIR N) s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨by (try dsimp only); exact inv_decS e5 (by decide), by rw [size_decS, e6, i2], by rw [hd _ (by decide), e3],
      by rw [hd _ (by decide), e4, show tb + N * j + N = tb + N * (j + 1) by ring],
      fun v hv i hi => ?_, fun x hx hx2 => ?_⟩
    · rw [rdK_eq (hd _ (by simp only [rC3]; (clear * - htb; omega)))]
      by_cases h : v = j + 1
      · subst h
        rw [show tb + N * (j + 1) + i = tb + N * j + N + i by ring, e1 i hi,
          wRow_succ_getDN j hi]
      · have hvj := Nat.mul_le_mul_left N (show v ≤ j by (clear * - hv h; omega))
        rw [rdK_eq (e2 _ (by simp only [regs]; (clear * - htb; omega)) (by (clear * - hi hvj; omega))), i5 v (by (clear * - hv h; omega)) i hi]
    · simp only [regs] at hx
      rw [show N * (j + 1 + 1) = N * j + 2 * N by ring] at hx2
      have hj1 : N * (j + 1) = N * j + N := by ring
      rw [hd _ (by simp only [rC3]; (clear * - hx; omega)), e2 x (by simp only [regs]; omega) (by (clear * - hx2 hj1; omega)),
        i6 x (by simp only [regs]; (clear * - hx; omega)) (by (clear * - hN hN1 hx2 hj1; omega))]
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord (N - 1)) s2.M, s2.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z2, z1, z0], ?_, ?_, fun v hv i hi => ?_,
      fun x hx hx2 => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), l2]
    · dsimp only
      rw [hE _ (by decide) (by decide), b2 _ (by decide) (by decide), o3]; rfl
    · obtain rfl : v = 0 := by (clear * - hv; omega)
      dsimp only
      rw [rdK_eq ((hE _ (by simp only [rC3]; (clear * - htb; omega)) (by (clear * - htb hT4; omega))).trans
          (b2 _ (by simp only [rLv]; (clear * - htb; omega)) (by simp only [rN3]; (clear * - htb; omega)))),
        Nat.mul_zero, Nat.add_zero, o1 i hi, wRow_zero_getDN hi]
    · dsimp only
      simp only [regs] at hx
      rw [hE _ (by simp only [rC3]; (clear * - hx; omega)) (by (clear * - hT4 hx; omega)), b2 _ (by simp only [rLv]; (clear * - hx; omega))
        (by simp only [rN3]; (clear * - hx; omega)), o2 x (by simp only [regs]; omega) (by (clear * - hx2; omega)),
        hH0 x (by simp only [regs]; (clear * - hx; omega))]
  have := iterL_ind (f := semXIR I (rowNIR N)) (c := rC3) (m := N - 1) P step (N - 1) 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - N; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨f1, f2, -, -, f5, f6⟩ := this
  have eN : N * (N - 1 + 1) = N * N := by rw [Nat.sub_add_cancel hN1]
  exact ⟨fun v hv i hi => f5 v (by (clear * - hN hN1 hv; omega)) i (by omega), fun x hx hx2 => f6 x hx (by (clear * - eN hx2; omega)), f1, f2⟩

theorem wtabNIR_normW (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) (hN1 : 1 ≤ N) {tb : ℕ} (htb : regs ≤ tb)
    (htb2 : tb + N * N < 2 ^ 64) (hsz : tb + N * N ≤ s.M.size) :
    ∀ v < N, ∀ i < N, rdK (semXIR I ((wtabNIR N tb)) s).M (tb + N * v + i) =
      (Lvm.Nb.normW point v).eval (point (2 ^ i)) := fun v hv i hi => by
  rw [(wtabNIR_sem (hN := hN) (hN1 := hN1) I s hM htb htb2 hsz).1 v hv i hi, wRow_spec point_xor (point_injOn_N hN) v hv i hi]

theorem levelNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A ta ℓ l : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hdisj : ta + N ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N l).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((levelNIR N ℓ)) s).M (A + i) = bflyLevel point N 0 l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((levelNIR N ℓ)) s).M x = rd s.M x) ∧
    (semXIR I ((levelNIR N ℓ)) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by (clear * - hN hℓ hl; omega))
  have hPl : l * 1 < 64 := by (clear * - hN hℓ hl; omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rN1 = toWord (2 ^ (ℓ - 1)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [levelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (pairNBody N) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP1]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) =
      if pairOf l i < j then bflyLevel point N 0 l Y i else Y i
  have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (pairNBody N) s')).M r = rd s'.M r := fun r hr s' hs' => by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_pairNBody N) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (pairNBody_nw (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ j s', j < 2 ^ (ℓ - 1) → P j s' → P (j + 1) (decS rC1 (semXIR I (pairNBody N) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ i < N, rdK s'.M (ta + i) = (wRow point N l).getD i 0 := fun i hi => by
      rw [← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi; omega)))
    obtain ⟨e1, e2, e3, e4⟩ := pairNBody_sem I s' i1 hN (A := A)
      (T := fun i => (wRow point N l).getD i 0)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT'
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (pairNBody N) s')).M x =
        rd (semXIR I (pairNBody N) s').M x := fun x hx => rd_decS (Ne.symm hx) _
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, if_neg (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, if_neg (lt_irrefl j)] at hhi'
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I (wf_pairNBody N) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwP _ (.inr (.inl rfl)) s' i1).trans i4, (nwP _ (.inl rfl) s' i1).trans i5,
      (nwP _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide), e4]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; (clear * - hx; omega)), e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1, regs] at *; (clear * - hA; omega)))]
      by_cases hq : pairOf l i = j
      · rw [if_pos (by (clear * - hq; omega))]
        rcases pair_cases hq with rfl | rfl
        · rw [e1, hlo', hhi', bflyLevel_lo]; rfl
        · rw [e2, hlo', hhi', bflyLevel_hi]
      · have hil : i ≠ loP l j := fun h => hq (by rw [h, pairOf_loP])
        have hih : i ≠ hiP l j := fun h => hq (by rw [h, pairOf_hiP])
        rw [rdK_eq (e3 _ (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hlh hil hih; omega)) (by (clear * - hih; omega))), i8 i hi]
        by_cases hlt : pairOf l i < j
        · rw [if_pos hlt, if_pos (by (clear * - hlt; omega))]
        · rw [if_neg hlt, if_neg (by (clear * - hlh hq hil hih hlt; omega))]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I (pairNBody N)) (c := rC1) (m := 2 ^ (ℓ - 1)) P step (2 ^ (ℓ - 1)) 0
    _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := this
  refine ⟨fun i hi => ?_, f7, z⟩
  rw [f8 i hi, if_pos (pairOf_lt hl hi)]

theorem bflyNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((bflyNIR N ℓ tb)) s).M (A + i) = bflyRun point N 0 ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((bflyNIR N ℓ tb)) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I ((bflyNIR N ℓ tb)) s).M := by
  have hs := hM.1
  simp only [regs] at hs hA htb
  have hℓ64 : ℓ < 2 ^ 64 := by (clear * - hN hℓ; omega)
  have w0 : WF (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)]) := by
    simp +decide [WF, Prim.dst, rLv, rTr, rN3, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)]) s
  have hH0 := hframe I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)]) s
    (by simp +decide [Lo, Prim.dst, regs, rLv, rTr, rN3, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
        s).M rLv = toWord 0 ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
        s).M rTr = toWord (tb + N * 0) ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
        s).M rN3 = toWord ℓ ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
        s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLv, rTr, rN3]; (clear * - s N I A tb ℓ hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rfl
    · exact hA0
  rw [bflyNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)]) s = s0
    at hM0 z0 hH0 r0
  obtain ⟨l0, t0, n0, a0⟩ := r0
  rw [loopK_eq I ((lvlNStep N ℓ)) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hℓ64]
  have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord ℓ) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC3) (n := rN3) (K := toWord ℓ) hM0 (by decide)
  have wl : WF ((levelNIR N ℓ)) := (wf_bflyNIR N ℓ tb).2.2.2.2.1
  have wlb : WF (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1]) := by
    simp +decide [WF, Prim.dst, rLv, uT1, rTr]
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rLv = toWord j ∧ rd s'.M rTr = toWord (tb + N * j) ∧ rd s'.M rA0 = toWord A ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = bflyRun point N 0 j Y i
  have step : ∀ j s', j < ℓ → P j s' → P (j + 1) (decS rC3 (semXIR I ((lvlNStep N ℓ)) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hjN : N * j + N ≤ N * N := by
      rw [show N * j + N = N * (j + 1) by ring]; exact Nat.mul_le_mul_left N (by (clear * - hℓ hj; omega))
    have hT : ∀ i < N, rdK s'.M (tb + N * j + i) = (wRow point N j).getD i 0 :=
      fun i hi => by
        rw [← hW j (by (clear * - hℓ hj; omega)) i (by omega)]
        exact rdK_eq (i6 _ (by simp only [regs]; (clear * - htb; omega)) (by (clear * - hA hA2 htb2 hdisj hjN hi; omega)))
    obtain ⟨e1, e2, e3⟩ := levelNIR_sem I s' i1 hN (Y := bflyRun point N 0 j Y) (by (clear * - hℓ; omega)) hj
      (by simp only [regs]; (clear * - hA; omega)) hA2 (by (clear * - hsz z0 i2; omega)) (by simp only [regs]; (clear * - htb; omega)) (by (clear * - htb2 hjN; omega))
      (by (clear * - hdisj hjN; omega)) i3 i5 i4 hT i7
    have hM1 := inv_sem I wl i1
    have nw : ∀ r, (r = rA0 ∨ r = rLv ∨ r = rTr) → rd (semXIR I ((levelNIR N ℓ)) s').M r = rd s'.M r :=
      fun r hr => frame I _ s' wl i1 _ (by rcases hr with rfl | rfl | rfl <;> decide)
        (levelNIR_nw (by rcases hr with rfl | rfl | rfl <;> simp) ℓ)
    rw [lvlNStep]
    simp only [semXIR_seq]
    generalize hs1 : semXIR I ((levelNIR N ℓ)) s' = s1 at e1 e2 e3 hM1 nw
    have hs1' := hM1.1
    simp only [regs] at hs1'
    have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N),
        .op .add rTr rTr uT1]) s1)).M x = rd (semXIR I (.blk [.op .add rLv rLv cOne,
        .const uT1 (toWord N), .op .add rTr rTr uT1]) s1).M x := fun x hx => rd_decS (Ne.symm hx) _
    have hb : ∀ x, x ≠ rLv → x ≠ uT1 → x ≠ rTr → rd (semXIR I (.blk [.op .add rLv rLv cOne,
        .const uT1 (toWord N), .op .add rTr rTr uT1]) s1).M x = rd s1.M x := fun x h1 h2 h3 =>
      rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I wlb hM1) (by decide), by rw [size_decS, size_sem, e3, i2], ?_, ?_,
      ?_, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, rLv, uT1, rTr]; (clear * - s1 N s A tb ℓ hs s0 z0 j s' i2 e3; omega))) only
        [rd_set_self, rd_set_ne]
      rw [nw _ (.inr (.inl rfl)), i3, show rd s1.M cOne = 1 from hM1.2 0 (by decide),
        add_one_toWord]
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, rLv, uT1, rTr]; (clear * - s1 N s A tb ℓ hs s0 z0 j s' i2 e3; omega))) only
        [rd_set_self, rd_set_ne]
      rw [nw _ (.inr (.inr rfl)), i4, add_toWord]
      congr 1; ring
    · rw [hd _ (by decide), hb _ (by decide) (by decide) (by decide), nw _ (.inl rfl), i5]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC3]; (clear * - hx; omega)), hb _ (by simp only [rLv]; (clear * - hx; omega))
        (by simp only [uT1]; (clear * - hx; omega)) (by simp only [rTr]; (clear * - hx; omega)), e2 x (by simp only [regs]; omega)
        hx2, i6 x (by simp only [regs]; (clear * - hx; omega)) hx2]
    · rw [rdK_eq ((hd _ (by simp only [rC3]; (clear * - hA; omega))).trans (hb _ (by simp only [rLv]; (clear * - hA; omega))
        (by simp only [uT1]; (clear * - hA; omega)) (by simp only [rTr]; (clear * - hA; omega)))), e1 i hi]
      rfl
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord ℓ) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), l0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only
      rw [hE _ (by simp only [rC3, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [show bflyRun point N 0 0 Y i = Y i from rfl, ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC3]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I ((lvlNStep N ℓ))) (c := rC3) (m := ℓ) P step ℓ 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  exact ⟨this.2.2.2.2.2.2, this.2.2.2.2.2.1, this.1⟩

theorem bflyNIR_coeffs (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    ∀ i < 2 ^ ℓ, rdK (semXIR I ((bflyNIR N ℓ tb)) s).M (A + i) = coeffsAt point N ℓ 0 Y i :=
  fun i hi => ((bflyNIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY).1 i hi).trans
    (bflyRun_eq point N 0 ℓ Y hi)

def fwdTopN (N ℓ : ℕ) : ℕ → (ℕ → BF64) → ℕ → BF64
  | 0, Y => Y
  | j + 1, Y => fwdLevel point N (ℓ - 1 - j) (fwdTopN N ℓ j Y)

theorem fwdRun_topN (N ℓ : ℕ) (Y : ℕ → BF64) :
    ∀ j ≤ ℓ, fwdRun point N ℓ Y = fwdRun point N (ℓ - j) (fwdTopN N ℓ j Y)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [fwdRun_topN N ℓ Y j (by (clear * - j ℓ hj; omega)), show ℓ - j = (ℓ - (j + 1)) + 1 by (clear * - ℓ j hj; omega), fwdRun, fwdTopN,
      show ℓ - (j + 1) = ℓ - 1 - j by (clear * - ℓ j hj; omega)]

theorem flevelNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A ta ℓ l : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hdisj : ta + N ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N l).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((flevelNIR N ℓ)) s).M (A + i) = fwdLevel point N l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((flevelNIR N ℓ)) s).M x = rd s.M x) ∧
    (semXIR I ((flevelNIR N ℓ)) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by (clear * - hN hℓ hl; omega))
  have hPl : l * 1 < 64 := by (clear * - hN hℓ hl; omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rN1 = toWord (2 ^ (ℓ - 1)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - 1)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [flevelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - 1)))]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (fpairNBody N) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP1]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if pairOf l i < j then fwdLevel point N l Y i else Y i
  have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (fpairNBody N) s')).M r = rd s'.M r := fun r hr s' hs' => by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_fpairNBody N) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (fpairNBody_nw (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ j s', j < 2 ^ (ℓ - 1) → P j s' →
      P (j + 1) (decS rC1 (semXIR I (fpairNBody N) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ i < N, rdK s'.M (ta + i) = (wRow point N l).getD i 0 := fun i hi => by
      rw [← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi; omega)))
    obtain ⟨e1, e2, e3, e4⟩ := fpairNBody_sem (hN := hN) I s' i1 (A := A)
      (T := fun i => (wRow point N l).getD i 0)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT'
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (fpairNBody N) s')).M x =
        rd (semXIR I (fpairNBody N) s').M x := fun x hx => rd_decS (Ne.symm hx) _
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, if_neg (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, if_neg (lt_irrefl j)] at hhi'
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I (wf_fpairNBody N) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwP _ (.inr (.inl rfl)) s' i1).trans i4, (nwP _ (.inl rfl) s' i1).trans i5,
      (nwP _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide), e4]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; (clear * - hx; omega)), e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1, regs] at *; (clear * - hA; omega)))]
      by_cases hq : pairOf l i = j
      · rw [if_pos (by (clear * - hq; omega))]
        rcases pair_cases hq with rfl | rfl
        · rw [e1, hlo', hhi', fwdLevel_lo]; rfl
        · rw [e2, hlo', hhi', fwdLevel_hi]; rfl
      · have hil : i ≠ loP l j := fun h => hq (by rw [h, pairOf_loP])
        have hih : i ≠ hiP l j := fun h => hq (by rw [h, pairOf_hiP])
        rw [rdK_eq (e3 _ (by simp only [regs]; (clear * - hA; omega)) (by (clear * - hlh hil hih; omega)) (by (clear * - hih; omega))), i8 i hi]
        by_cases hlt : pairOf l i < j
        · rw [if_pos hlt, if_pos (by (clear * - hlt; omega))]
        · rw [if_neg hlt, if_neg (by (clear * - hlh hq hil hih hlt; omega))]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I (fpairNBody N)) (c := rC1) (m := 2 ^ (ℓ - 1)) P step (2 ^ (ℓ - 1))
    0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := this
  refine ⟨fun i hi => ?_, f7, z⟩
  rw [f8 i hi, if_pos (pairOf_lt hl hi)]

theorem fwdNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I ((fwdNIR N ℓ tb)) s).M (A + i) = fwdRun point N ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I ((fwdNIR N ℓ tb)) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I ((fwdNIR N ℓ tb)) s).M := by
  have hs := hM.1
  simp only [regs] at hs hA htb
  have hℓ64 : ℓ < 2 ^ 64 := by (clear * - hN hℓ; omega)
  have w0 : WF (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)]) := by
    simp +decide [WF, Prim.dst, rKf, rTbf, rN3, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
    .const rN3 (toWord ℓ)]) s
  have hH0 := hframe I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
    .const rN3 (toWord ℓ)]) s
    (by simp +decide [Lo, Prim.dst, regs, rKf, rTbf, rN3, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
        .const rN3 (toWord ℓ)]) s).M rKf = toWord (ℓ - 0) ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
        .const rN3 (toWord ℓ)]) s).M rTbf = toWord tb ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
        .const rN3 (toWord ℓ)]) s).M rN3 = toWord ℓ ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
        .const rN3 (toWord ℓ)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKf, rTbf, rN3]; (clear * - s N I A tb ℓ hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · exact hA0
  rw [fwdNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb),
    .const rN3 (toWord ℓ)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨k0, t0, n0, a0⟩ := r0
  rw [loopK_eq I ((fStepN N ℓ)) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hℓ64]
  have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord ℓ) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC3) (n := rN3) (K := toWord ℓ) hM0 (by decide)
  have wpre : WF (.blk (fPreN N)) := by simp +decide [fPreN, WF, Prim.dst, rLv, uT1, rTr]
  have wl : WF ((flevelNIR N ℓ)) := (wf_fwdNIR N ℓ tb).2.2.2.2.2.1
  have wlb : WF (.blk [.op .sub rKf rKf cOne]) := by simp +decide [WF, Prim.dst, rKf]
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rKf = toWord (ℓ - j) ∧ rd s'.M rTbf = toWord tb ∧ rd s'.M rA0 = toWord A ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = fwdTopN N ℓ j Y i
  have step : ∀ j s', j < ℓ → P j s' → P (j + 1) (decS rC3 (semXIR I ((fStepN N ℓ)) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    obtain ⟨p1, p2, p3⟩ := fPreN_sem (hN := hN) I s' i1 hj hℓ64 (tb := tb) i3 i4
    have hM1 := inv_sem I wpre i1
    have hH1 := hframe I (.blk (fPreN N)) s' (by simp +decide [fPreN, Lo, Prim.dst, regs, rLv, uT1,
      rTr])
    have z1 := size_sem I (.blk (fPreN N)) s'
    rw [fStepN, semXIR_seq, semXIR_seq]
    generalize semXIR I (.blk (fPreN N)) s' = s1 at p1 p2 p3 hM1 hH1 z1
    have hjN : N * (ℓ - 1 - j) + N ≤ N * N := by
      rw [show N * (ℓ - 1 - j) + N = N * (ℓ - 1 - j + 1) by ring]
      exact Nat.mul_le_mul_left N (by (clear * - hℓ hj; omega))
    have hT : ∀ i < N, rdK s1.M (tb + N * (ℓ - 1 - j) + i) =
        (wRow point N (ℓ - 1 - j)).getD i 0 := fun i hi => by
      rw [← hW (ℓ - 1 - j) (by (clear * - hℓ hj; omega)) i (by omega)]
      exact rdK_eq ((hH1 _ (by simp only [regs]; (clear * - htb; omega))).trans
          (i6 _ (by simp only [regs]; (clear * - htb; omega)) (by (clear * - hA hA2 htb2 hdisj hjN hi; omega))))
    have hY1 : ∀ i < 2 ^ ℓ, rdK s1.M (A + i) = fwdTopN N ℓ j Y i := fun i hi => by
      rw [← i7 i hi]
      exact rdK_eq (hH1 _ (by simp only [regs]; (clear * - hA; omega)))
    have a1 : rd s1.M rA0 = toWord A := (p3 _ (by decide) (by decide) (by decide)).trans i5
    obtain ⟨e1, e2, e3⟩ := flevelNIR_sem (hN := hN) I s1 hM1 (Y := fwdTopN N ℓ j Y) (l := ℓ - 1 - j) (by (clear * - hℓ; omega))
      (by (clear * - hj; omega)) (by simp only [regs]; omega) hA2 (by (clear * - hsz z0 i2 z1; omega)) (by simp only [regs]; (clear * - htb; omega))
      (by (clear * - htb2 hjN; omega)) (by (clear * - hdisj hjN; omega)) p1 a1 p2 hT hY1
    have hM2 := inv_sem I wl hM1
    have nw : ∀ r, (r = rA0 ∨ r = rKf ∨ r = rTbf) →
        rd (semXIR I ((flevelNIR N ℓ)) s1).M r = rd s1.M r :=
      fun r hr => frame I _ s1 wl hM1 _ (by rcases hr with rfl | rfl | rfl <;> decide)
        (flevelNIR_nw (by rcases hr with rfl | rfl | rfl <;> simp) ℓ)
    generalize semXIR I ((flevelNIR N ℓ)) s1 = s2 at e1 e2 e3 hM2 nw
    have hs2 := hM2.1
    simp only [regs] at hs2
    have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (.blk [.op .sub rKf rKf cOne]) s2)).M x =
        rd (semXIR I (.blk [.op .sub rKf rKf cOne]) s2).M x := fun x hx => rd_decS (Ne.symm hx) _
    have hb : ∀ x, x ≠ rKf → rd (semXIR I (.blk [.op .sub rKf rKf cOne]) s2).M x = rd s2.M x :=
      fun x h1 => rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm h1)
    refine ⟨by (try dsimp only); exact inv_decS (inv_sem I wlb hM2) (by decide), by rw [size_decS, size_sem, e3, z1, i2], ?_,
      ?_, ?_, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, rKf]; (clear * - s2 N s A tb ℓ hs s0 z0 j s' i2 s1 z1 e3; omega))) only
        [rd_set_self]
      rw [nw _ (.inr (.inl rfl)), p3 _ (by decide) (by decide) (by decide), i3,
        show rd s2.M cOne = toWord 1 from hM2.2 0 (by decide), sub_toWord (by (clear * - hN hℓ htb htb2 hℓ64 hj hjN; omega)) (by (clear * - hj; omega)),
        show ℓ - j - 1 = ℓ - (j + 1) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ j; omega))]
    · rw [hd _ (by decide), hb _ (by decide), nw _ (.inr (.inr rfl)),
        p3 _ (by decide) (by decide) (by decide), i4]
    · rw [hd _ (by decide), hb _ (by decide), nw _ (.inl rfl), a1]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC3]; (clear * - hx; omega)), hb _ (by simp only [rKf]; (clear * - hx; omega)),
        e2 x (by simp only [regs]; (clear * - hx; omega)) hx2, hH1 x (by simp only [regs]; (clear * - hx; omega)),
        i6 x (by simp only [regs]; (clear * - hx; omega)) hx2]
    · rw [rdK_eq ((hd _ (by simp only [rC3]; (clear * - hA; omega))).trans (hb _ (by simp only [rKf]; (clear * - hA; omega)))),
        e1 i hi]
      rfl
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord ℓ) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), k0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only
      rw [hE _ (by simp only [rC3, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [show fwdTopN N ℓ 0 Y i = Y i from rfl, ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC3]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have := iterL_ind (f := semXIR I ((fStepN N ℓ))) (c := rC3) (m := ℓ) P step ℓ 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - ℓ; omega))) hP0
  rw [Nat.zero_add] at this
  refine ⟨fun i hi => ?_, this.2.2.2.2.2.1, this.1⟩
  rw [this.2.2.2.2.2.2 i hi, fwdRun_topN N ℓ Y ℓ le_rfl, Nat.sub_self]
  rfl

theorem fwdNIR_enc (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ m : ℕ}
    (hℓ : ℓ ≤ N) (hmℓ : m ≤ ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (c : Fin (2 ^ m) → BF64)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = if h : i < 2 ^ m then c ⟨i, h⟩ else 0) :
    ∀ j < 2 ^ ℓ, rdK (semXIR I ((fwdNIR N ℓ tb)) s).M (A + j) = encN point c j := by
  intro j hj
  rw [(fwdNIR_sem (hN := hN) I s hM hℓ hA hA2 hsz htb htb2 hdisj hA0 hW
    (Y := fun i => if h : i < 2 ^ m then c ⟨i, h⟩ else 0) hY).1 j hj]
  exact fwdRun_enc point_xor (point_injOn_N hN) hmℓ hℓ c _ (fun _ => rfl) hj

/-! ## Shared-`α` blocked NTTs (`2-Tier (4, 32)` for `laneIR`/`sbIR`, `Block-16` for `treeIR`) -/

/-- Counter of the shared-`α` block inner loop (unused in `Lvm.X`, strictly `< 187`). -/
def rC4 : ℕ := 178
/-- Count of the shared-`α` block inner loop (unused in `Lvm.X`, strictly `< 187`). -/
def rN4 : ℕ := 179

/-- One inverse butterfly reusing the cached `α` in `fAl` and incrementing `rAL`, `rAH`. -/
def pairStepBody : XIR :=
  .seq arithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- One forward butterfly reusing the cached `α` in `fAl` and incrementing `rAL`, `rAH`. -/
def fpairStepBody : XIR :=
  .seq farithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- One inverse block of `2^k` consecutive pairs sharing a single `α` computation. -/
def blockNBody (N k : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq (.blk [.const rN4 (toWord (2 ^ k))])
    (.seq (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody)
      (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]))))

/-- One forward block of `2^k` consecutive pairs sharing a single `α` computation. -/
def fblockNBody (N k : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq (.blk [.const rN4 (toWord (2 ^ k))])
    (.seq (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody)
      (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]))))

/-- An inverse level with `2^k`-pair shared-`α` blocking (`k ≤ l < ℓ`, tight `ℓ`-bit `α` scan). -/
def levelBlockNIR (_N ℓ k : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) (blockNBody ℓ k))

/-- A forward level with `2^k`-pair shared-`α` blocking (`k ≤ l < ℓ`, tight `ℓ`-bit `α` scan). -/
def flevelBlockNIR (_N ℓ k : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) (fblockNBody ℓ k))

/-- One inverse level step (`k = 0`: tight unblocked `levelNIR ℓ ℓ`; `k > 0`: `2^k`-blocked, table stride `N`). -/
def lvlStepK (N ℓ k : ℕ) : XIR :=
  if k = 0 then .seq (levelNIR ℓ ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])
  else .seq (levelBlockNIR N ℓ k) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])

/-- One forward level step (`k = 0`: tight unblocked `flevelNIR ℓ ℓ`; `k > 0`: `2^k`-blocked, table stride `N`). -/
def fStepK (N ℓ k : ℕ) : XIR :=
  if k = 0 then .seq (.blk (fPreN N)) (.seq (flevelNIR ℓ ℓ) (.blk [.op .sub rKf rKf cOne]))
  else .seq (.blk (fPreN N)) (.seq (flevelBlockNIR N ℓ k) (.blk [.op .sub rKf rKf cOne]))

/-- Run `cnt` inverse levels with block log-size `k`. -/
def bflyRange (N ℓ k cnt : ℕ) : XIR :=
  if cnt = 0 then .blk []
  else .seq (.blk [.const rN3 (toWord cnt)]) (.loopK rC3 rN3 (toWord cnt) (lvlStepK N ℓ k))

/-- Run `cnt` forward levels (descending) with block log-size `k`. -/
def fwdRange (N ℓ k cnt : ℕ) : XIR :=
  if cnt = 0 then .blk []
  else .seq (.blk [.const rN3 (toWord cnt)]) (.loopK rC3 rN3 (toWord cnt) (fStepK N ℓ k))

/-- **5-Tier `(1, 2, 4, 16, 256)` inverse NTT**: `l = 0` unblocked, `l = 1` block-2, `l = 2..3` block-4,
`l = 4..7` block-16, `l ≥ 8` block-256. -/
def bfly2NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 1 ℓ
  let c1 := min 2 ℓ - c0
  let c2 := min 4 ℓ - (c0 + c1)
  let c3 := min 8 ℓ - (c0 + c1 + c2)
  let c4 := ℓ - (c0 + c1 + c2 + c3)
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)])
    (.seq (bflyRange N ℓ 0 c0) (.seq (bflyRange N ℓ 1 c1) (.seq (bflyRange N ℓ 2 c2)
      (.seq (bflyRange N ℓ 4 c3) (bflyRange N ℓ 8 c4)))))

/-- **5-Tier `(1, 2, 4, 16, 256)` forward NTT**: `l ≥ 8` block-256, `l = 7..4` block-16, `l = 3..2` block-4,
`l = 1` block-2, `l = 0` unblocked. -/
def fwd2NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 1 ℓ
  let c1 := min 2 ℓ - c0
  let c2 := min 4 ℓ - (c0 + c1)
  let c3 := min 8 ℓ - (c0 + c1 + c2)
  let c4 := ℓ - (c0 + c1 + c2 + c3)
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)])
    (.seq (fwdRange N ℓ 8 c4) (.seq (fwdRange N ℓ 4 c3) (.seq (fwdRange N ℓ 2 c2)
      (.seq (fwdRange N ℓ 1 c1) (fwdRange N ℓ 0 c0)))))

/-- **1-Tier `Block-16` inverse NTT**: `l = 0..3` unblocked, `l ≥ 4` block-16. -/
def bfly16NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 4 ℓ
  let c1 := ℓ - c0
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)])
    (.seq (bflyRange N ℓ 0 c0) (bflyRange N ℓ 4 c1))

/-- **1-Tier `Block-16` forward NTT**: `l ≥ 4` block-16, `l = 3..0` unblocked. -/
def fwd16NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 4 ℓ
  let c1 := ℓ - c0
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)])
    (.seq (fwdRange N ℓ 4 c1) (fwdRange N ℓ 0 c0))

/-- **Tight unblocked inverse NTT** (`alphaNIR ℓ` with table stride `N`). -/
def bflyTightNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)]) (bflyRange N ℓ 0 ℓ)

/-- **Tight unblocked forward NTT** (`alphaNIR ℓ` with table stride `N`). -/
def fwdTightNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) (fwdRange N ℓ 0 ℓ)

/-! ### Well-formedness and non-writing lemmas -/

theorem wf_pairStepBody : WF pairStepBody := by
  refine ⟨wf_arithIR, by simp [WF, rAL, cTmp], by simp [WF, rAH, cTmp],
    by simp +decide [WF, Prim.dst, rAL, rAH]⟩

theorem wf_fpairStepBody : WF fpairStepBody := by
  refine ⟨wf_farithIR, by simp [WF, rAL, cTmp], by simp [WF, rAH, cTmp],
    by simp +decide [WF, Prim.dst, rAL, rAH]⟩

theorem pairStepBody_nw {r : ℕ}
    (hr : r = rC4 ∨ r = rN4 ∨ r = rQ ∨ r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
      r = rC3 ∨ r = rN3 ∨ r = fAl ∨ r = rKf ∨ r = rTbf ∨ 187 ≤ r) : ¬ Writes pairStepBody r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    all_goals try exact ⟨by decide, by decide⟩
    exact ⟨by omega, by simp only [fT]; omega⟩
  simp only [pairStepBody, arithIR, addK, Writes, Prim.dst, mulK_writes_iff h9.1 h9.2,
    List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rC4, rN4, rQ, rA0, rP2, rTr, rLv, rC1, rN1, rC3, rN3, fAl, rKf, rTbf,
    fU, fW, fH, fN, rAL, rAH, cTmp]; decide)
  simp only [fU, fW, fH, fN, rAL, rAH, cTmp]; omega

theorem fpairStepBody_nw {r : ℕ}
    (hr : r = rC4 ∨ r = rN4 ∨ r = rQ ∨ r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨
      r = rC3 ∨ r = rN3 ∨ r = fAl ∨ r = rKf ∨ r = rTbf ∨ 187 ≤ r) : ¬ Writes fpairStepBody r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    all_goals try exact ⟨by decide, by decide⟩
    exact ⟨by omega, by simp only [fT]; omega⟩
  simp only [fpairStepBody, farithIR, addK, Writes, Prim.dst, mulK_writes_iff h9.1 h9.2,
    List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rC4, rN4, rQ, rA0, rP2, rTr, rLv, rC1, rN1, rC3, rN3, fAl, rKf, rTbf,
    fU, fW, fH, fN, rAL, rAH, cTmp]; decide)
  simp only [fU, fW, fH, fN, rAL, rAH, cTmp]; omega

theorem wf_blockNBody (N k : ℕ) : WF (blockNBody N k) := by
  refine ⟨by simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH], wf_alphaNIR N,
    by simp +decide [WF, Prim.dst, rN4], ⟨⟨by decide, by decide, by decide⟩, by decide,
      pairStepBody_nw (.inl rfl), wf_pairStepBody⟩, by simp +decide [WF, Prim.dst, uT1, rQ]⟩

theorem wf_fblockNBody (N k : ℕ) : WF (fblockNBody N k) := by
  refine ⟨by simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH], wf_alphaNIR N,
    by simp +decide [WF, Prim.dst, rN4], ⟨⟨by decide, by decide, by decide⟩, by decide,
      fpairStepBody_nw (.inl rfl), wf_fpairStepBody⟩, by simp +decide [WF, Prim.dst, uT1, rQ]⟩

theorem blockNBody_nw (N k : ℕ) {r : ℕ}
    (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨ r = rC3 ∨ r = rN3 ∨
      r = rKf ∨ r = rTbf ∨ 187 ≤ r) : ¬ Writes (blockNBody N k) r := by
  have hp : ¬ Writes pairStepBody r := pairStepBody_nw (by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr <;> simp [*])
  simp only [blockNBody, pairPs, alphaNIR, alphaScanBit, Writes, Prim.dst, hp, List.mem_cons,
    exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rA0, rP2, rTr, rLv, rC1, rN1, rC3, rN3, rKf, rTbf, uT1, uX, uT2, rBs,
    rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit, rN4, rC4, rQ, cTmp]; decide)
  simp only [uT1, uX, uT2, rBs, rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit, rN4, rC4, rQ, cTmp]; omega

theorem fblockNBody_nw (N k : ℕ) {r : ℕ}
    (hr : r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv ∨ r = rC1 ∨ r = rN1 ∨ r = rC3 ∨ r = rN3 ∨
      r = rKf ∨ r = rTbf ∨ 187 ≤ r) : ¬ Writes (fblockNBody N k) r := by
  have hp : ¬ Writes fpairStepBody r := fpairStepBody_nw (by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr <;> simp [*])
  simp only [fblockNBody, pairPs, alphaNIR, alphaScanBit, Writes, Prim.dst, hp, List.mem_cons,
    exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rA0, rP2, rTr, rLv, rC1, rN1, rC3, rN3, rKf, rTbf, uT1, uX, uT2, rBs,
    rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit, rN4, rC4, rQ, cTmp]; decide)
  simp only [uT1, uX, uT2, rBs, rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit, rN4, rC4, rQ, cTmp]; omega

theorem wf_levelBlockNIR (N ℓ k : ℕ) : WF (levelBlockNIR N ℓ k) :=
  ⟨by simp +decide [WF, Prim.dst, rQ, rP2, rN1], ⟨by decide, by decide, by decide⟩, by decide,
    blockNBody_nw ℓ k (by simp), wf_blockNBody ℓ k⟩

theorem wf_flevelBlockNIR (N ℓ k : ℕ) : WF (flevelBlockNIR N ℓ k) :=
  ⟨by simp +decide [WF, Prim.dst, rQ, rP2, rN1], ⟨by decide, by decide, by decide⟩, by decide,
    fblockNBody_nw ℓ k (by simp), wf_fblockNBody ℓ k⟩

theorem levelBlockNIR_nw (N ℓ k : ℕ) {r : ℕ}
    (hr : r = rA0 ∨ r = rTr ∨ r = rLv ∨ r = rC3 ∨ r = rN3 ∨ r = rKf ∨ r = rTbf ∨ 187 ≤ r) :
    ¬ Writes (levelBlockNIR N ℓ k) r := by
  have hb : ¬ Writes (blockNBody ℓ k) r := blockNBody_nw ℓ k (by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr <;> simp [*])
  simp only [levelBlockNIR, Writes, Prim.dst, hb, List.mem_cons, exists_eq_or_imp, exists_eq_left,
    List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rA0, rTr, rLv, rC3, rN3, rKf, rTbf, rQ, rP2, rN1, rC1, cTmp]; decide)
  simp only [rQ, rP2, rN1, rC1, cTmp]; omega

theorem flevelBlockNIR_nw (N ℓ k : ℕ) {r : ℕ}
    (hr : r = rA0 ∨ r = rTr ∨ r = rLv ∨ r = rC3 ∨ r = rN3 ∨ r = rKf ∨ r = rTbf ∨ 187 ≤ r) :
    ¬ Writes (flevelBlockNIR N ℓ k) r := by
  have hb : ¬ Writes (fblockNBody ℓ k) r := fblockNBody_nw ℓ k (by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr <;> simp [*])
  simp only [flevelBlockNIR, Writes, Prim.dst, hb, List.mem_cons, exists_eq_or_imp, exists_eq_left,
    List.mem_nil_iff, or_false]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [rA0, rTr, rLv, rC3, rN3, rKf, rTbf, rQ, rP2, rN1, rC1, cTmp]; decide)
  simp only [rQ, rP2, rN1, rC1, cTmp]; omega

theorem wf_lvlStepK (N ℓ k : ℕ) : WF (lvlStepK N ℓ k) := by
  unfold lvlStepK; split
  · exact ⟨(wf_bflyNIR ℓ ℓ 0).2.2.2.2.1, by simp +decide [WF, Prim.dst, rLv, uT1, rTr]⟩
  · exact ⟨wf_levelBlockNIR N ℓ k, by simp +decide [WF, Prim.dst, rLv, uT1, rTr]⟩

theorem wf_fStepK (N ℓ k : ℕ) : WF (fStepK N ℓ k) := by
  unfold fStepK; split
  · exact ⟨by simp +decide [fPreN, WF, Prim.dst, rLv, uT1, rTr], (wf_fwdNIR ℓ ℓ 0).2.2.2.2.2.1,
      by simp +decide [WF, Prim.dst, rKf]⟩
  · exact ⟨by simp +decide [fPreN, WF, Prim.dst, rLv, uT1, rTr], wf_flevelBlockNIR N ℓ k,
      by simp +decide [WF, Prim.dst, rKf]⟩

private theorem levelNIR_nw_hi (N ℓ : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (levelNIR N ℓ) r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := ⟨by omega, by simp only [fT]; omega⟩
  simp only [levelNIR, pairNBody, pairPs, arithIR, alphaNIR, alphaScanBit, addK, Writes, Prim.dst,
    mulK_writes_iff h9.1 h9.2, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
  simp only [rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit,
    fU, fW, fH, fN, cTmp]; omega

private theorem flevelNIR_nw_hi (N ℓ : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (flevelNIR N ℓ) r := by
  have h9 : 9 ≤ r ∧ r ≠ fT := ⟨by omega, by simp only [fT]; omega⟩
  simp only [flevelNIR, fpairNBody, pairPs, farithIR, alphaNIR, alphaScanBit, addK, Writes, Prim.dst,
    mulK_writes_iff h9.1 h9.2, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
  simp only [rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, fAl, uI, rTa, rN2, rC2, fG, rBit,
    fU, fW, fH, fN, cTmp]; omega

theorem lvlStepK_nw (N ℓ k : ℕ) {r : ℕ} (hr : r = rA0 ∨ r = rC3 ∨ 187 ≤ r) :
    ¬ Writes (lvlStepK N ℓ k) r := by
  unfold lvlStepK; split
  · rcases hr with rfl | rfl | hr
    · exact fun h ↦ by
        simp only [Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left,
          List.mem_nil_iff, or_false] at h
        rcases h with h | h
        · exact levelNIR_nw (.inl rfl) ℓ h
        · simp [rA0, rLv, uT1, rTr] at h
    · have hlC3 : ¬ Writes (levelNIR ℓ ℓ) rC3 := fun h ↦ (wf_bflyNIR ℓ ℓ 0).2.2.2.1 (.inl h)
      simp only [Writes, Prim.dst, hlC3, List.mem_cons, exists_eq_or_imp, exists_eq_left,
        List.mem_nil_iff, false_or, or_false]
      simp only [rC3, rLv, uT1, rTr]; decide
    · exact fun h ↦ by
        simp only [Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left,
          List.mem_nil_iff, or_false] at h
        rcases h with h | h
        · exact levelNIR_nw_hi ℓ ℓ hr h
        · simp only [rLv, uT1, rTr] at h; omega
  · have hl := levelBlockNIR_nw N ℓ k (by tauto)
    simp only [Writes, Prim.dst, hl, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
    rcases hr with rfl | rfl | hr
    all_goals try (simp only [rA0, rC3, rLv, uT1, rTr]; decide)
    simp only [rLv, uT1, rTr]; omega

theorem fStepK_nw (N ℓ k : ℕ) {r : ℕ} (hr : r = rA0 ∨ r = rC3 ∨ 187 ≤ r) :
    ¬ Writes (fStepK N ℓ k) r := by
  unfold fStepK; split
  · rcases hr with rfl | rfl | hr
    · exact fun h ↦ by
        simp only [fPreN, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left,
          List.mem_nil_iff, or_false] at h
        rcases h with h | h | h
        · simp [rA0, rLv, uT1, rTr] at h
        · exact flevelNIR_nw (.inl rfl) ℓ h
        · simp [rA0, rKf] at h
    · have hlC3 : ¬ Writes (flevelNIR ℓ ℓ) rC3 := fun h ↦ (wf_fwdNIR ℓ ℓ 0).2.2.2.1 (.inr (.inl h))
      simp only [fPreN, Writes, Prim.dst, hlC3, List.mem_cons, exists_eq_or_imp, exists_eq_left,
        List.mem_nil_iff, false_or, or_false]
      simp only [rC3, rLv, uT1, rTr, rKf]; decide
    · exact fun h ↦ by
        simp only [fPreN, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left,
          List.mem_nil_iff, or_false] at h
        rcases h with h | h | h
        · simp only [rLv, uT1, rTr] at h; omega
        · exact flevelNIR_nw_hi ℓ ℓ hr h
        · simp only [rKf] at h; omega
  · have hl := flevelBlockNIR_nw N ℓ k (by tauto)
    simp only [fPreN, Writes, Prim.dst, hl, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, false_or, or_false]
    rcases hr with rfl | rfl | hr
    all_goals try (simp only [rA0, rC3, rLv, uT1, rTr, rKf]; decide)
    simp only [rLv, uT1, rTr, rKf]; omega

theorem wf_bflyRange (N ℓ k cnt : ℕ) : WF (bflyRange N ℓ k cnt) := by
  unfold bflyRange; split
  · simp [WF]
  · exact ⟨by simp +decide [WF, Prim.dst, rN3], ⟨by decide, by decide, by decide⟩, by decide,
      lvlStepK_nw N ℓ k (.inr (.inl rfl)), wf_lvlStepK N ℓ k⟩

theorem wf_fwdRange (N ℓ k cnt : ℕ) : WF (fwdRange N ℓ k cnt) := by
  unfold fwdRange; split
  · simp [WF]
  · exact ⟨by simp +decide [WF, Prim.dst, rN3], ⟨by decide, by decide, by decide⟩, by decide,
      fStepK_nw N ℓ k (.inr (.inl rfl)), wf_fStepK N ℓ k⟩

theorem bflyRange_nw (N ℓ k cnt : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (bflyRange N ℓ k cnt) r := by
  unfold bflyRange; split
  · simp [Writes]
  · have hs := lvlStepK_nw N ℓ k (by tauto)
    simp only [Writes, Prim.dst, hs, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
    rcases hr with rfl | hr
    · simp only [rA0, rN3, rC3, cTmp]; decide
    · simp only [rN3, rC3, cTmp]; omega

theorem fwdRange_nw (N ℓ k cnt : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (fwdRange N ℓ k cnt) r := by
  unfold fwdRange; split
  · simp [Writes]
  · have hs := fStepK_nw N ℓ k (by tauto)
    simp only [Writes, Prim.dst, hs, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff, or_false]
    rcases hr with rfl | hr
    · simp only [rA0, rN3, rC3, cTmp]; decide
    · simp only [rN3, rC3, cTmp]; omega

theorem wf_bfly2NIR (N ℓ tb : ℕ) : WF (bfly2NIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rLv, rTr], wf_bflyRange .., wf_bflyRange .., wf_bflyRange ..,
    wf_bflyRange .., wf_bflyRange ..⟩

theorem wf_fwd2NIR (N ℓ tb : ℕ) : WF (fwd2NIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rKf, rTbf], wf_fwdRange .., wf_fwdRange .., wf_fwdRange ..,
    wf_fwdRange .., wf_fwdRange ..⟩

theorem wf_bfly16NIR (N ℓ tb : ℕ) : WF (bfly16NIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rLv, rTr], wf_bflyRange .., wf_bflyRange ..⟩

theorem wf_fwd16NIR (N ℓ tb : ℕ) : WF (fwd16NIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rKf, rTbf], wf_fwdRange .., wf_fwdRange ..⟩

theorem wf_bflyTightNIR (N ℓ tb : ℕ) : WF (bflyTightNIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rLv, rTr], wf_bflyRange ..⟩

theorem wf_fwdTightNIR (N ℓ tb : ℕ) : WF (fwdTightNIR N ℓ tb) :=
  ⟨by simp +decide [WF, Prim.dst, rKf, rTbf], wf_fwdRange ..⟩

theorem bfly2NIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (bfly2NIR N ℓ tb) r := by
  simp only [bfly2NIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, bflyRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rLv, rTr]; decide
  · simp only [rLv, rTr]; omega

theorem fwd2NIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (fwd2NIR N ℓ tb) r := by
  simp only [fwd2NIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, fwdRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rKf, rTbf]; decide
  · simp only [rKf, rTbf]; omega

theorem bfly16NIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (bfly16NIR N ℓ tb) r := by
  simp only [bfly16NIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, bflyRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rLv, rTr]; decide
  · simp only [rLv, rTr]; omega

theorem fwd16NIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (fwd16NIR N ℓ tb) r := by
  simp only [fwd16NIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, fwdRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rKf, rTbf]; decide
  · simp only [rKf, rTbf]; omega

theorem bflyTightNIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (bflyTightNIR N ℓ tb) r := by
  simp only [bflyTightNIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, bflyRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rLv, rTr]; decide
  · simp only [rLv, rTr]; omega

theorem fwdTightNIR_nw (N ℓ tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) : ¬ Writes (fwdTightNIR N ℓ tb) r := by
  simp only [fwdTightNIR, Writes, Prim.dst, List.mem_cons, exists_eq_or_imp, exists_eq_left, List.mem_nil_iff,
    or_false, fwdRange_nw _ _ _ _ hr]
  rcases hr with rfl | hr
  · simp only [rA0, rKf, rTbf]; decide
  · simp only [rKf, rTbf]; omega

/-! ### Tight `α`-bit truncation lemmas (`ℓ ≤ N`) -/

private theorem sum_range_testBit_eq {ℓ N x : ℕ} {T : ℕ → BF64} (hℓ : ℓ ≤ N) (hx : x < 2 ^ ℓ) :
    (∑ i ∈ range ℓ, if x.testBit i then T i else 0) =
      ∑ i ∈ range N, if x.testBit i then T i else 0 := by
  refine Finset.sum_subset (Finset.range_mono hℓ) fun i _ hi => ?_
  have hle : ℓ ≤ i := by simp only [Finset.mem_range, not_lt] at hi; exact hi
  have htb : x.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hle))
  simp [htb]

private theorem wRow_getD_eq {ℓ N : ℕ} (hℓ : ℓ ≤ N) :
    ∀ {v : ℕ}, v < ℓ → ∀ {i : ℕ}, i < ℓ → (wRow point ℓ v).getD i 0 = (wRow point N v).getD i 0
  | 0, _, i, hi => by rw [wRow_zero_getDN hi, wRow_zero_getDN (lt_of_lt_of_le hi hℓ)]
  | v + 1, hv, i, hi => by
    rw [wRow_succ_getDN v hi, wRow_succ_getDN v (lt_of_lt_of_le hi hℓ),
      wRow_getD_eq hℓ (by omega) hi, wRow_getD_eq hℓ (by omega) hv]

private theorem wAt_eq {ℓ N l x : ℕ} (hℓ : ℓ ≤ N) (hl : l < ℓ) (hx : x < 2 ^ ℓ) :
    wAt point ℓ l x = wAt point N l x := by
  unfold wAt
  have hc : (∑ i ∈ range ℓ, if x.testBit i then (wRow point ℓ l).getD i 0 else 0) =
      ∑ i ∈ range ℓ, if x.testBit i then (wRow point N l).getD i 0 else 0 :=
    Finset.sum_congr rfl fun i hi => by rw [wRow_getD_eq hℓ hl (Finset.mem_range.mp hi)]
  exact hc.trans (sum_range_testBit_eq hℓ hx)

private theorem bflyLevel_eq {ℓ N l i : ℕ} (hℓ : ℓ ≤ N) (hl : l < ℓ) (hi : i < 2 ^ ℓ) (Y : ℕ → BF64) :
    bflyLevel point ℓ 0 l Y i = bflyLevel point N 0 l Y i := by
  unfold bflyLevel
  dsimp only
  have hbase : 0 + i / 2 ^ (l + 1) * 2 ^ (l + 1) < 2 ^ ℓ := by
    have := Nat.div_add_mod' i (2 ^ (l + 1)); omega
  rw [wAt_eq hℓ hl hbase]

private theorem fwdLevel_eq {ℓ N l i : ℕ} (hℓ : ℓ ≤ N) (hl : l < ℓ) (hi : i < 2 ^ ℓ) (Y : ℕ → BF64) :
    fwdLevel point ℓ l Y i = fwdLevel point N l Y i := by
  unfold fwdLevel
  dsimp only
  have hbase : i / 2 ^ (l + 1) * 2 ^ (l + 1) < 2 ^ ℓ := by
    have := Nat.div_add_mod' i (2 ^ (l + 1)); omega
  rw [wAt_eq hℓ hl hbase]

/-! ### Block index arithmetic (`k ≤ l`) -/

private theorem div_block {k l m j : ℕ} (hkl : k ≤ l) (hj : j < 2 ^ k) :
    (m * 2 ^ k + j) / 2 ^ l = m / 2 ^ (l - k) := by
  have hpow : 2 ^ l = 2 ^ k * 2 ^ (l - k) := by rw [← pow_add, Nat.add_sub_cancel' hkl]
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm m (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem baseP_block {k l m j : ℕ} (hkl : k ≤ l) (hj : j < 2 ^ k) :
    baseP l (m * 2 ^ k + j) = baseP l (m * 2 ^ k) := by
  have h0 : (m * 2 ^ k) / 2 ^ l = m / 2 ^ (l - k) := by
    simpa using div_block hkl (Nat.two_pow_pos k)
  simp only [baseP, div_block hkl hj, h0]

private theorem mod_block {k l m j : ℕ} (hkl : k ≤ l) (hj : j < 2 ^ k) :
    (m * 2 ^ k + j) % 2 ^ l = (m * 2 ^ k) % 2 ^ l + j := by
  have h1 := Nat.div_add_mod (m * 2 ^ k + j) (2 ^ l)
  have h2 := Nat.div_add_mod (m * 2 ^ k) (2 ^ l)
  have hd1 := div_block (m := m) hkl hj
  have hd0 : (m * 2 ^ k) / 2 ^ l = m / 2 ^ (l - k) := by
    simpa using div_block hkl (Nat.two_pow_pos k)
  rw [hd1] at h1; rw [hd0] at h2
  omega

private theorem loP_block {k l m j : ℕ} (hkl : k ≤ l) (hj : j < 2 ^ k) :
    loP l (m * 2 ^ k + j) = loP l (m * 2 ^ k) + j := by
  simp only [loP, baseP_block hkl hj, mod_block hkl hj]
  ring

private theorem hiP_block {k l m j : ℕ} (hkl : k ≤ l) (hj : j < 2 ^ k) :
    hiP l (m * 2 ^ k + j) = hiP l (m * 2 ^ k) + j := by
  simp only [hiP, loP_block hkl hj]
  ring

/-! ### Inner step semantics (`pairStepBody` / `fpairStepBody`) -/

theorem pairStepBody_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {a b : ℕ}
    (ha : regs ≤ a) (hab : a < b) (hb2 : b < 2 ^ 64) (hsz : b < s.M.size)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I pairStepBody s).M a = rdK s.M a + rdK s.M fAl * (rdK s.M b + rdK s.M a) ∧
    rdK (semXIR I pairStepBody s).M b = rdK s.M b + rdK s.M a ∧
    (∀ x, regs ≤ x → x ≠ a → x ≠ b → rd (semXIR I pairStepBody s).M x = rd s.M x) ∧
    rd (semXIR I pairStepBody s).M rAL = toWord (a + 1) ∧
    rd (semXIR I pairStepBody s).M rAH = toWord (b + 1) ∧
    rdK (semXIR I pairStepBody s).M fAl = rdK s.M fAl := by
  have hs := hM.1
  simp only [regs] at hs ha
  obtain ⟨b1, b2⟩ := arith_sem I s hM (by omega) (by simp only [regs]; omega) hb2 hAL hAH
  have hM1 := inv_sem I wf_arithIR hM
  have z1 := size_sem I arithIR s
  have hH1 := hframe I arithIR s lo_arithIR
  have nw1 : ∀ r, (r = rAL ∨ r = rAH ∨ r = fAl) → rd (semXIR I arithIR s).M r = rd s.M r := fun r hr ↦
    frame I _ s wf_arithIR hM _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [arithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, fAl,
        mulK_writes_iff, or_false])
  rw [pairStepBody, semXIR_seq]
  generalize semXIR I arithIR s = s1 at b1 b2 hM1 hH1 nw1 z1
  have l1 : rd s1.M rAL = toWord a := (nw1 _ (.inl rfl)).trans hAL
  have h1 : rd s1.M rAH = toWord b := (nw1 _ (.inr (.inl rfl))).trans hAH
  have al1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (nw1 _ (.inr (.inr rfl)))
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := rAL) (v := fN) (x := a)
    (by decide) (by decide) l1 (by simp only [regs]; omega) (by omega) (by omega)
  have z2 := size_sem I (.store rAL fN) s1
  rw [semXIR_seq]
  generalize semXIR I (.store rAL fN) s1 = s2 at c1 c2 hM2 z2
  have hT4 : cTmp = 4 := rfl
  have hr2 : ∀ r, r < 256 → r ≠ cTmp → rd s2.M r = rd s1.M r := fun r hr hne ↦
    c2 r (by omega) hne
  have h2 : rd s2.M rAH = toWord b := (hr2 _ (by decide) (by decide)).trans h1
  have l2 : rd s2.M rAL = toWord a := (hr2 _ (by decide) (by decide)).trans l1
  have f2 : rdK s2.M fH = rdK s1.M fH := rdK_eq (hr2 _ (by decide) (by decide))
  have al2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (hr2 _ (by decide) (by decide))).trans al1
  obtain ⟨d1, d2, hM3⟩ := store_sem I s2 hM2 (p := rAH) (v := fH) (x := b)
    (by decide) (by decide) h2 (by simp only [regs]; omega) hb2 (by omega)
  rw [semXIR_seq]
  generalize semXIR I (.store rAH fH) s2 = s3 at d1 d2 hM3
  have hr3 : ∀ r, r < 256 → r ≠ cTmp → rd s3.M r = rd s2.M r := fun r hr hne ↦
    d2 r (by omega) hne
  have e4 : ∀ x, x ≠ rAL → x ≠ rAH → rd (semXIR I (.blk [.op .add rAL rAL cOne,
      .op .add rAH rAH cOne]) s3).M x = rd s3.M x := fun x hne1 hne2 ↦
    rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm hne1, Ne.symm hne2⟩)
  have hs3 := hM3.1
  simp only [regs] at hs3
  refine ⟨?_, ?_, fun x hx x1 x2 ↦ ?_, ?_, ?_, ?_⟩
  · rw [rdK_eq (e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega)),
      rdK_eq (d2 _ (by omega) (by omega)), rdK_eq c1, b1]
  · rw [rdK_eq (e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega)),
      rdK_eq d1, f2, b2]
  · simp only [regs] at hx
    rw [e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega),
      d2 _ x2 (by omega), c2 _ x1 (by omega), hH1 x (by simp only [regs]; omega)]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hr3 _ (by decide) (by decide), l2, hr3 _ (by decide) (by decide),
      show rd s2.M cOne = 1 from hM2.2 0 (by decide), add_one_toWord]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hr3 _ (by decide) (by decide), h2, hr3 _ (by decide) (by decide),
      show rd s2.M cOne = 1 from hM2.2 0 (by decide), add_one_toWord]
  · rw [rdK_eq (e4 _ (by decide) (by decide)), rdK_eq (hr3 _ (by decide) (by decide)), al2]

theorem fpairStepBody_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {a b : ℕ}
    (ha : regs ≤ a) (hab : a < b) (hb2 : b < 2 ^ 64) (hsz : b < s.M.size)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I fpairStepBody s).M a = rdK s.M a + rdK s.M fAl * rdK s.M b ∧
    rdK (semXIR I fpairStepBody s).M b = rdK s.M a + rdK s.M fAl * rdK s.M b + rdK s.M b ∧
    (∀ x, regs ≤ x → x ≠ a → x ≠ b → rd (semXIR I fpairStepBody s).M x = rd s.M x) ∧
    rd (semXIR I fpairStepBody s).M rAL = toWord (a + 1) ∧
    rd (semXIR I fpairStepBody s).M rAH = toWord (b + 1) ∧
    rdK (semXIR I fpairStepBody s).M fAl = rdK s.M fAl := by
  have hs := hM.1
  simp only [regs] at hs ha
  obtain ⟨b1, b2⟩ := farith_sem I s hM (by omega) (by simp only [regs]; omega) hb2 hAL hAH
  have hM1 := inv_sem I wf_farithIR hM
  have z1 := size_sem I farithIR s
  have hH1 := hframe I farithIR s lo_farithIR
  have nw1 : ∀ r, (r = rAL ∨ r = rAH ∨ r = fAl) → rd (semXIR I farithIR s).M r = rd s.M r := fun r hr ↦
    frame I _ s wf_farithIR hM _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
      rcases hr with rfl | rfl | rfl <;>
      simp +decide [farithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, fAl,
        mulK_writes_iff, or_false])
  rw [fpairStepBody, semXIR_seq]
  generalize semXIR I farithIR s = s1 at b1 b2 hM1 hH1 nw1 z1
  have l1 : rd s1.M rAL = toWord a := (nw1 _ (.inl rfl)).trans hAL
  have h1 : rd s1.M rAH = toWord b := (nw1 _ (.inr (.inl rfl))).trans hAH
  have al1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (nw1 _ (.inr (.inr rfl)))
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := rAL) (v := fN) (x := a)
    (by decide) (by decide) l1 (by simp only [regs]; omega) (by omega) (by omega)
  have z2 := size_sem I (.store rAL fN) s1
  rw [semXIR_seq]
  generalize semXIR I (.store rAL fN) s1 = s2 at c1 c2 hM2 z2
  have hT4 : cTmp = 4 := rfl
  have hr2 : ∀ r, r < 256 → r ≠ cTmp → rd s2.M r = rd s1.M r := fun r hr hne ↦
    c2 r (by omega) hne
  have h2 : rd s2.M rAH = toWord b := (hr2 _ (by decide) (by decide)).trans h1
  have l2 : rd s2.M rAL = toWord a := (hr2 _ (by decide) (by decide)).trans l1
  have f2 : rdK s2.M fH = rdK s1.M fH := rdK_eq (hr2 _ (by decide) (by decide))
  have al2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (hr2 _ (by decide) (by decide))).trans al1
  obtain ⟨d1, d2, hM3⟩ := store_sem I s2 hM2 (p := rAH) (v := fH) (x := b)
    (by decide) (by decide) h2 (by simp only [regs]; omega) hb2 (by omega)
  rw [semXIR_seq]
  generalize semXIR I (.store rAH fH) s2 = s3 at d1 d2 hM3
  have hr3 : ∀ r, r < 256 → r ≠ cTmp → rd s3.M r = rd s2.M r := fun r hr hne ↦
    d2 r (by omega) hne
  have e4 : ∀ x, x ≠ rAL → x ≠ rAH → rd (semXIR I (.blk [.op .add rAL rAL cOne,
      .op .add rAH rAH cOne]) s3).M x = rd s3.M x := fun x hne1 hne2 ↦
    rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm hne1, Ne.symm hne2⟩)
  have hs3 := hM3.1
  simp only [regs] at hs3
  refine ⟨?_, ?_, fun x hx x1 x2 ↦ ?_, ?_, ?_, ?_⟩
  · rw [rdK_eq (e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega)),
      rdK_eq (d2 _ (by omega) (by omega)), rdK_eq c1, b1]
  · rw [rdK_eq (e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega)),
      rdK_eq d1, f2, b2]
  · simp only [regs] at hx
    rw [e4 _ (by simp only [rAL]; omega) (by simp only [rAH]; omega),
      d2 _ x2 (by omega), c2 _ x1 (by omega), hH1 x (by simp only [regs]; omega)]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hr3 _ (by decide) (by decide), l2, hr3 _ (by decide) (by decide),
      show rd s2.M cOne = 1 from hM2.2 0 (by decide), add_one_toWord]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hr3 _ (by decide) (by decide), h2, hr3 _ (by decide) (by decide),
      show rd s2.M cOne = 1 from hM2.2 0 (by decide), add_one_toWord]
  · rw [rdK_eq (e4 _ (by decide) (by decide)), rdK_eq (hr3 _ (by decide) (by decide)), al2]

/-! ### Blocked level semantics (`levelBlockNIR` / `flevelBlockNIR`) -/

theorem levelBlockNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A ta ℓ l k : ℕ}
    {Y : ℕ → BF64} (hℓ : ℓ ≤ N) (hkl : k ≤ l) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hdisj : ta + N ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N l).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (levelBlockNIR N ℓ k) s).M (A + i) = bflyLevel point N 0 l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (levelBlockNIR N ℓ k) s).M x = rd s.M x) ∧
    (semXIR I (levelBlockNIR N ℓ k) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hkℓ : k ≤ ℓ - 1 := by omega
  have hMblk : 2 ^ (ℓ - 1 - k) * 2 ^ k = 2 ^ (ℓ - 1) := by rw [← pow_add, Nat.sub_add_cancel hkℓ]
  have hM64 : 2 ^ (ℓ - 1 - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPl : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s
    (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rQ =
        toWord (0 * 2 ^ k) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rP2 =
        toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rN1 =
        toWord (2 ^ (ℓ - 1 - k)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rA0 =
        toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rTr =
        toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; omega)) only [rd_set_self, rd_set_ne]
    · simp only [Nat.zero_mul]; rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide),
        shl_toWord (by omega) (by rw [Nat.one_mul]; exact hPl), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [levelBlockNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s = s0
    at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (blockNBody ℓ k) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hM64]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1 - k))) hM0 (by decide)
  let P : ℕ → St → Prop := fun m s' ↦ Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord (m * 2 ^ k) ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if pairOf l i < m * 2 ^ k then bflyLevel point N 0 l Y i else Y i
  have nwB : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (blockNBody ℓ k) s')).M r = rd s'.M r := fun r hr s' hs' ↦ by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_blockNBody ℓ k) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (blockNBody_nw ℓ k (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ m s', m < 2 ^ (ℓ - 1 - k) → P m s' → P (m + 1) (decS rC1 (semXIR I (blockNBody ℓ k) s')) := by
    rintro m s' hm ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hmq : (m + 1) * 2 ^ k ≤ 2 ^ (ℓ - 1) := by rw [← hMblk]; exact Nat.mul_le_mul_right _ hm
    have hq0lt : m * 2 ^ k < 2 ^ (ℓ - 1) := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.add_mul, one_mul] at hmq; omega
    have hhi0 := hiP_lt hl hq0lt
    have hlh0 := loP_lt_hiP l (m * 2 ^ k)
    have hbase_lt : baseP l (m * 2 ^ k) < 2 ^ ℓ := by
      have : baseP l (m * 2 ^ k) ≤ loP l (m * 2 ^ k) := by simp [loP]
      omega
    have hbase0 : baseP l (m * 2 ^ k) < 2 ^ 64 := by
      have : baseP l (m * 2 ^ k) ≤ loP l (m * 2 ^ k) := by simp [loP]
      omega
    -- Step 1: pairPs
    have wp1 : WF (.blk pairPs) := by simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH]
    obtain ⟨pa1, pa2, pa3⟩ := pairPs_sem I s' i1 (A := A) (by omega) hPl i3 i4 i5
    have hMs1 := inv_sem I wp1 i1
    have zs1 := size_sem I (.blk pairPs) s'
    have hHs1 := hframe I (.blk pairPs) s' (by simp +decide [pairPs, Lo, Prim.dst, regs, uT1, uX, uT2, rBs, rAL, rAH])
    have q1 : rd (semXIR I (.blk pairPs) s').M rQ = toWord (m * 2 ^ k) := by
      rw [frame I _ s' wp1 i1 _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH, rQ]), i3]
    have t1 : rd (semXIR I (.blk pairPs) s').M rTr = toWord ta := by
      rw [frame I _ s' wp1 i1 _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH, rTr]), i6]
    have hT1 : ∀ i < N, rdK (semXIR I (.blk pairPs) s').M (ta + i) = (wRow point N l).getD i 0 := fun i hi ↦ by
      rw [rdK_eq (hHs1 _ (by simp only [regs]; omega)), ← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; omega) (by omega))
    -- Step 2: alphaNIR ℓ
    have s1_eq : semXIR I (blockNBody ℓ k) s' =
        semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1])
          (semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody)
            (semXIR I (.blk [.const rN4 (toWord (2 ^ k))])
              (semXIR I (alphaNIR ℓ) (semXIR I (.blk pairPs) s')))) := by
      simp [blockNBody, semXIR_seq]
    generalize semXIR I (.blk pairPs) s' = s1 at pa1 pa2 pa3 hMs1 zs1 hHs1 q1 t1 hT1 s1_eq
    have a2 := alphaNIR_sem I s1 hMs1 (by omega : ℓ ≤ 64) hbase0 (by simp only [regs]; omega) (by omega : ta + ℓ < 2 ^ 64) pa1 t1
      (fun i hi ↦ hT1 i (by omega))
    rw [sum_range_testBit_eq (T := fun i ↦ (wRow point N l).getD i 0) hℓ hbase_lt] at a2
    have hMs2 := inv_sem I (wf_alphaNIR ℓ) hMs1
    have zs2 := size_sem I (alphaNIR ℓ) s1
    have hHs2 := hframeK I (alphaNIR ℓ) s1 (loK_alphaNIR (N := ℓ))
    have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I (alphaNIR ℓ) s1).M r = rd s1.M r := fun r hr ↦
      frame I _ s1 (wf_alphaNIR ℓ) hMs1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
        rcases hr with rfl | rfl | rfl <;>
        simp +decide [alphaNIR, alphaScanBit, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL, rAH, rQ, or_false])
    generalize semXIR I (alphaNIR ℓ) s1 = s2 at a2 hMs2 zs2 hHs2 nwA s1_eq
    -- Step 3: const rN4 (2^k)
    have wn4 : WF (.blk [.const rN4 (toWord (2 ^ k))]) := by simp +decide [WF, Prim.dst, rN4]
    have hMs3 := inv_sem I wn4 hMs2
    have zs3 := size_sem I (.blk [.const rN4 (toWord (2 ^ k))]) s2
    have hHs3 := hframe I (.blk [.const rN4 (toWord (2 ^ k))]) s2 (by simp +decide [Lo, Prim.dst, regs, rN4])
    have eN4 : ∀ r, r ≠ rN4 → rd (semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2).M r = rd s2.M r := fun r hr ↦
      rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
    have hN4v : rd (semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2).M rN4 = toWord (2 ^ k) := by
      have := hMs2.1; simp only [regs] at this
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [rN4]; omega)
    generalize semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2 = s3 at hMs3 zs3 hHs3 eN4 hN4v s1_eq
    have hH3 : ∀ x, regs ≤ x → rd s3.M x = rd s'.M x := fun x hx ↦
      (hHs3 x hx).trans ((hHs2 x hx).trans (hHs1 x hx))
    have l3 : rd s3.M rAL = toWord (A + loP l (m * 2 ^ k)) := (eN4 _ (by decide)).trans ((nwA _ (.inl rfl)).trans pa2)
    have h3 : rd s3.M rAH = toWord (A + hiP l (m * 2 ^ k)) := (eN4 _ (by decide)).trans ((nwA _ (.inr (.inl rfl))).trans pa3)
    have q3 : rd s3.M rQ = toWord (m * 2 ^ k) := (eN4 _ (by decide)).trans ((nwA _ (.inr (.inr rfl))).trans q1)
    have al3 : rdK s3.M fAl = ∑ i ∈ range N, if (baseP l (m * 2 ^ k)).testBit i then (wRow point N l).getD i 0 else 0 :=
      (rdK_eq (eN4 _ (by decide))).trans a2
    -- Step 4: inner loopK over j = 0 .. 2^k - 1
    let Pin : ℕ → St → Prop := fun j st ↦ Lvm.X.Inv st.M ∧ st.M.size = s.M.size ∧
      rd st.M rAL = toWord (A + loP l (m * 2 ^ k) + j) ∧
      rd st.M rAH = toWord (A + hiP l (m * 2 ^ k) + j) ∧
      rd st.M rQ = toWord (m * 2 ^ k) ∧
      rdK st.M fAl = (∑ i ∈ range N, if (baseP l (m * 2 ^ k)).testBit i then (wRow point N l).getD i 0 else 0) ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd st.M x = rd s.M x) ∧
      ∀ i < 2 ^ ℓ, rdK st.M (A + i) = if pairOf l i < m * 2 ^ k + j then bflyLevel point N 0 l Y i else Y i
    have hInE : ∀ i, i ≠ rC4 → i ≠ cTmp → rd (entryK rC4 rN4 (toWord (2 ^ k)) s3.M) i = rd s3.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hPin0 : Pin 0 ⟨entryK rC4 rN4 (toWord (2 ^ k)) s3.M, s3.o⟩ := by
      refine ⟨inv_entryK hMs3 (by decide), by simp [size_entryK, zs3, zs2, zs1, i2], ?_, ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
      · rw [hInE _ (by decide) (by decide), l3, Nat.add_zero]
      · rw [hInE _ (by decide) (by decide), h3, Nat.add_zero]
      · rw [hInE _ (by decide) (by decide), q3]
      · rw [rdK_eq (hInE _ (by decide) (by decide)), al3]
      · simp only [regs] at hx
        rw [hInE _ (by simp only [rC4]; omega) (by simp only [cTmp]; omega), hH3 x (by simp only [regs]; omega),
          i7 x (by simp only [regs]; omega) hx2]
      · rw [Nat.add_zero, rdK_eq (hInE _ (by simp only [rC4]; omega) (by simp only [cTmp]; omega)),
          rdK_eq (hH3 _ (by simp only [regs]; omega)), i8 i hi]
    have hInStep : ∀ j st, j < 2 ^ k → Pin j st → Pin (j + 1) (decS rC4 (semXIR I pairStepBody st)) := by
      rintro j st hj ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩
      have hqj : m * 2 ^ k + j < 2 ^ (ℓ - 1) := by rw [Nat.add_mul, one_mul] at hmq; omega
      have hlo_eq : A + loP l (m * 2 ^ k) + j = A + loP l (m * 2 ^ k + j) := by rw [loP_block hkl hj]; ring
      have hhi_eq : A + hiP l (m * 2 ^ k) + j = A + hiP l (m * 2 ^ k + j) := by rw [hiP_block hkl hj]; ring
      have hhij := hiP_lt hl hqj
      have hlhj := loP_lt_hiP l (m * 2 ^ k + j)
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pairStepBody_sem I st j1
        (a := A + loP l (m * 2 ^ k + j)) (b := A + hiP l (m * 2 ^ k + j))
        (by simp only [regs]; omega) (by omega) (by omega) (by omega) (hlo_eq ▸ j3) (hhi_eq ▸ j4)
      have hlo' := j8 _ (by omega : loP l (m * 2 ^ k + j) < 2 ^ ℓ)
      have hhi' := j8 _ hhij
      rw [pairOf_loP, if_neg (lt_irrefl _)] at hlo'
      rw [pairOf_hiP, if_neg (lt_irrefl _)] at hhi'
      have hd : ∀ x, x ≠ rC4 → rd (decS rC4 (semXIR I pairStepBody st)).M x = rd (semXIR I pairStepBody st).M x :=
        fun x hx ↦ rd_decS (Ne.symm hx) _
      have hQnw : rd (semXIR I pairStepBody st).M rQ = toWord (m * 2 ^ k) := by
        rw [frame I _ st wf_pairStepBody j1 _ (by decide) (pairStepBody_nw (by simp)), j5]
      refine ⟨inv_decS (inv_sem I wf_pairStepBody j1) (by decide), by rw [size_decS, size_sem, j2], ?_, ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hd _ (by decide), e4, ← hlo_eq]; rfl
      · rw [hd _ (by decide), e5, ← hhi_eq]; rfl
      · rw [hd _ (by decide), hQnw]
      · rw [rdK_eq (hd _ (by decide)), e6, j6]
      · simp only [regs] at hx
        rw [hd _ (by simp only [rC4]; omega), e3 x (by simp only [regs]; omega) (by omega) (by omega),
          j7 x (by simp only [regs]; omega) hx2]
      · rw [rdK_eq (hd _ (by simp only [rC4]; omega))]
        by_cases hpq : pairOf l i = m * 2 ^ k + j
        · rw [if_pos (by omega)]
          rcases pair_cases hpq with rfl | rfl
          · rw [e1, hlo', hhi', j6, ← baseP_block hkl hj, bflyLevel_lo]; rfl
          · rw [e2, hlo', hhi', bflyLevel_hi]
        · have hil : i ≠ loP l (m * 2 ^ k + j) := fun h ↦ hpq (by rw [h, pairOf_loP])
          have hih : i ≠ hiP l (m * 2 ^ k + j) := fun h ↦ hpq (by rw [h, pairOf_hiP])
          rw [rdK_eq (e3 _ (by simp only [regs]; omega) (by omega) (by omega)), j8 i hi]
          by_cases hlt : pairOf l i < m * 2 ^ k + j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    have hInEq : semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody) s3 =
        iterL (semXIR I pairStepBody) rC4 (2 ^ k) ⟨entryK rC4 rN4 (toWord (2 ^ k)) s3.M, s3.o⟩ := by
      rw [loopK_eq I pairStepBody s3 hMs3 (by decide) (by decide) (by decide) hN4v, toNat_toWord hK64]
    have hInFin : Pin (2 ^ k) (semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody) s3) := by
      rw [hInEq]
      have := iterL_ind (f := semXIR I pairStepBody) (c := rC4) (m := 2 ^ k) Pin hInStep (2 ^ k) 0 _ (by omega) hPin0
      rwa [Nat.zero_add] at this
    obtain ⟨f1, f2, -, -, f5, -, f7, f8⟩ := hInFin
    generalize semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody) s3 = s4 at f1 f2 f5 f7 f8 s1_eq
    -- Step 5: rQ += 2^k
    have wq : WF (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) := by
      simp +decide [WF, Prim.dst, uT1, rQ]
    have hMs5 := inv_sem I wq f1
    have zs5 := size_sem I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4
    have eQ : ∀ x, x ≠ uT1 → x ≠ rQ → rd (semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4).M x =
        rd s4.M x := fun x h1 h2 ↦ rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
    have hQ5 : rd (semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4).M rQ =
        toWord ((m + 1) * 2 ^ k) := by
      have := f1.1; simp only [regs] at this
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, uT1, rQ]; omega)) only [rd_set_self, rd_set_ne]
      rw [f5, add_toWord, Nat.add_mul, one_mul]
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (blockNBody ℓ k) s')).M x = rd (semXIR I (blockNBody ℓ k) s').M x :=
      fun x hx ↦ rd_decS (Ne.symm hx) _
    refine ⟨inv_decS (inv_sem I (wf_blockNBody ℓ k) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwB _ (.inr (.inl rfl)) s' i1).trans i4, (nwB _ (.inl rfl) s' i1).trans i5,
      (nwB _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hd _ (by decide), s1_eq, hQ5]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; omega), s1_eq, eQ _ (by simp only [uT1]; omega) (by simp only [rQ]; omega),
        f7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1]; omega)), s1_eq,
        rdK_eq (eQ _ (by simp only [uT1]; omega) (by simp only [rQ]; omega)), f8 i hi, Nat.add_mul, one_mul]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) s0.M, s0.o⟩ := by
    refine ⟨hME, by simp [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), q0]
    · rw [hE _ (by decide) (by decide), p0]
    · rw [hE _ (by decide) (by decide), a0]
    · rw [hE _ (by decide) (by decide), t0]
    · simp only [regs] at hx
      rw [hE _ (by simp only [rC1]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
    · rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; omega) (by simp only [cTmp]; omega)).trans (hH0 _ (by simp only [regs]; omega)))
  have hfin := iterL_ind (f := semXIR I (blockNBody ℓ k)) (c := rC1) (m := 2 ^ (ℓ - 1 - k)) P step (2 ^ (ℓ - 1 - k)) 0
    _ (by omega) hP0
  rw [Nat.zero_add] at hfin
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := hfin
  refine ⟨fun i hi ↦ ?_, f7, z⟩
  rw [f8 i hi, hMblk, if_pos (pairOf_lt hl hi)]

theorem flevelBlockNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A ta ℓ l k : ℕ}
    {Y : ℕ → BF64} (hℓ : ℓ ≤ N) (hkl : k ≤ l) (hl : l < ℓ) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hdisj : ta + N ≤ A ∨ A + 2 ^ ℓ ≤ ta)
    (hLv : rd s.M rLv = toWord l) (hA0 : rd s.M rA0 = toWord A) (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N l).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (flevelBlockNIR N ℓ k) s).M (A + i) = fwdLevel point N l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (flevelBlockNIR N ℓ k) s).M x = rd s.M x) ∧
    (semXIR I (flevelBlockNIR N ℓ k) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs hA hta
  have hkℓ : k ≤ ℓ - 1 := by omega
  have hMblk : 2 ^ (ℓ - 1 - k) * 2 ^ k = 2 ^ (ℓ - 1) := by rw [← pow_add, Nat.sub_add_cancel hkℓ]
  have hM64 : 2 ^ (ℓ - 1 - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hP1 : 2 ^ (ℓ - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPl : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s
    (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rQ =
        toWord (0 * 2 ^ k) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rP2 =
        toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rN1 =
        toWord (2 ^ (ℓ - 1 - k)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rA0 =
        toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s).M rTr =
        toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; omega)) only [rd_set_self, rd_set_ne]
    · simp only [Nat.zero_mul]; rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide),
        shl_toWord (by omega) (by rw [Nat.one_mul]; exact hPl), Nat.one_mul]
    · exact hA0
    · exact hTr
  rw [flevelBlockNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))]) s = s0
    at hM0 z0 hH0 r0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (fblockNBody ℓ k) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hM64]
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - 1 - k))) hM0 (by decide)
  let P : ℕ → St → Prop := fun m s' ↦ Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord (m * 2 ^ k) ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if pairOf l i < m * 2 ^ k then fwdLevel point N l Y i else Y i
  have nwB : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr) → ∀ s', Lvm.X.Inv s'.M →
      rd (decS rC1 (semXIR I (fblockNBody ℓ k) s')).M r = rd s'.M r := fun r hr s' hs' ↦ by
    rw [rd_decS (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact frame I _ s' (wf_fblockNBody ℓ k) hs' _ (by rcases hr with rfl | rfl | rfl <;> decide)
      (fblockNBody_nw ℓ k (by rcases hr with rfl | rfl | rfl <;> simp))
  have step : ∀ m s', m < 2 ^ (ℓ - 1 - k) → P m s' → P (m + 1) (decS rC1 (semXIR I (fblockNBody ℓ k) s')) := by
    rintro m s' hm ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    have hmq : (m + 1) * 2 ^ k ≤ 2 ^ (ℓ - 1) := by rw [← hMblk]; exact Nat.mul_le_mul_right _ hm
    have hq0lt : m * 2 ^ k < 2 ^ (ℓ - 1) := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.add_mul, one_mul] at hmq; omega
    have hhi0 := hiP_lt hl hq0lt
    have hlh0 := loP_lt_hiP l (m * 2 ^ k)
    have hbase_lt : baseP l (m * 2 ^ k) < 2 ^ ℓ := by
      have : baseP l (m * 2 ^ k) ≤ loP l (m * 2 ^ k) := by simp [loP]
      omega
    have hbase0 : baseP l (m * 2 ^ k) < 2 ^ 64 := by
      have : baseP l (m * 2 ^ k) ≤ loP l (m * 2 ^ k) := by simp [loP]
      omega
    have wp1 : WF (.blk pairPs) := by simp +decide [pairPs, WF, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH]
    obtain ⟨pa1, pa2, pa3⟩ := pairPs_sem I s' i1 (A := A) (by omega) hPl i3 i4 i5
    have hMs1 := inv_sem I wp1 i1
    have zs1 := size_sem I (.blk pairPs) s'
    have hHs1 := hframe I (.blk pairPs) s' (by simp +decide [pairPs, Lo, Prim.dst, regs, uT1, uX, uT2, rBs, rAL, rAH])
    have q1 : rd (semXIR I (.blk pairPs) s').M rQ = toWord (m * 2 ^ k) := by
      rw [frame I _ s' wp1 i1 _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH, rQ]), i3]
    have t1 : rd (semXIR I (.blk pairPs) s').M rTr = toWord ta := by
      rw [frame I _ s' wp1 i1 _ (by decide) (by simp +decide [pairPs, Writes, Prim.dst, uT1, uX, uT2, rBs, rAL, rAH, rTr]), i6]
    have hT1 : ∀ i < N, rdK (semXIR I (.blk pairPs) s').M (ta + i) = (wRow point N l).getD i 0 := fun i hi ↦ by
      rw [rdK_eq (hHs1 _ (by simp only [regs]; omega)), ← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; omega) (by omega))
    have s1_eq : semXIR I (fblockNBody ℓ k) s' =
        semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1])
          (semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody)
            (semXIR I (.blk [.const rN4 (toWord (2 ^ k))])
              (semXIR I (alphaNIR ℓ) (semXIR I (.blk pairPs) s')))) := by
      simp [fblockNBody, semXIR_seq]
    generalize semXIR I (.blk pairPs) s' = s1 at pa1 pa2 pa3 hMs1 zs1 hHs1 q1 t1 hT1 s1_eq
    have a2 := alphaNIR_sem I s1 hMs1 (by omega : ℓ ≤ 64) hbase0 (by simp only [regs]; omega) (by omega : ta + ℓ < 2 ^ 64) pa1 t1
      (fun i hi ↦ hT1 i (by omega))
    rw [sum_range_testBit_eq (T := fun i ↦ (wRow point N l).getD i 0) hℓ hbase_lt] at a2
    have hMs2 := inv_sem I (wf_alphaNIR ℓ) hMs1
    have zs2 := size_sem I (alphaNIR ℓ) s1
    have hHs2 := hframeK I (alphaNIR ℓ) s1 (loK_alphaNIR (N := ℓ))
    have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = rQ) → rd (semXIR I (alphaNIR ℓ) s1).M r = rd s1.M r := fun r hr ↦
      frame I _ s1 (wf_alphaNIR ℓ) hMs1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (by
        rcases hr with rfl | rfl | rfl <;>
        simp +decide [alphaNIR, alphaScanBit, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL, rAH, rQ, or_false])
    generalize semXIR I (alphaNIR ℓ) s1 = s2 at a2 hMs2 zs2 hHs2 nwA s1_eq
    have wn4 : WF (.blk [.const rN4 (toWord (2 ^ k))]) := by simp +decide [WF, Prim.dst, rN4]
    have hMs3 := inv_sem I wn4 hMs2
    have zs3 := size_sem I (.blk [.const rN4 (toWord (2 ^ k))]) s2
    have hHs3 := hframe I (.blk [.const rN4 (toWord (2 ^ k))]) s2 (by simp +decide [Lo, Prim.dst, regs, rN4])
    have eN4 : ∀ r, r ≠ rN4 → rd (semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2).M r = rd s2.M r := fun r hr ↦
      rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
    have hN4v : rd (semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2).M rN4 = toWord (2 ^ k) := by
      have := hMs2.1; simp only [regs] at this
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [rN4]; omega)
    generalize semXIR I (.blk [.const rN4 (toWord (2 ^ k))]) s2 = s3 at hMs3 zs3 hHs3 eN4 hN4v s1_eq
    have hH3 : ∀ x, regs ≤ x → rd s3.M x = rd s'.M x := fun x hx ↦
      (hHs3 x hx).trans ((hHs2 x hx).trans (hHs1 x hx))
    have l3 : rd s3.M rAL = toWord (A + loP l (m * 2 ^ k)) := (eN4 _ (by decide)).trans ((nwA _ (.inl rfl)).trans pa2)
    have h3 : rd s3.M rAH = toWord (A + hiP l (m * 2 ^ k)) := (eN4 _ (by decide)).trans ((nwA _ (.inr (.inl rfl))).trans pa3)
    have q3 : rd s3.M rQ = toWord (m * 2 ^ k) := (eN4 _ (by decide)).trans ((nwA _ (.inr (.inr rfl))).trans q1)
    have al3 : rdK s3.M fAl = ∑ i ∈ range N, if (baseP l (m * 2 ^ k)).testBit i then (wRow point N l).getD i 0 else 0 :=
      (rdK_eq (eN4 _ (by decide))).trans a2
    let Pin : ℕ → St → Prop := fun j st ↦ Lvm.X.Inv st.M ∧ st.M.size = s.M.size ∧
      rd st.M rAL = toWord (A + loP l (m * 2 ^ k) + j) ∧
      rd st.M rAH = toWord (A + hiP l (m * 2 ^ k) + j) ∧
      rd st.M rQ = toWord (m * 2 ^ k) ∧
      rdK st.M fAl = (∑ i ∈ range N, if (baseP l (m * 2 ^ k)).testBit i then (wRow point N l).getD i 0 else 0) ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd st.M x = rd s.M x) ∧
      ∀ i < 2 ^ ℓ, rdK st.M (A + i) = if pairOf l i < m * 2 ^ k + j then fwdLevel point N l Y i else Y i
    have hInE : ∀ i, i ≠ rC4 → i ≠ cTmp → rd (entryK rC4 rN4 (toWord (2 ^ k)) s3.M) i = rd s3.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hPin0 : Pin 0 ⟨entryK rC4 rN4 (toWord (2 ^ k)) s3.M, s3.o⟩ := by
      refine ⟨inv_entryK hMs3 (by decide), by simp [size_entryK, zs3, zs2, zs1, i2], ?_, ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
      · rw [hInE _ (by decide) (by decide), l3, Nat.add_zero]
      · rw [hInE _ (by decide) (by decide), h3, Nat.add_zero]
      · rw [hInE _ (by decide) (by decide), q3]
      · rw [rdK_eq (hInE _ (by decide) (by decide)), al3]
      · simp only [regs] at hx
        rw [hInE _ (by simp only [rC4]; omega) (by simp only [cTmp]; omega), hH3 x (by simp only [regs]; omega),
          i7 x (by simp only [regs]; omega) hx2]
      · rw [Nat.add_zero, rdK_eq (hInE _ (by simp only [rC4]; omega) (by simp only [cTmp]; omega)),
          rdK_eq (hH3 _ (by simp only [regs]; omega)), i8 i hi]
    have hInStep : ∀ j st, j < 2 ^ k → Pin j st → Pin (j + 1) (decS rC4 (semXIR I fpairStepBody st)) := by
      rintro j st hj ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩
      have hqj : m * 2 ^ k + j < 2 ^ (ℓ - 1) := by rw [Nat.add_mul, one_mul] at hmq; omega
      have hlo_eq : A + loP l (m * 2 ^ k) + j = A + loP l (m * 2 ^ k + j) := by rw [loP_block hkl hj]; ring
      have hhi_eq : A + hiP l (m * 2 ^ k) + j = A + hiP l (m * 2 ^ k + j) := by rw [hiP_block hkl hj]; ring
      have hhij := hiP_lt hl hqj
      have hlhj := loP_lt_hiP l (m * 2 ^ k + j)
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fpairStepBody_sem I st j1
        (a := A + loP l (m * 2 ^ k + j)) (b := A + hiP l (m * 2 ^ k + j))
        (by simp only [regs]; omega) (by omega) (by omega) (by omega) (hlo_eq ▸ j3) (hhi_eq ▸ j4)
      have hlo' := j8 _ (by omega : loP l (m * 2 ^ k + j) < 2 ^ ℓ)
      have hhi' := j8 _ hhij
      rw [pairOf_loP, if_neg (lt_irrefl _)] at hlo'
      rw [pairOf_hiP, if_neg (lt_irrefl _)] at hhi'
      have hd : ∀ x, x ≠ rC4 → rd (decS rC4 (semXIR I fpairStepBody st)).M x = rd (semXIR I fpairStepBody st).M x :=
        fun x hx ↦ rd_decS (Ne.symm hx) _
      have hQnw : rd (semXIR I fpairStepBody st).M rQ = toWord (m * 2 ^ k) := by
        rw [frame I _ st wf_fpairStepBody j1 _ (by decide) (fpairStepBody_nw (by simp)), j5]
      refine ⟨inv_decS (inv_sem I wf_fpairStepBody j1) (by decide), by rw [size_decS, size_sem, j2], ?_, ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hd _ (by decide), e4, ← hlo_eq]; rfl
      · rw [hd _ (by decide), e5, ← hhi_eq]; rfl
      · rw [hd _ (by decide), hQnw]
      · rw [rdK_eq (hd _ (by decide)), e6, j6]
      · simp only [regs] at hx
        rw [hd _ (by simp only [rC4]; omega), e3 x (by simp only [regs]; omega) (by omega) (by omega),
          j7 x (by simp only [regs]; omega) hx2]
      · rw [rdK_eq (hd _ (by simp only [rC4]; omega))]
        by_cases hpq : pairOf l i = m * 2 ^ k + j
        · rw [if_pos (by omega)]
          rcases pair_cases hpq with rfl | rfl
          · rw [e1, hlo', hhi', j6, ← baseP_block hkl hj, fwdLevel_lo]; rfl
          · rw [e2, hlo', hhi', j6, ← baseP_block hkl hj, fwdLevel_hi]; rfl
        · have hil : i ≠ loP l (m * 2 ^ k + j) := fun h ↦ hpq (by rw [h, pairOf_loP])
          have hih : i ≠ hiP l (m * 2 ^ k + j) := fun h ↦ hpq (by rw [h, pairOf_hiP])
          rw [rdK_eq (e3 _ (by simp only [regs]; omega) (by omega) (by omega)), j8 i hi]
          by_cases hlt : pairOf l i < m * 2 ^ k + j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    have hInEq : semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody) s3 =
        iterL (semXIR I fpairStepBody) rC4 (2 ^ k) ⟨entryK rC4 rN4 (toWord (2 ^ k)) s3.M, s3.o⟩ := by
      rw [loopK_eq I fpairStepBody s3 hMs3 (by decide) (by decide) (by decide) hN4v, toNat_toWord hK64]
    have hInFin : Pin (2 ^ k) (semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody) s3) := by
      rw [hInEq]
      have := iterL_ind (f := semXIR I fpairStepBody) (c := rC4) (m := 2 ^ k) Pin hInStep (2 ^ k) 0 _ (by omega) hPin0
      rwa [Nat.zero_add] at this
    obtain ⟨f1, f2, -, -, f5, -, f7, f8⟩ := hInFin
    generalize semXIR I (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody) s3 = s4 at f1 f2 f5 f7 f8 s1_eq
    have wq : WF (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) := by
      simp +decide [WF, Prim.dst, uT1, rQ]
    have hMs5 := inv_sem I wq f1
    have zs5 := size_sem I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4
    have eQ : ∀ x, x ≠ uT1 → x ≠ rQ → rd (semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4).M x =
        rd s4.M x := fun x h1 h2 ↦ rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
    have hQ5 : rd (semXIR I (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]) s4).M rQ =
        toWord ((m + 1) * 2 ^ k) := by
      have := f1.1; simp only [regs] at this
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, uT1, rQ]; omega)) only [rd_set_self, rd_set_ne]
      rw [f5, add_toWord, Nat.add_mul, one_mul]
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I (fblockNBody ℓ k) s')).M x = rd (semXIR I (fblockNBody ℓ k) s').M x :=
      fun x hx ↦ rd_decS (Ne.symm hx) _
    refine ⟨inv_decS (inv_sem I (wf_fblockNBody ℓ k) i1) (by decide), by rw [size_decS, size_sem, i2], ?_,
      (nwB _ (.inr (.inl rfl)) s' i1).trans i4, (nwB _ (.inl rfl) s' i1).trans i5,
      (nwB _ (.inr (.inr rfl)) s' i1).trans i6, fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hd _ (by decide), s1_eq, hQ5]
    · simp only [regs] at hx
      rw [hd _ (by simp only [rC1]; omega), s1_eq, eQ _ (by simp only [uT1]; omega) (by simp only [rQ]; omega),
        f7 x (by simp only [regs]; omega) hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1]; omega)), s1_eq,
        rdK_eq (eQ _ (by simp only [uT1]; omega) (by simp only [rQ]; omega)), f8 i hi, Nat.add_mul, one_mul]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) s0.M, s0.o⟩ := by
    refine ⟨hME, by simp [size_entryK, z0], ?_, ?_, ?_, ?_, fun x hx _ ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), q0]
    · rw [hE _ (by decide) (by decide), p0]
    · rw [hE _ (by decide) (by decide), a0]
    · rw [hE _ (by decide) (by decide), t0]
    · simp only [regs] at hx
      rw [hE _ (by simp only [rC1]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
    · rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; omega) (by simp only [cTmp]; omega)).trans (hH0 _ (by simp only [regs]; omega)))
  have hfin := iterL_ind (f := semXIR I (fblockNBody ℓ k)) (c := rC1) (m := 2 ^ (ℓ - 1 - k)) P step (2 ^ (ℓ - 1 - k)) 0
    _ (by omega) hP0
  rw [Nat.zero_add] at hfin
  obtain ⟨-, z, -, -, -, -, f7, f8⟩ := hfin
  refine ⟨fun i hi ↦ ?_, f7, z⟩
  rw [f8 i hi, hMblk, if_pos (pairOf_lt hl hi)]

/-! ### Range & tiered NTT semantics (`bfly2NIR`, `fwd2NIR`, `bfly16NIR`, `fwd16NIR`) -/

theorem bflyRange_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64)
    {A tb ℓ k start cnt : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hEnd : start + cnt ≤ ℓ) (hks : cnt = 0 ∨ k ≤ start)
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hLv : rd s.M rLv = toWord start) (hTr : rd s.M rTr = toWord (tb + N * start))
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = bflyRun point N 0 start Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (bflyRange N ℓ k cnt) s).M (A + i) = bflyRun point N 0 (start + cnt) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bflyRange N ℓ k cnt) s).M x = rd s.M x) ∧
    rd (semXIR I (bflyRange N ℓ k cnt) s).M rLv = toWord (start + cnt) ∧
    rd (semXIR I (bflyRange N ℓ k cnt) s).M rTr = toWord (tb + N * (start + cnt)) ∧
    rd (semXIR I (bflyRange N ℓ k cnt) s).M rA0 = toWord A ∧
    Lvm.X.Inv (semXIR I (bflyRange N ℓ k cnt) s).M ∧
    (semXIR I (bflyRange N ℓ k cnt) s).M.size = s.M.size := by
  unfold bflyRange
  by_cases hcnt : cnt = 0
  · subst hcnt
    simp only [↓reduceIte, Nat.add_zero]
    exact ⟨hY, fun _ _ _ ↦ rfl, hLv, hTr, hA0, hM, rfl⟩
  · rw [if_neg hcnt]
    have hks' : k ≤ start := hks.resolve_left hcnt
    have hcnt64 : cnt < 2 ^ 64 := by omega
    have hs := hM.1
    simp only [regs] at hs hA htb
    have w0 : WF (.blk [.const rN3 (toWord cnt)]) := by simp +decide [WF, Prim.dst, rN3]
    have hM0 := inv_sem I w0 hM
    have z0 := size_sem I (.blk [.const rN3 (toWord cnt)]) s
    have hH0 := hframe I (.blk [.const rN3 (toWord cnt)]) s (by simp +decide [Lo, Prim.dst, regs, rN3])
    have e0 : ∀ r, r ≠ rN3 → rd (semXIR I (.blk [.const rN3 (toWord cnt)]) s).M r = rd s.M r := fun r hr ↦
      rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
    have n0 : rd (semXIR I (.blk [.const rN3 (toWord cnt)]) s).M rN3 = toWord cnt := by
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [rN3]; omega)
    rw [semXIR_seq]
    generalize semXIR I (.blk [.const rN3 (toWord cnt)]) s = s0 at hM0 z0 hH0 e0 n0
    rw [loopK_eq I (lvlStepK N ℓ k) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hcnt64]
    have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord cnt) s0.M) i = rd s0.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hME := inv_entryK (c := rC3) (n := rN3) (K := toWord cnt) hM0 (by decide)
    have wlb : WF (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1]) := by
      simp +decide [WF, Prim.dst, rLv, uT1, rTr]
    let P : ℕ → St → Prop := fun j s' ↦ Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
      rd s'.M rLv = toWord (start + j) ∧ rd s'.M rTr = toWord (tb + N * (start + j)) ∧ rd s'.M rA0 = toWord A ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
      ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = bflyRun point N 0 (start + j) Y i
    have step : ∀ j s', j < cnt → P j s' → P (j + 1) (decS rC3 (semXIR I (lvlStepK N ℓ k) s')) := by
      rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
      have hjN : N * (start + j) + N ≤ N * N := by
        rw [show N * (start + j) + N = N * (start + j + 1) by ring]
        exact Nat.mul_le_mul_left N (by omega)
      have hT : ∀ i < N, rdK s'.M (tb + N * (start + j) + i) = (wRow point N (start + j)).getD i 0 := fun i hi ↦ by
        rw [← hW (start + j) (by omega) i hi]
        exact rdK_eq (i6 _ (by simp only [regs]; omega) (by omega))
      -- Split on whether k = 0 (levelNIR) or k > 0 (levelBlockNIR)
      have hLev : ∃ lev : XIR, lvlStepK N ℓ k =
            .seq lev (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1]) ∧
          WF lev ∧
          (∀ r, (r = rA0 ∨ r = rLv ∨ r = rTr) → ¬ Writes lev r) ∧
          (∀ i < 2 ^ ℓ, rdK (semXIR I lev s').M (A + i) = bflyLevel point N 0 (start + j) (bflyRun point N 0 (start + j) Y) i) ∧
          (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I lev s').M x = rd s'.M x) ∧
          (semXIR I lev s').M.size = s'.M.size := by
        by_cases hk0 : k = 0
        · refine ⟨levelNIR ℓ ℓ, by simp [lvlStepK, hk0], (wf_bflyNIR ℓ ℓ tb).2.2.2.2.1,
            fun r hr ↦ levelNIR_nw (by rcases hr with rfl | rfl | rfl <;> simp) ℓ, ?_⟩
          obtain ⟨r1, r2, r3⟩ := levelNIR_sem (N := ℓ) I s' i1 (by omega) (Y := bflyRun point N 0 (start + j) Y) le_rfl (by omega)
            (by simp only [regs]; omega) hA2 (by omega) (by simp only [regs]; omega) (by omega) (by omega) i3 i5 i4
            (fun i hi ↦ (hT i (by omega)).trans (wRow_getD_eq hℓ (by omega) hi).symm) i7
          exact ⟨fun i hi ↦ (r1 i hi).trans (bflyLevel_eq hℓ (by omega) hi _), r2, r3⟩
        · refine ⟨levelBlockNIR N ℓ k, by simp [lvlStepK, hk0], wf_levelBlockNIR N ℓ k,
            fun r hr ↦ levelBlockNIR_nw N ℓ k (by rcases hr with rfl | rfl | rfl <;> simp), ?_⟩
          exact levelBlockNIR_sem I s' i1 hN (Y := bflyRun point N 0 (start + j) Y) hℓ (by omega) (by omega)
            (by simp only [regs]; omega) hA2 (by omega) (by simp only [regs]; omega) (by omega) (by omega) i3 i5 i4 hT i7
      obtain ⟨lev, hStepEq, wlev, nwlev, e1, e2, e3⟩ := hLev
      have hM1 := inv_sem I wlev i1
      have nw : ∀ r, (r = rA0 ∨ r = rLv ∨ r = rTr) → rd (semXIR I lev s').M r = rd s'.M r := fun r hr ↦
        frame I _ s' wlev i1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (nwlev r hr)
      rw [hStepEq, semXIR_seq]
      generalize semXIR I lev s' = s1 at e1 e2 e3 hM1 nw
      have hs1' := hM1.1; simp only [regs] at hs1'
      have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N),
          .op .add rTr rTr uT1]) s1)).M x = rd (semXIR I (.blk [.op .add rLv rLv cOne,
          .const uT1 (toWord N), .op .add rTr rTr uT1]) s1).M x := fun x hx ↦ rd_decS (Ne.symm hx) _
      have hb : ∀ x, x ≠ rLv → x ≠ uT1 → x ≠ rTr → rd (semXIR I (.blk [.op .add rLv rLv cOne,
          .const uT1 (toWord N), .op .add rTr rTr uT1]) s1).M x = rd s1.M x := fun x h1 h2 h3 ↦
        rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩)
      refine ⟨inv_decS (inv_sem I wlb hM1) (by decide), by rw [size_decS, size_sem, e3, i2], ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hd _ (by decide)]
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, rLv, uT1, rTr]; omega)) only [rd_set_self, rd_set_ne]
        rw [nw _ (.inr (.inl rfl)), i3, show rd s1.M cOne = 1 from hM1.2 0 (by decide), add_one_toWord]; rfl
      · rw [hd _ (by decide)]
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, rLv, uT1, rTr]; omega)) only [rd_set_self, rd_set_ne]
        rw [nw _ (.inr (.inr rfl)), i4, add_toWord]
        congr 1; ring
      · rw [hd _ (by decide), hb _ (by decide) (by decide) (by decide), nw _ (.inl rfl), i5]
      · simp only [regs] at hx
        rw [hd _ (by simp only [rC3]; omega), hb _ (by simp only [rLv]; omega) (by simp only [uT1]; omega)
          (by simp only [rTr]; omega), e2 x (by simp only [regs]; omega) hx2, i6 x (by simp only [regs]; omega) hx2]
      · rw [rdK_eq ((hd _ (by simp only [rC3]; omega)).trans (hb _ (by simp only [rLv]; omega)
          (by simp only [uT1]; omega) (by simp only [rTr]; omega))), e1 i hi]
        rw [show start + (j + 1) = (start + j) + 1 by omega]; rfl
    have hP0 : P 0 ⟨entryK rC3 rN3 (toWord cnt) s0.M, s0.o⟩ := by
      refine ⟨hME, by simp [size_entryK, z0], ?_, ?_, ?_, fun x hx _ ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hLv, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hTr, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hA0]
      · simp only [regs] at hx
        rw [hE _ (by simp only [rC3]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
      · rw [Nat.add_zero, ← hY i hi]
        exact rdK_eq ((hE _ (by simp only [rC3]; omega) (by simp only [cTmp]; omega)).trans (hH0 _ (by simp only [regs]; omega)))
    have hfin := iterL_ind (f := semXIR I (lvlStepK N ℓ k)) (c := rC3) (m := cnt) P step cnt 0 _ (by omega) hP0
    rw [Nat.zero_add] at hfin
    exact ⟨hfin.2.2.2.2.2.2, hfin.2.2.2.2.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.1, hfin.2.1⟩

theorem fwdRange_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64)
    {A tb ℓ k j0 cnt : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hEnd : j0 + cnt ≤ ℓ) (hkl : cnt = 0 ∨ k ≤ ℓ - (j0 + cnt))
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hKf : rd s.M rKf = toWord (ℓ - j0)) (hTbf : rd s.M rTbf = toWord tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = fwdTopN N ℓ j0 Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fwdRange N ℓ k cnt) s).M (A + i) = fwdTopN N ℓ (j0 + cnt) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwdRange N ℓ k cnt) s).M x = rd s.M x) ∧
    rd (semXIR I (fwdRange N ℓ k cnt) s).M rKf = toWord (ℓ - (j0 + cnt)) ∧
    rd (semXIR I (fwdRange N ℓ k cnt) s).M rTbf = toWord tb ∧
    rd (semXIR I (fwdRange N ℓ k cnt) s).M rA0 = toWord A ∧
    Lvm.X.Inv (semXIR I (fwdRange N ℓ k cnt) s).M ∧
    (semXIR I (fwdRange N ℓ k cnt) s).M.size = s.M.size := by
  unfold fwdRange
  by_cases hcnt : cnt = 0
  · subst hcnt
    simp only [↓reduceIte, Nat.add_zero]
    exact ⟨hY, fun _ _ _ ↦ rfl, hKf, hTbf, hA0, hM, rfl⟩
  · rw [if_neg hcnt]
    have hkl' : k ≤ ℓ - (j0 + cnt) := hkl.resolve_left hcnt
    have hcnt64 : cnt < 2 ^ 64 := by omega
    have hℓ64 : ℓ < 2 ^ 64 := by omega
    have hs := hM.1
    simp only [regs] at hs hA htb
    have w0 : WF (.blk [.const rN3 (toWord cnt)]) := by simp +decide [WF, Prim.dst, rN3]
    have hM0 := inv_sem I w0 hM
    have z0 := size_sem I (.blk [.const rN3 (toWord cnt)]) s
    have hH0 := hframe I (.blk [.const rN3 (toWord cnt)]) s (by simp +decide [Lo, Prim.dst, regs, rN3])
    have e0 : ∀ r, r ≠ rN3 → rd (semXIR I (.blk [.const rN3 (toWord cnt)]) s).M r = rd s.M r := fun r hr ↦
      rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
    have n0 : rd (semXIR I (.blk [.const rN3 (toWord cnt)]) s).M rN3 = toWord cnt := by
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [rN3]; omega)
    rw [semXIR_seq]
    generalize semXIR I (.blk [.const rN3 (toWord cnt)]) s = s0 at hM0 z0 hH0 e0 n0
    rw [loopK_eq I (fStepK N ℓ k) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hcnt64]
    have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord cnt) s0.M) i = rd s0.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hME := inv_entryK (c := rC3) (n := rN3) (K := toWord cnt) hM0 (by decide)
    have wpre : WF (.blk (fPreN N)) := by simp +decide [fPreN, WF, Prim.dst, rLv, uT1, rTr]
    have wlb : WF (.blk [.op .sub rKf rKf cOne]) := by simp +decide [WF, Prim.dst, rKf]
    let P : ℕ → St → Prop := fun j s' ↦ Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
      rd s'.M rKf = toWord (ℓ - (j0 + j)) ∧ rd s'.M rTbf = toWord tb ∧ rd s'.M rA0 = toWord A ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
      ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = fwdTopN N ℓ (j0 + j) Y i
    have step : ∀ j s', j < cnt → P j s' → P (j + 1) (decS rC3 (semXIR I (fStepK N ℓ k) s')) := by
      rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
      obtain ⟨p1, p2, p3⟩ := fPreN_sem (hN := hN) I s' i1 (j := j0 + j) (by omega) hℓ64 (tb := tb) i3 i4
      have hM1 := inv_sem I wpre i1
      have hH1 := hframe I (.blk (fPreN N)) s' (by simp +decide [fPreN, Lo, Prim.dst, regs, rLv, uT1, rTr])
      have z1 := size_sem I (.blk (fPreN N)) s'
      have hjN : N * (ℓ - 1 - (j0 + j)) + N ≤ N * N := by
        rw [show N * (ℓ - 1 - (j0 + j)) + N = N * (ℓ - 1 - (j0 + j) + 1) by ring]
        exact Nat.mul_le_mul_left N (by omega)
      have hStep : ∃ lev : XIR, fStepK N ℓ k = .seq (.blk (fPreN N)) (.seq lev (.blk [.op .sub rKf rKf cOne])) ∧
          WF lev ∧ (∀ r, (r = rA0 ∨ r = rKf ∨ r = rTbf) → ¬ Writes lev r) ∧
          let s1 := semXIR I (.blk (fPreN N)) s'
          (∀ i < 2 ^ ℓ, rdK (semXIR I lev s1).M (A + i) = fwdLevel point N (ℓ - 1 - (j0 + j)) (fwdTopN N ℓ (j0 + j) Y) i) ∧
          (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I lev s1).M x = rd s1.M x) ∧
          (semXIR I lev s1).M.size = s1.M.size := by
        set s1 := semXIR I (.blk (fPreN N)) s'
        have hT : ∀ i < N, rdK s1.M (tb + N * (ℓ - 1 - (j0 + j)) + i) = (wRow point N (ℓ - 1 - (j0 + j))).getD i 0 := fun i hi ↦ by
          rw [← hW (ℓ - 1 - (j0 + j)) (by omega) i hi]
          exact rdK_eq ((hH1 _ (by simp only [regs]; omega)).trans (i6 _ (by simp only [regs]; omega) (by omega)))
        have hY1 : ∀ i < 2 ^ ℓ, rdK s1.M (A + i) = fwdTopN N ℓ (j0 + j) Y i := fun i hi ↦ by
          rw [← i7 i hi]; exact rdK_eq (hH1 _ (by simp only [regs]; omega))
        have a1 : rd s1.M rA0 = toWord A := (p3 _ (by decide) (by decide) (by decide)).trans i5
        by_cases hk0 : k = 0
        · refine ⟨flevelNIR ℓ ℓ, by simp [fStepK, hk0], (wf_fwdNIR ℓ ℓ tb).2.2.2.2.2.1,
            fun r hr ↦ flevelNIR_nw (by rcases hr with rfl | rfl | rfl <;> simp) ℓ, ?_⟩
          obtain ⟨r1, r2, r3⟩ := flevelNIR_sem (N := ℓ) I s1 hM1 (by omega) (Y := fwdTopN N ℓ (j0 + j) Y) (l := ℓ - 1 - (j0 + j)) le_rfl (by omega)
            (by simp only [regs]; omega) hA2 (by omega) (by simp only [regs]; omega) (by omega) (by omega) p1 a1 p2
            (fun i hi ↦ (hT i (by omega)).trans (wRow_getD_eq hℓ (by omega) hi).symm) hY1
          exact ⟨fun i hi ↦ (r1 i hi).trans (fwdLevel_eq hℓ (by omega) hi _), r2, r3⟩
        · refine ⟨flevelBlockNIR N ℓ k, by simp [fStepK, hk0], wf_flevelBlockNIR N ℓ k,
            fun r hr ↦ flevelBlockNIR_nw N ℓ k (by rcases hr with rfl | rfl | rfl <;> simp), ?_⟩
          exact flevelBlockNIR_sem (hN := hN) I s1 hM1 (Y := fwdTopN N ℓ (j0 + j) Y) (l := ℓ - 1 - (j0 + j)) hℓ
            (by omega) (by omega) (by simp only [regs]; omega) hA2 (by omega) (by simp only [regs]; omega)
            (by omega) (by omega) p1 a1 p2 hT hY1
      obtain ⟨lev, hStepEq, wlev, nwlev, e1, e2, e3⟩ := hStep
      rw [hStepEq, semXIR_seq, semXIR_seq]
      generalize semXIR I (.blk (fPreN N)) s' = s1 at p1 p2 p3 hM1 hH1 z1 e1 e2 e3
      have hM2 := inv_sem I wlev hM1
      have nw : ∀ r, (r = rA0 ∨ r = rKf ∨ r = rTbf) → rd (semXIR I lev s1).M r = rd s1.M r := fun r hr ↦
        frame I _ s1 wlev hM1 _ (by rcases hr with rfl | rfl | rfl <;> decide) (nwlev r hr)
      generalize semXIR I lev s1 = s2 at e1 e2 e3 hM2 nw
      have hs2 := hM2.1; simp only [regs] at hs2
      have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (.blk [.op .sub rKf rKf cOne]) s2)).M x =
          rd (semXIR I (.blk [.op .sub rKf rKf cOne]) s2).M x := fun x hx ↦ rd_decS (Ne.symm hx) _
      have hb : ∀ x, x ≠ rKf → rd (semXIR I (.blk [.op .sub rKf rKf cOne]) s2).M x = rd s2.M x := fun x h1 ↦
        rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact Ne.symm h1)
      refine ⟨inv_decS (inv_sem I wlb hM2) (by decide), by rw [size_decS, size_sem, e3, z1, i2], ?_, ?_, ?_,
        fun x hx hx2 ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hd _ (by decide)]
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, rKf]; omega)) only [rd_set_self]
        rw [nw _ (.inr (.inl rfl)), p3 _ (by decide) (by decide) (by decide), i3,
          show rd s2.M cOne = toWord 1 from hM2.2 0 (by decide), sub_toWord (by omega) (by omega),
          show ℓ - (j0 + j) - 1 = ℓ - (j0 + (j + 1)) by omega]
      · rw [hd _ (by decide), hb _ (by decide), nw _ (.inr (.inr rfl)), p3 _ (by decide) (by decide) (by decide), i4]
      · rw [hd _ (by decide), hb _ (by decide), nw _ (.inl rfl), p3 _ (by decide) (by decide) (by decide), i5]
      · simp only [regs] at hx
        rw [hd _ (by simp only [rC3]; omega), hb _ (by simp only [rKf]; omega),
          e2 x (by simp only [regs]; omega) hx2, hH1 x (by simp only [regs]; omega), i6 x (by simp only [regs]; omega) hx2]
      · rw [rdK_eq ((hd _ (by simp only [rC3]; omega)).trans (hb _ (by simp only [rKf]; omega))), e1 i hi,
          show j0 + (j + 1) = (j0 + j) + 1 by omega]; rfl
    have hP0 : P 0 ⟨entryK rC3 rN3 (toWord cnt) s0.M, s0.o⟩ := by
      refine ⟨hME, by simp [size_entryK, z0], ?_, ?_, ?_, fun x hx _ ↦ ?_, fun i hi ↦ ?_⟩ <;> dsimp only
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hKf, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hTbf]
      · rw [hE _ (by decide) (by decide), e0 _ (by decide), hA0]
      · simp only [regs] at hx
        rw [hE _ (by simp only [rC3]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
      · rw [Nat.add_zero, ← hY i hi]
        exact rdK_eq ((hE _ (by simp only [rC3]; omega) (by simp only [cTmp]; omega)).trans (hH0 _ (by simp only [regs]; omega)))
    have hfin := iterL_ind (f := semXIR I (fStepK N ℓ k)) (c := rC3) (m := cnt) P step cnt 0 _ (by omega) hP0
    rw [Nat.zero_add] at hfin
    exact ⟨hfin.2.2.2.2.2.2, hfin.2.2.2.2.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.1, hfin.2.1⟩

/-- **5-Tier `(1, 2, 4, 16, 256)` inverse NTT** matches `bflyRun point N 0 ℓ Y` identically. -/
theorem bfly2NIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (bfly2NIR N ℓ tb) s).M (A + i) = bflyRun point N 0 ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bfly2NIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (bfly2NIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  set c0 := min 1 ℓ
  set c1 := min 2 ℓ - c0
  set c2 := min 4 ℓ - (c0 + c1)
  set c3 := min 8 ℓ - (c0 + c1 + c2)
  set c4 := ℓ - (c0 + c1 + c2 + c3)
  have w0 : WF (.blk [.const rLv 0, .const rTr (toWord tb)]) := by simp +decide [WF, Prim.dst, rLv, rTr]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rLv 0, .const rTr (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rLv 0, .const rTr (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rLv, rTr])
  have r0 : rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rLv = toWord 0 ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rTr = toWord (tb + N * 0) ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLv, rTr]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · simp
    · exact hA0
  rw [bfly2NIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  generalize semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, l1, t1, a1, m1, z1⟩ := bflyRange_sem I s0 hM0 hN (Y := Y) (start := 0) (cnt := c0) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2 (by omega)
    (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1 l1 t1
  have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyRange N ℓ 0 c0) s0).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f1 _ (by simp only [regs]; omega) (by omega)), rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi]
  generalize semXIR I (bflyRange N ℓ 0 c0) s0 = s1 at y1 f1 l1 t1 a1 m1 z1 hW1
  obtain ⟨y2, f2, l2, t2, a2, m2, z2⟩ := bflyRange_sem I s1 m1 hN (Y := Y) (start := c0) (cnt := c1) (k := 1)
    hℓ (by omega) (by by_cases h : c1 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj l1 t1 a1 hW1 y1
  have hW2 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyRange N ℓ 1 c1) s1).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f2 _ (by simp only [regs]; omega) (by omega)), hW1 v hv i hi]
  generalize semXIR I (bflyRange N ℓ 1 c1) s1 = s2 at y2 f2 l2 t2 a2 m2 z2 hW2
  obtain ⟨y3, f3, l3, t3, a3, m3, z3⟩ := bflyRange_sem I s2 m2 hN (Y := Y) (start := c0 + c1) (cnt := c2) (k := 2)
    hℓ (by omega) (by by_cases h : c2 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj l2 t2 a2 hW2 y2
  have hW3 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyRange N ℓ 2 c2) s2).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f3 _ (by simp only [regs]; omega) (by omega)), hW2 v hv i hi]
  generalize semXIR I (bflyRange N ℓ 2 c2) s2 = s3 at y3 f3 l3 t3 a3 m3 z3 hW3
  obtain ⟨y4, f4, l4, t4, a4, m4, z4⟩ := bflyRange_sem I s3 m3 hN (Y := Y) (start := c0 + c1 + c2) (cnt := c3) (k := 4)
    hℓ (by omega) (by by_cases h : c3 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj l3 t3 a3 hW3 y3
  have hW4 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyRange N ℓ 4 c3) s3).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f4 _ (by simp only [regs]; omega) (by omega)), hW3 v hv i hi]
  generalize semXIR I (bflyRange N ℓ 4 c3) s3 = s4 at y4 f4 l4 t4 a4 m4 z4 hW4
  obtain ⟨y5, f5, -, -, -, m5, -⟩ := bflyRange_sem I s4 m4 hN (Y := Y) (start := c0 + c1 + c2 + c3) (cnt := c4) (k := 8)
    hℓ (by omega) (by by_cases h : c4 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj l4 t4 a4 hW4 y4
  rw [show c0 + c1 + c2 + c3 + c4 = ℓ by omega] at y5
  exact ⟨y5, fun x hx hx2 ↦ (f5 x hx hx2).trans ((f4 x hx hx2).trans ((f3 x hx hx2).trans ((f2 x hx hx2).trans ((f1 x hx hx2).trans (hH0 x hx))))), m5⟩

/-- **5-Tier `(1, 2, 4, 16, 256)` forward NTT** matches `fwdRun point N ℓ Y` identically. -/
theorem fwd2NIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fwd2NIR N ℓ tb) s).M (A + i) = fwdRun point N ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwd2NIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (fwd2NIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  set c0 := min 1 ℓ
  set c1 := min 2 ℓ - c0
  set c2 := min 4 ℓ - (c0 + c1)
  set c3 := min 8 ℓ - (c0 + c1 + c2)
  set c4 := ℓ - (c0 + c1 + c2 + c3)
  have w0 : WF (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) := by simp +decide [WF, Prim.dst, rKf, rTbf]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rKf, rTbf])
  have r0 : rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rKf = toWord (ℓ - 0) ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rTbf = toWord tb ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKf, rTbf]; omega)) only [rd_set_self, rd_set_ne]
    · simp
    · exact hA0
  rw [fwd2NIR, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  generalize semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, k1, t1, a1, m1, z1⟩ := fwdRange_sem I s0 hM0 hN (Y := Y) (j0 := 0) (cnt := c4) (k := 8)
    hℓ (by omega) (by by_cases h : c4 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1 k1
  have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdRange N ℓ 8 c4) s0).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f1 _ (by simp only [regs]; omega) (by omega)), rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi]
  generalize semXIR I (fwdRange N ℓ 8 c4) s0 = s1 at y1 f1 k1 t1 a1 m1 z1 hW1
  obtain ⟨y2, f2, k2, t2, a2, m2, z2⟩ := fwdRange_sem I s1 m1 hN (Y := Y) (j0 := c4) (cnt := c3) (k := 4)
    hℓ (by omega) (by by_cases h : c3 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj k1 t1 a1 hW1 y1
  have hW2 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdRange N ℓ 4 c3) s1).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f2 _ (by simp only [regs]; omega) (by omega)), hW1 v hv i hi]
  generalize semXIR I (fwdRange N ℓ 4 c3) s1 = s2 at y2 f2 k2 t2 a2 m2 z2 hW2
  obtain ⟨y3, f3, k3, t3, a3, m3, z3⟩ := fwdRange_sem I s2 m2 hN (Y := Y) (j0 := c4 + c3) (cnt := c2) (k := 2)
    hℓ (by omega) (by by_cases h : c2 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj k2 t2 a2 hW2 y2
  have hW3 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdRange N ℓ 2 c2) s2).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f3 _ (by simp only [regs]; omega) (by omega)), hW2 v hv i hi]
  generalize semXIR I (fwdRange N ℓ 2 c2) s2 = s3 at y3 f3 k3 t3 a3 m3 z3 hW3
  obtain ⟨y4, f4, k4, t4, a4, m4, z4⟩ := fwdRange_sem I s3 m3 hN (Y := Y) (j0 := c4 + c3 + c2) (cnt := c1) (k := 1)
    hℓ (by omega) (by by_cases h : c1 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj k3 t3 a3 hW3 y3
  have hW4 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdRange N ℓ 1 c1) s3).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f4 _ (by simp only [regs]; omega) (by omega)), hW3 v hv i hi]
  generalize semXIR I (fwdRange N ℓ 1 c1) s3 = s4 at y4 f4 k4 t4 a4 m4 z4 hW4
  obtain ⟨y5, f5, -, -, -, m5, -⟩ := fwdRange_sem I s4 m4 hN (Y := Y) (j0 := c4 + c3 + c2 + c1) (cnt := c0) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj k4 t4 a4 hW4 y4
  rw [show c4 + c3 + c2 + c1 + c0 = ℓ by omega] at y5
  refine ⟨fun i hi ↦ ?_, fun x hx hx2 ↦ (f5 x hx hx2).trans ((f4 x hx hx2).trans ((f3 x hx hx2).trans ((f2 x hx hx2).trans ((f1 x hx hx2).trans (hH0 x hx))))), m5⟩
  rw [y5 i hi, fwdRun_topN N ℓ Y ℓ le_rfl, Nat.sub_self]; rfl

/-- **1-Tier `Block-16` inverse NTT** matches `bflyRun point N 0 ℓ Y` identically. -/
theorem bfly16NIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (bfly16NIR N ℓ tb) s).M (A + i) = bflyRun point N 0 ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bfly16NIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (bfly16NIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  set c0 := min 4 ℓ; set c1 := ℓ - c0
  have w0 : WF (.blk [.const rLv 0, .const rTr (toWord tb)]) := by simp +decide [WF, Prim.dst, rLv, rTr]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rLv 0, .const rTr (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rLv 0, .const rTr (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rLv, rTr])
  have r0 : rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rLv = toWord 0 ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rTr = toWord (tb + N * 0) ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLv, rTr]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · simp
    · exact hA0
  rw [bfly16NIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, l1, t1, a1, m1, z1⟩ := bflyRange_sem I s0 hM0 hN (Y := Y) (start := 0) (cnt := c0) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2 (by omega)
    (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1 l1 t1
  have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyRange N ℓ 0 c0) s0).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f1 _ (by simp only [regs]; omega) (by omega)), rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi]
  generalize semXIR I (bflyRange N ℓ 0 c0) s0 = s1 at y1 f1 l1 t1 a1 m1 z1 hW1
  obtain ⟨y2, f2, -, -, -, m2, -⟩ := bflyRange_sem I s1 m1 hN (Y := Y) (start := c0) (cnt := c1) (k := 4)
    hℓ (by omega) (by by_cases h : c1 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj l1 t1 a1 hW1 y1
  rw [show c0 + c1 = ℓ by omega] at y2
  exact ⟨y2, fun x hx hx2 ↦ (f2 x hx hx2).trans ((f1 x hx hx2).trans (hH0 x hx)), m2⟩

/-- **1-Tier `Block-16` forward NTT** matches `fwdRun point N ℓ Y` identically. -/
theorem fwd16NIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fwd16NIR N ℓ tb) s).M (A + i) = fwdRun point N ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwd16NIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (fwd16NIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  set c0 := min 4 ℓ; set c1 := ℓ - c0
  have w0 : WF (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) := by simp +decide [WF, Prim.dst, rKf, rTbf]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rKf, rTbf])
  have r0 : rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rKf = toWord (ℓ - 0) ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rTbf = toWord tb ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKf, rTbf]; omega)) only [rd_set_self, rd_set_ne]
    · simp
    · exact hA0
  rw [fwd16NIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, k1, t1, a1, m1, z1⟩ := fwdRange_sem I s0 hM0 hN (Y := Y) (j0 := 0) (cnt := c1) (k := 4)
    hℓ (by omega) (by by_cases h : c1 = 0; exact .inl h; exact .inr (by omega)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1 k1
  have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdRange N ℓ 4 c1) s0).M (tb + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi ↦ by
      have hvn : N * v + i < N * N := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
      rw [rdK_eq (f1 _ (by simp only [regs]; omega) (by omega)), rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi]
  generalize semXIR I (fwdRange N ℓ 4 c1) s0 = s1 at y1 f1 k1 t1 a1 m1 z1 hW1
  obtain ⟨y2, f2, -, -, -, m2, -⟩ := fwdRange_sem I s1 m1 hN (Y := Y) (j0 := c1) (cnt := c0) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2
    (by omega) (by simp only [regs]; omega) htb2 hdisj k1 t1 a1 hW1 y1
  rw [show c1 + c0 = ℓ by omega] at y2
  refine ⟨fun i hi ↦ ?_, fun x hx hx2 ↦ (f2 x hx hx2).trans ((f1 x hx hx2).trans (hH0 x hx)), m2⟩
  rw [y2 i hi, fwdRun_topN N ℓ Y ℓ le_rfl, Nat.sub_self]; rfl

/-- **Tight unblocked inverse NTT** matches `bflyRun point N 0 ℓ Y` identically. -/
theorem bflyTightNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (bflyTightNIR N ℓ tb) s).M (A + i) = bflyRun point N 0 ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bflyTightNIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (bflyTightNIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  have w0 : WF (.blk [.const rLv 0, .const rTr (toWord tb)]) := by simp +decide [WF, Prim.dst, rLv, rTr]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rLv 0, .const rTr (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rLv 0, .const rTr (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rLv, rTr])
  have r0 : rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rLv = toWord 0 ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rTr = toWord (tb + N * 0) ∧
      rd (semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLv, rTr]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · simp
    · exact hA0
  rw [bflyTightNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rLv 0, .const rTr (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, -, -, -, m1, -⟩ := bflyRange_sem I s0 hM0 hN (Y := Y) (start := 0) (cnt := ℓ) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2 (by omega)
    (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1
  exact ⟨y1, fun x hx hx2 ↦ (f1 x hx hx2).trans (hH0 x hx), m1⟩

/-- **Tight unblocked forward NTT** matches `fwdRun point N ℓ Y` identically. -/
theorem fwdTightNIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) (hN : N ≤ 64) {A tb ℓ : ℕ} {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64) (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb)
    (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fwdTightNIR N ℓ tb) s).M (A + i) = fwdRun point N ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwdTightNIR N ℓ tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (fwdTightNIR N ℓ tb) s).M := by
  have hs := hM.1; simp only [regs] at hs hA htb
  have w0 : WF (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) := by simp +decide [WF, Prim.dst, rKf, rTbf]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s
  have hH0 := hframe I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s (by simp +decide [Lo, Prim.dst, regs, rKf, rTbf])
  have r0 : rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rKf = toWord (ℓ - 0) ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rTbf = toWord tb ∧
      rd (semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s).M rA0 = toWord A := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKf, rTbf]; omega)) only [rd_set_self, rd_set_ne]
    · simp
    · exact hA0
  rw [fwdTightNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) s = s0 at hM0 z0 hH0 r0
  obtain ⟨y1, f1, -, -, -, m1, -⟩ := fwdRange_sem I s0 hM0 hN (Y := Y) (j0 := 0) (cnt := ℓ) (k := 0)
    hℓ (by omega) (.inr (Nat.zero_le _)) (by simp only [regs]; omega) hA2 (by omega)
    (by simp only [regs]; omega) htb2 hdisj r0.1 r0.2.1 r0.2.2
    (fun v hv i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hW v hv i hi])
    (fun i hi ↦ by rw [rdK_eq (hH0 _ (by simp only [regs]; omega)), hY i hi]; rfl)
  rw [Nat.zero_add] at y1
  refine ⟨fun i hi ↦ ?_, fun x hx hx2 ↦ (f1 x hx hx2).trans (hH0 x hx), m1⟩
  rw [y1 i hi, fwdRun_topN N ℓ Y ℓ le_rfl, Nat.sub_self]; rfl

end Lvm6.Subfield32.NTT
