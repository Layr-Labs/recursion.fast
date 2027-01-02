import LvmMPXNtt4
import Lvm6FDCost
import PackedBundle0131
import Lvm6FDSemLam
import PackedBundle0231
import PackedBundle0172Part1
import CompactBCert
import CombinedEnd
import Subfield32TwinVTwBFast
import Lvm6Inner4Node
import PackedBundle0205
import PackedBundle0181Part1
import Lvm6XBExp
import PackedBundle0245Part1
import Lvm6VPhiRK
import PackedBundle0240Part1
import PackedBundle0237Part1
section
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
def rC4 : ℕ := 178
def rN4 : ℕ := 179
def pairStepBody : XIR :=
  .seq arithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))
def fpairStepBody : XIR :=
  .seq farithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))
def blockNBody (N k : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq (.blk [.const rN4 (toWord (2 ^ k))])
    (.seq (.loopK rC4 rN4 (toWord (2 ^ k)) pairStepBody)
      (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]))))
def fblockNBody (N k : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq (.blk [.const rN4 (toWord (2 ^ k))])
    (.seq (.loopK rC4 rN4 (toWord (2 ^ k)) fpairStepBody)
      (.blk [.const uT1 (toWord (2 ^ k)), .op .add rQ rQ uT1]))))
def levelBlockNIR (_N ℓ k : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) (blockNBody ℓ k))
def flevelBlockNIR (_N ℓ k : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1 - k)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1 - k))) (fblockNBody ℓ k))
def lvlStepK (N ℓ k : ℕ) : XIR :=
  if k = 0 then .seq (levelNIR ℓ ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])
  else .seq (levelBlockNIR N ℓ k) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])
def fStepK (N ℓ k : ℕ) : XIR :=
  if k = 0 then .seq (.blk (fPreN N)) (.seq (flevelNIR ℓ ℓ) (.blk [.op .sub rKf rKf cOne]))
  else .seq (.blk (fPreN N)) (.seq (flevelBlockNIR N ℓ k) (.blk [.op .sub rKf rKf cOne]))
def bflyRange (N ℓ k cnt : ℕ) : XIR :=
  if cnt = 0 then .blk []
  else .seq (.blk [.const rN3 (toWord cnt)]) (.loopK rC3 rN3 (toWord cnt) (lvlStepK N ℓ k))
def fwdRange (N ℓ k cnt : ℕ) : XIR :=
  if cnt = 0 then .blk []
  else .seq (.blk [.const rN3 (toWord cnt)]) (.loopK rC3 rN3 (toWord cnt) (fStepK N ℓ k))
def bfly2NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 1 ℓ
  let c1 := min 2 ℓ - c0
  let c2 := min 4 ℓ - (c0 + c1)
  let c3 := min 8 ℓ - (c0 + c1 + c2)
  let c4 := ℓ - (c0 + c1 + c2 + c3)
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)])
    (.seq (bflyRange N ℓ 0 c0) (.seq (bflyRange N ℓ 1 c1) (.seq (bflyRange N ℓ 2 c2)
      (.seq (bflyRange N ℓ 4 c3) (bflyRange N ℓ 8 c4)))))
def fwd2NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 1 ℓ
  let c1 := min 2 ℓ - c0
  let c2 := min 4 ℓ - (c0 + c1)
  let c3 := min 8 ℓ - (c0 + c1 + c2)
  let c4 := ℓ - (c0 + c1 + c2 + c3)
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)])
    (.seq (fwdRange N ℓ 8 c4) (.seq (fwdRange N ℓ 4 c3) (.seq (fwdRange N ℓ 2 c2)
      (.seq (fwdRange N ℓ 1 c1) (fwdRange N ℓ 0 c0)))))
def bfly16NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 4 ℓ
  let c1 := ℓ - c0
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)])
    (.seq (bflyRange N ℓ 0 c0) (bflyRange N ℓ 4 c1))
def fwd16NIR (N ℓ tb : ℕ) : XIR :=
  let c0 := min 4 ℓ
  let c1 := ℓ - c0
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)])
    (.seq (fwdRange N ℓ 4 c1) (fwdRange N ℓ 0 c0))
def bflyTightNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb)]) (bflyRange N ℓ 0 ℓ)
def fwdTightNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb)]) (fwdRange N ℓ 0 ℓ)
end Lvm6.Subfield32.NTT
end
section
section BroadPackedBundle0144
section ScopeSubfield32FDIR
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
def leafBody : XIR :=
  .seq (copyPoint zU zI) (.seq (.store zA zU) (.seq (.blk [.op .xor zT zU cOne, .op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne]))))
def leavesIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)
def zC3 : ℕ := 188
def zN3 : ℕ := 189
def parentBfly (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.bfly16NIR N (h + 1) tb else NTT.bflyTightNIR N (h + 1) tb
def parentFwd (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.fwd16NIR N (h + 2) tb else NTT.fwdTightNIR N (h + 2) tb
def parentExtStep (N ℓ B h : ℕ) : XIR :=
  .seq (parentBfly N h (tbA B)) (.seq (parentFwd N h (tbA B)) (.blk [.const rA0 (toWord (wA B ℓ))]))
def parentBodyS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ)), .const zN3 (toWord 2)])
    (.seq (.loopK zC3 zN3 (toWord 2) (parentExtStep N ℓ B h))
    (.seq (.blk [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))
def tLevelIRS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBodyS N ℓ B h))
def treeIRS (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIRS N ℓ B h) (tLevelIRS N ℓ B h)
def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (NTT.wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIRS N ℓ B ℓ) (invsIR ℓ B))))
def synBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)), .op .add zA zD zI,
    .const zD (toWord (tA B ℓ)), .op .add zB zD zI, .const zD (toWord (gA B ℓ)), .op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq mulPoint
        (.blk [.op .xor zS1 zS1 zU, .op .add zC zC cOne]))))))))
def synIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zS0 0, .const zS1 0, .const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))
def corrIR (ℓ B : ℕ) : XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq mulIndex
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)), .op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])
def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B)) (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (NTT.bfly2NIR N (ℓ + 1) (tbA B)))))))))
end Lvm6.Subfield32.FD
end ScopeSubfield32FDIR
end BroadPackedBundle0144
section BroadSubfield32FDLam
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
end Lvm6.Subfield32.FD
end BroadSubfield32FDLam
section BroadSubfield32FDLane
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
end Lvm6.Subfield32.FD
end BroadSubfield32FDLane
end
section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
namespace Lvm6.Subfield32.Fold
open Lvm6.X (rdE2 HoldsW foldArith bitsToNat_cons')
open Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
attribute [local irreducible] entryK storeM
inductive SOp where
  | cst (d : ℕ) (w : Word)
  | op (o : XOp) (d a b : ℕ)
  | mul (d a b : ℕ)
  | ld (d a : ℕ)
  | point (d : ℕ)
namespace SOp
def ir : SOp → XIR
  | cst d w => .blk [.const d w]
  | op o d a b => .blk [.op o d a b]
  | mul d a b => .blk (mulKC d a b)
  | point d => basisCode d gates
  | ld d a => .load d a
end SOp
def sIR : List SOp → XIR
  | [] => .blk []
  | o :: os => .seq o.ir (sIR os)
  def fC : ℕ := 210
  def fNn : ℕ := 211
  def fK : ℕ := 212
  def fP : ℕ := 213
  def fQ : ℕ := 214
  def fX : ℕ := 216
  def fA0 : ℕ := 217
  def fA1 : ℕ := 218
  def fB0 : ℕ := 219
  def fB1 : ℕ := 220
  def fT : ℕ := 221
  def fa0 : ℕ := 222
  def fa1 : ℕ := 223
  def fb0 : ℕ := 224
  def fb1 : ℕ := 225
  def fc0 : ℕ := 226
  def fc1 : ℕ := 227
  def ft0 : ℕ := 228
  def ft1 : ℕ := 229
  def ft2 : ℕ := 230
  def ft3 : ℕ := 231
  def ft4 : ℕ := 232
  def fG : ℕ := 233
  def fV : ℕ := 234
  def fW : ℕ := 235
  def f4 : ℕ := 236
  def f2 : ℕ := 237
  def fQ1 : ℕ := 238
  def fC2 : ℕ := 239
  def fN2 : ℕ := 240
def foldPro (h m inB outB chA : ℕ) : List SOp :=
  [.cst fP (toWord inB), .cst fQ (toWord outB), .cst fK (toWord 0), .cst fG (toWord 2), .cst f4 (toWord 4),
    .cst f2 (toWord 2), .cst fNn (toWord (2 ^ m)), .cst fN2 (toWord (2 ^ h)), .cst fT (toWord chA),
    .ld fA0 fT, .op .add fT fT cOne, .ld fA1 fT, .op .add fT fT cOne,
    .ld fB0 fT, .op .add fT fT cOne, .ld fB1 fT]
def foldPosPre : List SOp :=
  [.op .or fX fK fK, .point fX, .mul fc0 fB0 fX, .op .xor fc0 fc0 fA0, .mul fc1 fB1 fX, .op .xor fc1 fc1 fA1]
def foldLanePre : List SOp :=
  [.ld fa0 fP, .op .add fT fP cOne, .ld fa1 fT, .op .add fT fT cOne, .ld fb0 fT, .op .add fT fT cOne, .ld fb1 fT,
    .mul ft0 fc0 fa0, .mul ft1 fc1 fa1, .mul ft2 fc0 fa1, .mul ft3 fc1 fa0, .mul ft4 fG ft1,
    .op .xor fV ft0 ft1, .op .xor fV fV fb0, .op .xor fW ft2 ft3, .op .xor fW fW ft4, .op .xor fW fW fb1,
    .op .add fQ1 fQ cOne]
def foldLanePost : List SOp := [.op .add fP fP f4, .op .add fQ fQ f2]
def foldLaneBody : XIR := .seq (sIR foldLanePre) (.seq (.store fQ fV) (.seq (.store fQ1 fW) (sIR foldLanePost)))
def foldPosPost : List SOp := [.op .add fK fK cOne]
def foldPosBody (m : ℕ) : XIR :=
  .seq (sIR foldPosPre) (.seq (.loopK fC fNn (toWord (2 ^ m)) foldLaneBody) (sIR foldPosPost))
def foldIR (h m inB outB chA : ℕ) : XIR :=
  .seq (sIR (foldPro h m inB outB chA)) (.loopK fC2 fN2 (toWord (2 ^ h)) (foldPosBody m))
end Lvm6.Subfield32.Fold
end
section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Frame
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.Subfield32.Machine
theorem basis_below {b r : Nat} (hr : r < b) (hb : 9 ≤ b) :
    ∀ gs, AllBelow b (basisCode r gs)
  | [] => by simp [basisCode, AllBelow]
  | g :: gs => by
    refine ⟨?_, basis_below hr hb gs⟩
    simp [AllBelow, shearCode, Prim.dst]; omega
theorem basis_free (r : Nat) : ∀ gs, hasOut (basisCode r gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOut, basis_free r gs]
theorem rowFirst_writes {r : Nat} (h : r ≠ fG) (h7 : r ≠ 7) (h8 : r ≠ 8) :
    ¬ Writes NTT.rowFirst r := by
  simp [NTT.rowFirst, Writes, Prim.dst, h.symm, basis_no_write fG r h h7 h8 gates]
theorem rowFirst_below : AllBelow 187 NTT.rowFirst :=
  ⟨by simp [AllBelow, Prim.dst, fG], basis_below (by decide) (by decide) gates⟩
theorem wf_wtabNIR (N tb : ℕ) : WF (NTT.wtabNIR N tb) := by
  have rf := rowFirst_writes (r := rC2) (by decide) (by decide) (by decide)
  change ¬ Writes NTT.rowFirst 159 at rf
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowNIR N⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [NTT.row0NIR, NTT.row0Body, rf, NTT.rowFirst_wf, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowNIR, rowNBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]
theorem allBelow_wtabNIR (N tb : ℕ) : AllBelow 187 (NTT.wtabNIR N tb) := by
  simp (disch := decide) only [NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, rowFirst_below, rowNIR, rowNBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rTr, rLv, rN3, rC3, uI, rTa, rN2, rC2, fG, fU, fW, fH,
    fAl, fN, uT1, rAH, cTmp]
  decide
theorem hasOut_wtabNIR' (N tb : ℕ) : hasOut (NTT.wtabNIR N tb) = false := by
  simp [NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, NTT.rowFirst, basis_free, rowNIR, rowNBody, Lvm.X.mulK, Lvm.X.invK, hasOut]
end Lvm6.Subfield32.Frame
end
section
section BroadPackedBundle0293
section ScopeSubfield32Desc
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Desc
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB Lvm6.CompactB
def foldsIR (h : ℕ) : (m j : ℕ) → (bf ch : ℕ → ℕ) → XIR
  | _, 0, _, _ => .blk []
  | m, j + 1, bf, ch => .seq (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0))
      (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)))
def trIR (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR := .seq (foldsIR h m j bf ch) (tabsIR j m tb tS bf j)
def tr0IR (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIR h base (bf 0)) (trIR h 0 6 bf ch tb tS)
def trM (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' ℓ colB' str' hA colB str) (trIR h 0 ℓ bf ch tb tS)
def tr0M (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IR h base bf ch tb tS)
def trF (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (startIR κ ℓ sA colB str) (trIR h 0 ℓ bf ch tb tS)
def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)
def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)
def laneX (N ℓ m B : ℕ) (ld : XIR) : XIR := .seq ld (.seq (Lvm6.Subfield32.FD.laneIR N ℓ m B) (cpyX ℓ B))
def lanesX (N ℓ m B : ℕ) (ld : XIR) (n : ℕ) : XIR := .loopK cLn nLn (toWord n) (laneX N ℓ m B ld)
def roundL (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq g.sb (.seq (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) (.seq (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) (.seq (lanesX N ℓ g.m B g.ld g.n) (.blk [.op .add rRd rRd cOne]))))
def groupX (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq (.blk [.const nRd (toWord g.nr)]) (.loopK cRd nRd (toWord g.nr) (roundL N ℓ B colB str g))
def groupsX (N ℓ B colB str : ℕ) : List GroupX → XIR
  | [] => .blk []
  | g :: gs => .seq (groupX N ℓ B colB str g) (groupsX N ℓ B colB str gs)
def laneB2 (N ℓ B colB str d : ℕ) : XIR :=
  .seq (sIR [.cst bU (toWord str), .op .mul Lvm6.X.bT bQ bU, .cst bU (toWord colB), .op .add ySr Lvm6.X.bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))])
    (.seq (mcpLoop (d + 1))
    (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
    (.seq (.blk [.const rA0 (toWord (rwA B ℓ))])
    (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ))
    (.seq (sIR [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
        .cst Lvm6.X.bN2 (toWord (2 ^ ℓ))])
    (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody)
      (sIR [.op .add bQ bQ cOne])))))))
def sbIR (N ℓ B colB str d tS K : ℕ) : XIR :=
  .seq (sIR (sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) (.seq (zeroIR (2 ^ ℓ) (flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB2 N ℓ B colB str d)) (scanIR ℓ B d))))
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.BD i) (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) K, Lvm6.X.ldF (Lvm6.XGB.tbD i) (Lvm6.XGB.BD i) (Lvm6.XGB.ht6 i), nr, n,
    Lvm6.XGB.dD i + 3⟩
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 2 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 128 64]
  | 1 => [grpD 1 2 8 4, grpD 1 1 16 8, grpD 1 1 32 16]
  | _ => [grpD 2 2 8 4, grpD 2 2 32 16]
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (Lvm6.XGB.kapD 1) 4 (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (F.hi 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (Lvm6.XGB.ht6 0) (Lvm6.XGB.wB6 0) (Lvm6.XGB.bfD 0) (F.ch 0)
      (Lvm6.XGB.tbD 0) (Lvm6.XGB.tSD 0), gsD 0, Lvm6.XGB.BD 0, Lvm6.XGB.colBD 0, Lvm6.XGB.strD 0⟩
  | 1 => ⟨trM (Lvm6.XGB.kapD 2) 4 4 (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (F.hi 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.bfD 1)
      (F.ch 1) (Lvm6.XGB.tbD 1) (Lvm6.XGB.tSD 1), gsD 1, Lvm6.XGB.BD 1, Lvm6.XGB.colBD 1, Lvm6.XGB.strD 1⟩
  | _ => ⟨trF (Lvm6.XGB.kapD 2) 4 F.s (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (Lvm6.XGB.ht6 2) (Lvm6.XGB.bfD 2) (F.ch 2) (Lvm6.XGB.tbD 2) (Lvm6.XGB.tSD 2), gsD 2, Lvm6.XGB.BD 2,
      Lvm6.XGB.colBD 2, Lvm6.XGB.strD 2⟩
def levelX (i : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str L.gs))
def descX6 (L : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq (levelX 2 (L 2)) (.seq (levelX 1 (L 1)) (.seq (levelX 0 (L 0)) fin))
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    Lvm6.X.ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩
def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 128 64]
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => LvD F (i + 1)
def descB (F : FrontA) : XIR := descX6 (LvB F) finXB
def descBcC : XIR := .seq fillIRBC (descB FDep)
end Lvm6.Subfield32.Desc
end ScopeSubfield32Desc
section ScopeCombinedWire
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
namespace Lvm6.CombinedWire
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.Inner4Ary (VInner4Fast guardGate4 VInner4Fast_queries_le_qVlvm)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.Inner4Ary.Node (FInner4Concrete ksRegAffInner4B)
def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw
def VScFinal : Lvm.T.SProg := fun vk c π =>
  if Lvm6.Cert.isB π then VSBcompact vk c π
  else VInner4Fast (guardGate4 FInner4Concrete) vk c π
theorem VScFinal_notB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = false) :
    VScFinal vk c π = VInner4Fast (guardGate4 FInner4Concrete) vk c π := by
  simp [VScFinal, h]
theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedCB_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedCB (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]
theorem queries_VScFinal (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScFinal vk c π).queries H).length ≤ qVlvm := by
  unfold VScFinal
  split
  · exact queries_VSBcompact H vk c π
  · exact VInner4Fast_queries_le_qVlvm (guardGate4 FInner4Concrete) H vk c π
end Lvm6.CombinedWire
end ScopeCombinedWire
section ScopeSubfield32Static
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm.X Lvm6.FD
def writesB : XIR → Nat → Bool
  | .blk p, i => p.any fun q => q.dst == i
  | .load d _, i | .input d _, i => i == d
  | .store .., i => i == cTmp
  | .out _, _ => false
  | .seq p q, i | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ p, i => i == c || i == cTmp || writesB p i
  | .loopT c _ _ p, i => i == c || writesB p i
theorem writesB_iff (p : XIR) (i : Nat) : writesB p i = true ↔ Writes p i := by
  induction p <;> simp_all [writesB, Writes, or_assoc]
def wellFormed : XIR → Bool
  | .blk ps => ps.all fun p => decide (4 ≤ p.dst)
  | .load d _ | .input d _ => decide (4 ≤ d)
  | .store a _ => a != cTmp
  | .out _ => true
  | .seq p q | .ite _ p q => wellFormed p && wellFormed q
  | .loopK c n _ b | .loopT c n _ b =>
    decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && wellFormed b
theorem wellFormed_iff (p : XIR) : wellFormed p = true ↔ WF p := by
  induction p <;> simp_all [wellFormed, WF, ← writesB_iff, and_assoc]
def fixed : XIR → Bool
  | .seq p q | .ite _ p q => fixed p && fixed q
  | .loopK _ _ _ p => fixed p
  | .loopT .. => false
  | _ => true
theorem fixed_iff (p : XIR) : fixed p = true ↔ NoLoopT p := by
  induction p <;> simp_all [fixed, NoLoopT]
theorem cost_fixed (p : XIR) (t : Nat) (h : NoLoopT p) : cost p t = cost p 0 := by
  induction p <;> simp_all [cost, NoLoopT]
theorem outs_zero (p : XIR) (t : Nat) (h : hasOutF p = false) : outs p t = 0 := by
  induction p <;> simp_all [outs, hasOutF]
end Lvm6.Subfield32.Static
end ScopeSubfield32Static
section ScopeSubfield32GlueXDescBack
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
section
variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}
end
end Lvm6.Subfield32.X
namespace Lvm6.Subfield32.Whir
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal
section Ladder
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}
end Ladder
end Lvm6.Subfield32.Whir
end ScopeSubfield32GlueXDescBack
section ScopeSubfield32GlueXDescTr
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
attribute [local irreducible] entryK storeM
 def tA : ℕ := 236
 def tV : ℕ := 237
end Lvm6.Subfield32.X
end ScopeSubfield32GlueXDescTr
section ScopeSubfield32GlueXIndChain
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
section Steps
variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}
end Steps
end Lvm6.Subfield32.X
end ScopeSubfield32GlueXIndChain
end BroadPackedBundle0293
section BroadSubfield32Budget
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static Lvm6.Subfield32.Desc
end Lvm6.Subfield32
end BroadSubfield32Budget
end
