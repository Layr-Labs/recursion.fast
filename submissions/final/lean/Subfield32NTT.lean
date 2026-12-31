import LvmMPXNtt4
import Lvm6FDCost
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

end Lvm6.Subfield32.NTT
