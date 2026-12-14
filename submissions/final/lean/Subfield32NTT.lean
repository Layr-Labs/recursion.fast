import LvmMPXNtt4
import Subfield32Machine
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
  have hP0' : 2 ^ (ℓ - groupLog N ℓ) < 2 ^ 64 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by norm_num) (by unfold groupLog; split <;> omega : ℓ - groupLog N ℓ ≤ ℓ - 1)) hP1
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rN1 = toWord (2 ^ (ℓ - groupLog N ℓ)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  have lv0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rLv = toWord l :=
    (rd_blkN_of_not_writes I _ s (by simp +decide [Prim.dst, rQ, rN1, rP2, rLv])).trans hLv
  rw [levelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s = s0 at hM0 z0 hH0 r0 lv0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (bundleN N ℓ (pairNBody N)) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP0']
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - groupLog N ℓ))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - groupLog N ℓ))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧ rd s'.M rLv = toWord l ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) =
      if pairOf l i < j then bflyLevel point N 0 l Y i else Y i
  let T : ℕ → BF64 := fun i => (wRow point N l).getD i 0
  have dec : ∀ j u, P j u → P j (decS rC1 u) := by
    rintro j u ⟨a,b,c,d,e,g,v,k,m⟩
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 u).M x = rd u.M x := fun _ hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS a (by decide), by rw [size_decS,b], (hd _ (by decide)).trans c,
      (hd _ (by decide)).trans d, (hd _ (by decide)).trans e, (hd _ (by decide)).trans g,
      (hd _ (by decide)).trans v, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by simp only [rC1, regs] at *; omega), k _ hx hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1]; omega)), m i hi]
  have dec4 : ∀ j u, P j u → P j (decS rC4 u) := by
    rintro j u ⟨a,b,c,d,e,g,v,k,m⟩
    have hd : ∀ x, x ≠ rC4 → rd (decS rC4 u).M x = rd u.M x := fun _ hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS a (by decide), by rw [size_decS,b], (hd _ (by decide)).trans c,
      (hd _ (by decide)).trans d, (hd _ (by decide)).trans e, (hd _ (by decide)).trans g,
      (hd _ (by decide)).trans v, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by simp only [rC4, regs] at *; omega), k _ hx hx2]
    · rw [rdK_eq (hd _ (by simp only [rC4]; omega)), m i hi]
  have warm : ∀ q u, q < 2 ^ (ℓ-1) → P q u →
      Lvm.X.Inv (semXIR I (warmN N) u).M ∧ rd (semXIR I (warmN N) u).M rN4 = 16 ∧
      P q (startedN I N u) ∧ rdK (startedN I N u).M fBase = tabSumN N l q T := by
    rintro q u hq ⟨a,b,c,d,e,g,v,k,m⟩
    have hT' : ∀ i < N, rdK u.M (ta+i) = T i := fun i hi => by
      exact (rdK_eq (k _ (by simp only [regs];omega) (by clear * - hdisj hi;omega))).trans (hT i hi)
    have hb : baseP l q < 2^64 := by
      have := hiP_lt hl hq
      have hh := loP_lt_hiP l q
      have hhh : baseP l q ≤ loP l q := by simp [loP]
      omega
    obtain ⟨mw,cw,mv,zv,fr,al⟩ := warmN_sem I u a hN (by omega) (by omega) hb (by simp only [regs];omega) hta2 c d e g hT'
    refine ⟨mw,cw,⟨mv,zv.trans b,(fr _ (by simp)).trans c,(fr _ (by simp)).trans d,
      (fr _ (by simp)).trans e,(fr _ (by simp)).trans g,(fr _ (by simp)).trans v,
      fun x hx hx2 => (fr x (by simp [hx])).trans (k x hx hx2),fun i hi => ?_⟩,al⟩
    exact (rdK_eq (fr _ (by right;right;right;right;right;simp only [regs];omega))).trans (m i hi)
  have nw : ∀ j u b, P j u → rdK (semXIR I (pairNBody N b) u).M fBase = rdK u.M fBase :=
    fun j u b h => rdK_eq (frame I _ u (wf_pairNBody N b) h.1 _ (by decide)
      (by cases b <;> simp +decide [pairNBody,pairPs,arithIR,alphaSelect,alphaReuse,alphaLow,alphaNIR,alphaScanBit,
        addK,mulK_writes_iff,Writes,Prim.dst,uT1,uT2,uX,rBs,rAL,rAH,fAl,rC2,rN2,cTmp,regs,rBit,rTa,uI,fG,fBase,
        rN4,rQ,rP2,rA0,rTr,rLv,fU,fW,fH,fT,fN]))
  have step : ∀ j s' b, j < 2 ^ (ℓ - 1) → P j s' → cacheReady N l j T b s' →
      P (j+1) (semXIR I (pairNBody N b) s') ∧
      rdK (semXIR I (pairNBody N b) s').M fAl = tabSumN N l j T := by
    rintro j s' b hj ⟨i1,i2,i3,i4,i5,i6,iv,i7,i8⟩ hc
    have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv) →
        rd (semXIR I (pairNBody N b) s').M r = rd s'.M r := fun r hr =>
      frame I _ s' (wf_pairNBody N b) i1 _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (pairNBody_nw (by rcases hr with rfl | rfl | rfl | rfl <;> simp))
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ i < N, rdK s'.M (ta + i) = (wRow point N l).getD i 0 := fun i hi => by
      rw [← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi; omega)))
    obtain ⟨e1, e2, e3, e4, e5⟩ := pairNBody_sem I s' i1 hN (A := A)
      (T := fun i => (wRow point N l).getD i 0)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT' hc
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, if_neg (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, if_neg (lt_irrefl j)] at hhi'
    refine ⟨⟨inv_sem I (wf_pairNBody N b) i1, by rw [size_sem, i2], e4,
      (nwP _ (by simp)).trans i4, (nwP _ (by simp)).trans i5,
      (nwP _ (by simp)).trans i6, (nwP _ (by simp)).trans iv, fun x hx hx2 => ?_, fun i hi => ?_⟩, e5⟩
    · simp only [regs] at hx
      rw [e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    ·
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
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - groupLog N ℓ))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only; rw [hE _ (by decide) (by decide), lv0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have hlast := iterBundles I (l := l) (T := T) hℓ (pairNBody N) P _ hP0 dec
    (fun _ _ h => h.2.2.2.2.2.2.1) step dec4 warm nw
  obtain ⟨-, z, -, -, -, -, -, f7, f8⟩ := hlast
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
  have hP0' : 2 ^ (ℓ - groupLog N ℓ) < 2 ^ 64 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by norm_num) (by unfold groupLog; split <;> omega : ℓ - groupLog N ℓ ≤ ℓ - 1)) hP1
  have w0 : WF (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) := by
    simp +decide [WF, Prim.dst, rQ, rP2, rN1, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s
  have hH0 := hframe I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s (by simp +decide [Lo, Prim.dst, regs, rQ, rP2, rN1,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  have r0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rQ = toWord 0 ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rP2 = toWord (2 ^ l) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rN1 = toWord (2 ^ (ℓ - groupLog N ℓ)) ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rA0 = toWord A ∧
      rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rTr = toWord ta := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rQ, rP2, rN1]; (clear * - s N I A ta ℓ l hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hLv, show rd s.M cOne = toWord 1 from hM.2 0 (by decide), shl_toWord (by (clear * - hPl; omega))
        (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by (clear * - hPl; omega))), Nat.one_mul]
    · exact hA0
    · exact hTr
  have lv0 : rd (semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
        .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s).M rLv = toWord l :=
    (rd_blkN_of_not_writes I _ s (by simp +decide [Prim.dst, rQ, rN1, rP2, rLv])).trans hLv
  rw [flevelNIR, semXIR_seq]
  generalize semXIR I (.blk [.const rQ 0, .op .shl rP2 cOne rLv,
    .const rN1 (toWord (2 ^ (ℓ - groupLog N ℓ)))]) s = s0 at hM0 z0 hH0 r0 lv0
  obtain ⟨q0, p0, n0, a0, t0⟩ := r0
  rw [loopK_eq I (bundleN N ℓ (fpairNBody N)) s0 hM0 (by decide) (by decide) (by decide) n0, toNat_toWord hP0']
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ (ℓ - groupLog N ℓ))) s0.M) i =
      rd s0.M i := fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := toWord (2 ^ (ℓ - groupLog N ℓ))) hM0 (by decide)
  let P : ℕ → St → Prop := fun j s' => Lvm.X.Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rQ = toWord j ∧ rd s'.M rP2 = toWord (2 ^ l) ∧ rd s'.M rA0 = toWord A ∧
    rd s'.M rTr = toWord ta ∧ rd s'.M rLv = toWord l ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    ∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if pairOf l i < j then fwdLevel point N l Y i else Y i
  let T : ℕ → BF64 := fun i => (wRow point N l).getD i 0
  have dec : ∀ j u, P j u → P j (decS rC1 u) := by
    rintro j u ⟨a,b,c,d,e,g,v,k,m⟩
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 u).M x = rd u.M x := fun _ hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS a (by decide), by rw [size_decS,b], (hd _ (by decide)).trans c,
      (hd _ (by decide)).trans d, (hd _ (by decide)).trans e, (hd _ (by decide)).trans g,
      (hd _ (by decide)).trans v, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by simp only [rC1, regs] at *; omega), k _ hx hx2]
    · rw [rdK_eq (hd _ (by simp only [rC1]; omega)), m i hi]
  have dec4 : ∀ j u, P j u → P j (decS rC4 u) := by
    rintro j u ⟨a,b,c,d,e,g,v,k,m⟩
    have hd : ∀ x, x ≠ rC4 → rd (decS rC4 u).M x = rd u.M x := fun _ hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS a (by decide), by rw [size_decS,b], (hd _ (by decide)).trans c,
      (hd _ (by decide)).trans d, (hd _ (by decide)).trans e, (hd _ (by decide)).trans g,
      (hd _ (by decide)).trans v, fun x hx hx2 => ?_, fun i hi => ?_⟩
    · rw [hd _ (by simp only [rC4, regs] at *; omega), k _ hx hx2]
    · rw [rdK_eq (hd _ (by simp only [rC4]; omega)), m i hi]
  have warm : ∀ q u, q < 2 ^ (ℓ-1) → P q u →
      Lvm.X.Inv (semXIR I (warmN N) u).M ∧ rd (semXIR I (warmN N) u).M rN4 = 16 ∧
      P q (startedN I N u) ∧ rdK (startedN I N u).M fBase = tabSumN N l q T := by
    rintro q u hq ⟨a,b,c,d,e,g,v,k,m⟩
    have hT' : ∀ i < N, rdK u.M (ta+i) = T i := fun i hi => by
      exact (rdK_eq (k _ (by simp only [regs];omega) (by clear * - hdisj hi;omega))).trans (hT i hi)
    have hb : baseP l q < 2^64 := by
      have := hiP_lt hl hq
      have hh := loP_lt_hiP l q
      have hhh : baseP l q ≤ loP l q := by simp [loP]
      omega
    obtain ⟨mw,cw,mv,zv,fr,al⟩ := warmN_sem I u a hN (by omega) (by omega) hb (by simp only [regs];omega) hta2 c d e g hT'
    refine ⟨mw,cw,⟨mv,zv.trans b,(fr _ (by simp)).trans c,(fr _ (by simp)).trans d,
      (fr _ (by simp)).trans e,(fr _ (by simp)).trans g,(fr _ (by simp)).trans v,
      fun x hx hx2 => (fr x (by simp [hx])).trans (k x hx hx2),fun i hi => ?_⟩,al⟩
    exact (rdK_eq (fr _ (by right;right;right;right;right;simp only [regs];omega))).trans (m i hi)
  have nw : ∀ j u b, P j u → rdK (semXIR I (fpairNBody N b) u).M fBase = rdK u.M fBase :=
    fun j u b h => rdK_eq (frame I _ u (wf_fpairNBody N b) h.1 _ (by decide)
      (by cases b <;> simp +decide [fpairNBody,pairPs,farithIR,alphaSelect,alphaReuse,alphaLow,alphaNIR,alphaScanBit,
        addK,mulK_writes_iff,Writes,Prim.dst,uT1,uT2,uX,rBs,rAL,rAH,fAl,rC2,rN2,cTmp,regs,rBit,rTa,uI,fG,fBase,
        rN4,rQ,rP2,rA0,rTr,rLv,fU,fW,fH,fT,fN]))
  have step : ∀ j s' b, j < 2 ^ (ℓ - 1) → P j s' → cacheReady N l j T b s' →
      P (j+1) (semXIR I (fpairNBody N b) s') ∧
      rdK (semXIR I (fpairNBody N b) s').M fAl = tabSumN N l j T := by
    rintro j s' b hj ⟨i1,i2,i3,i4,i5,i6,iv,i7,i8⟩ hc
    have nwP : ∀ r, (r = rA0 ∨ r = rP2 ∨ r = rTr ∨ r = rLv) →
        rd (semXIR I (fpairNBody N b) s').M r = rd s'.M r := fun r hr =>
      frame I _ s' (wf_fpairNBody N b) i1 _ (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (fpairNBody_nw (by rcases hr with rfl | rfl | rfl | rfl <;> simp))
    have hhi := hiP_lt hl hj
    have hlh := loP_lt_hiP l j
    have hT' : ∀ i < N, rdK s'.M (ta + i) = (wRow point N l).getD i 0 := fun i hi => by
      rw [← hT i hi]
      exact rdK_eq (i7 _ (by simp only [regs]; (clear * - hta; omega)) (by (clear * - hdisj hi; omega)))
    obtain ⟨e1, e2, e3, e4, e5⟩ := fpairNBody_sem (hN := hN) I s' i1 (A := A)
      (T := fun i => (wRow point N l).getD i 0)
      (by (clear * - hPl; omega)) (by simp only [regs]; omega) (by (clear * - hP1 hj; omega)) (by (clear * - hA2 hhi; omega)) (by (clear * - hsz z0 i2 hhi; omega))
      (by simp only [regs]; (clear * - hta; omega)) hta2 i3 i4 i5 i6 hT' hc
    have hlo' := i8 _ (by (clear * - hhi hlh; omega) : loP l j < 2 ^ ℓ)
    have hhi' := i8 _ hhi
    rw [pairOf_loP, if_neg (lt_irrefl j)] at hlo'
    rw [pairOf_hiP, if_neg (lt_irrefl j)] at hhi'
    refine ⟨⟨inv_sem I (wf_fpairNBody N b) i1, by rw [size_sem, i2], e4,
      (nwP _ (by simp)).trans i4, (nwP _ (by simp)).trans i5,
      (nwP _ (by simp)).trans i6, (nwP _ (by simp)).trans iv, fun x hx hx2 => ?_, fun i hi => ?_⟩, e5⟩
    · simp only [regs] at hx
      rw [e3 x (by simp only [regs]; omega) (by (clear * - hhi hlh hx2; omega))
        (by (clear * - hhi hx2; omega)), i7 x (by simp only [regs]; omega) hx2]
    ·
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
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ (ℓ - groupLog N ℓ))) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, ?_, fun x hx _ => ?_, fun i hi => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), q0]
    · dsimp only; rw [hE _ (by decide) (by decide), p0]
    · dsimp only; rw [hE _ (by decide) (by decide), a0]
    · dsimp only; rw [hE _ (by decide) (by decide), t0]
    · dsimp only; rw [hE _ (by decide) (by decide), lv0]
    · dsimp only
      rw [hE _ (by simp only [rC1, regs] at *; (clear * - hx; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega)),
        hH0 x hx]
    · dsimp only
      rw [if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (by simp only [rC1]; (clear * - hA; omega)) (by simp only [cTmp]; (clear * - hA; omega))).trans
        (hH0 _ (by simp only [regs]; (clear * - hA; omega))))
  have hlast := iterBundles I (l := l) (T := T) hℓ (fpairNBody N) P _ hP0 dec
    (fun _ _ h => h.2.2.2.2.2.2.1) step dec4 warm nw
  obtain ⟨-, z, -, -, -, -, -, f7, f8⟩ := hlast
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

end Lvm6.Subfield32.NTT
