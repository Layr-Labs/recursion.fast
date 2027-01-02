import S2Terminal
import S2Decoder
import S2SpeedDispatch
import UnifiedCertificate

/-! ## S2Install: 2-layer `S2` witness normalization (`62` K-words, `b = 14`, `dim = 16384`),
child-buffer installation (`zeroAll` + `1152` contiguous live half-tile K-stripes covering
pages `232..240`, `rank = 157..165`, zeroing dead pages `241..247`), and `finish2L`
(`.seq normalization2L (.seq install2L (.seq Unified.Emit.unpack Unified.Emit.emit))`). -/
namespace Packed674.S2.Install2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
open LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.Machine.Transfer Packed674.BEEP
open Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Projection2L Packed674.S2.Terminal2L
open Packed674.Unified Packed674.Unified.Emit
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-! ### 1. 2-layer `b = 14`, `dim = 16384`, `62` K-word Basis normalization -/

def destination2L (l : Fin 2) (k : Nat) : Nat :=
  Decoder.outputBase + k * (degree2L l + 1)

theorem dest2L_mono (l : Fin 2) {i j : Nat} (h : i ≤ j) :
    destination2L l i ≤ destination2L l j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem dest2L_step (l : Fin 2) (k : Nat) :
    destination2L l (k + 1) = destination2L l k + (degree2L l + 1) := by
  unfold destination2L; rw [Nat.succ_mul, Nat.add_assoc]

def bits2L : Nat := 14
def dim2L : Nat := 2^bits2L            -- 16384
def buffer2L : Nat := 2^33 + 2^28
def slot2L (k : Nat) : Nat := buffer2L + k * dim2L

theorem slot2L_mono {i j : Nat} (h : i ≤ j) : slot2L i ≤ slot2L j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem slot2L_step (k : Nat) : slot2L (k + 1) = slot2L k + dim2L := by
  unfold slot2L; rw [Nat.succ_mul, Nat.add_assoc]

theorem basis2L_limits :
    bits2L ≤ 16 ∧ degree2L 0 + 1 < 2^64 ∧ dim2L < 2^64 ∧
    regs ≤ destination2L 0 0 ∧ destination2L 0 64 ≤ Basis.tableBase ∧
    Basis.tableBase + 256 ≤ buffer2L ∧ slot2L 64 < XB.mem6B := by
  decide

def convert2L (k : Nat) : XIR :=
  .seq (Basis.grid (destination2L 0 k) (degree2L 0 + 1) (slot2L k) dim2L)
    (Basis.butterfly bits2L Basis.tableBase (slot2L k))

def conversionCost2L : Nat :=
  31 + dim2L * (1902 + 24 * (degree2L 0 + 1)) + bits2L * (291 * 2^(bits2L - 1) + 23)

theorem convert2L_static (k : Nat) :
    WF (convert2L k) ∧ NoLoopT (convert2L k) ∧ hasOut (convert2L k) = false ∧
    sizeIR (convert2L k) = 2064 ∧ (∀ t, cost (convert2L k) t = conversionCost2L) ∧
    ∀ z, 202 < z → ¬ Writes (convert2L k) z := by
  obtain ⟨hl, hn, hm, _⟩ := basis2L_limits
  obtain ⟨aw, al, ao, az, ac, af⟩ := Basis.grid_static (destination2L 0 k) _ (slot2L k) _ hn hm
  obtain ⟨hw, hh, ho, hz, hc, hf⟩ := Basis.butterfly_static bits2L Basis.tableBase (slot2L k) hl
  refine ⟨⟨aw, hw⟩, ⟨al, hh⟩, ?_, ?_, ?_, ?_⟩
  · simp [convert2L, hasOut, ao, ho]
  · rw [convert2L, sizeIR, az, hz]
  · intro t; rw [convert2L, cost, ac, hc, conversionCost2L]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega), hf z h⟩

theorem convert2L_sem (k : Nat) (hk : k < 62)
    (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hw : Basis.HasTable s.M) (P : K[X]) (hd : P.natDegree ≤ degree2L 0)
    (hc : ∀ j ≤ degree2L 0, rdK s.M (destination2L 0 k + j) = P.coeff j) :
    let t := semXIR I (convert2L k) s
    X.Inv t.M ∧ (∀ i < dim2L, rdK t.M (slot2L k + i) =
      coeffsAt Lvm6.Subfield32.point 16 bits2L 0 (fun j => P.eval (Lvm6.Subfield32.point j)) i) ∧
    (∀ z, regs ≤ z → (z < slot2L k ∨ slot2L (k + 1) ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨hl, _, _, hp, hq, ht, he⟩ := basis2L_limits
  have ha := hp.trans (dest2L_mono 0 (Nat.zero_le k))
  have hb := (dest2L_mono 0 (show k + 1 ≤ 64 by omega)).trans hq
  rw [dest2L_step] at hb
  have hbase : buffer2L ≤ slot2L k := Nat.le_add_right _ _
  have bound := (slot2L_mono (show k + 1 ≤ 64 by omega)).trans_lt he
  rw [slot2L_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let a := semXIR I (Basis.grid (destination2L 0 k) (degree2L 0 + 1) (slot2L k) dim2L) s
  obtain ⟨hi, hy, hf⟩ := Basis.grid_sem (destination2L 0 k) (degree2L 0 + 1) (slot2L k) dim2L
    I s hs ha (by omega) (by omega) (by omega) P (by omega) (fun j hj => hc j (by omega))
  have wa : Basis.HasTable a.M := by
    intro v hv i hi'
    have low : 189 < Basis.tableBase := by decide
    exact (congrArg wK (hf (Basis.tableBase + 16 * v + i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hu, ho, hg, hr⟩ := Basis.butterfly_sem bits2L Basis.tableBase (slot2L k) I a hi
    (Y := fun j => P.eval (Lvm6.Subfield32.point j)) hl (by decide) (by omega) bound.le size wa hy
  refine ⟨hu, ho, ?_, hr.trans (hf 209 (by decide) (.inl (by have := (show 209 < Basis.tableBase by decide); omega)))⟩
  intro z hz' h
  rw [slot2L_step] at h
  exact (hg z hz' h).trans (hf z (by unfold regs at hz'; omega) h)

def transform2L : Nat → XIR
  | 0 => Basis.table
  | k + 1 => .seq (transform2L k) (convert2L k)

theorem transform2L_static (k : Nat) :
    WF (transform2L k) ∧ NoLoopT (transform2L k) ∧ hasOut (transform2L k) = false ∧
    sizeIR (transform2L k) = 3040 + 2065 * k ∧
    (∀ t, cost (transform2L k) t = 57176 + k * (conversionCost2L + 1)) ∧
    ∀ z, 202 < z → ¬ Writes (transform2L k) z := by
  induction k with
  | zero => simpa [transform2L] using Basis.table_static
  | succ k ih =>
    obtain ⟨hw, hl, ho, hz, hc, hf⟩ := ih
    obtain ⟨aw, al, ao, az, ac, af⟩ := convert2L_static k
    refine ⟨⟨hw, aw⟩, ⟨hl, al⟩, ?_, ?_, ?_, ?_⟩
    · simp [transform2L, hasOut, ho, ao]
    · rw [transform2L, sizeIR, hz, az]; omega
    · intro t; rw [transform2L, cost, hc, ac, Nat.succ_mul]; omega
    · intro z hh; exact not_or.mpr ⟨hf z hh, af z hh⟩

def normalization2L : XIR := transform2L 62

theorem normalization2L_static (t : Nat) :
    WF normalization2L ∧ NoLoopT normalization2L ∧ hasOut normalization2L = false ∧
    sizeIR normalization2L = 131070 ∧ cost normalization2L t = 57176 + 62 * (conversionCost2L + 1) := by
  obtain ⟨wf, nl, no, sz, ct, _⟩ := transform2L_static 62
  exact ⟨wf, nl, no, sz, ct t⟩

noncomputable section

def projK2L (a : Nat) : E2 →+ K :=
  if a % 2 = 0 then ⟨⟨fun x => x.re, rfl⟩, fun _ _ => rfl⟩
  else ⟨⟨fun x => x.im, rfl⟩, fun _ _ => rfl⟩

theorem projK2L_linear (a : Nat) (x : E2) (y : K) :
    projK2L a (x * algebraMap K E2 y) = projK2L a x * y := by
  have hC : algebraMap K E2 y = ⟨y, 0⟩ := rfl
  rw [hC]
  unfold projK2L
  split <;> simp

theorem inverse_component2L (k n s : Nat) (u : Nat → E2) (j : Nat) :
    projK2L k (coeffsAt Lvm6.Subfield32.point 16 n s u j) =
      coeffsAt Lvm6.Subfield32.point 16 n s (fun i => projK2L k (u i)) j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    have scale (x : K) (y : E2) :
        projK2L k (algebraMap K E2 x * y) = x * projK2L k y := by
      rw [mul_comm, projK2L_linear, mul_comm]
    simp only [coeffsAt]
    split <;> simp only [map_sub, scale, ih]; rfl

def lanesPoly2L (T : Tup E2 5) (r : Nat) : E2[X] := T (laneBits 5 r)

def decoded2L (T : Tup E2 5) (a : Nat) : K[X] :=
  Solver.component (projK2L a) (lanesPoly2L T (a / 2))

def gridValue2L (P : Nat → K[X]) (k j : Nat) : K :=
  coeffsAt Lvm6.Subfield32.point 16 bits2L 0
    (fun z => (P k).eval (Lvm6.Subfield32.point z)) j

def DecodedAt2L (l : Fin 2) (T : Tup E2 5) (M : Mem) : Prop :=
  ∀ a < 64, ∀ j ≤ degree2L l, rdK M (destination2L l a + j) =
    projK2L a ((lanesPoly2L T (a / 2)).coeff j)

theorem grid_lane2L (T : Tup E2 5) (k j : Nat) :
    gridValue2L (decoded2L T) k j =
      projK2L k (laneCoefficient 5 bits2L (k / 2) j T) := by
  simp only [gridValue2L, decoded2L, lanesPoly2L,
    Solver.component_eval (algebraMap K E2) (projK2L k) (projK2L_linear k),
    laneCoefficient, LinearMap.coe_mk, AddHom.coe_mk, inverse_component2L]

theorem transform2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 0) T) (atMem : DecodedAt2L 0 T s.M) (k : Nat) (hk : k ≤ 62) :
    let t := semXIR I (transform2L k) s
    X.Inv t.M ∧ Basis.HasTable t.M ∧
    (∀ i < k, ∀ j < dim2L, rdK t.M (slot2L i + j) = gridValue2L (decoded2L T) i j) ∧
    (∀ z, regs ≤ z → (z < Basis.tableBase ∨ slot2L k ≤ z) → rd t.M z = rd s.M z) := by
  obtain ⟨_, _, _, hp, hq, ht, _⟩ := basis2L_limits
  induction k with
  | zero =>
    obtain ⟨hi, hw, hf, _⟩ := Basis.table_sem I s hs hz
    refine ⟨hi, hw, fun _ hj => False.elim (by omega), ?_⟩
    intro z hz' ho
    simp [slot2L] at ho
    exact hf z hz' (by omega)
  | succ k ih =>
    let a := semXIR I (transform2L k) s
    obtain ⟨hi, hw, he, hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    have low := hp.trans (dest2L_mono 0 (Nat.zero_le k))
    have high := (dest2L_mono 0 (show k + 1 ≤ 64 by omega)).trans hq
    rw [dest2L_step] at high
    have coeff (j : Nat) (hj : j ≤ degree2L 0) :
        rdK a.M (destination2L 0 k + j) = (decoded2L T k).coeff j := by
      have h1 := congrArg wK (hf (destination2L 0 k + j) (by omega) (.inl (by omega)))
      dsimp only [a, rdK]
      rw [h1]
      exact (atMem k (by omega) j hj).trans (by rw [decoded2L, Solver.component_coeff])
    have deg : (decoded2L T k).natDegree ≤ degree2L 0 :=
      (Solver.component_deg _ _).trans (hd _)
    obtain ⟨hu, ho, hg, _⟩ := convert2L_sem k (by omega) I a hi size hw _ deg coeff
    have hb : buffer2L ≤ slot2L k := Nat.le_add_right _ _
    rw [transform2L, semXIR_seq]
    refine ⟨hu, ?_, ?_, ?_⟩
    · intro v hv i hi'
      have hl : regs ≤ Basis.tableBase := by decide
      exact (congrArg wK (hg (Basis.tableBase + 16 * v + i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
    · intro i hik j hj
      by_cases eq : i = k
      · subst i; exact ho j hj
      · have prior := slot2L_mono (show i + 1 ≤ k by omega)
        rw [slot2L_step] at prior
        have lo : regs ≤ buffer2L := by decide
        have hi0 := Nat.le_add_right buffer2L (i * dim2L)
        exact (congrArg wK (hg (slot2L i + j) (by unfold slot2L; omega) (.inl (by omega)))).trans (he i (by omega) j hj)
    · intro z hz' ho
      have h1 : z < slot2L k ∨ slot2L (k + 1) ≤ z := by
        rcases ho with h | h
        · exact .inl (by omega)
        · exact .inr h
      have h2 : z < Basis.tableBase ∨ slot2L k ≤ z := by
        rcases ho with h | h
        · exact .inl h
        · exact .inr ((slot2L_mono (Nat.le_succ k)).trans h)
      exact (hg z hz' h1).trans (hf z hz' h2)

theorem normalization2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 0) T) (atMem : DecodedAt2L 0 T s.M) :
    let t := semXIR I normalization2L s
    X.Inv t.M ∧
    (∀ i < 62, ∀ j < dim2L, rdK t.M (slot2L i + j) = gridValue2L (decoded2L T) i j) := by
  obtain ⟨hi, _, hgrid, _⟩ := transform2L_sem T I s hs hz hd atMem 62 le_rfl
  exact ⟨hi, hgrid⟩

end

/-! ### 2. `install2L`: Zero 16-page child buffer `232..247`, then copy `1152` live K-word stripes (`232..240`) -/

/-- Exact contiguous SparsePages rank on pages `232..247`: `232..240` map to `157..165 < 169`;
    `241..247` are dead (`>= 169`). Verified in kernel in `< 5 ms`. -/
theorem child_pages_rank :
    (∀ p : Fin 9, SparsePages.rank (232 + p.val) = 157 + p.val) ∧
    (∀ p : Fin 7, livePages ≤ SparsePages.rank (241 + p.val)) := by
  decide +kernel

def zeroLayout2L : Transfer.Layout :=
  ⟨buffer2L, XB.tBA, 0, 1, 131072, true⟩

def zeroAll2L : XIR := Transfer.copy zeroLayout2L

theorem zeroLayout2L_fits : Transfer.Fits zeroLayout2L := by
  constructor <;> decide

def liveSeg2L (i : Nat) : Transfer.Layout :=
  let h := i / 2
  let b := i % 2
  let ht := 10048 + h
  let lane := ht % 31
  let band := ht / 31
  ⟨slot2L (2 * lane + b) + 32 * band, XB.tBA + 128 * h + 2 * b, 1, 4, 32, false⟩

def manyBal (f : Nat → Transfer.Layout) (lo : Nat) : Nat → XIR
  | 0 => .blk []
  | 1 => Transfer.copy (f lo)
  | n + 2 =>
    let half := (n + 2) / 2
    .seq (manyBal f lo half) (manyBal f (lo + half) (n + 2 - half))
termination_by n => n

theorem manyBal_static {f : Nat → Transfer.Layout} {N k : Nat}
    (hv : Transfer.Valid f N k) (hb : k < 2^64) (t : Nat) (lo n : Nat) (hn : 0 < n) (hln : lo + n ≤ N) :
    WF (manyBal f lo n) ∧ NoLoopT (manyBal f lo n) ∧ hasOut (manyBal f lo n) = false ∧
    sizeIR (manyBal f lo n) + 1 ≤ 49 * n ∧ cost (manyBal f lo n) t + 1 ≤ (33 + 32 * k) * n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hk : (f lo).count = k := hv.columns lo (by omega)
      obtain ⟨w, nl, o, sz, ct, _⟩ := Transfer.static (f lo) t (by rw [hk]; exact hb)
      rw [hk] at ct
      simp only [manyBal]
      exact ⟨w, nl, o, by omega, by omega⟩
    | m + 2 =>
      let half := (m + 2) / 2
      have h1 : half < m + 2 := by unfold half; omega
      have h2 : m + 2 - half < m + 2 := by unfold half; omega
      obtain ⟨w1, nl1, o1, sz1, ct1⟩ := ih half h1 lo (by unfold half; omega) (by omega)
      obtain ⟨w2, nl2, o2, sz2, ct2⟩ := ih (m + 2 - half) h2 (lo + half) (by unfold half; omega) (by omega)
      simp only [manyBal, WF, NoLoopT, hasOut, sizeIR, cost]
      refine ⟨⟨w1, w2⟩, ⟨nl1, nl2⟩, by rw [o1, o2]; rfl, ?_, ?_⟩
      · have hsum : 49 * half + 49 * (m + 2 - half) = 49 * (m + 2) := by
          rw [← Nat.mul_add]; congr 1; unfold half; omega
        change sizeIR (manyBal f lo half) + sizeIR (manyBal f (lo + half) (m + 2 - half)) + 1 + 1 ≤ _
        omega
      · have hsum : (33 + 32 * k) * half + (33 + 32 * k) * (m + 2 - half) = (33 + 32 * k) * (m + 2) := by
          rw [← Nat.mul_add]; congr 1; unfold half; omega
        change cost (manyBal f lo half) t + cost (manyBal f (lo + half) (m + 2 - half)) t + 1 + 1 ≤ _
        omega

theorem manyBal_sem {f : Nat → Transfer.Layout} {N k : Nat}
    (hv : Transfer.Valid f N k) (I : Array Word) (lo n : Nat) (hln : lo + n ≤ N)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (manyBal f lo n) s
    X.Inv t.M ∧
    (∀ i, lo ≤ i → i < lo + n → ∀ j < k, rd t.M (Transfer.address (f i) j) = value (f i) s.M j) ∧
    (∀ z, regs ≤ z → (∀ i, lo ≤ i → i < lo + n → ∀ j < k, z ≠ Transfer.address (f i) j) →
      rd t.M z = rd s.M z) := by
  induction n using Nat.strong_induction_on generalizing lo s with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : semXIR I (manyBal f lo 0) s = s := by simp [manyBal, semXIR]
      dsimp only; rw [h0]
      exact ⟨hs, fun i h1 h2 => False.elim (by omega), fun _ _ _ => rfl⟩
    | 1 =>
      have hlo : lo < N := by omega
      have hk : (f lo).count = k := hv.columns lo hlo
      obtain ⟨ht, out, keep⟩ := Transfer.copy_sem (f lo) (hv.fits lo hlo) I s hs hz
      rw [hk] at out keep
      simp only [manyBal]
      refine ⟨ht, fun i h1 h2 j hj => ?_, fun z hrz hne => keep z hrz fun j hj => hne lo (by omega) (by omega) j hj⟩
      have hi : i = lo := by omega
      subst hi; exact out j hj
    | m + 2 =>
      let half := (m + 2) / 2
      have h1 : half < m + 2 := by unfold half; omega
      have h2 : m + 2 - half < m + 2 := by unfold half; omega
      let u := semXIR I (manyBal f lo half) s
      obtain ⟨hu, out1, keep1⟩ := ih half h1 lo (by omega) s hs hz
      have hsz_u : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
      obtain ⟨ht, out2, keep2⟩ := ih (m + 2 - half) h2 (lo + half) (by omega) u hu hsz_u
      simp only [manyBal, semXIR_seq]
      refine ⟨ht, ?_, ?_⟩
      · intro i hlo_i hi_lt j hj
        by_cases hlt : i < lo + half
        · have hdisj : ∀ i2, lo + half ≤ i2 → i2 < lo + half + (m + 2 - half) → ∀ j2 < k,
              Transfer.address (f i) j ≠ Transfer.address (f i2) j2 := by
            intro i2 hi1 hi2 j2 hj2 heq
            have := hv.injective i (by omega) j hj i2 (by omega) j2 hj2 heq
            omega
          have haddr_regs : regs ≤ Transfer.address (f i) j := by
            have := (hv.fits i (by omega)).low
            unfold Transfer.address; omega
          exact (keep2 _ haddr_regs hdisj).trans (out1 i hlo_i hlt j hj)
        · have hval : value (f i) u.M j = value (f i) s.M j := by
            unfold value
            split
            · rfl
            · apply keep1
              · have h1f := (hv.fits i (by omega)).low
                have h2f := (hv.fits i (by omega)).apart
                unfold Transfer.address at h2f
                unfold origin; omega
              · intro i2 hi1 hi2 j2 hj2
                exact ne_of_gt (hv.separate i2 (by omega) j2 hj2 i (by omega) j hj)
          have hi2 : i < lo + half + (m + 2 - half) := by omega
          exact (out2 i (by omega) hi2 j hj).trans hval
      · intro z hrz hne
        have hne2 : ∀ i, lo + half ≤ i → i < lo + half + (m + 2 - half) → ∀ j < k, z ≠ Transfer.address (f i) j :=
          fun i h1a h2a j hj => hne i (by omega) (by omega) j hj
        have hne1 : ∀ i, lo ≤ i → i < lo + half → ∀ j < k, z ≠ Transfer.address (f i) j :=
          fun i h1a h2a j hj => hne i h1a (by omega) j hj
        exact (keep2 z hrz hne2).trans (keep1 z hrz hne1)

def install2L : XIR := .seq zeroAll2L (manyBal liveSeg2L 0 1152)

theorem liveSeg2L_valid : Transfer.Valid liveSeg2L 1152 32 := by
  constructor
  · intro i hi
    have hlane : (10048 + i / 2) % 31 < 31 := Nat.mod_lt _ (by decide)
    have hband : (10048 + i / 2) / 31 < 349 := by omega
    constructor <;> norm_num [liveSeg2L, origin, Transfer.address, slot2L, dim2L, bits2L,
      buffer2L, XB.mem6B, XB.tBA, regs] <;> omega
  · intro i _; rfl
  · intro i hi j hj k hk l hl
    norm_num [liveSeg2L, Transfer.address, origin, slot2L, dim2L, bits2L, buffer2L, XB.tBA]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address, liveSeg2L]
    omega

theorem install2L_static (t : Nat) :
    WF install2L ∧ NoLoopT install2L ∧ hasOut install2L = false ∧
    sizeIR install2L ≤ 56500 ∧ cost install2L t ≤ 5500000 := by
  obtain ⟨z1, z2, z3, z4, z5, _⟩ := Transfer.static zeroLayout2L t (by decide)
  obtain ⟨m1, m2, m3, m4, m5⟩ := manyBal_static liveSeg2L_valid (by decide) t 0 1152 (by decide) le_rfl
  refine ⟨⟨z1, m1⟩, ⟨z2, m2⟩, by simp [install2L, zeroAll2L, hasOut, z3, m3], ?_, ?_⟩
  · simp only [install2L, zeroAll2L, sizeIR]; omega
  · simp only [install2L, zeroAll2L, cost, zeroLayout2L] at z5 m5 ⊢; omega

noncomputable section

theorem read_word2L (T : Tup E2 5) (h j b : Nat) (hh : h < 576) (hj : j < 32) (hb : b < 2) :
    unpackStack32 (recover2L T) (64 * (14848 + h) + 2 * j + b) =
      gridValue2L (decoded2L T) (2 * ((10048 + h) % 31) + b) (32 * ((10048 + h) / 31) + j) := by
  have hp : h / 64 < 9 := by omega
  have hrank : SparsePages.rank (232 + h / 64) = 157 + h / 64 := child_pages_rank.1 ⟨h / 64, hp⟩
  let base := 232 * 8192 + 128 * h + 4 * j + 2 * b
  have hbase_eq : 2 * (64 * (14848 + h) + 2 * j + b) = base := by unfold base; omega
  have hpage0 : base / 8192 = 232 + h / 64 := by unfold base; omega
  have hpage1 : (base + 1) / 8192 = 232 + h / 64 := by unfold base; omega
  have hlive0 : live2L base := by unfold live2L livePages; rw [hpage0, hrank]; omega
  have hlive1 : live2L (base + 1) := by unfold live2L livePages; rw [hpage1, hrank]; omega
  have hht0 : halfTile base = 10048 + h := by
    unfold halfTile; rw [hpage0, hrank]; unfold base; omega
  have hht1 : halfTile (base + 1) = 10048 + h := by
    unfold halfTile; rw [hpage1, hrank]; unfold base; omega
  have hslot0 : toSlot base = 32 * (32 * ((10048 + h) / 31) + j) + (10048 + h) % 31 := by
    dsimp only [toSlot, numCols]; rw [hht0]; unfold base; omega
  have hslot1 : toSlot (base + 1) = 32 * (32 * ((10048 + h) / 31) + j) + (10048 + h) % 31 := by
    dsimp only [toSlot, numCols]; rw [hht1]; unfold base; omega
  have hmod0 : base % 4 = 2 * b := by unfold base; omega
  have hmod1 : (base + 1) % 4 = 2 * b + 1 := by unfold base; omega
  rw [unpackStack32, hbase_eq, recover2L, recover2L, ite_eq_left hlive0, ite_eq_left hlive1,
    hslot0, hslot1, grid_lane2L]
  have hdiv2 : (2 * ((10048 + h) % 31) + b) / 2 = (10048 + h) % 31 := by omega
  have hlane_lt : (10048 + h) % 31 < 31 := Nat.mod_lt _ (by decide)
  have hslot_mod : (32 * (32 * ((10048 + h) / 31) + j) + (10048 + h) % 31) % 32 = (10048 + h) % 31 := by omega
  have hslot_div : (32 * (32 * ((10048 + h) / 31) + j) + (10048 + h) % 31) / 32 = 32 * ((10048 + h) / 31) + j := by omega
  rw [hdiv2, interleaved2L, hslot_mod, hslot_div]
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases hb_cases with rfl | rfl
  · simp only [hmod0, hmod1, Nat.mul_zero, Nat.zero_add, Nat.add_zero, projK2L, Packed674.limbs,
      show (2 * ((10048 + h) % 31)) % 2 = 0 by omega, ite_true, bits2L]
    exact (eq_lo32K_add_hi32K _).symm
  · simp only [hmod0, hmod1, Nat.mul_one, projK2L, Packed674.limbs,
      show (2 * ((10048 + h) % 31) + 1) % 2 ≠ 0 by omega, ite_false, bits2L]
    exact (eq_lo32K_add_hi32K _).symm

private theorem rd_eq_lane_rdK (w : Word) : w = (K.lane (wK w)).toBitVec := rfl
private theorem zero_eq_lane_zero : (0 : Word) = (K.lane (0 : K)).toBitVec := rfl

private theorem install2L_post (T : Tup E2 5) (I : Array Word) (s a : St)
    (ha : X.Inv a.M) (hsz_a : XB.mem6B ≤ a.M.size)
    (data : ∀ i < 62, ∀ j < dim2L, rdK s.M (slot2L i + j) = gridValue2L (decoded2L T) i j)
    (zout : ∀ j < zeroLayout2L.count, rd a.M (Transfer.address zeroLayout2L j) = value zeroLayout2L s.M j)
    (zkeep : ∀ z, regs ≤ z → (∀ j < zeroLayout2L.count, z ≠ Transfer.address zeroLayout2L j) → rd a.M z = rd s.M z) :
    let t := semXIR I (manyBal liveSeg2L 0 1152) a
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded (recover2L T)) := by
  obtain ⟨ht, mout, mkeep⟩ := manyBal_sem liveSeg2L_valid I 0 1152 le_rfl a ha hsz_a
  refine ⟨ht, ?_⟩
  intro w lo high
  unfold XB.halfStrideB at lo high
  let u := w - 29 * 65536
  have hu_lt : u < 131072 := by unfold u; omega
  have hw_eq : colB6 + w = XB.tBA + u := by
    rw [XB.tBA_eq]; unfold u XB.halfStrideB; omega
  by_cases hlive : u < 73728 ∧ u % 2 = 0
  · obtain ⟨hu_small, hu_even⟩ := hlive
    let h := u / 128
    let j := (u % 128) / 4
    let b := (u % 4) / 2
    let i := 2 * h + b
    have hh : h < 576 := by unfold h; omega
    have hj : j < 32 := by unfold j; omega
    have hb : b < 2 := by unfold b; omega
    have hi : i < 1152 := by unfold i; omega
    have haddr : colB6 + w = Transfer.address (liveSeg2L i) j := by
      rw [hw_eq, Transfer.address, liveSeg2L]
      dsimp only [i, h, j, b]
      omega
    rw [haddr, mout i (Nat.zero_le i) hi j hj]
    simp only [Transfer.value, liveSeg2L, Transfer.origin, Bool.false_eq_true, ite_false]
    have hsrc_ge : XB.tBA + 131072 ≤ slot2L (2 * ((10048 + i / 2) % 31) + i % 2) + (32 * ((10048 + i / 2) / 31) + 1 * j) := by
      unfold slot2L buffer2L XB.tBA; omega
    have hsrc_keep : rd a.M (slot2L (2 * ((10048 + i / 2) % 31) + i % 2) + (32 * ((10048 + i / 2) / 31) + 1 * j)) =
        rd s.M (slot2L (2 * ((10048 + i / 2) % 31) + i % 2) + (32 * ((10048 + i / 2) / 31) + 1 * j)) := by
      apply zkeep
      · unfold slot2L buffer2L regs; omega
      · intro k hk
        simp only [Transfer.address, zeroLayout2L, one_mul]
        unfold zeroLayout2L at hk; dsimp only at hk; omega
    rw [Nat.add_assoc, hsrc_keep]
    have hlane_lt : (10048 + i / 2) % 31 < 31 := Nat.mod_lt _ (by decide)
    have hband_lt : (10048 + i / 2) / 31 < 349 := by omega
    have hdata := data (2 * ((10048 + i / 2) % 31) + i % 2) (by omega)
      (32 * ((10048 + i / 2) / 31) + 1 * j) (by unfold dim2L bits2L; omega)
    have hw_even : w % 2 = 0 := by unfold u at hu_even; omega
    simp only [stW, padded, ite_eq_left hw_even]
    have hidx_eq : w / 2 = 64 * (14848 + h) + 2 * j + b := by dsimp only [h, j, b, u]; omega
    have hi_div : i / 2 = h := by unfold i; omega
    have hi_mod : i % 2 = b := by unfold i; omega
    simp only [one_mul] at hdata ⊢
    rw [hidx_eq, read_word2L T h j b hh hj hb, ← hi_div, ← hi_mod, ← hdata]
    exact rd_eq_lane_rdK _
  · have hno_hit : ∀ i < 1152, ∀ j < 32, colB6 + w ≠ Transfer.address (liveSeg2L i) j := by
      intro i hi j hj heq
      rw [hw_eq, Transfer.address, liveSeg2L] at heq
      dsimp only at heq
      have : u = 128 * (i / 2) + 2 * (i % 2) + 4 * j := by omega
      apply hlive
      constructor <;> omega
    have hregs : regs ≤ colB6 + w := by unfold colB6 regs; omega
    rw [mkeep (colB6 + w) hregs (fun i _ hi j hj => hno_hit i hi j hj)]
    have hz_addr : colB6 + w = Transfer.address zeroLayout2L u := by
      rw [hw_eq, Transfer.address, zeroLayout2L]; simp
    rw [hz_addr, zout u hu_lt]
    simp only [Transfer.value, zeroLayout2L, ite_true, stW, padded]
    by_cases hw_even : w % 2 = 0
    · rw [ite_eq_left hw_even]
      have hu_ge : 73728 ≤ u := by
        by_contra hlt; apply hlive; exact ⟨by omega, by unfold u; omega⟩
      have hdead (c : Nat) (hc : c < 2) : ¬ live2L (2 * (w / 2) + c) := by
        unfold live2L
        have hp_ge : 241 ≤ (2 * (w / 2) + c) / 8192 := by unfold u at hu_ge; omega
        have hp_lt : (2 * (w / 2) + c) / 8192 < 248 := by omega
        let p : Fin 7 := ⟨(2 * (w / 2) + c) / 8192 - 241, by omega⟩
        have hpeq : (2 * (w / 2) + c) / 8192 = 241 + p.val := by unfold p; dsimp; omega
        rw [hpeq]
        exact Nat.not_lt.mpr (child_pages_rank.2 p)
      have hdead0 : ¬ live2L (2 * (w / 2)) := by simpa using hdead 0 (by decide)
      simp only [unpackStack32, recover2L, ite_eq_right hdead0,
        ite_eq_right (hdead 1 (by decide)), mul_zero, add_zero]
      exact zero_eq_lane_zero
    · rw [ite_eq_right hw_even]; rfl

theorem install2L_sem (T : Tup E2 5) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (data : ∀ i < 62, ∀ j < dim2L, rdK s.M (slot2L i + j) = gridValue2L (decoded2L T) i j) :
    let t := semXIR I install2L s
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded (recover2L T)) := by
  obtain ⟨ha, zout, zkeep⟩ := Transfer.copy_sem zeroLayout2L zeroLayout2L_fits I s hs hz
  have hsz_a : XB.mem6B ≤ (semXIR I zeroAll2L s).M.size := by rw [size_sem]; exact hz
  rw [install2L, semXIR_seq]
  exact install2L_post T I s (semXIR I zeroAll2L s) ha hsz_a data zout zkeep

end

/-! ### 3. Full 2-layer witness emission `finish2L` (`normalization2L` -> `install2L` -> `unpack` -> `emit`) -/

def finish2L : XIR :=
  .seq normalization2L (.seq install2L (.seq Unified.Emit.unpack Unified.Emit.emit))

attribute [local irreducible] normalization2L install2L Unified.Emit.unpack Unified.Emit.emit semXIR decodeWit Unified.Emit.packet

theorem finish2L_static (t : Nat) :
    SafeStage finish2L ∧ outs finish2L t ≤ outCap ∧ sizeIR finish2L ≤ 218000 ∧
    Lvm.X.cost finish2L t ≤ 285000000000 := by
  obtain ⟨wf, nl, no, sz, ct⟩ := normalization2L_static t
  obtain ⟨a, b, c, d, e⟩ := install2L_static t
  obtain ⟨ew, en, ec, eo⟩ := Unified.Emit.bounded t
  have uw : WF Unified.Emit.unpack := by
    unfold Unified.Emit.unpack; exact ⟨XB.wf_unpackIR _ _, XB.wf_unpackIR _ _⟩
  have un : NoLoopT Unified.Emit.unpack := by
    unfold Unified.Emit.unpack; exact ⟨XB.noLoopT_unpackIR _ _, XB.noLoopT_unpackIR _ _⟩
  have fixed : NoLoopT finish2L := ⟨nl, b, un, en⟩
  refine ⟨⟨⟨wf, a, uw, ew⟩, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩, ?_, ?_, ?_⟩
  · simp only [finish2L, outs, no_outputs _ _ no, no_outputs _ _ c, Unified.Emit.unpack,
      XB.outs_unpackIR, zero_add]
    exact eo
  · have hu : sizeIR Unified.Emit.unpack ≤ 200 := by
      simp only [Unified.Emit.unpack, sizeIR, XB.sizeIR_unpackIR]; decide
    have he := Unified.Emit.measured.1
    rw [finish2L, sizeIR, sizeIR, sizeIR]
    omega
  · have bd : 57176 + 62 * (conversionCost2L + 1) ≤ 284000000000 := by decide
    have hu : Lvm.X.cost Unified.Emit.unpack t ≤ 50000000 := by
      simp only [Unified.Emit.unpack, Lvm.X.cost, XB.cost_unpackIR, XB.halfStrideB]; decide
    rw [finish2L, Lvm.X.cost, Lvm.X.cost, Lvm.X.cost]
    omega

noncomputable section

theorem finish2L_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup E2 5)
    (hd : DegLE (degree2L 0) T) (atMem : DecodedAt2L 0 T s.M)
    {vk c : Digest} {h : Header} (ok : Unified.Emit.Checked vk c (recover2L T) h) :
    decodeWit (semXIR I finish2L s).o.toList = some (Unified.Emit.output (recover2L T) h) := by
  let a := semXIR I normalization2L s
  let b := semXIR I install2L a
  let z := semXIR I Unified.Emit.unpack b
  obtain ⟨ha, data⟩ := normalization2L_sem T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb, heap⟩ := install2L_sem T I a ha size data
  have room : XB.mem6B ≤ b.M.size := by unfold b; rw [size_sem]; exact size
  have no : b.o = #[] := by
    unfold b a
    rw [sem_o _ _ _ (install2L_static 0).2.2.1, sem_o _ _ _ (normalization2L_static 0).2.2.1, empty]
  obtain ⟨hz', out, got⟩ := Unified.Emit.unpack_sem I b hb room _ heap
  rw [Unified.Emit.packet_padded] at got
  have read : parse (child z.M tB6 (tB6 + 34875)).π = some h := by rw [got]; exact ok.read
  have eq := node_sem I z hz' tB6 (tB6 + 34875) (by decide)
    (by change tB6 + 34875 < 2^40; decide) (by decide) (by decide)
  rw [binding _ _ _ h read, got, out, no, Array.toList_empty, List.nil_append] at eq
  rw [finish2L, semXIR_seq, semXIR_seq, semXIR_seq, Unified.Emit.emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6 + 34875)) z).o.toList = _
  rw [eq]
  exact decodeWit_witWords _ (fits_of_rel ok.rel)

end

end Packed674.S2.Install2L
