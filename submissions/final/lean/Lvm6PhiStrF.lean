-- New for lvm6 (WP STR): the factored form of a strided run. Atoms share their template entry's weight
-- `c·eq(κ, o)·eq(m_hi, row)` (rows off one small kernel) and their low slot bits off one kernel, so an atom costs
-- one product; the finals read `eq(b[n…], ·)` off two kernels shared by every run with the same `n`.
import Lvm6PhiStr
import Lvm6VPhiR3

/-!
# Factored strided runs

* **`SRunF`**: template entries `(c, o, r)` at slots `xh r = (xr·2^hb + r)·2^(p+n)`; atoms `(e, k)` (`k < 2^p`)
  grouped by initial word. `toSRun` is the plain run (`SRun`), `ents` its expansion.
* **`SRunF.valT`**: low kernel `eq(m[0,p), ·)`, row kernel `eq(m[p+n, p+n+hb), ·)`, one `eqAtF` for `xr`, three
  products per template entry, one per atom, the automaton, the finals through `fy`. **`SRunF.valT_eq`**.
* **`SRunF.valG`** (PHIV4): the finals grouped by their high word bits (`hgGo`, `hgGo_eq`), **`SRunF.valG_eq`**;
  **`SRunF.valGS`**: the row weights off a shared table (`initS`, **`SRunF.initS_eq`**, **`SRunF.valGS_eq`**).
* `autoStepP2B`, `runAuto2B` (MUL): `KT.autoStepP2`, `KT.runAuto2` on `m2B` (`runAuto2B_eq`); `valGS` runs them
  (`valT` and `valG` are statements' forms only).
* **`yTab`**, **`yTab_eq`**: `eq(b[n…], z)` as a low kernel over `b[n, 11)` times the high kernel over `b[11, 21)`.
-/

set_option autoImplicit false

namespace Lvm6.V

open Lvm Lvm.E2V Lvm.Typed.K Lvm.Typed.KT

/-- **A factored strided run.** -/
structure SRunF where
  p : ℕ
  n : ℕ
  R : ℕ
  hb : ℕ
  xr : ℕ
  tpl : Array (FE2 × ℕ × ℕ)
  grp : Array (ℕ × Array (ℕ × ℕ))
  deriving Inhabited

/-- The slot of template row `r` at iteration `0`, `k = 0`. -/
def SRunF.xh (F : SRunF) (r : ℕ) : ℕ := (F.xr * 2 ^ F.hb + r) * 2 ^ (F.p + F.n)

/-- An atom as the plain run's atom. -/
def SRunF.atom (F : SRunF) (ek : ℕ × ℕ) : FE2 × ℕ × ℕ :=
  let t := F.tpl.getD ek.1 default
  (t.1, t.2.1, F.xh t.2.2 + ek.2)

/-- **The plain run.** -/
def SRunF.toSRun (F : SRunF) : SRun := ⟨F.p, F.n, F.R, F.grp.map fun g => (g.1, g.2.map F.atom)⟩

/-- **Its entries.** -/
def SRunF.ents (F : SRunF) : List (FE2 × ℕ × ℕ × ℕ) := F.toSRun.ents

/-- **Its check.** -/
def SRunF.okB (F : SRunF) : Bool :=
  F.toSRun.okB && decide (F.p + F.n + F.hb ≤ 20) && F.tpl.toList.all (fun t => decide (t.2.2 < 2 ^ F.hb)) &&
    F.grp.toList.all fun g => g.2.toList.all fun ek => decide (ek.1 < F.tpl.size) && decide (ek.2 < 2 ^ F.p)

/-- The initial states, factored. -/
def SRunF.initT (F : SRunF) (fa : ℕ → FE2) (m : List FE2) : Array (ℕ × FE2) :=
  let L := kerF (m.take F.p)
  let mh := m.drop (F.p + F.n)
  let K := kerF (mh.take F.hb)
  let H := eqAtF (mh.drop F.hb) F.xr
  let W := F.tpl.map fun t => t.1 * (fa t.2.1 * (K.getD t.2.2 0 * H))
  F.grp.map fun g => (g.1, g.2.foldl (fun s ek => s + W.getD ek.1 0 * L.getD ek.2 0) 0)

/-- **The factored value** (`fy` the finals' weights `eq(b[n…], ·)`). -/
def SRunF.valT (F : SRunF) (fa fy : ℕ → FE2) (m b : List FE2) : FE2 :=
  (runAuto2 ⟨#[], m.toArray, b.toArray⟩ F.toSRun.xs F.R (F.initT fa m)).foldl (fun s cv => s + cv.2 * fy cv.1) 0

/-- PHIV4: `s + hi(h)·g + Σ v·lo(c % M)·hi(c / M)` over the list, one `hi` product per run of equal `c / M`
(`g` the open run's sum). -/
@[specialize] def hgGo (lo hi : ℕ → FE2) (M : ℕ) : List (ℕ × FE2) → ℕ → FE2 → FE2 → FE2
  | [], h, g, s => s + mulE (hi h) g
  | cv :: l, h, g, s =>
    if cv.1 / M = h then hgGo lo hi M l h (g + mulE cv.2 (lo (cv.1 % M))) s
    else hgGo lo hi M l (cv.1 / M) (mulE cv.2 (lo (cv.1 % M))) (s + mulE (hi h) g)

theorem hgGo_eq (lo hi : ℕ → FE2) (M : ℕ) : ∀ (l : List (ℕ × FE2)) (h : ℕ) (g s : FE2),
    hgGo lo hi M l h g s = s + hi h * g + (l.map fun cv => cv.2 * (lo (cv.1 % M) * hi (cv.1 / M))).sum
  | [], h, g, s => by simp [hgGo, mulE_eq]
  | cv :: l, h, g, s => by
    rw [hgGo]
    split
    · rename_i hc
      rw [hgGo_eq lo hi M l h, List.map_cons, List.sum_cons, mulE_eq, hc]
      ring
    · rw [hgGo_eq lo hi M l, List.map_cons, List.sum_cons, mulE_eq, mulE_eq]
      ring

/-- **The factored value, finals grouped** by `z / M` (`fy z = lo(z % M)·hi(z / M)`): one product a final, one a
group (`valT`: two a final). -/
@[specialize] def SRunF.valG (F : SRunF) (fa lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2) : FE2 :=
  hgGo lo hi M (runAuto2 ⟨#[], m.toArray, b.toArray⟩ F.toSRun.xs F.R (F.initT fa m)).toList 0 0 0

theorem SRunF.valG_eq (F : SRunF) (fa lo hi fy : ℕ → FE2) (M : ℕ) (m b : List FE2)
    (hy : ∀ z, fy z = lo (z % M) * hi (z / M)) : F.valG fa lo hi M m b = F.valT fa fy m b := by
  unfold SRunF.valG SRunF.valT
  rw [hgGo_eq, ← Array.foldl_toList, foldl_sumF]
  simp [hy]

theorem kerF_getD (ρ : List FE2) (i : ℕ) (h : i < 2 ^ ρ.length) : (kerF ρ).getD i 0 = eqAtF ρ i := by
  rw [kerF_eq, eqKernelAF_getD]; simp [h]

theorem SRunF.initT_eq (F : SRunF) (hok : F.okB = true) (fa : ℕ → FE2) (m : List FE2) (hm : m.length = 20) :
    F.initT fa m = F.toSRun.init fa (eqAtF (m.take F.p)) (eqAtF (m.drop (F.p + F.n))) := by
  simp only [SRunF.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨-, hl⟩, htr⟩, hat⟩ := hok
  apply Array.ext'
  simp only [SRunF.initT, SRun.init, SRunF.toSRun, Array.toList_map, List.map_map]
  refine List.map_congr_left fun g hg => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, foldl_sumF, foldl_sumF, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun ek hek => ?_)
  obtain ⟨he, hk⟩ := hat g hg ek hek
  have hte : F.tpl.getD ek.1 default = F.tpl[ek.1] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem he]
  have hr : (F.tpl[ek.1]).2.2 < 2 ^ F.hb := htr _ (Array.getElem_mem_toList he)
  have hW : (F.tpl.map fun t => t.1 * (fa t.2.1 * ((kerF ((m.drop (F.p + F.n)).take F.hb)).getD t.2.2 0 *
      eqAtF ((m.drop (F.p + F.n)).drop F.hb) F.xr))).getD ek.1 0 =
      F.tpl[ek.1].1 * (fa F.tpl[ek.1].2.1 * ((kerF ((m.drop (F.p + F.n)).take F.hb)).getD F.tpl[ek.1].2.2 0 *
      eqAtF ((m.drop (F.p + F.n)).drop F.hb) F.xr)) := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem he]
  have hlp : (m.take F.p).length = F.p := by simp; omega
  have hlh : ((m.drop (F.p + F.n)).take F.hb).length = F.hb := by simp; omega
  have h1 : (F.xh F.tpl[ek.1].2.2 + ek.2) % 2 ^ F.p = ek.2 := by
    unfold SRunF.xh
    rw [pow_add, show (F.xr * 2 ^ F.hb + F.tpl[ek.1].2.2) * (2 ^ F.p * 2 ^ F.n) =
      ((F.xr * 2 ^ F.hb + F.tpl[ek.1].2.2) * 2 ^ F.n) * 2 ^ F.p by ring, Nat.mul_add_mod_of_lt hk]
  have h2 : (F.xh F.tpl[ek.1].2.2 + ek.2) / 2 ^ (F.p + F.n) = F.xr * 2 ^ F.hb + F.tpl[ek.1].2.2 := by
    unfold SRunF.xh
    have : ek.2 < 2 ^ (F.p + F.n) := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt this, Nat.add_zero]
  simp only [Function.comp_apply, SRunF.atom, hte, hW, kerF_getD _ _ (by rw [hlp]; exact hk), kerF_getD _ _ (by rw [hlh]; exact hr),
    h1, h2]
  rw [show F.xr * 2 ^ F.hb + F.tpl[ek.1].2.2 = F.tpl[ek.1].2.2 + 2 ^ F.hb * F.xr by ring,
    eq_split _ F.hb _ _ (by simp; omega) hr]
  ring

/-- **The factored run is the sum of its entries.** -/
theorem SRunF.valT_eq (F : SRunF) (hok : F.okB = true) (fa fy : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) (hy : ∀ z, fy z = eqAtF (b.drop F.n) z) :
    F.valT fa fy m b = (F.ents.map fun e => e.1 * (fa e.2.1 * (eqAtF m e.2.2.1 * eqAtF b e.2.2.2))).sum := by
  obtain rfl : fy = eqAtF (b.drop F.n) := funext hy
  have h0 := hok
  simp only [SRunF.okB, Bool.and_eq_true] at h0
  rw [SRunF.ents, ← SRun.valW_eq F.toSRun fa m b h0.1.1.1 hm hb]
  unfold SRunF.valT SRun.valW
  rw [F.initT_eq hok fa m hm]
  rfl

/-- PHIV4: the initial states with the row weight `eq(m.drop (p + n), r + 2^hb·xr)` read off a shared table (`fx`),
not a per-run kernel of `m[p+n, p+n+hb)` and an `eqAtF` of the rest. -/
def SRunF.initS (F : SRunF) (fa fx : ℕ → FE2) (m : List FE2) : Array (ℕ × FE2) :=
  let L := kerF (m.take F.p)
  let W := F.tpl.map fun t => t.1 * (fa t.2.1 * fx (t.2.2 + 2 ^ F.hb * F.xr))
  F.grp.map fun g => (g.1, g.2.foldl (fun s ek => s + W.getD ek.1 0 * L.getD ek.2 0) 0)

theorem SRunF.initS_eq (F : SRunF) (hok : F.okB = true) (fa fx : ℕ → FE2) (m : List FE2) (hm : m.length = 20)
    (hfx : ∀ z, fx z = eqAtF (m.drop (F.p + F.n)) z) : F.initS fa fx m = F.initT fa m := by
  simp only [SRunF.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨-, hl⟩, htr⟩, -⟩ := hok
  have hW : (F.tpl.map fun t => t.1 * (fa t.2.1 * fx (t.2.2 + 2 ^ F.hb * F.xr))) =
      F.tpl.map fun t => t.1 * (fa t.2.1 * ((kerF ((m.drop (F.p + F.n)).take F.hb)).getD t.2.2 0 *
        eqAtF ((m.drop (F.p + F.n)).drop F.hb) F.xr)) := by
    apply Array.map_congr_left
    intro t ht
    have hr : t.2.2 < 2 ^ F.hb := htr t (Array.mem_toList_iff.mpr ht)
    have hlh : ((m.drop (F.p + F.n)).take F.hb).length = F.hb := by simp; omega
    rw [hfx, eq_split _ F.hb _ _ (by simp; omega) hr, kerF_getD _ _ (by rw [hlh]; exact hr)]
  unfold SRunF.initS SRunF.initT
  simp only [hW]

/-! ## The automaton on `m2B` (MUL)

`KT.autoStepP2` and `KT.runAuto2` with `m2B` for `KT.m2` (`runAuto2B_eq`). -/

/-- A fixed factor and its reversed coordinates for repeated quadratic extension products. -/
structure PreparedField where
  re : UInt64
  im : UInt64
  revRe : UInt64
  revIm : UInt64

@[inline] def prepareField (a : FE2) : PreparedField :=
  ⟨a.re.val, a.im.val, rev64 a.re.val, rev64 a.im.val⟩

@[inline] def m2Prepared (a : PreparedField) (b : FE2) : FE2 :=
  let br := b.re.val
  let bi := b.im.val
  let rbr := rev64 br
  let rbi := rev64 bi
  let l0 := bmul64 a.re br
  let l1 := bmul64 a.im bi
  let lm := bmul64 (a.re ^^^ a.im) (br ^^^ bi)
  let h0 := bmul64 a.revRe rbr
  let h1 := bmul64 a.revIm rbi
  let hm := bmul64 (a.revRe ^^^ a.revIm) (rbr ^^^ rbi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨FK.reduce rl rh⟩,
    ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

theorem m2Prepared_eq (a b : FE2) : m2Prepared (prepareField a) b = m2B a b := rfl

theorem m2Prepared_comm (a b : FE2) : m2Prepared (prepareField a) b = m2B b a := by
  rw [m2Prepared_eq, m2B_eq, m2B_eq, Lvm.Typed.KT.m2_eq, Lvm.Typed.KT.m2_eq, mul_comm]


private theorem u64_shl_xor (x y k : UInt64) : (x ^^^ y) <<< k = (x <<< k) ^^^ (y <<< k) := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.shiftLeft_xor_distrib]

private theorem u64_shr_xor (x y k : UInt64) : (x ^^^ y) >>> k = (x >>> k) ^^^ (y >>> k) := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.ushiftRight_xor_distrib]

private theorem shl1_or_shr63 (x y : UInt64) : (x <<< 1) ||| (y >>> 63) = (x <<< 1) ^^^ (y >>> 63) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [BitVec.getLsbD_of_ge y.toBitVec (63 + i) (by omega)]
    simp

private theorem reduce_xor (a b c d : UInt64) :
    Lvm.FK.reduce (a ^^^ c) (b ^^^ d) = Lvm.FK.reduce a b ^^^ Lvm.FK.reduce c d := by
  unfold Lvm.FK.reduce
  simp only [u64_shr_xor, u64_shl_xor]
  ac_rfl

@[inline] def m2PreparedRight (a : FE2) (b : PreparedField) : FE2 := m2Prepared b a

theorem m2PreparedRight_eq (a b : FE2) : m2PreparedRight a (prepareField b) = m2B a b :=
  m2Prepared_comm b a

theorem m2Prepared_add_one (a x : FE2) :
    m2Prepared (prepareField (a2 1 a)) x = a2 x (m2Prepared (prepareField a) x) := by
  rw [m2Prepared_eq, m2Prepared_eq, m2B_eq, m2B_eq, Lvm.Typed.KT.m2_eq, Lvm.Typed.KT.m2_eq, a2_fun]
  dsimp only; ring

@[inline] def m2PreparedAdd2 (x : FE2) (p1 : PreparedField) (y : FE2) (p2 : PreparedField) : FE2 :=
  let xr := x.re.val; let xi := x.im.val
  let rxr := rev64 xr; let rxi := rev64 xi
  let l0a := bmul64 p1.re xr
  let l1a := bmul64 p1.im xi
  let lma := bmul64 (p1.re ^^^ p1.im) (xr ^^^ xi)
  let h0a := bmul64 p1.revRe rxr
  let h1a := bmul64 p1.revIm rxi
  let hma := bmul64 (p1.revRe ^^^ p1.revIm) (rxr ^^^ rxi)
  let yr := y.re.val; let yi := y.im.val
  let ryr := rev64 yr; let ryi := rev64 yi
  let l0 := l0a ^^^ bmul64 p2.re yr
  let l1 := l1a ^^^ bmul64 p2.im yi
  let lm := lma ^^^ bmul64 (p2.re ^^^ p2.im) (yr ^^^ yi)
  let h0 := h0a ^^^ bmul64 p2.revRe ryr
  let h1 := h1a ^^^ bmul64 p2.revIm ryi
  let hm := hma ^^^ bmul64 (p2.revRe ^^^ p2.revIm) (ryr ^^^ ryi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨Lvm.FK.reduce rl rh⟩,
    ⟨Lvm.FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

theorem m2PreparedAdd2_eq (x y : FE2) (p1 p2 : PreparedField) :
    m2PreparedAdd2 x p1 y p2 = a2 (m2PreparedRight x p1) (m2PreparedRight y p2) := by
  unfold m2PreparedAdd2 m2PreparedRight m2Prepared a2
  simp only [shl1_or_shr63]
  congr 1
  · congr 1
    rw [← reduce_xor]
    simp only [rev64_xor, shiftRight_one_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl
  · congr 1
    rw [← reduce_xor]
    simp only [rev64_xor, u64_shl_xor, u64_shr_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl

@[inline] def m2PreparedAdd3 (x : FE2) (p1 : PreparedField) (y : FE2) (p2 : PreparedField)
    (z : FE2) (p3 : PreparedField) : FE2 :=
  let xr := x.re.val; let xi := x.im.val
  let rxr := rev64 xr; let rxi := rev64 xi
  let l0a := bmul64 p1.re xr
  let l1a := bmul64 p1.im xi
  let lma := bmul64 (p1.re ^^^ p1.im) (xr ^^^ xi)
  let h0a := bmul64 p1.revRe rxr
  let h1a := bmul64 p1.revIm rxi
  let hma := bmul64 (p1.revRe ^^^ p1.revIm) (rxr ^^^ rxi)
  let yr := y.re.val; let yi := y.im.val
  let ryr := rev64 yr; let ryi := rev64 yi
  let l0b := l0a ^^^ bmul64 p2.re yr
  let l1b := l1a ^^^ bmul64 p2.im yi
  let lmb := lma ^^^ bmul64 (p2.re ^^^ p2.im) (yr ^^^ yi)
  let h0b := h0a ^^^ bmul64 p2.revRe ryr
  let h1b := h1a ^^^ bmul64 p2.revIm ryi
  let hmb := hma ^^^ bmul64 (p2.revRe ^^^ p2.revIm) (ryr ^^^ ryi)
  let zr := z.re.val; let zi := z.im.val
  let rzr := rev64 zr; let rzi := rev64 zi
  let l0 := l0b ^^^ bmul64 p3.re zr
  let l1 := l1b ^^^ bmul64 p3.im zi
  let lm := lmb ^^^ bmul64 (p3.re ^^^ p3.im) (zr ^^^ zi)
  let h0 := h0b ^^^ bmul64 p3.revRe rzr
  let h1 := h1b ^^^ bmul64 p3.revIm rzi
  let hm := hmb ^^^ bmul64 (p3.revRe ^^^ p3.revIm) (rzr ^^^ rzi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨Lvm.FK.reduce rl rh⟩,
    ⟨Lvm.FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

theorem m2PreparedAdd3_eq (x y z : FE2) (p1 p2 p3 : PreparedField) :
    m2PreparedAdd3 x p1 y p2 z p3 =
      a2 (m2PreparedRight x p1) (a2 (m2PreparedRight y p2) (m2PreparedRight z p3)) := by
  unfold m2PreparedAdd3 m2PreparedRight m2Prepared a2
  simp only [shl1_or_shr63]
  congr 1
  · congr 1
    rw [← reduce_xor, ← reduce_xor]
    simp only [rev64_xor, shiftRight_one_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl
  · congr 1
    rw [← reduce_xor, ← reduce_xor]
    simp only [rev64_xor, u64_shl_xor, u64_shr_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl

@[inline] def m2PreparedAdd4 (w : FE2) (p1 : PreparedField) (x : FE2) (p2 : PreparedField)
    (y : FE2) (p3 : PreparedField) (z : FE2) (p4 : PreparedField) : FE2 :=
  let wr := w.re.val; let wi := w.im.val
  let rwr := rev64 wr; let rwi := rev64 wi
  let l0a := bmul64 p1.re wr
  let l1a := bmul64 p1.im wi
  let lma := bmul64 (p1.re ^^^ p1.im) (wr ^^^ wi)
  let h0a := bmul64 p1.revRe rwr
  let h1a := bmul64 p1.revIm rwi
  let hma := bmul64 (p1.revRe ^^^ p1.revIm) (rwr ^^^ rwi)
  let xr := x.re.val; let xi := x.im.val
  let rxr := rev64 xr; let rxi := rev64 xi
  let l0b := l0a ^^^ bmul64 p2.re xr
  let l1b := l1a ^^^ bmul64 p2.im xi
  let lmb := lma ^^^ bmul64 (p2.re ^^^ p2.im) (xr ^^^ xi)
  let h0b := h0a ^^^ bmul64 p2.revRe rxr
  let h1b := h1a ^^^ bmul64 p2.revIm rxi
  let hmb := hma ^^^ bmul64 (p2.revRe ^^^ p2.revIm) (rxr ^^^ rxi)
  let yr := y.re.val; let yi := y.im.val
  let ryr := rev64 yr; let ryi := rev64 yi
  let l0c := l0b ^^^ bmul64 p3.re yr
  let l1c := l1b ^^^ bmul64 p3.im yi
  let lmc := lmb ^^^ bmul64 (p3.re ^^^ p3.im) (yr ^^^ yi)
  let h0c := h0b ^^^ bmul64 p3.revRe ryr
  let h1c := h1b ^^^ bmul64 p3.revIm ryi
  let hmc := hmb ^^^ bmul64 (p3.revRe ^^^ p3.revIm) (ryr ^^^ ryi)
  let zr := z.re.val; let zi := z.im.val
  let rzr := rev64 zr; let rzi := rev64 zi
  let l0 := l0c ^^^ bmul64 p4.re zr
  let l1 := l1c ^^^ bmul64 p4.im zi
  let lm := lmc ^^^ bmul64 (p4.re ^^^ p4.im) (zr ^^^ zi)
  let h0 := h0c ^^^ bmul64 p4.revRe rzr
  let h1 := h1c ^^^ bmul64 p4.revIm rzi
  let hm := hmc ^^^ bmul64 (p4.revRe ^^^ p4.revIm) (rzr ^^^ rzi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨Lvm.FK.reduce rl rh⟩,
    ⟨Lvm.FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

theorem m2PreparedAdd4_eq (w x y z : FE2) (p1 p2 p3 p4 : PreparedField) :
    m2PreparedAdd4 w p1 x p2 y p3 z p4 =
      a2 (a2 (m2PreparedRight w p1) (m2PreparedRight x p2))
        (a2 (m2PreparedRight y p3) (m2PreparedRight z p4)) := by
  unfold m2PreparedAdd4 m2PreparedRight m2Prepared a2
  simp only [shl1_or_shr63]
  congr 1
  · congr 1
    rw [← reduce_xor, ← reduce_xor, ← reduce_xor]
    simp only [rev64_xor, shiftRight_one_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl
  · congr 1
    rw [← reduce_xor, ← reduce_xor, ← reduce_xor]
    simp only [rev64_xor, u64_shl_xor, u64_shr_xor]
    refine congrArg₂ Lvm.FK.reduce ?_ ?_ <;> ac_rfl

@[inline] def m2PreparedAddLeft (x : FE2) (p : PreparedField) (y : FE2) : FE2 :=
  let br := y.re.val
  let bi := y.im.val
  let rbr := rev64 br
  let rbi := rev64 bi
  let l0 := bmul64 p.re br
  let l1 := bmul64 p.im bi
  let lm := bmul64 (p.re ^^^ p.im) (br ^^^ bi)
  let h0 := bmul64 p.revRe rbr
  let h1 := bmul64 p.revIm rbi
  let hm := bmul64 (p.revRe ^^^ p.revIm) (rbr ^^^ rbi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨FK.reduce rl rh ^^^ x.re.val⟩,
    ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63))) ^^^ x.im.val⟩⟩

theorem m2PreparedAddLeft_eq (x : FE2) (p : PreparedField) (y : FE2) :
    m2PreparedAddLeft x p y = a2 x (m2Prepared p y) := by
  unfold m2PreparedAddLeft m2Prepared a2
  dsimp only
  congr 1 <;> congr 1 <;> exact UInt64.xor_comm _ _

@[noinline] private def m2Prepared_ni (a : @& PreparedField) (b : @& FE2) : FE2 := m2Prepared a b
@[noinline] private def m2PreparedRight_ni (a : @& FE2) (b : @& PreparedField) : FE2 := m2PreparedRight a b
@[noinline] private def m2PreparedAdd2_ni (x : @& FE2) (p1 : @& PreparedField) (y : @& FE2) (p2 : @& PreparedField) : FE2 :=
  m2PreparedAdd2 x p1 y p2
@[noinline] private def m2PreparedAdd3_ni (x : @& FE2) (p1 : @& PreparedField) (y : @& FE2) (p2 : @& PreparedField)
    (z : @& FE2) (p3 : @& PreparedField) : FE2 :=
  m2PreparedAdd3 x p1 y p2 z p3
@[noinline] private def m2PreparedAdd4_ni (w : @& FE2) (p1 : @& PreparedField) (x : @& FE2) (p2 : @& PreparedField)
    (y : @& FE2) (p3 : @& PreparedField) (z : @& FE2) (p4 : @& PreparedField) : FE2 :=
  m2PreparedAdd4 w p1 x p2 y p3 z p4
@[noinline] private def m2PairVal (py : @& PreparedField) (v0 v1 : @& FE2) : FE2 :=
  m2PreparedAddLeft v0 py (a2 v0 v1)
@[noinline] private def m2PairStep (px py : @& PreparedField) (v0 v1 : @& FE2) : FE2 :=
  m2Prepared px (m2PreparedAddLeft v0 py (a2 v0 v1))
@[noinline] private def m2MergeSame (px : @& PreparedField) (a b : @& FE2) : FE2 :=
  m2PreparedAddLeft a px (a2 a b)

private theorem m2Prepared_ni_eq (a : PreparedField) (b : FE2) : m2Prepared_ni a b = m2Prepared a b := rfl
private theorem m2PreparedRight_ni_eq (a : FE2) (b : PreparedField) :
    m2PreparedRight_ni a b = m2PreparedRight a b := rfl
private theorem m2PreparedAdd2_ni_eq (x : FE2) (p1 : PreparedField) (y : FE2) (p2 : PreparedField) :
    m2PreparedAdd2_ni x p1 y p2 = m2PreparedAdd2 x p1 y p2 := rfl
private theorem m2PreparedAdd3_ni_eq (x : FE2) (p1 : PreparedField) (y : FE2) (p2 : PreparedField)
    (z : FE2) (p3 : PreparedField) :
    m2PreparedAdd3_ni x p1 y p2 z p3 = m2PreparedAdd3 x p1 y p2 z p3 := rfl
private theorem m2PreparedAdd4_ni_eq (w : FE2) (p1 : PreparedField) (x : FE2) (p2 : PreparedField)
    (y : FE2) (p3 : PreparedField) (z : FE2) (p4 : PreparedField) :
    m2PreparedAdd4_ni w p1 x p2 y p3 z p4 = m2PreparedAdd4 w p1 x p2 y p3 z p4 := rfl
private theorem m2PairVal_eq (py : PreparedField) (v0 v1 : FE2) :
    m2PairVal py v0 v1 = a2 v0 (m2Prepared py (a2 v0 v1)) :=
  m2PreparedAddLeft_eq v0 py (a2 v0 v1)
private theorem m2PairStep_eq (px py : PreparedField) (v0 v1 : FE2) :
    m2PairStep px py v0 v1 = m2Prepared px (a2 v0 (m2Prepared py (a2 v0 v1))) := by
  unfold m2PairStep; rw [m2PreparedAddLeft_eq]
private theorem m2MergeSame_eq (px : PreparedField) (a b : FE2) :
    m2MergeSame px a b = a2 a (m2Prepared px (a2 a b)) :=
  m2PreparedAddLeft_eq a px (a2 a b)

private def autoHalfGo (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size)
    (ts : Array ℕ) (xs : Array FE2) (ks : ByteArray) : Array ℕ × Array FE2 × ByteArray :=
  if hi : i < n then
    let c := cs[i]
    let v := vs[i]
    let d := c + sh
    if d &&& 1 == 0 then
      let pair := if hi1 : i + 1 < n then cs[i + 1] == c + 1 else false
      if hp : pair then
        have hi1' : i + 1 < n := by
          dsimp only [pair] at hp; split at hp <;> [assumption; simp at hp]
        let v' := vs[i + 1]
        autoHalfGo cs vs prepY sh n (i + 2) hcs hvs (ts.push (d >>> 1))
          (xs.push (a2 v (m2Prepared prepY (a2 v v')))) (ks.push (2 : UInt8))
      else
        autoHalfGo cs vs prepY sh n (i + 1) hcs hvs (ts.push (d >>> 1)) (xs.push v) (ks.push (0 : UInt8))
    else
      autoHalfGo cs vs prepY sh n (i + 1) hcs hvs (ts.push (d >>> 1)) (xs.push v) (ks.push (1 : UInt8))
  else (ts, xs, ks)
termination_by n - i

private def autoMergeGo (prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 : PreparedField)
    (ta tb : Array ℕ) (va vb : Array FE2) (ka kb : ByteArray)
    (hva : ta.size ≤ va.size) (hvb : tb.size ≤ vb.size)
    (hka : ta.size ≤ ka.size) (hkb : tb.size ≤ kb.size)
    (i j : ℕ) (oc : Array ℕ) (ov : Array FE2) : Array ℕ × Array FE2 :=
  if hi : i < ta.size then
    if hj : j < tb.size then
      let a := ta[i]
      let b := tb[j]
      if a < b then
        let x := va[i]
        let k := ka[i]
        autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) j
          (oc.push a)
          (ov.push (if k == 2 then m2Prepared prepX1 x
            else m2PreparedRight x (if k == 0 then prep00 else prep01)))
      else if b < a then
        let x := vb[j]
        let k := kb[j]
        autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb i (j + 1)
          (oc.push b)
          (ov.push (if k == 2 then m2Prepared prepX x
            else m2PreparedRight x (if k == 0 then prep10 else prep11)))
      else
        let x := va[i]
        let y := vb[j]
        let k := ka[i]
        let k' := kb[j]
        let v :=
          if k != 2 && k' != 2 then
            m2PreparedAdd2 x (if k == 0 then prep00 else prep01) y (if k' == 0 then prep10 else prep11)
          else
            let A := if k == 2 then x else if k == 0 then m2Prepared prepY1 x else m2Prepared prepY x
            let B := if k' == 2 then y else if k' == 0 then m2Prepared prepY1 y else m2Prepared prepY y
            a2 A (m2Prepared prepX (a2 A B))
        autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) (j + 1)
          (oc.push a) (ov.push v)
    else
      let a := ta[i]
      let x := va[i]
      let k := ka[i]
      autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) j
        (oc.push a)
        (ov.push (if k == 2 then m2Prepared prepX1 x
          else m2PreparedRight x (if k == 0 then prep00 else prep01)))
  else if hj : j < tb.size then
    let b := tb[j]
    let x := vb[j]
    let k := kb[j]
    autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb i (j + 1)
      (oc.push b)
      (ov.push (if k == 2 then m2Prepared prepX x
        else m2PreparedRight x (if k == 0 then prep10 else prep11)))
  else (oc, ov)
termination_by (ta.size - i) + (tb.size - j)

@[inline] private def pick2 {α : Type} (i : ℕ) (a b : α) : α :=
  if i == 0 then a else b

private def autoMerge2Go (prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 : @& PreparedField)
    (lenA lenB : ℕ) (t0a t0b : ℕ) (v0a v0b : @& FE2) (k0a k0b : ℕ)
    (t1a t1b : ℕ) (v1a v1b : @& FE2) (k1a k1b : ℕ)
    (i j : ℕ) (oc : Array ℕ) (ov : Array FE2) : Array ℕ × Array FE2 :=
  if i < lenA || j < lenB then
    let a := pick2 i t0a t0b
    let b := pick2 j t1a t1b
    if j ≥ lenB || (i < lenA && a < b) then
      let x := pick2 i v0a v0b
      let k := pick2 i k0a k0b
      autoMerge2Go prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b
        (i + 1) j (oc.push a)
        (ov.push (if k == 2 then m2Prepared_ni prepX1 x
          else m2PreparedRight_ni x (if k == 0 then prep00 else prep01)))
    else if i ≥ lenA || b < a then
      let x := pick2 j v1a v1b
      let k := pick2 j k1a k1b
      autoMerge2Go prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b
        i (j + 1) (oc.push b)
        (ov.push (if k == 2 then m2Prepared_ni prepX x
          else m2PreparedRight_ni x (if k == 0 then prep10 else prep11)))
    else
      let x := pick2 i v0a v0b
      let y := pick2 j v1a v1b
      let k := pick2 i k0a k0b
      let k' := pick2 j k1a k1b
      let v :=
        if k != 2 && k' != 2 then
          m2PreparedAdd2_ni x (if k == 0 then prep00 else prep01) y (if k' == 0 then prep10 else prep11)
        else
          let A := if k == 2 then x else if k == 0 then m2Prepared_ni prepY1 x else m2Prepared_ni prepY x
          let B := if k' == 2 then y else if k' == 0 then m2Prepared_ni prepY1 y else m2Prepared_ni prepY y
          m2MergeSame prepX A B
      autoMerge2Go prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b
        (i + 1) (j + 1) (oc.push a) (ov.push v)
  else (oc, ov)
termination_by (lenA - i) + (lenB - j)
decreasing_by
  all_goals
    simp_wf
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
    omega

private theorem autoHalfGo_sizes (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    ∀ d i ts xs ks, n - i = d → ts.size = xs.size → ts.size = ks.size →
      let r := autoHalfGo cs vs prepY sh n i hcs hvs ts xs ks
      r.1.size = r.2.1.size ∧ r.1.size = r.2.2.size := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i ts xs ks hd hx hk
    dsimp only
    by_cases hi : i < n
    · rw [autoHalfGo, dite_eq_left hi]
      dsimp only
      by_cases hev : ((cs[i] + sh) &&& 1 == 0) = true
      · rw [ite_eq_left hev]
        by_cases hp : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
        · rw [dite_eq_left hp]
          exact ih (n - (i + 2)) (by omega) (i + 2) _ _ _ rfl
            (by rw [Array.size_push, Array.size_push, hx])
            (by rw [Array.size_push, ByteArray.size_push, hk])
        · rw [dite_eq_right hp]
          exact ih (n - (i + 1)) (by omega) (i + 1) _ _ _ rfl
            (by rw [Array.size_push, Array.size_push, hx])
            (by rw [Array.size_push, ByteArray.size_push, hk])
      · rw [ite_eq_right hev]
        exact ih (n - (i + 1)) (by omega) (i + 1) _ _ _ rfl
          (by rw [Array.size_push, Array.size_push, hx])
          (by rw [Array.size_push, ByteArray.size_push, hk])
    · rw [autoHalfGo, dite_eq_right hi]
      exact ⟨hx, hk⟩

/-- Precomputed per-`(rxk, ryk)` field elements and `PreparedField` tables for `autoStepP2BPre`. -/
structure StepPre where
  rxk : FE2
  ryk : FE2
  e00 : FE2
  e01 : FE2
  e10 : FE2
  e11 : FE2
  prepX : PreparedField
  prepX1 : PreparedField
  prepY : PreparedField
  prepY1 : PreparedField
  prep00 : PreparedField
  prep01 : PreparedField
  prep10 : PreparedField
  prep11 : PreparedField

@[inline] def mkStepPre (rxk ryk : FE2) : StepPre :=
  let p := m2B rxk ryk
  let e00 := a2 (a2 (a2 1 rxk) ryk) p
  let e01 := a2 ryk p
  let e10 := a2 rxk p
  let e11 := p
  { rxk, ryk, e00, e01, e10, e11,
    prepX := prepareField rxk, prepX1 := prepareField (a2 1 rxk),
    prepY := prepareField ryk, prepY1 := prepareField (a2 1 ryk),
    prep00 := prepareField e00, prep01 := prepareField e01,
    prep10 := prepareField e10, prep11 := prepareField e11 }

/-- Two-cursor direct merge over `(cs, vs)` eliminating `autoHalfGo` and all 6 temporary `ha`/`hb` arrays. -/
private def autoMergeDirectGo (sp : @& StepPre) (cs : @& Array ℕ) (vs : @& Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size)
    (i j : ℕ) (oc : Array ℕ) (ov : Array FE2) : Array ℕ × Array FE2 :=
  if hi : i < n then
    let c0 := cs[i]
    let a := c0 >>> 1
    if hj : j < n then
      let c1 := cs[j]
      let d1 := c1 + R
      let b := d1 >>> 1
      if a < b then
        let v0 := vs[i]
        let evenA := (c0 &&& 1) == 0
        if pairA : (evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)) then
          have hi1 : i + 1 < n := by by_contra hno; simp [hno] at pairA
          autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) j (oc.push a)
            (ov.push (m2PreparedAdd2_ni v0 sp.prep00 vs[i + 1] sp.prep01))
        else
          autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) j (oc.push a)
            (ov.push (m2PreparedRight_ni v0 (if evenA then sp.prep00 else sp.prep01)))
      else if b < a then
        let v1 := vs[j]
        let evenB := (d1 &&& 1) == 0
        if pairB : (evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)) then
          have hj1 : j + 1 < n := by by_contra hno; simp [hno] at pairB
          autoMergeDirectGo sp cs vs n R hcs hvs i (j + 2) (oc.push b)
            (ov.push (m2PreparedAdd2_ni v1 sp.prep10 vs[j + 1] sp.prep11))
        else
          autoMergeDirectGo sp cs vs n R hcs hvs i (j + 1) (oc.push b)
            (ov.push (m2PreparedRight_ni v1 (if evenB then sp.prep10 else sp.prep11)))
      else
        let v0 := vs[i]
        let v1 := vs[j]
        let evenA := (c0 &&& 1) == 0
        let evenB := (d1 &&& 1) == 0
        let pairA := evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)
        let pairB := evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)
        if hpA : pairA then
          have hi1 : i + 1 < n := by by_contra hno; simp [pairA, hno] at hpA
          if hpB : pairB then
            have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
            autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 2) (oc.push a)
              (ov.push (m2PreparedAdd4_ni v0 sp.prep00 vs[i + 1] sp.prep01 v1 sp.prep10 vs[j + 1] sp.prep11))
          else
            autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 1) (oc.push a)
              (ov.push (m2PreparedAdd3_ni v0 sp.prep00 vs[i + 1] sp.prep01
                v1 (if evenB then sp.prep10 else sp.prep11)))
        else if hpB : pairB then
          have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
          autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 2) (oc.push a)
            (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
              v1 sp.prep10 vs[j + 1] sp.prep11))
        else
          let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
            v1 (if evenB then sp.prep10 else sp.prep11)
          autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 1) (oc.push a) (ov.push v)
    else
      let v0 := vs[i]
      let evenA := (c0 &&& 1) == 0
      if pairA : (evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)) then
        have hi1 : i + 1 < n := by by_contra hno; simp [hno] at pairA
        autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) j (oc.push a)
          (ov.push (m2PreparedAdd2_ni v0 sp.prep00 vs[i + 1] sp.prep01))
      else
        autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) j (oc.push a)
          (ov.push (m2PreparedRight_ni v0 (if evenA then sp.prep00 else sp.prep01)))
  else if hj : j < n then
    let c1 := cs[j]
    let d1 := c1 + R
    let b := d1 >>> 1
    let v1 := vs[j]
    let evenB := (d1 &&& 1) == 0
    if pairB : (evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)) then
      have hj1 : j + 1 < n := by by_contra hno; simp [hno] at pairB
      autoMergeDirectGo sp cs vs n R hcs hvs i (j + 2) (oc.push b)
        (ov.push (m2PreparedAdd2_ni v1 sp.prep10 vs[j + 1] sp.prep11))
    else
      autoMergeDirectGo sp cs vs n R hcs hvs i (j + 1) (oc.push b)
        (ov.push (m2PreparedRight_ni v1 (if evenB then sp.prep10 else sp.prep11)))
  else (oc, ov)
termination_by (n - i) + (n - j)

private theorem str_usize_toNat_ofNat_lt (n : ℕ) (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  exact @USize.toNat_ofNat_of_lt n (Nat.lt_of_lt_of_le h hs)

private theorem str_usize_toNat_one : (1 : USize).toNat = 1 :=
  str_usize_toNat_ofNat_lt 1 (by decide)

private theorem str_usize_toNat_two : (2 : USize).toNat = 2 :=
  str_usize_toNat_ofNat_lt 2 (by decide)

private theorem str_usize_toNat_add_one (a : USize) (h : a.toNat + 1 < 4294967296) :
    (a + 1).toNat = a.toNat + 1 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, str_usize_toNat_one, Nat.mod_eq_of_lt (by change a.toNat + 1 < USize.size; omega)]

private theorem str_usize_toNat_add_two (a : USize) (h : a.toNat + 2 < 4294967296) :
    (a + 2).toNat = a.toNat + 2 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, str_usize_toNat_two, Nat.mod_eq_of_lt (by change a.toNat + 2 < USize.size; omega)]

private theorem str_usize_toNat_add (a b : USize) (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by change a.toNat + b.toNat < USize.size; omega)]

private theorem str_usize_toNat_shr1 (a : USize) : (a >>> 1).toNat = a.toNat >>> 1 := by
  have hs : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by simpa [USize.size] using USize.le_size
  have hnb : 32 ≤ System.Platform.numBits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs
  rw [USize.toNat_shiftRight, str_usize_toNat_one, Nat.mod_eq_of_lt (by omega)]

private theorem str_u_and1_beq0 (x : USize) (n : ℕ) (hx : x.toNat = n) :
    ((x &&& 1) == 0) = ((n &&& 1) == 0) := by
  have hand : (x &&& 1).toNat = n &&& 1 := by
    rw [USize.toNat_and, str_usize_toNat_one, hx]
  by_cases h0 : (x &&& 1).toNat = 0
  · have hb1 : (x &&& 1) = 0 := USize.toNat_inj.mp (by rw [h0, USize.toNat_zero])
    have hb2 : n &&& 1 = 0 := by rw [← hand, h0]
    simp [hb1, hb2]
  · have hb1 : (x &&& 1) ≠ 0 := fun h => h0 (by rw [h, USize.toNat_zero])
    have hb2 : n &&& 1 ≠ 0 := by rw [← hand]; exact h0
    rw [beq_eq_false_iff_ne.mpr hb1, beq_eq_false_iff_ne.mpr hb2]

private theorem str_u_pair_beq (cs : Array ℕ) (i nU : USize) (n : ℕ) (hnU : nU.toNat = n)
    (hn32 : n < 268435456) (hiU : i.toNat ≤ n) (hcs : n ≤ cs.size)
    (c0U : USize) (c0 : ℕ) (hc0 : c0 < 268435456) (hc0U : c0U.toNat = c0) :
    (if hi1 : i + 1 < nU then
        let c01 := cs.uget (i + 1) (by
          have hi1' : (i + 1).toNat = i.toNat + 1 := str_usize_toNat_add_one i (by omega)
          have hlt : (i + 1).toNat < nU.toNat := USize.lt_iff_toNat_lt.mp hi1
          omega)
        if hc01 : c01 < 268435457 then USize.ofNat c01 == c0U + 1 else false
      else false) =
      (if hi1 : i.toNat + 1 < n then cs[i.toNat + 1]'(by omega) == c0 + 1 else false) := by
  have hi1n : (i + 1).toNat = i.toNat + 1 := str_usize_toNat_add_one i (by omega)
  have hc0p1 : (c0U + 1).toNat = c0 + 1 := by
    rw [str_usize_toNat_add_one c0U (by omega), hc0U]
  by_cases hi1 : i.toNat + 1 < n
  · have hi1U : i + 1 < nU := USize.lt_iff_toNat_lt.mpr (by rw [hi1n, hnU]; exact hi1)
    rw [dite_eq_left hi1U, dite_eq_left hi1]
    dsimp only [Array.uget]
    simp only [hi1n]
    set c01 := cs[i.toNat + 1]'(by omega)
    by_cases hc01 : c01 < 268435457
    · rw [dite_eq_left hc01]
      have hc01U : (USize.ofNat c01).toNat = c01 := str_usize_toNat_ofNat_lt c01 (by omega)
      by_cases heq : c01 = c0 + 1
      · have heqU : USize.ofNat c01 = c0U + 1 := USize.toNat_inj.mp (by rw [hc01U, hc0p1, heq])
        rw [beq_iff_eq.mpr heqU, beq_iff_eq.mpr heq]
      · have hneU : USize.ofNat c01 ≠ c0U + 1 := fun h => heq (by
          have := congrArg USize.toNat h; rw [hc01U, hc0p1] at this; exact this)
        rw [beq_eq_false_iff_ne.mpr hneU, beq_eq_false_iff_ne.mpr heq]
    · rw [dite_eq_right hc01]
      have hne : c01 ≠ c0 + 1 := by omega
      rw [beq_eq_false_iff_ne.mpr hne]
  · have hi1U : ¬ (i + 1 < nU) := fun h => hi1 (by
      have := USize.lt_iff_toNat_lt.mp h; rw [hi1n, hnU] at this; exact this)
    rw [dite_eq_right hi1U, dite_eq_right hi1]

/-- Two-cursor direct merge over `(cs, vs)` in `USize` coordinates and indices (`n, R, cs[k] < 268435456`). -/
private def autoMergeDirectUGo (sp : @& StepPre) (cs : @& Array ℕ) (vs : @& Array FE2)
    (n R : ℕ) (nU RU : USize) (hnU : nU.toNat = n) (hRU : RU.toNat = R)
    (hn32 : n < 268435456) (hR32 : R < 268435456)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size)
    (i j : USize) (hiU : i.toNat ≤ n) (hjU : j.toNat ≤ n)
    (oc : Array ℕ) (ov : Array FE2) : Array ℕ × Array FE2 :=
  if hi : i < nU then
    have hiN : i.toNat < n := by
      have h1 := USize.lt_iff_toNat_lt.mp hi; rw [hnU] at h1; exact h1
    have hi1_lt : (i + 1).toNat = i.toNat + 1 := str_usize_toNat_add_one i (by omega)
    let c0 := cs.uget i (by omega)
    if hc0 : c0 < 268435456 then
      let c0U := USize.ofNat c0
      let aU := c0U >>> 1
      let a := aU.toNat
      if hj : j < nU then
        have hjN : j.toNat < n := by
          have h1 := USize.lt_iff_toNat_lt.mp hj; rw [hnU] at h1; exact h1
        have hj1_lt : (j + 1).toNat = j.toNat + 1 := str_usize_toNat_add_one j (by omega)
        let c1 := cs.uget j (by omega)
        if hc1 : c1 < 268435456 then
          let c1U := USize.ofNat c1
          let d1U := c1U + RU
          let bU := d1U >>> 1
          let b := bU.toNat
          if aU < bU then
            let v0 := vs.uget i (by omega)
            let evenA := (c0U &&& 1) == 0
            if pairA : (evenA && (if hi1 : i + 1 < nU then
                let c01 := cs.uget (i + 1) (by
                  have hlt := USize.lt_iff_toNat_lt.mp hi1; rw [hnU] at hlt; omega)
                if hc01 : c01 < 268435457 then USize.ofNat c01 == c0U + 1 else false
              else false)) then
              have hi1U : i + 1 < nU := by by_contra hno; simp [hno] at pairA
              have hi1N : (i + 1).toNat < n := by
                have h1 := USize.lt_iff_toNat_lt.mp hi1U; rw [hnU] at h1; exact h1
              have hi2_eq : (i + 2).toNat = i.toNat + 2 := str_usize_toNat_add_two i (by omega)
              have hi2_le : (i + 2).toNat ≤ n := by rw [hi2_eq]; omega
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 2) j hi2_le hjU
                (oc.push a) (ov.push (m2PreparedAdd2_ni v0 sp.prep00 (vs.uget (i + 1) (by omega)) sp.prep01))
            else
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 1) j (by omega) hjU
                (oc.push a) (ov.push (m2PreparedRight_ni v0 (if evenA then sp.prep00 else sp.prep01)))
          else if bU < aU then
            let v1 := vs.uget j (by omega)
            let evenB := (d1U &&& 1) == 0
            if pairB : (evenB && (if hj1 : j + 1 < nU then
                let c11 := cs.uget (j + 1) (by
                  have hlt := USize.lt_iff_toNat_lt.mp hj1; rw [hnU] at hlt; omega)
                if hc11 : c11 < 268435457 then USize.ofNat c11 == c1U + 1 else false
              else false)) then
              have hj1U : j + 1 < nU := by by_contra hno; simp [hno] at pairB
              have hj1N : (j + 1).toNat < n := by
                have h1 := USize.lt_iff_toNat_lt.mp hj1U; rw [hnU] at h1; exact h1
              have hj2_eq : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
              have hj2_le : (j + 2).toNat ≤ n := by rw [hj2_eq]; omega
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs i (j + 2) hiU hj2_le
                (oc.push b) (ov.push (m2PreparedAdd2_ni v1 sp.prep10 (vs.uget (j + 1) (by omega)) sp.prep11))
            else
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs i (j + 1) hiU (by omega)
                (oc.push b) (ov.push (m2PreparedRight_ni v1 (if evenB then sp.prep10 else sp.prep11)))
          else
            let v0 := vs.uget i (by omega)
            let v1 := vs.uget j (by omega)
            let evenA := (c0U &&& 1) == 0
            let evenB := (d1U &&& 1) == 0
            let pairA := evenA && (if hi1 : i + 1 < nU then
              let c01 := cs.uget (i + 1) (by
                have hlt := USize.lt_iff_toNat_lt.mp hi1; rw [hnU] at hlt; omega)
              if hc01 : c01 < 268435457 then USize.ofNat c01 == c0U + 1 else false
            else false)
            let pairB := evenB && (if hj1 : j + 1 < nU then
              let c11 := cs.uget (j + 1) (by
                have hlt := USize.lt_iff_toNat_lt.mp hj1; rw [hnU] at hlt; omega)
              if hc11 : c11 < 268435457 then USize.ofNat c11 == c1U + 1 else false
            else false)
            if hpA : pairA then
              have hi1U : i + 1 < nU := by by_contra hno; simp [pairA, hno] at hpA
              have hi1N : (i + 1).toNat < n := by
                have h1 := USize.lt_iff_toNat_lt.mp hi1U; rw [hnU] at h1; exact h1
              have hi2_eq : (i + 2).toNat = i.toNat + 2 := str_usize_toNat_add_two i (by omega)
              have hi2_le : (i + 2).toNat ≤ n := by rw [hi2_eq]; omega
              if hpB : pairB then
                have hj1U : j + 1 < nU := by by_contra hno; simp [pairB, hno] at hpB
                have hj1N : (j + 1).toNat < n := by
                  have h1 := USize.lt_iff_toNat_lt.mp hj1U; rw [hnU] at h1; exact h1
                have hj2_le : (j + 2).toNat ≤ n := by
                  rw [str_usize_toNat_add_two j (by omega)]; omega
                autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 2) (j + 2) hi2_le hj2_le
                  (oc.push a)
                  (ov.push (m2PreparedAdd4_ni v0 sp.prep00 (vs.uget (i + 1) (by omega)) sp.prep01
                    v1 sp.prep10 (vs.uget (j + 1) (by omega)) sp.prep11))
              else
                autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 2) (j + 1) hi2_le (by omega)
                  (oc.push a)
                  (ov.push (m2PreparedAdd3_ni v0 sp.prep00 (vs.uget (i + 1) (by omega)) sp.prep01
                    v1 (if evenB then sp.prep10 else sp.prep11)))
            else if hpB : pairB then
              have hj1U : j + 1 < nU := by by_contra hno; simp [pairB, hno] at hpB
              have hj1N : (j + 1).toNat < n := by
                have h1 := USize.lt_iff_toNat_lt.mp hj1U; rw [hnU] at h1; exact h1
              have hj2_eq : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
              have hj2_le : (j + 2).toNat ≤ n := by rw [hj2_eq]; omega
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 1) (j + 2) (by omega) hj2_le
                (oc.push a)
                (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
                  v1 sp.prep10 (vs.uget (j + 1) (by omega)) sp.prep11))
            else
              let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
                v1 (if evenB then sp.prep10 else sp.prep11)
              autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 1) (j + 1) (by omega) (by omega)
                (oc.push a) (ov.push v)
        else
          autoMergeDirectGo sp cs vs n R hcs hvs i.toNat j.toNat oc ov
      else
        let v0 := vs.uget i (by omega)
        let evenA := (c0U &&& 1) == 0
        if pairA : (evenA && (if hi1 : i + 1 < nU then
            let c01 := cs.uget (i + 1) (by
              have hlt := USize.lt_iff_toNat_lt.mp hi1; rw [hnU] at hlt; omega)
            if hc01 : c01 < 268435457 then USize.ofNat c01 == c0U + 1 else false
          else false)) then
          have hi1U : i + 1 < nU := by by_contra hno; simp [hno] at pairA
          have hi1N : (i + 1).toNat < n := by
            have h1 := USize.lt_iff_toNat_lt.mp hi1U; rw [hnU] at h1; exact h1
          have hi2_le : (i + 2).toNat ≤ n := by
            rw [str_usize_toNat_add_two i (by omega)]; omega
          autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 2) j hi2_le hjU
            (oc.push a) (ov.push (m2PreparedAdd2_ni v0 sp.prep00 (vs.uget (i + 1) (by omega)) sp.prep01))
        else
          autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs (i + 1) j (by omega) hjU
            (oc.push a) (ov.push (m2PreparedRight_ni v0 (if evenA then sp.prep00 else sp.prep01)))
    else
      autoMergeDirectGo sp cs vs n R hcs hvs i.toNat j.toNat oc ov
  else if hj : j < nU then
    have hjN : j.toNat < n := by
      have h1 := USize.lt_iff_toNat_lt.mp hj; rw [hnU] at h1; exact h1
    have hj1_lt : (j + 1).toNat = j.toNat + 1 := str_usize_toNat_add_one j (by omega)
    let c1 := cs.uget j (by omega)
    if hc1 : c1 < 268435456 then
      let c1U := USize.ofNat c1
      let d1U := c1U + RU
      let bU := d1U >>> 1
      let b := bU.toNat
      let v1 := vs.uget j (by omega)
      let evenB := (d1U &&& 1) == 0
      if pairB : (evenB && (if hj1 : j + 1 < nU then
          let c11 := cs.uget (j + 1) (by
            have hlt := USize.lt_iff_toNat_lt.mp hj1; rw [hnU] at hlt; omega)
          if hc11 : c11 < 268435457 then USize.ofNat c11 == c1U + 1 else false
        else false)) then
        have hj1U : j + 1 < nU := by by_contra hno; simp [hno] at pairB
        have hj1N : (j + 1).toNat < n := by
          have h1 := USize.lt_iff_toNat_lt.mp hj1U; rw [hnU] at h1; exact h1
        have hj2_le : (j + 2).toNat ≤ n := by
          rw [str_usize_toNat_add_two j (by omega)]; omega
        autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs i (j + 2) hiU hj2_le
          (oc.push b) (ov.push (m2PreparedAdd2_ni v1 sp.prep10 (vs.uget (j + 1) (by omega)) sp.prep11))
      else
        autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs i (j + 1) hiU (by omega)
          (oc.push b) (ov.push (m2PreparedRight_ni v1 (if evenB then sp.prep10 else sp.prep11)))
    else
      autoMergeDirectGo sp cs vs n R hcs hvs i.toNat j.toNat oc ov
  else (oc, ov)
termination_by (n - i.toNat) + (n - j.toNat)
decreasing_by
  all_goals
    simp_wf
    have hsz : (4294967296 : ℕ) ≤ 2 ^ System.Platform.numBits := by
      simpa [USize.size] using USize.le_size
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem autoMergeDirectUGo_eq (sp : StepPre) (cs : Array ℕ) (vs : Array FE2)
    (n R : ℕ) (nU RU : USize) (hnU : nU.toNat = n) (hRU : RU.toNat = R)
    (hn32 : n < 268435456) (hR32 : R < 268435456)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    ∀ (d : ℕ) (i j : USize) (hiU : i.toNat ≤ n) (hjU : j.toNat ≤ n) (oc : Array ℕ) (ov : Array FE2),
      (n - i.toNat) + (n - j.toNat) = d →
      autoMergeDirectUGo sp cs vs n R nU RU hnU hRU hn32 hR32 hcs hvs i j hiU hjU oc ov =
        autoMergeDirectGo sp cs vs n R hcs hvs i.toNat j.toNat oc ov := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hiU hjU oc ov hd
    rw [autoMergeDirectUGo, autoMergeDirectGo]
    by_cases hi : i.toNat < n
    · have hi_u : i < nU := USize.lt_iff_toNat_lt.mpr (by rw [hnU]; exact hi)
      rw [dite_eq_left hi_u, dite_eq_left hi]
      dsimp only [Array.uget]
      by_cases hc0 : cs[i.toNat]'(by omega) < 268435456
      · rw [dite_eq_left hc0]
        have hc0U : (USize.ofNat (cs[i.toNat]'(by omega))).toNat = cs[i.toNat]'(by omega) :=
          str_usize_toNat_ofNat_lt _ (by omega)
        have haU : ((USize.ofNat (cs[i.toNat]'(by omega))) >>> 1).toNat = (cs[i.toNat]'(by omega)) >>> 1 := by
          rw [str_usize_toNat_shr1, hc0U]
        have hevA : (((USize.ofNat (cs[i.toNat]'(by omega))) &&& 1) == 0) =
            ((cs[i.toNat]'(by omega) &&& 1) == 0) :=
          str_u_and1_beq0 (USize.ofNat (cs[i.toNat]'(by omega))) (cs[i.toNat]'(by omega)) hc0U
        have hpA : (if hi1 : i + 1 < nU then
              let c01 := cs[(i + 1).toNat]'(by
                have hi1' := str_usize_toNat_add_one i (by omega)
                have hlt := USize.lt_iff_toNat_lt.mp hi1; rw [hnU] at hlt; omega)
              if hc01 : c01 < 268435457 then USize.ofNat c01 == USize.ofNat (cs[i.toNat]'(by omega)) + 1 else false
            else false) =
            (if hi1 : i.toNat + 1 < n then cs[i.toNat + 1]'(by omega) == cs[i.toNat]'(by omega) + 1 else false) :=
          str_u_pair_beq cs i nU n hnU hn32 hiU hcs (USize.ofNat (cs[i.toNat]'(by omega)))
            (cs[i.toNat]'(by omega)) hc0 hc0U
        have hi1n : (i + 1).toNat = i.toNat + 1 := str_usize_toNat_add_one i (by omega)
        by_cases hj : j.toNat < n
        · have hj_u : j < nU := USize.lt_iff_toNat_lt.mpr (by rw [hnU]; exact hj)
          rw [dite_eq_left hj_u, dite_eq_left hj]
          by_cases hc1 : cs[j.toNat]'(by omega) < 268435456
          · rw [dite_eq_left hc1]
            have hc1U : (USize.ofNat (cs[j.toNat]'(by omega))).toNat = cs[j.toNat]'(by omega) :=
              str_usize_toNat_ofNat_lt _ (by omega)
            have hd1U : (USize.ofNat (cs[j.toNat]'(by omega)) + RU).toNat = cs[j.toNat]'(by omega) + R := by
              rw [str_usize_toNat_add (USize.ofNat _) RU (by rw [hc1U, hRU]; omega), hc1U, hRU]
            have hbU : ((USize.ofNat (cs[j.toNat]'(by omega)) + RU) >>> 1).toNat =
                (cs[j.toNat]'(by omega) + R) >>> 1 := by
              rw [str_usize_toNat_shr1, hd1U]
            have hevB : (((USize.ofNat (cs[j.toNat]'(by omega)) + RU) &&& 1) == 0) =
                (((cs[j.toNat]'(by omega) + R) &&& 1) == 0) :=
              str_u_and1_beq0 (USize.ofNat (cs[j.toNat]'(by omega)) + RU) (cs[j.toNat]'(by omega) + R) hd1U
            have hpB : (if hj1 : j + 1 < nU then
                  let c11 := cs[(j + 1).toNat]'(by
                    have hj1' := str_usize_toNat_add_one j (by omega)
                    have hlt := USize.lt_iff_toNat_lt.mp hj1; rw [hnU] at hlt; omega)
                  if hc11 : c11 < 268435457 then USize.ofNat c11 == USize.ofNat (cs[j.toNat]'(by omega)) + 1 else false
                else false) =
                (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false) :=
              str_u_pair_beq cs j nU n hnU hn32 hjU hcs (USize.ofNat (cs[j.toNat]'(by omega)))
                (cs[j.toNat]'(by omega)) hc1 hc1U
            have hj1n : (j + 1).toNat = j.toNat + 1 := str_usize_toNat_add_one j (by omega)
            have hlt_ab : ((USize.ofNat (cs[i.toNat]'(by omega)) >>> 1) <
                  (USize.ofNat (cs[j.toNat]'(by omega)) + RU) >>> 1) ↔
                (cs[i.toNat]'(by omega) >>> 1 < (cs[j.toNat]'(by omega) + R) >>> 1) := by
              rw [USize.lt_iff_toNat_lt, haU, hbU]
            have hlt_ba : ((USize.ofNat (cs[j.toNat]'(by omega)) + RU) >>> 1 <
                  (USize.ofNat (cs[i.toNat]'(by omega)) >>> 1)) ↔
                ((cs[j.toNat]'(by omega) + R) >>> 1 < cs[i.toNat]'(by omega) >>> 1) := by
              rw [USize.lt_iff_toNat_lt, haU, hbU]
            by_cases h1 : cs[i.toNat]'(by omega) >>> 1 < (cs[j.toNat]'(by omega) + R) >>> 1
            · rw [if_pos (hlt_ab.mpr h1), if_pos h1]
              simp only [hevA, hpA, haU]
              by_cases hpa : ((cs[i.toNat]'(by omega) &&& 1 == 0) &&
                  (if hi1 : i.toNat + 1 < n then cs[i.toNat + 1]'(by omega) == cs[i.toNat]'(by omega) + 1 else false)) = true
              · rw [dite_eq_left hpa, dite_eq_left hpa]
                have hi2n : (i + 2).toNat = i.toNat + 2 := str_usize_toNat_add_two i (by omega)
                rw [ih ((n - (i + 2).toNat) + (n - j.toNat)) (by omega) (i + 2) j _ _ _ _ rfl]
                simp only [hi1n, hi2n]
              · rw [dite_eq_right hpa, dite_eq_right hpa]
                rw [ih ((n - (i + 1).toNat) + (n - j.toNat)) (by omega) (i + 1) j _ _ _ _ rfl]
                simp only [hi1n]
            · rw [if_neg (fun h => h1 (hlt_ab.mp h)), if_neg h1]
              by_cases h2 : (cs[j.toNat]'(by omega) + R) >>> 1 < cs[i.toNat]'(by omega) >>> 1
              · rw [if_pos (hlt_ba.mpr h2), if_pos h2]
                simp only [hevB, hpB, hbU]
                by_cases hpb : (((cs[j.toNat]'(by omega) + R) &&& 1 == 0) &&
                    (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false)) = true
                · rw [dite_eq_left hpb, dite_eq_left hpb]
                  have hj2n : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
                  rw [ih ((n - i.toNat) + (n - (j + 2).toNat)) (by omega) i (j + 2) _ _ _ _ rfl]
                  simp only [hj1n, hj2n]
                · rw [dite_eq_right hpb, dite_eq_right hpb]
                  rw [ih ((n - i.toNat) + (n - (j + 1).toNat)) (by omega) i (j + 1) _ _ _ _ rfl]
                  simp only [hj1n]
              · rw [if_neg (fun h => h2 (hlt_ba.mp h)), if_neg h2]
                simp only [hevA, hevB, hpA, hpB, haU]
                by_cases hpa : ((cs[i.toNat]'(by omega) &&& 1 == 0) &&
                    (if hi1 : i.toNat + 1 < n then cs[i.toNat + 1]'(by omega) == cs[i.toNat]'(by omega) + 1 else false)) = true
                · rw [dite_eq_left hpa, dite_eq_left hpa]
                  have hi2n : (i + 2).toNat = i.toNat + 2 := str_usize_toNat_add_two i (by omega)
                  by_cases hpb : (((cs[j.toNat]'(by omega) + R) &&& 1 == 0) &&
                      (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false)) = true
                  · rw [dite_eq_left hpb, dite_eq_left hpb]
                    have hj2n : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
                    rw [ih ((n - (i + 2).toNat) + (n - (j + 2).toNat)) (by omega) (i + 2) (j + 2) _ _ _ _ rfl]
                    simp only [hi1n, hj1n, hi2n, hj2n]
                  · rw [dite_eq_right hpb, dite_eq_right hpb]
                    rw [ih ((n - (i + 2).toNat) + (n - (j + 1).toNat)) (by omega) (i + 2) (j + 1) _ _ _ _ rfl]
                    simp only [hi1n, hi2n, hj1n]
                · rw [dite_eq_right hpa, dite_eq_right hpa]
                  by_cases hpb : (((cs[j.toNat]'(by omega) + R) &&& 1 == 0) &&
                      (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false)) = true
                  · rw [dite_eq_left hpb, dite_eq_left hpb]
                    have hj2n : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
                    rw [ih ((n - (i + 1).toNat) + (n - (j + 2).toNat)) (by omega) (i + 1) (j + 2) _ _ _ _ rfl]
                    simp only [hi1n, hj1n, hj2n]
                  · rw [dite_eq_right hpb, dite_eq_right hpb]
                    rw [ih ((n - (i + 1).toNat) + (n - (j + 1).toNat)) (by omega) (i + 1) (j + 1) _ _ _ _ rfl]
                    simp only [hi1n, hj1n]
          · rw [dite_eq_right hc1]
        · have hj_u : ¬ (j < nU) := fun h => hj (by have h1 := USize.lt_iff_toNat_lt.mp h; rw [hnU] at h1; exact h1)
          rw [dite_eq_right hj_u, dite_eq_right hj]
          simp only [hevA, hpA, haU]
          by_cases hpa : ((cs[i.toNat]'(by omega) &&& 1 == 0) &&
              (if hi1 : i.toNat + 1 < n then cs[i.toNat + 1]'(by omega) == cs[i.toNat]'(by omega) + 1 else false)) = true
          · rw [dite_eq_left hpa, dite_eq_left hpa]
            have hi2n : (i + 2).toNat = i.toNat + 2 := str_usize_toNat_add_two i (by omega)
            rw [ih ((n - (i + 2).toNat) + (n - j.toNat)) (by omega) (i + 2) j _ _ _ _ rfl]
            simp only [hi1n, hi2n]
          · rw [dite_eq_right hpa, dite_eq_right hpa]
            rw [ih ((n - (i + 1).toNat) + (n - j.toNat)) (by omega) (i + 1) j _ _ _ _ rfl]
            simp only [hi1n]
      · rw [dite_eq_right hc0]
    · have hi_u : ¬ (i < nU) := fun h => hi (by have h1 := USize.lt_iff_toNat_lt.mp h; rw [hnU] at h1; exact h1)
      rw [dite_eq_right hi_u, dite_eq_right hi]
      by_cases hj : j.toNat < n
      · have hj_u : j < nU := USize.lt_iff_toNat_lt.mpr (by rw [hnU]; exact hj)
        rw [dite_eq_left hj_u, dite_eq_left hj]
        dsimp only [Array.uget]
        by_cases hc1 : cs[j.toNat]'(by omega) < 268435456
        · rw [dite_eq_left hc1]
          have hc1U : (USize.ofNat (cs[j.toNat]'(by omega))).toNat = cs[j.toNat]'(by omega) :=
            str_usize_toNat_ofNat_lt _ (by omega)
          have hd1U : (USize.ofNat (cs[j.toNat]'(by omega)) + RU).toNat = cs[j.toNat]'(by omega) + R := by
            rw [str_usize_toNat_add (USize.ofNat _) RU (by rw [hc1U, hRU]; omega), hc1U, hRU]
          have hbU : ((USize.ofNat (cs[j.toNat]'(by omega)) + RU) >>> 1).toNat =
              (cs[j.toNat]'(by omega) + R) >>> 1 := by
            rw [str_usize_toNat_shr1, hd1U]
          have hevB : (((USize.ofNat (cs[j.toNat]'(by omega)) + RU) &&& 1) == 0) =
              (((cs[j.toNat]'(by omega) + R) &&& 1) == 0) :=
            str_u_and1_beq0 (USize.ofNat (cs[j.toNat]'(by omega)) + RU) (cs[j.toNat]'(by omega) + R) hd1U
          have hpB : (if hj1 : j + 1 < nU then
                let c11 := cs[(j + 1).toNat]'(by
                  have hj1' := str_usize_toNat_add_one j (by omega)
                  have hlt := USize.lt_iff_toNat_lt.mp hj1; rw [hnU] at hlt; omega)
                if hc11 : c11 < 268435457 then USize.ofNat c11 == USize.ofNat (cs[j.toNat]'(by omega)) + 1 else false
              else false) =
              (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false) :=
            str_u_pair_beq cs j nU n hnU hn32 hjU hcs (USize.ofNat (cs[j.toNat]'(by omega)))
              (cs[j.toNat]'(by omega)) hc1 hc1U
          have hj1n : (j + 1).toNat = j.toNat + 1 := str_usize_toNat_add_one j (by omega)
          simp only [hevB, hpB, hbU]
          by_cases hpb : (((cs[j.toNat]'(by omega) + R) &&& 1 == 0) &&
              (if hj1 : j.toNat + 1 < n then cs[j.toNat + 1]'(by omega) == cs[j.toNat]'(by omega) + 1 else false)) = true
          · rw [dite_eq_left hpb, dite_eq_left hpb]
            have hj2n : (j + 2).toNat = j.toNat + 2 := str_usize_toNat_add_two j (by omega)
            rw [ih ((n - i.toNat) + (n - (j + 2).toNat)) (by omega) i (j + 2) _ _ _ _ rfl]
            simp only [hj1n, hj2n]
          · rw [dite_eq_right hpb, dite_eq_right hpb]
            rw [ih ((n - i.toNat) + (n - (j + 1).toNat)) (by omega) i (j + 1) _ _ _ _ rfl]
            simp only [hj1n]
        · rw [dite_eq_right hc1]
      · have hj_u : ¬ (j < nU) := fun h => hj (by have h1 := USize.lt_iff_toNat_lt.mp h; rw [hnU] at h1; exact h1)
        rw [dite_eq_right hj_u, dite_eq_right hj]

/-- `autoStepP2B` using precomputed `StepPre` (eliminates repeated `m2B rxk ryk` and `prepareField` calls). -/
@[specialize] def autoStepP2BPre (R : ℕ) (sp : @& StepPre) (cs : @& Array ℕ) (vs : @& Array FE2) : Array ℕ × Array FE2 :=
  let n := cs.size
  if hvs : n ≤ vs.size then
    if h0 : n = 0 then (#[], #[])
    else if h1 : n = 1 then
      let c := cs[0]'(by omega)
      let v := vs[0]'(by omega)
      let t0 := c >>> 1
      let d1 := c + R
      let t1 := d1 >>> 1
      let p0 := if c &&& 1 == 0 then sp.prep00 else sp.prep01
      let p1 := if d1 &&& 1 == 0 then sp.prep10 else sp.prep11
      if t0 < t1 then (#[t0, t1], #[m2PreparedRight_ni v p0, m2PreparedRight_ni v p1])
      else if t1 < t0 then (#[t1, t0], #[m2PreparedRight_ni v p1, m2PreparedRight_ni v p0])
      else (#[t0], #[m2PreparedAdd2_ni v p0 v p1])
    else if h2 : n = 2 then
      let c0 := cs[0]'(by omega)
      let c1 := cs[1]'(by omega)
      let v0 := vs[0]'(by omega)
      let v1 := vs[1]'(by omega)
      let (lenA, t0a, v0a, k0a, t0b, v0b, k0b) :=
        if c0 &&& 1 == 0 && c1 == c0 + 1 then
          (1, c0 >>> 1, m2PairVal sp.prepY v0 v1, 2, 0, (0 : FE2), 0)
        else
          (2, c0 >>> 1, v0, if c0 &&& 1 == 0 then 0 else 1, c1 >>> 1, v1, if c1 &&& 1 == 0 then 0 else 1)
      let d0 := c0 + R
      let d1 := c1 + R
      let (lenB, t1a, v1a, k1a, t1b, v1b, k1b) :=
        if d0 &&& 1 == 0 && c1 == c0 + 1 then
          (1, d0 >>> 1, m2PairVal sp.prepY v0 v1, 2, 0, (0 : FE2), 0)
        else
          (2, d0 >>> 1, v0, if d0 &&& 1 == 0 then 0 else 1, d1 >>> 1, v1, if d1 &&& 1 == 0 then 0 else 1)
      autoMerge2Go sp.prepX sp.prepX1 sp.prepY sp.prepY1 sp.prep00 sp.prep01 sp.prep10 sp.prep11
        lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b
        0 0 (Array.mkEmpty 4) (Array.mkEmpty 4)
    else if h32 : n < 268435456 ∧ R < 268435456 then
      autoMergeDirectUGo sp cs vs n R (USize.ofNat n) (USize.ofNat R)
        (str_usize_toNat_ofNat_lt n (by omega)) (str_usize_toNat_ofNat_lt R (by omega))
        h32.1 h32.2 (le_refl n) hvs 0 0 (by simp) (by simp) (Array.mkEmpty (2 * n)) (Array.mkEmpty (2 * n))
    else
      autoMergeDirectGo sp cs vs n R (le_refl n) hvs 0 0 (Array.mkEmpty (2 * n)) (Array.mkEmpty (2 * n))
  else autoStepP2 R sp.rxk sp.ryk cs vs

/-- `KT.autoStepP2` on `m2B`, using tail-recursive merge/half loops and zero-alloc fast paths for `cs.size ≤ 2`. -/
def autoStepP2B (R : ℕ) (rxk ryk : FE2) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  let n := cs.size
  if hvs : n ≤ vs.size then
    if h0 : n = 0 then (#[], #[])
    else if h1 : n = 1 then
      let c := cs[0]'(by omega)
      let v := vs[0]'(by omega)
      let p := m2B rxk ryk
      let t0 := c >>> 1
      let d1 := c + R
      let t1 := d1 >>> 1
      let e0 := if c &&& 1 == 0 then a2 (a2 (a2 1 rxk) ryk) p else a2 ryk p
      let e1 := if d1 &&& 1 == 0 then a2 rxk p else p
      if t0 < t1 then (#[t0, t1], #[m2B v e0, m2B v e1])
      else if t1 < t0 then (#[t1, t0], #[m2B v e1, m2B v e0])
      else (#[t0], #[a2 (m2B v e0) (m2B v e1)])
    else if h2 : n = 2 then
      let c0 := cs[0]'(by omega)
      let c1 := cs[1]'(by omega)
      let v0 := vs[0]'(by omega)
      let v1 := vs[1]'(by omega)
      let p := m2B rxk ryk
      let e00 := a2 (a2 (a2 1 rxk) ryk) p
      let e01 := a2 ryk p
      let e10 := a2 rxk p
      let e11 := p
      let prepX := prepareField rxk
      let prepX1 := prepareField (a2 1 rxk)
      let prepY := prepareField ryk
      let prepY1 := prepareField (a2 1 ryk)
      let (lenA, t0a, v0a, k0a, t0b, v0b, k0b) :=
        if c0 &&& 1 == 0 && c1 == c0 + 1 then
          (1, c0 >>> 1, a2 v0 (m2Prepared prepY (a2 v0 v1)), 2, 0, (0 : FE2), 0)
        else
          (2, c0 >>> 1, v0, if c0 &&& 1 == 0 then 0 else 1, c1 >>> 1, v1, if c1 &&& 1 == 0 then 0 else 1)
      let d0 := c0 + R
      let d1 := c1 + R
      let (lenB, t1a, v1a, k1a, t1b, v1b, k1b) :=
        if d0 &&& 1 == 0 && c1 == c0 + 1 then
          (1, d0 >>> 1, a2 v0 (m2Prepared prepY (a2 v0 v1)), 2, 0, (0 : FE2), 0)
        else
          (2, d0 >>> 1, v0, if d0 &&& 1 == 0 then 0 else 1, d1 >>> 1, v1, if d1 &&& 1 == 0 then 0 else 1)
      autoMerge2Go prepX prepX1 prepY prepY1 (prepareField e00) (prepareField e01) (prepareField e10) (prepareField e11)
        lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b
        0 0 (Array.mkEmpty 4) (Array.mkEmpty 4)
    else
      let p := m2B rxk ryk
      let e00 := a2 (a2 (a2 1 rxk) ryk) p
      let e01 := a2 ryk p
      let e10 := a2 rxk p
      let e11 := p
      let prepX := prepareField rxk
      let prepX1 := prepareField (a2 1 rxk)
      let prepY := prepareField ryk
      let prepY1 := prepareField (a2 1 ryk)
      let ha := autoHalfGo cs vs prepY 0 n 0 (le_refl n) hvs
        (Array.mkEmpty n) (Array.mkEmpty n) (ByteArray.emptyWithCapacity n)
      let hb := autoHalfGo cs vs prepY R n 0 (le_refl n) hvs
        (Array.mkEmpty n) (Array.mkEmpty n) (ByteArray.emptyWithCapacity n)
      have ha_sz := autoHalfGo_sizes cs vs prepY 0 n (le_refl n) hvs n 0 _ _ _ (Nat.sub_zero n) rfl
        (by simp [Array.mkEmpty_eq, ByteArray.size])
      have hb_sz := autoHalfGo_sizes cs vs prepY R n (le_refl n) hvs n 0 _ _ _ (Nat.sub_zero n) rfl
        (by simp [Array.mkEmpty_eq, ByteArray.size])
      autoMergeGo prepX prepX1 prepY prepY1 (prepareField e00) (prepareField e01) (prepareField e10) (prepareField e11)
        ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
        (le_of_eq ha_sz.1) (le_of_eq hb_sz.1) (le_of_eq ha_sz.2) (le_of_eq hb_sz.2)
        0 0 (Array.mkEmpty (ha.1.size + hb.1.size)) (Array.mkEmpty (ha.1.size + hb.1.size))
  else autoStepP2 R rxk ryk cs vs

/-- `KT.runAuto2` on `m2B`. -/
def runAuto2B (P : Pt2) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × FE2)) : Array (ℕ × FE2) := Id.run do
  let mut cs := st.map (·.1)
  let mut vs := st.map (·.2)
  for k in [0:xs.size] do
    let r := autoStepP2B R (P.rx.getD (xs.getD k 0) 0) (P.ry.getD k 0) cs vs
    cs := r.1
    vs := r.2
  return (Array.range cs.size).map fun i ↦ (cs.getD i 0, vs.getD i 0)

private theorem nat_and_1 (n : ℕ) : n &&& 1 = n % 2 := by
  simp [Nat.and_one_is_mod]

private theorem nat_shr_1 (n : ℕ) : n >>> 1 = n / 2 := by
  simpa using Nat.shiftRight_eq_div_pow n 1

private theorem byteArray_map_push (b : ByteArray) (x : UInt8) :
    (b.push x).data.map UInt8.toNat = (b.data.map UInt8.toNat).push x.toNat := by
  simp [ByteArray.data_push, Array.map_push]

private theorem byteArray_empty_map (n : ℕ) :
    (ByteArray.emptyWithCapacity n).data.map UInt8.toNat = #[] := by
  have h : (ByteArray.emptyWithCapacity n).data = #[] := rfl
  rw [h]; simp

private theorem byteArray_getD_map {b : ByteArray} {i : ℕ} (hi : i < b.size) :
    (b.data.map UInt8.toNat).getD i 0 = b[i].toNat := by
  have hi' : i < (b.data.map UInt8.toNat).size := by rw [Array.size_map]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some, Array.getElem_map]
  rfl

private theorem getD_eq_getElem {α : Type} [Inhabited α] (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

private theorem u8_beq_nat (x : UInt8) (n : ℕ) (hn : n < 256) :
    (x == UInt8.ofNat n) = (x.toNat == n) := by
  by_cases h : x.toNat = n
  · have hx : x = UInt8.ofNat n := UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]; exact h)
    simp [hx, Nat.mod_eq_of_lt hn]
  · have hx : x ≠ UInt8.ofNat n := fun he => h (by rw [he, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn])
    simp [beq_false_of_ne hx, beq_false_of_ne h]

private theorem u8_ofNat_beq2 (k : ℕ) (hk : k < 3) :
    (UInt8.ofNat k == (2 : UInt8)) = (k == 2) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem u8_ofNat_beq0 (k : ℕ) (hk : k < 3) :
    (UInt8.ofNat k == (0 : UInt8)) = (k == 0) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem autoHalfGo_eq_auto_half (cs : Array ℕ) (vs : Array FE2) (ryk : FE2) (sh : ℕ)
    (hvs : cs.size ≤ vs.size) :
    (let r := autoHalfGo cs vs (prepareField ryk) sh cs.size 0 (le_refl _) hvs
       (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
     (r.1, r.2.1, r.2.2.data.map UInt8.toNat)) =
      auto_half cs vs ryk sh := by
  unfold auto_half
  simp only [Id.run_bind, Id.run_pure]
  refine auto_loop (β := Array ℕ × Array FE2 × Array ℕ × ℕ) _ (fun s => cs.size - s.2.2.2)
    (fun s => ∃ kb : ByteArray, kb.data.map UInt8.toNat = s.2.2.1 ∧
      (let r := autoHalfGo cs vs (prepareField ryk) sh cs.size 0 (le_refl _) hvs
          (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
       (r.1, r.2.1, r.2.2.data.map UInt8.toNat)) =
      (let r := autoHalfGo cs vs (prepareField ryk) sh cs.size s.2.2.2 (le_refl _) hvs s.1 s.2.1 kb
       (r.1, r.2.1, r.2.2.data.map UInt8.toNat)))
    (fun s =>
      let r := autoHalfGo cs vs (prepareField ryk) sh cs.size 0 (le_refl _) hvs
        (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
      (r.1, r.2.1, r.2.2.data.map UInt8.toNat) = (s.1, s.2.1, s.2.2.1))
    ?_ (Array.mkEmpty cs.size, Array.mkEmpty cs.size, Array.mkEmpty cs.size, 0)
    ⟨ByteArray.emptyWithCapacity cs.size, by rw [byteArray_empty_map, Array.mkEmpty_eq], rfl⟩
  rintro ⟨ts, xs, ks, i⟩ ⟨kb, hkb, hinv⟩
  dsimp only at hkb hinv ⊢
  by_cases hlt : i < cs.size
  · rw [ite_eq_left hlt]
    have hci : cs.getD i 0 = cs[i] := getD_eq_getElem cs hlt 0
    have hvi : vs.getD i 0 = vs[i]'(Nat.lt_of_lt_of_le hlt hvs) :=
      getD_eq_getElem vs (Nat.lt_of_lt_of_le hlt hvs) 0
    by_cases hev : (cs.getD i 0 + sh) % 2 = 0
    · have hevB : ((cs[i] + sh) &&& 1 == 0) = true := by rw [← hci, nat_and_1, beq_iff_eq]; exact hev
      have hevB' : ((cs.getD i 0 + sh) % 2 == 0) = true := by rw [beq_iff_eq]; exact hev
      by_cases hp : i + 1 < cs.size ∧ cs.getD (i + 1) 0 = cs.getD i 0 + 1
      · have hi1 : i + 1 < cs.size := hp.1
        have hci1 : cs.getD (i + 1) 0 = cs[i + 1] := getD_eq_getElem cs hi1 0
        have hvi1 : vs.getD (i + 1) 0 = vs[i + 1]'(Nat.lt_of_lt_of_le hi1 hvs) :=
          getD_eq_getElem vs (Nat.lt_of_lt_of_le hi1 hvs) 0
        have hpair : (if hi1' : i + 1 < cs.size then cs[i + 1] == cs[i] + 1 else false) = true := by
          rw [dite_eq_left hi1, beq_iff_eq, ← hci, ← hci1]; exact hp.2
        have hpB : (decide (i + 1 < cs.size) && (cs.getD (i + 1) 0 == cs.getD i 0 + 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hp
        simp only [hevB', hpB, ↓reduceIte]
        refine ⟨⟨kb.push 2, by rw [byteArray_map_push, hkb]; rfl, ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [hinv, autoHalfGo, dif_pos hlt, ite_eq_left hevB]
        dsimp only
        rw [dif_pos hpair]
        simp only [hci, hvi, hvi1, nat_shr_1, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]
      · have hpair : ¬ (if hi1' : i + 1 < cs.size then cs[i + 1] == cs[i] + 1 else false) = true := by
          intro h; apply hp
          by_cases hi1 : i + 1 < cs.size
          · rw [dite_eq_left hi1, beq_iff_eq] at h
            exact ⟨hi1, by rw [getD_eq_getElem cs hi1 0, hci]; exact h⟩
          · rw [dite_eq_right hi1] at h; simp at h
        have hpB : (decide (i + 1 < cs.size) && (cs.getD (i + 1) 0 == cs.getD i 0 + 1)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; exact not_and_or.mp hp
        simp only [hevB', hpB, ↓reduceIte, Bool.false_eq_true]
        refine ⟨⟨kb.push 0, by rw [byteArray_map_push, hkb]; rfl, ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [hinv, autoHalfGo, dif_pos hlt, ite_eq_left hevB]
        dsimp only
        rw [dif_neg hpair]
        simp only [hci, hvi, nat_shr_1]
    · have hevB : ¬ ((cs[i] + sh) &&& 1 == 0) = true := by rw [← hci, nat_and_1, beq_iff_eq]; exact hev
      have hevB' : ((cs.getD i 0 + sh) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; exact hev
      simp only [hevB', ↓reduceIte, Bool.false_eq_true]
      refine ⟨⟨kb.push 1, by rw [byteArray_map_push, hkb]; rfl, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hinv, autoHalfGo, dif_pos hlt, ite_eq_right (by simpa using hevB)]
      simp only [hci, hvi, nat_shr_1]
  · rw [ite_eq_right hlt]
    rw [hinv, autoHalfGo, dif_neg hlt]
    exact congrArg (fun k => (ts, xs, k)) hkb

private theorem autoMergeGo_step (prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 : PreparedField)
    (ta tb : Array ℕ) (va vb : Array FE2) (ka kb : ByteArray)
    (hva : ta.size ≤ va.size) (hvb : tb.size ≤ vb.size)
    (hka : ta.size ≤ ka.size) (hkb : tb.size ≤ kb.size)
    (i j : ℕ) (oc : Array ℕ) (ov : Array FE2) :
    autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb i j oc ov =
      if hi : i < ta.size then
        if hj : j < tb.size then
          let a := ta[i]
          let b := tb[j]
          if a < b then
            let x := va[i]
            let k := ka[i]
            autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) j
              (oc.push a)
              (ov.push (if k == 2 then m2Prepared prepX1 x
                else m2PreparedRight x (if k == 0 then prep00 else prep01)))
          else if b < a then
            let x := vb[j]
            let k := kb[j]
            autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb i (j + 1)
              (oc.push b)
              (ov.push (if k == 2 then m2Prepared prepX x
                else m2PreparedRight x (if k == 0 then prep10 else prep11)))
          else
            let x := va[i]
            let y := vb[j]
            let k := ka[i]
            let k' := kb[j]
            let v :=
              if k != 2 && k' != 2 then
                m2PreparedAdd2 x (if k == 0 then prep00 else prep01) y (if k' == 0 then prep10 else prep11)
              else
                let A := if k == 2 then x else if k == 0 then m2Prepared prepY1 x else m2Prepared prepY x
                let B := if k' == 2 then y else if k' == 0 then m2Prepared prepY1 y else m2Prepared prepY y
                a2 A (m2Prepared prepX (a2 A B))
            autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) (j + 1)
              (oc.push a) (ov.push v)
        else
          let a := ta[i]
          let x := va[i]
          let k := ka[i]
          autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb (i + 1) j
            (oc.push a)
            (ov.push (if k == 2 then m2Prepared prepX1 x
              else m2PreparedRight x (if k == 0 then prep00 else prep01)))
      else if hj : j < tb.size then
        let b := tb[j]
        let x := vb[j]
        let k := kb[j]
        autoMergeGo prepX prepX1 prepY prepY1 prep00 prep01 prep10 prep11 ta tb va vb ka kb hva hvb hka hkb i (j + 1)
          (oc.push b)
          (ov.push (if k == 2 then m2Prepared prepX x
            else m2PreparedRight x (if k == 0 then prep10 else prep11)))
      else (oc, ov) := by
  conv_lhs => unfold autoMergeGo

private theorem autoMergeGo_eq_auto_merge (rxk ryk : FE2) (ta tb : Array ℕ)
    (va vb : Array FE2) (ka kb : ByteArray)
    (hva : ta.size ≤ va.size) (hvb : tb.size ≤ vb.size)
    (hka : ta.size ≤ ka.size) (hkb : tb.size ≤ kb.size) :
    autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
      (prepareField (a2 (a2 (a2 1 rxk) ryk) (m2B rxk ryk)))
      (prepareField (a2 ryk (m2B rxk ryk)))
      (prepareField (a2 rxk (m2B rxk ryk)))
      (prepareField (m2B rxk ryk))
      ta tb va vb ka kb hva hvb hka hkb 0 0 (Array.mkEmpty (ta.size + tb.size)) (Array.mkEmpty (ta.size + tb.size)) =
      auto_merge rxk ryk (ta, va, ka.data.map UInt8.toNat) (tb, vb, kb.data.map UInt8.toNat) := by
  unfold auto_merge
  simp only [Id.run_bind, Id.run_pure]
  refine auto_loop (β := Array ℕ × Array FE2 × ℕ × ℕ) _
    (fun s => (ta.size - s.2.2.1) + (tb.size - s.2.2.2))
    (fun s => autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
        (prepareField (a2 (a2 (a2 1 rxk) ryk) (m2B rxk ryk)))
        (prepareField (a2 ryk (m2B rxk ryk)))
        (prepareField (a2 rxk (m2B rxk ryk)))
        (prepareField (m2B rxk ryk))
        ta tb va vb ka kb hva hvb hka hkb 0 0 (Array.mkEmpty (ta.size + tb.size)) (Array.mkEmpty (ta.size + tb.size)) =
      autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
        (prepareField (a2 (a2 (a2 1 rxk) ryk) (m2B rxk ryk)))
        (prepareField (a2 ryk (m2B rxk ryk)))
        (prepareField (a2 rxk (m2B rxk ryk)))
        (prepareField (m2B rxk ryk))
        ta tb va vb ka kb hva hvb hka hkb s.2.2.1 s.2.2.2 s.1 s.2.1)
    (fun s => autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
        (prepareField (a2 (a2 (a2 1 rxk) ryk) (m2B rxk ryk)))
        (prepareField (a2 ryk (m2B rxk ryk)))
        (prepareField (a2 rxk (m2B rxk ryk)))
        (prepareField (m2B rxk ryk))
        ta tb va vb ka kb hva hvb hka hkb 0 0 (Array.mkEmpty (ta.size + tb.size)) (Array.mkEmpty (ta.size + tb.size)) =
      (s.1, s.2.1))
    ?_ _ rfl
  rintro ⟨oc, ov, i, j⟩ hinv
  dsimp only at hinv ⊢
  by_cases hi : i < ta.size <;> by_cases hj : j < tb.size
  · have hcondB : (decide (i < ta.size) || decide (j < tb.size)) = true := by simp [hi]
    rw [ite_eq_left hcondB]
    have hta : ta.getD i 0 = ta[i] := getD_eq_getElem ta hi 0
    have htb : tb.getD j 0 = tb[j] := getD_eq_getElem tb hj 0
    have hva_i : va.getD i 0 = va[i]'(Nat.lt_of_lt_of_le hi hva) := getD_eq_getElem va _ 0
    have hvb_j : vb.getD j 0 = vb[j]'(Nat.lt_of_lt_of_le hj hvb) := getD_eq_getElem vb _ 0
    have hka_i : (ka.data.map UInt8.toNat).getD i 0 = ka[i].toNat := byteArray_getD_map (Nat.lt_of_lt_of_le hi hka)
    have hkb_j : (kb.data.map UInt8.toNat).getD j 0 = kb[j].toNat := byteArray_getD_map (Nat.lt_of_lt_of_le hj hkb)
    have hka2 : (ka[i] == (2 : UInt8)) = ((ka.data.map UInt8.toNat).getD i 0 == 2) := by
      rw [hka_i]; exact u8_beq_nat _ 2 (by norm_num)
    have hka0 : (ka[i] == (0 : UInt8)) = ((ka.data.map UInt8.toNat).getD i 0 == 0) := by
      rw [hka_i]; exact u8_beq_nat _ 0 (by norm_num)
    have hkb2 : (kb[j] == (2 : UInt8)) = ((kb.data.map UInt8.toNat).getD j 0 == 2) := by
      rw [hkb_j]; exact u8_beq_nat _ 2 (by norm_num)
    have hkb0 : (kb[j] == (0 : UInt8)) = ((kb.data.map UInt8.toNat).getD j 0 == 0) := by
      rw [hkb_j]; exact u8_beq_nat _ 0 (by norm_num)
    rcases Nat.lt_trichotomy ta[i] tb[j] with hlt | heq | hgt
    · have h1B : (decide (j ≥ tb.size) || (decide (i < ta.size) && decide (ta.getD i 0 < tb.getD j 0))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        right; exact ⟨hi, by rw [hta, htb]; exact hlt⟩
      simp only [h1B, ↓reduceIte]
      refine ⟨?_, by dsimp only; omega⟩
      dsimp only
      rw [hinv, autoMergeGo_step, dite_eq_left hi, dite_eq_left hj, ite_eq_left (by simp [hlt])]
      dsimp only
      simp only [hta, hva_i, hka2, hka0, m2Prepared_add_one]
      simp only [m2Prepared_eq, ← apply_ite prepareField,
        m2PreparedRight_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
    · have h1B : (decide (j ≥ tb.size) || (decide (i < ta.size) && decide (ta.getD i 0 < tb.getD j 0))) = false := by
        simp [hi, hj, hta, htb, heq]
      have h2B : (decide (i ≥ ta.size) || decide (tb.getD j 0 < ta.getD i 0)) = false := by
        simp [hi, hta, htb, heq]
      by_cases hk : ((ka.data.map UInt8.toNat).getD i 0 != 2 && (kb.data.map UInt8.toNat).getD j 0 != 2) = true
      · have hk' : (ka[i] != 2 && kb[j] != 2) = true := by
          simp only [Bool.and_eq_true, bne] at hk ⊢
          rw [hka2, hkb2]; exact hk
        simp only [h1B, h2B, hk, ↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only
        rw [hinv, autoMergeGo_step, dite_eq_left hi, dite_eq_left hj]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk']
        simp only [hta, hva_i, hvb_j, hka0, hkb0, m2PreparedAdd2_eq, ← apply_ite prepareField,
          m2PreparedRight_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
      · have hk' : ¬ (ka[i] != 2 && kb[j] != 2) = true := by
          simp only [Bool.and_eq_true, bne] at hk ⊢
          rw [hka2, hkb2]; exact hk
        simp only [h1B, h2B, hk, ↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only
        rw [hinv, autoMergeGo_step, dite_eq_left hi, dite_eq_left hj]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hk']
        simp only [hta, hva_i, hvb_j, hka2, hka0, hkb2, hkb0, m2Prepared_add_one]
        simp only [m2Prepared_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
    · have h1B : (decide (j ≥ tb.size) || (decide (i < ta.size) && decide (ta.getD i 0 < tb.getD j 0))) = false := by
        simp only [ge_iff_le, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
        exact ⟨hj, Or.inr (by rw [hta, htb]; omega)⟩
      have h2B : (decide (i ≥ ta.size) || decide (tb.getD j 0 < ta.getD i 0)) = true := by
        simp [hta, htb, hgt]
      simp only [h1B, h2B, ↓reduceIte, Bool.false_eq_true]
      refine ⟨?_, by dsimp only; omega⟩
      dsimp only
      rw [hinv, autoMergeGo_step, dite_eq_left hi, dite_eq_left hj]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left hgt]
      simp only [htb, hvb_j, hkb2, hkb0, m2Prepared_eq, ← apply_ite prepareField,
        m2PreparedRight_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
  · have hcondB : (decide (i < ta.size) || decide (j < tb.size)) = true := by simp [hi]
    have h1B : (decide (j ≥ tb.size) || (decide (i < ta.size) && decide (ta.getD i 0 < tb.getD j 0))) = true := by
      simp [show j ≥ tb.size by omega]
    rw [ite_eq_left hcondB]
    simp only [h1B, ↓reduceIte]
    refine ⟨?_, by dsimp only; omega⟩
    dsimp only
    have hta : ta.getD i 0 = ta[i] := getD_eq_getElem ta hi 0
    have hva_i : va.getD i 0 = va[i]'(Nat.lt_of_lt_of_le hi hva) := getD_eq_getElem va _ 0
    have hka_i : (ka.data.map UInt8.toNat).getD i 0 = ka[i].toNat := byteArray_getD_map (Nat.lt_of_lt_of_le hi hka)
    have hka2 : (ka[i] == (2 : UInt8)) = ((ka.data.map UInt8.toNat).getD i 0 == 2) := by
      rw [hka_i]; exact u8_beq_nat _ 2 (by norm_num)
    have hka0 : (ka[i] == (0 : UInt8)) = ((ka.data.map UInt8.toNat).getD i 0 == 0) := by
      rw [hka_i]; exact u8_beq_nat _ 0 (by norm_num)
    rw [hinv, autoMergeGo_step, dite_eq_left hi, dite_eq_right hj]
    simp only [hta, hva_i, hka2, hka0, m2Prepared_add_one]
    simp only [m2Prepared_eq, ← apply_ite prepareField,
      m2PreparedRight_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
  · have hcondB : (decide (i < ta.size) || decide (j < tb.size)) = true := by simp [hj]
    have h1B : (decide (j ≥ tb.size) || (decide (i < ta.size) && decide (ta.getD i 0 < tb.getD j 0))) = false := by
      simp [show ¬ (j ≥ tb.size) by omega, hi]
    have h2B : (decide (i ≥ ta.size) || decide (tb.getD j 0 < ta.getD i 0)) = true := by
      simp [show i ≥ ta.size by omega]
    rw [ite_eq_left hcondB]
    simp only [h1B, h2B, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, by dsimp only; omega⟩
    dsimp only
    have htb : tb.getD j 0 = tb[j] := getD_eq_getElem tb hj 0
    have hvb_j : vb.getD j 0 = vb[j]'(Nat.lt_of_lt_of_le hj hvb) := getD_eq_getElem vb _ 0
    have hkb_j : (kb.data.map UInt8.toNat).getD j 0 = kb[j].toNat := byteArray_getD_map (Nat.lt_of_lt_of_le hj hkb)
    have hkb2 : (kb[j] == (2 : UInt8)) = ((kb.data.map UInt8.toNat).getD j 0 == 2) := by
      rw [hkb_j]; exact u8_beq_nat _ 2 (by norm_num)
    have hkb0 : (kb[j] == (0 : UInt8)) = ((kb.data.map UInt8.toNat).getD j 0 == 0) := by
      rw [hkb_j]; exact u8_beq_nat _ 0 (by norm_num)
    rw [hinv, autoMergeGo_step, dite_eq_right hi, dite_eq_left hj]
    simp only [htb, hvb_j, hkb2, hkb0, m2Prepared_eq, ← apply_ite prepareField,
      m2PreparedRight_eq, m2B_fun, m2_fun, a2_fun, kt_sub2]
  · have hcondB : (decide (i < ta.size) || decide (j < tb.size)) = false := by simp [hi, hj]
    rw [ite_eq_right (Bool.eq_false_iff.mp hcondB), hinv, autoMergeGo_step, dite_eq_right hi, dite_eq_right hj]
    rfl

private theorem autoHalfGo_step (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size)
    (ts : Array ℕ) (xs : Array FE2) (ks : ByteArray) :
    autoHalfGo cs vs prepY sh n i hcs hvs ts xs ks =
      if hi : i < n then
        let c := cs[i]
        let v := vs[i]
        let d := c + sh
        if d &&& 1 == 0 then
          let pair := if hi1 : i + 1 < n then cs[i + 1] == c + 1 else false
          if hp : pair then
            have hi1' : i + 1 < n := by
              dsimp only [pair] at hp; split at hp <;> [assumption; simp at hp]
            let v' := vs[i + 1]
            autoHalfGo cs vs prepY sh n (i + 2) hcs hvs (ts.push (d >>> 1))
              (xs.push (a2 v (m2Prepared prepY (a2 v v')))) (ks.push 2)
          else
            autoHalfGo cs vs prepY sh n (i + 1) hcs hvs (ts.push (d >>> 1)) (xs.push v) (ks.push 0)
        else
          autoHalfGo cs vs prepY sh n (i + 1) hcs hvs (ts.push (d >>> 1)) (xs.push v) (ks.push 1)
      else (ts, xs, ks) := by
  rw [autoHalfGo]

private theorem autoMergeGo_one (rxk ryk v : FE2) (t0 t1 : ℕ) (k0 k1 : UInt8)
    (hk0 : k0.toNat < 2) (hk1 : k1.toNat < 2) :
    let p := m2B rxk ryk
    let e0 := if k0 == 0 then a2 (a2 (a2 1 rxk) ryk) p else a2 ryk p
    let e1 := if k1 == 0 then a2 rxk p else p
    autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
      (prepareField (a2 (a2 (a2 1 rxk) ryk) p))
      (prepareField (a2 ryk p))
      (prepareField (a2 rxk p))
      (prepareField p)
      #[t0] #[t1] #[v] #[v] (ByteArray.mk #[k0]) (ByteArray.mk #[k1])
      (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      0 0 (Array.mkEmpty 2) (Array.mkEmpty 2) =
      if t0 < t1 then (#[t0, t1], #[m2B v e0, m2B v e1])
      else if t1 < t0 then (#[t1, t0], #[m2B v e1, m2B v e0])
      else (#[t0], #[a2 (m2B v e0) (m2B v e1)]) := by
  dsimp only
  have hne0 : (k0 == 2) = false := beq_false_of_ne (fun h => by rw [h] at hk0; simp at hk0)
  have hne1 : (k1 == 2) = false := beq_false_of_ne (fun h => by rw [h] at hk1; simp at hk1)
  have hnt0 : (k0 != 2) = true := by simp [bne, hne0]
  have hnt1 : (k1 != 2) = true := by simp [bne, hne1]
  have hka : (ByteArray.mk #[k0])[0]'(by show 0 < 1; omega) = k0 := rfl
  have hkb : (ByteArray.mk #[k1])[0]'(by show 0 < 1; omega) = k1 := rfl
  have hv : (#[v] : Array FE2)[0]'(by simp) = v := rfl
  have hta : (#[t0] : Array ℕ)[0]'(by simp) = t0 := rfl
  have htb : (#[t1] : Array ℕ)[0]'(by simp) = t1 := rfl
  by_cases hlt1 : t0 < t1
  · rw [ite_eq_left hlt1, autoMergeGo_step, dite_eq_left (by simp), dite_eq_left (by simp),
      ite_eq_left (by simpa [hta, htb] using hlt1),
      autoMergeGo_step, dite_eq_right (by simp), dite_eq_left (by simp),
      autoMergeGo_step, dite_eq_right (by simp), dite_eq_right (by simp)]
    simp only [Array.mkEmpty_eq, hka, hkb, hv, hta, htb, hne0, hne1, Bool.false_eq_true, ↓reduceIte,
      ← apply_ite prepareField, m2PreparedRight_eq]
    rfl
  · rw [ite_eq_right hlt1]
    by_cases hlt2 : t1 < t0
    · rw [ite_eq_left hlt2, autoMergeGo_step, dite_eq_left (by simp), dite_eq_left (by simp),
        ite_eq_right (by simpa [hta, htb] using hlt1), ite_eq_left (by simpa [hta, htb] using hlt2),
        autoMergeGo_step, dite_eq_left (by simp), dite_eq_right (by simp),
        autoMergeGo_step, dite_eq_right (by simp), dite_eq_right (by simp)]
      simp only [Array.mkEmpty_eq, hka, hkb, hv, hta, htb, hne0, hne1, Bool.false_eq_true, ↓reduceIte,
        ← apply_ite prepareField, m2PreparedRight_eq]
      rfl
    · rw [ite_eq_right hlt2, autoMergeGo_step, dite_eq_left (by simp), dite_eq_left (by simp),
        ite_eq_right (by simpa [hta, htb] using hlt1), ite_eq_right (by simpa [hta, htb] using hlt2),
        autoMergeGo_step, dite_eq_right (by simp), dite_eq_right (by simp)]
      simp only [Array.mkEmpty_eq, hka, hkb, hv, hta, hnt0, hnt1, Bool.and_self, ↓reduceIte,
        m2PreparedAdd2_eq, ← apply_ite prepareField, m2PreparedRight_eq]
      rfl

private theorem autoHalfGo_one (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n : ℕ)
    (hn : n = 1) (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    autoHalfGo cs vs prepY sh n 0 hcs hvs
        (Array.mkEmpty n) (Array.mkEmpty n) (ByteArray.emptyWithCapacity n) =
      (#[(cs[0]'(by omega) + sh) >>> 1], #[vs[0]'(by omega)],
        ByteArray.mk #[if (cs[0]'(by omega) + sh) &&& 1 == 0 then (0 : UInt8) else 1]) := by
  subst hn
  rw [autoHalfGo_step, dite_eq_left (by omega)]
  dsimp only
  by_cases hev : ((cs[0] + sh) &&& 1 == 0) = true
  · conv_lhs =>
      rw [ite_eq_left hev]
      rw [dite_eq_right (by simp), autoHalfGo_step, dite_eq_right (by omega)]
    simp only [Array.mkEmpty_eq, hev, ↓reduceIte]; rfl
  · conv_lhs =>
      rw [ite_eq_right hev, autoHalfGo_step, dite_eq_right (by omega)]
    simp only [Array.mkEmpty_eq, hev]; rfl

private theorem autoHalfGo_two (cs : Array ℕ) (vs : Array FE2) (ryk : FE2) (sh n : ℕ)
    (hn : n = 2) (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    let c0 := cs[0]'(by omega)
    let c1 := cs[1]'(by omega)
    let v0 := vs[0]'(by omega)
    let v1 := vs[1]'(by omega)
    let d0 := c0 + sh
    let d1 := c1 + sh
    autoHalfGo cs vs (prepareField ryk) sh n 0 hcs hvs
        (Array.mkEmpty n) (Array.mkEmpty n) (ByteArray.emptyWithCapacity n) =
      if d0 &&& 1 == 0 && c1 == c0 + 1 then
        (#[d0 >>> 1], #[a2 v0 (m2B ryk (a2 v0 v1))], ByteArray.mk #[2])
      else
        (#[d0 >>> 1, d1 >>> 1], #[v0, v1],
          ByteArray.mk #[if d0 &&& 1 == 0 then 0 else 1, if d1 &&& 1 == 0 then 0 else 1]) := by
  subst hn
  dsimp only
  rw [autoHalfGo_step, dite_eq_left (by omega)]
  dsimp only
  by_cases hev0 : ((cs[0] + sh) &&& 1 == 0) = true
  · by_cases hpair : (cs[1] == cs[0] + 1) = true
    · have hcond : (if hi1 : 0 + 1 < 2 then cs[0 + 1] == cs[0] + 1 else false) = true := by
        rw [dite_eq_left (by omega)]; exact hpair
      have hboth : (((cs[0] + sh) &&& 1 == 0) && (cs[1] == cs[0] + 1)) = true := by
        simp only [hev0, hpair, Bool.and_self]
      conv_rhs => rw [ite_eq_left hboth]
      conv_lhs =>
        rw [ite_eq_left hev0]
        rw [dite_eq_left hcond, autoHalfGo_step, dite_eq_right (by omega)]
      simp only [Array.mkEmpty_eq, m2Prepared_eq]; rfl
    · have hcond : ¬ (if hi1 : 0 + 1 < 2 then cs[0 + 1] == cs[0] + 1 else false) = true := by
        rw [dite_eq_left (by omega)]; exact hpair
      have hboth : ¬ (((cs[0] + sh) &&& 1 == 0) && (cs[1] == cs[0] + 1)) = true := by
        simp only [Bool.and_eq_true, not_and]; intro _; exact hpair
      conv_rhs => rw [ite_eq_right hboth]
      conv_lhs =>
        rw [ite_eq_left hev0]
        rw [dite_eq_right hcond, autoHalfGo_step, dite_eq_left (by omega)]
      dsimp only
      by_cases hev1 : ((cs[1] + sh) &&& 1 == 0) = true
      · conv_lhs =>
          rw [ite_eq_left hev1]
          rw [dite_eq_right (by simp), autoHalfGo_step, dite_eq_right (by omega)]
        simp only [Array.mkEmpty_eq, hev0, hev1, ↓reduceIte]; rfl
      · conv_lhs =>
          rw [ite_eq_right hev1, autoHalfGo_step, dite_eq_right (by omega)]
        simp only [Array.mkEmpty_eq, hev0, hev1, ↓reduceIte]; rfl
  · have hboth : ¬ (((cs[0] + sh) &&& 1 == 0) && (cs[1] == cs[0] + 1)) = true := by
      simp only [Bool.and_eq_true, not_and]; intro h; exact absurd h hev0
    conv_rhs => rw [ite_eq_right hboth]
    conv_lhs => rw [ite_eq_right hev0, autoHalfGo_step, dite_eq_left (by omega)]
    dsimp only
    by_cases hev1 : ((cs[1] + sh) &&& 1 == 0) = true
    · conv_lhs =>
        rw [ite_eq_left hev1]
        rw [dite_eq_right (by simp), autoHalfGo_step, dite_eq_right (by omega)]
      simp only [Array.mkEmpty_eq, hev0, hev1, ↓reduceIte, Bool.false_eq_true]; rfl
    · conv_lhs =>
        rw [ite_eq_right hev1, autoHalfGo_step, dite_eq_right (by omega)]
      simp only [Array.mkEmpty_eq, hev0, hev1, ↓reduceIte, Bool.false_eq_true]; rfl

private theorem pick2_eq {α : Type} [Inhabited α] (a b : α) (two : Bool) (i : ℕ)
    (hi : i < if two then 2 else 1) :
    pick2 i a b = (if two then #[a, b] else #[a]).getD i default := by
  cases two with
  | false =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | true =>
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl <;> rfl

private theorem autoMerge2Go_eq (rxk ryk : FE2) (twoA twoB : Bool)
    (t0a t0b : ℕ) (v0a v0b : FE2) (k0a k0b : ℕ) (t1a t1b : ℕ) (v1a v1b : FE2) (k1a k1b : ℕ)
    (hk0a : k0a < 3) (hk0b : k0b < 3) (hk1a : k1a < 3) (hk1b : k1b < 3) :
    let p := m2B rxk ryk
    let e00 := a2 (a2 (a2 1 rxk) ryk) p
    let e01 := a2 ryk p
    let e10 := a2 rxk p
    let e11 := p
    let lenA := if twoA then 2 else 1
    let lenB := if twoB then 2 else 1
    let ta := if twoA then #[t0a, t0b] else #[t0a]
    let va := if twoA then #[v0a, v0b] else #[v0a]
    let ka := ByteArray.mk (if twoA then #[UInt8.ofNat k0a, UInt8.ofNat k0b] else #[UInt8.ofNat k0a])
    let tb := if twoB then #[t1a, t1b] else #[t1a]
    let vb := if twoB then #[v1a, v1b] else #[v1a]
    let kb := ByteArray.mk (if twoB then #[UInt8.ofNat k1a, UInt8.ofNat k1b] else #[UInt8.ofNat k1a])
    ∀ (hva : ta.size ≤ va.size) (hvb : tb.size ≤ vb.size) (hka : ta.size ≤ ka.size) (hkb : tb.size ≤ kb.size)
      d i j oc ov, (lenA - i) + (lenB - j) = d →
      autoMerge2Go (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
          (prepareField e00) (prepareField e01) (prepareField e10) (prepareField e11)
          lenA lenB t0a t0b v0a v0b k0a k0b t1a t1b v1a v1b k1a k1b i j oc ov =
        autoMergeGo (prepareField rxk) (prepareField (a2 1 rxk)) (prepareField ryk) (prepareField (a2 1 ryk))
          (prepareField e00) (prepareField e01) (prepareField e10) (prepareField e11)
          ta tb va vb ka kb hva hvb hka hkb i j oc ov := by
  dsimp only
  have hszA : (if twoA then #[t0a, t0b] else #[t0a]).size = if twoA then 2 else 1 := by
    cases twoA <;> rfl
  have hszB : (if twoB then #[t1a, t1b] else #[t1a]).size = if twoB then 2 else 1 := by
    cases twoB <;> rfl
  have hszVa : (if twoA then #[v0a, v0b] else #[v0a]).size = if twoA then 2 else 1 := by
    cases twoA <;> rfl
  have hszVb : (if twoB then #[v1a, v1b] else #[v1a]).size = if twoB then 2 else 1 := by
    cases twoB <;> rfl
  have hszKa : (ByteArray.mk (if twoA then #[UInt8.ofNat k0a, UInt8.ofNat k0b] else #[UInt8.ofNat k0a])).size =
      if twoA then 2 else 1 := by
    cases twoA <;> rfl
  have hszKb : (ByteArray.mk (if twoB then #[UInt8.ofNat k1a, UInt8.ofNat k1b] else #[UInt8.ofNat k1a])).size =
      if twoB then 2 else 1 := by
    cases twoB <;> rfl
  intro hva hvb hka hkb d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j oc ov hd
    rw [autoMerge2Go, autoMergeGo_step]
    by_cases hi : i < if twoA then 2 else 1 <;> by_cases hj : j < if twoB then 2 else 1
    · have hcondB : (decide (i < if twoA then 2 else 1) || decide (j < if twoB then 2 else 1)) = true := by simp [hi]
      have hi_ta : i < (if twoA then #[t0a, t0b] else #[t0a]).size := by rw [hszA]; exact hi
      have hj_tb : j < (if twoB then #[t1a, t1b] else #[t1a]).size := by rw [hszB]; exact hj
      rw [ite_eq_left hcondB, dite_eq_left hi_ta, dite_eq_left hj_tb]
      dsimp only
      have hta : pick2 i t0a t0b = (if twoA then #[t0a, t0b] else #[t0a])[i] := by
        rw [pick2_eq t0a t0b twoA i hi, getD_eq_getElem _ hi_ta]
      have htb : pick2 j t1a t1b = (if twoB then #[t1a, t1b] else #[t1a])[j] := by
        rw [pick2_eq t1a t1b twoB j hj, getD_eq_getElem _ hj_tb]
      have hva_eq : pick2 i v0a v0b = (if twoA then #[v0a, v0b] else #[v0a])[i]'(by rw [hszVa]; exact hi) := by
        rw [pick2_eq v0a v0b twoA i hi, getD_eq_getElem _ (by rw [hszVa]; exact hi)]
      have hvb_eq : pick2 j v1a v1b = (if twoB then #[v1a, v1b] else #[v1a])[j]'(by rw [hszVb]; exact hj) := by
        rw [pick2_eq v1a v1b twoB j hj, getD_eq_getElem _ (by rw [hszVb]; exact hj)]
      have hka_v : (ByteArray.mk (if twoA then #[UInt8.ofNat k0a, UInt8.ofNat k0b] else #[UInt8.ofNat k0a]))[i]'(by rw [hszKa]; exact hi) =
          UInt8.ofNat (pick2 i k0a k0b) := by
        cases twoA
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl
        · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hi2 with rfl | rfl <;> rfl
      have hkb_v : (ByteArray.mk (if twoB then #[UInt8.ofNat k1a, UInt8.ofNat k1b] else #[UInt8.ofNat k1a]))[j]'(by rw [hszKb]; exact hj) =
          UInt8.ofNat (pick2 j k1a k1b) := by
        cases twoB
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0; rfl
        · have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
          rcases hj2 with rfl | rfl <;> rfl
      have hk0_lt : pick2 i k0a k0b < 3 := by
        unfold pick2; split_ifs <;> assumption
      have hk1_lt : pick2 j k1a k1b < 3 := by
        unfold pick2; split_ifs <;> assumption
      have hka2 : (UInt8.ofNat (pick2 i k0a k0b) == (2 : UInt8)) = (pick2 i k0a k0b == 2) :=
        u8_ofNat_beq2 _ hk0_lt
      have hka0 : (UInt8.ofNat (pick2 i k0a k0b) == (0 : UInt8)) = (pick2 i k0a k0b == 0) :=
        u8_ofNat_beq0 _ hk0_lt
      have hkb2 : (UInt8.ofNat (pick2 j k1a k1b) == (2 : UInt8)) = (pick2 j k1a k1b == 2) :=
        u8_ofNat_beq2 _ hk1_lt
      have hkb0 : (UInt8.ofNat (pick2 j k1a k1b) == (0 : UInt8)) = (pick2 j k1a k1b == 0) :=
        u8_ofNat_beq0 _ hk1_lt
      rw [hta, htb, hva_eq, hvb_eq, hka_v, hkb_v, hka2, hka0, hkb2, hkb0]
      set a := (if twoA then #[t0a, t0b] else #[t0a])[i]
      set b := (if twoB then #[t1a, t1b] else #[t1a])[j]
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · have hc1 : (decide (j ≥ if twoB then 2 else 1) || (decide (i < if twoA then 2 else 1) && decide (a < b))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; right; exact ⟨hi, hlt⟩
        rw [ite_eq_left hc1, ite_eq_left hlt]
        simp only [m2Prepared_ni_eq, m2PreparedRight_ni_eq]
        exact ih ((if twoA then 2 else 1) - (i + 1) + ((if twoB then 2 else 1) - j)) (by omega) _ _ _ _ rfl
      · have hc1 : (decide (j ≥ if twoB then 2 else 1) || (decide (i < if twoA then 2 else 1) && decide (a < b))) = false := by
          simp only [ge_iff_le, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, Or.inr (by omega)⟩
        have hc2 : (decide (i ≥ if twoA then 2 else 1) || decide (b < a)) = false := by
          simp only [ge_iff_le, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [ite_eq_right (Bool.eq_false_iff.mp hc1), ite_eq_right (Bool.eq_false_iff.mp hc2),
          ite_eq_right (show ¬ (a < b) by omega), ite_eq_right (show ¬ (b < a) by omega)]
        simp only [bne, hka2, hkb2, m2Prepared_ni_eq, m2PreparedAdd2_ni_eq, m2MergeSame_eq]
        exact ih ((if twoA then 2 else 1) - (i + 1) + ((if twoB then 2 else 1) - (j + 1))) (by omega) _ _ _ _ rfl
      · have hc1 : (decide (j ≥ if twoB then 2 else 1) || (decide (i < if twoA then 2 else 1) && decide (a < b))) = false := by
          simp only [ge_iff_le, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, Or.inr (by omega)⟩
        have hc2 : (decide (i ≥ if twoA then 2 else 1) || decide (b < a)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hgt
        rw [ite_eq_right (Bool.eq_false_iff.mp hc1), ite_eq_left hc2,
          ite_eq_right (show ¬ (a < b) by omega), ite_eq_left hgt]
        simp only [m2Prepared_ni_eq, m2PreparedRight_ni_eq]
        exact ih ((if twoA then 2 else 1) - i + ((if twoB then 2 else 1) - (j + 1))) (by omega) _ _ _ _ rfl
    · have hcondB : (decide (i < if twoA then 2 else 1) || decide (j < if twoB then 2 else 1)) = true := by simp [hi]
      have h1B : (decide (j ≥ if twoB then 2 else 1) ||
            (decide (i < if twoA then 2 else 1) && decide (pick2 i t0a t0b < pick2 j t1a t1b))) = true := by
        simp only [ge_iff_le, Bool.or_eq_true, decide_eq_true_eq]; left; omega
      have hi_ta : i < (if twoA then #[t0a, t0b] else #[t0a]).size := by rw [hszA]; exact hi
      have hj_tb : ¬ j < (if twoB then #[t1a, t1b] else #[t1a]).size := by rw [hszB]; exact hj
      rw [ite_eq_left hcondB, ite_eq_left h1B, dite_eq_left hi_ta, dite_eq_right hj_tb]
      have hta : pick2 i t0a t0b = (if twoA then #[t0a, t0b] else #[t0a])[i] := by
        rw [pick2_eq t0a t0b twoA i hi, getD_eq_getElem _ hi_ta]
      have hva_eq : pick2 i v0a v0b = (if twoA then #[v0a, v0b] else #[v0a])[i]'(by rw [hszVa]; exact hi) := by
        rw [pick2_eq v0a v0b twoA i hi, getD_eq_getElem _ (by rw [hszVa]; exact hi)]
      have hka_v : (ByteArray.mk (if twoA then #[UInt8.ofNat k0a, UInt8.ofNat k0b] else #[UInt8.ofNat k0a]))[i]'(by rw [hszKa]; exact hi) =
          UInt8.ofNat (pick2 i k0a k0b) := by
        cases twoA
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl
        · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hi2 with rfl | rfl <;> rfl
      have hk0_lt : pick2 i k0a k0b < 3 := by unfold pick2; split_ifs <;> assumption
      have hka2 : (UInt8.ofNat (pick2 i k0a k0b) == (2 : UInt8)) = (pick2 i k0a k0b == 2) :=
        u8_ofNat_beq2 _ hk0_lt
      have hka0 : (UInt8.ofNat (pick2 i k0a k0b) == (0 : UInt8)) = (pick2 i k0a k0b == 0) :=
        u8_ofNat_beq0 _ hk0_lt
      rw [hta, hva_eq, hka_v]
      dsimp only
      rw [hka2, hka0]
      simp only [m2Prepared_ni_eq, m2PreparedRight_ni_eq]
      exact ih ((if twoA then 2 else 1) - (i + 1) + ((if twoB then 2 else 1) - j)) (by omega) _ _ _ _ rfl
    · have hcondB : (decide (i < if twoA then 2 else 1) || decide (j < if twoB then 2 else 1)) = true := by simp [hj]
      have h1B : (decide (j ≥ if twoB then 2 else 1) ||
            (decide (i < if twoA then 2 else 1) && decide (pick2 i t0a t0b < pick2 j t1a t1b))) = false := by
        simp only [ge_iff_le, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, Or.inl hi⟩
      have h2B : (decide (i ≥ if twoA then 2 else 1) || decide (pick2 j t1a t1b < pick2 i t0a t0b)) = true := by
        simp only [ge_iff_le, Bool.or_eq_true, decide_eq_true_eq]; left; omega
      have hi_ta : ¬ i < (if twoA then #[t0a, t0b] else #[t0a]).size := by rw [hszA]; exact hi
      have hj_tb : j < (if twoB then #[t1a, t1b] else #[t1a]).size := by rw [hszB]; exact hj
      rw [ite_eq_left hcondB, ite_eq_right (Bool.eq_false_iff.mp h1B), ite_eq_left h2B, dite_eq_right hi_ta, dite_eq_left hj_tb]
      have htb : pick2 j t1a t1b = (if twoB then #[t1a, t1b] else #[t1a])[j] := by
        rw [pick2_eq t1a t1b twoB j hj, getD_eq_getElem _ hj_tb]
      have hvb_eq : pick2 j v1a v1b = (if twoB then #[v1a, v1b] else #[v1a])[j]'(by rw [hszVb]; exact hj) := by
        rw [pick2_eq v1a v1b twoB j hj, getD_eq_getElem _ (by rw [hszVb]; exact hj)]
      have hkb_v : (ByteArray.mk (if twoB then #[UInt8.ofNat k1a, UInt8.ofNat k1b] else #[UInt8.ofNat k1a]))[j]'(by rw [hszKb]; exact hj) =
          UInt8.ofNat (pick2 j k1a k1b) := by
        cases twoB
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0; rfl
        · have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
          rcases hj2 with rfl | rfl <;> rfl
      have hk1_lt : pick2 j k1a k1b < 3 := by unfold pick2; split_ifs <;> assumption
      have hkb2 : (UInt8.ofNat (pick2 j k1a k1b) == (2 : UInt8)) = (pick2 j k1a k1b == 2) :=
        u8_ofNat_beq2 _ hk1_lt
      have hkb0 : (UInt8.ofNat (pick2 j k1a k1b) == (0 : UInt8)) = (pick2 j k1a k1b == 0) :=
        u8_ofNat_beq0 _ hk1_lt
      rw [htb, hvb_eq, hkb_v]
      dsimp only
      rw [hkb2, hkb0]
      simp only [m2Prepared_ni_eq, m2PreparedRight_ni_eq]
      exact ih ((if twoA then 2 else 1) - i + ((if twoB then 2 else 1) - (j + 1))) (by omega) _ _ _ _ rfl
    · have hcondB : (decide (i < if twoA then 2 else 1) || decide (j < if twoB then 2 else 1)) = false := by simp [hi, hj]
      have hi_ta : ¬ i < (if twoA then #[t0a, t0b] else #[t0a]).size := by rw [hszA]; exact hi
      have hj_tb : ¬ j < (if twoB then #[t1a, t1b] else #[t1a]).size := by rw [hszB]; exact hj
      rw [ite_eq_right (Bool.eq_false_iff.mp hcondB), dite_eq_right hi_ta, dite_eq_right hj_tb]

theorem autoStepP2B_eq (R : ℕ) (rxk ryk : FE2) (cs : Array ℕ) (vs : Array FE2) :
    autoStepP2B R rxk ryk cs vs = autoStepP2 R rxk ryk cs vs := by
  by_cases hvs : cs.size ≤ vs.size
  · rw [autoStepP2_eqG, auto_autoStepP_eq]
    have ha0 := autoHalfGo_eq_auto_half cs vs ryk 0 hvs
    have haR := autoHalfGo_eq_auto_half cs vs ryk R hvs
    dsimp only at ha0 haR
    set r0 := autoHalfGo cs vs (prepareField ryk) 0 cs.size 0 (le_refl _) hvs
      (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
    set rR := autoHalfGo cs vs (prepareField ryk) R cs.size 0 (le_refl _) hvs
      (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
    have h0sz := autoHalfGo_sizes cs vs (prepareField ryk) 0 cs.size (le_refl _) hvs cs.size 0
      (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
      (Nat.sub_zero _) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
    have hRsz := autoHalfGo_sizes cs vs (prepareField ryk) R cs.size (le_refl _) hvs cs.size 0
      (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
      (Nat.sub_zero _) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
    rw [← ha0, ← haR, ← autoMergeGo_eq_auto_merge rxk ryk r0.1 rR.1 r0.2.1 rR.2.1 r0.2.2 rR.2.2
      (le_of_eq h0sz.1) (le_of_eq hRsz.1) (le_of_eq h0sz.2) (le_of_eq hRsz.2)]
    unfold autoStepP2B
    rw [dite_eq_left hvs]
    dsimp only
    by_cases h0 : cs.size = 0
    · rw [dite_eq_left h0]
      have hz0 : r0 = (#[], #[], ByteArray.emptyWithCapacity 0) := by
        dsimp only [r0]; rw [autoHalfGo_step, dite_eq_right (by omega)]; rfl
      have hzR : rR = (#[], #[], ByteArray.emptyWithCapacity 0) := by
        dsimp only [rR]; rw [autoHalfGo_step, dite_eq_right (by omega)]; rfl
      rw [autoMergeGo_step]
      have hsz0 : r0.1.size = 0 := by rw [hz0]; rfl
      have hszR : rR.1.size = 0 := by rw [hzR]; rfl
      rw [dite_eq_right (by omega), dite_eq_right (by omega), hsz0, hszR]
      simp only [Array.mkEmpty_eq]
    · rw [dite_eq_right h0]
      by_cases h1 : cs.size = 1
      · rw [dite_eq_left h1]
        have hr0_1 : r0 = (#[(cs[0]'(by omega) + 0) >>> 1], #[vs[0]'(by omega)],
            ByteArray.mk #[if (cs[0]'(by omega) + 0) &&& 1 == 0 then 0 else 1]) :=
          autoHalfGo_one cs vs (prepareField ryk) 0 cs.size h1 (le_refl _) hvs
        have hrR_1 : rR = (#[(cs[0]'(by omega) + R) >>> 1], #[vs[0]'(by omega)],
            ByteArray.mk #[if (cs[0]'(by omega) + R) &&& 1 == 0 then 0 else 1]) :=
          autoHalfGo_one cs vs (prepareField ryk) R cs.size h1 (le_refl _) hvs
        have hsz2 : r0.1.size + rR.1.size = 2 := by rw [hr0_1, hrR_1]; rfl
        set k0 : UInt8 := if (cs[0]'(by omega) &&& 1 == 0) = true then 0 else 1
        set k1 : UInt8 := if ((cs[0]'(by omega) + R) &&& 1 == 0) = true then 0 else 1
        have hk0 : k0.toNat < 2 := by dsimp only [k0]; split_ifs <;> decide
        have hk1 : k1.toNat < 2 := by dsimp only [k1]; split_ifs <;> decide
        have hm1 := autoMergeGo_one rxk ryk (vs[0]'(by omega)) (cs[0]'(by omega) >>> 1)
          ((cs[0]'(by omega) + R) >>> 1) k0 k1 hk0 hk1
        have hk00 : (k0 == 0) = (cs[0]'(by omega) &&& 1 == 0) := by
          dsimp only [k0]; split_ifs <;> simp_all
        have hk10 : (k1 == 0) = ((cs[0]'(by omega) + R) &&& 1 == 0) := by
          dsimp only [k1]; split_ifs <;> simp_all
        simp only [hr0_1, hrR_1, Nat.add_zero] at hsz2 ⊢
        rw [hsz2, hm1]
        simp only [hk00, hk10]
      · rw [dite_eq_right h1]
        by_cases h2 : cs.size = 2
        · rw [dite_eq_left h2]
          have hr0_2 := autoHalfGo_two cs vs ryk 0 cs.size h2 (le_refl _) hvs
          have hrR_2 := autoHalfGo_two cs vs ryk R cs.size h2 (le_refl _) hvs
          have hr0_2' : r0 = if (cs[0]'(by omega) + 0) &&& 1 == 0 && cs[1]'(by omega) == cs[0]'(by omega) + 1 then
              (#[(cs[0]'(by omega) + 0) >>> 1], #[a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))], ByteArray.mk #[2])
            else (#[(cs[0]'(by omega) + 0) >>> 1, (cs[1]'(by omega) + 0) >>> 1], #[vs[0]'(by omega), vs[1]'(by omega)],
              ByteArray.mk #[if (cs[0]'(by omega) + 0) &&& 1 == 0 then 0 else 1, if (cs[1]'(by omega) + 0) &&& 1 == 0 then 0 else 1]) :=
            hr0_2
          have hrR_2' : rR = if (cs[0]'(by omega) + R) &&& 1 == 0 && cs[1]'(by omega) == cs[0]'(by omega) + 1 then
              (#[(cs[0]'(by omega) + R) >>> 1], #[a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))], ByteArray.mk #[2])
            else (#[(cs[0]'(by omega) + R) >>> 1, (cs[1]'(by omega) + R) >>> 1], #[vs[0]'(by omega), vs[1]'(by omega)],
              ByteArray.mk #[if (cs[0]'(by omega) + R) &&& 1 == 0 then 0 else 1, if (cs[1]'(by omega) + R) &&& 1 == 0 then 0 else 1]) :=
            hrR_2
          have hu2 : UInt8.ofNat 2 = (2 : UInt8) := rfl
          have hu01 : ∀ b : Bool, UInt8.ofNat (if b = true then 0 else 1) = if b = true then 0 else 1 := fun b => by cases b <;> rfl
          simp only [hr0_2', hrR_2', Nat.add_zero, m2Prepared_eq]
          by_cases ha : ((cs[0]'(by omega) &&& 1 == 0) && (cs[1]'(by omega) == cs[0]'(by omega) + 1)) = true <;>
            by_cases hb : (((cs[0]'(by omega) + R) &&& 1 == 0) && (cs[1]'(by omega) == cs[0]'(by omega) + 1)) = true <;>
            simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, Array.mkEmpty_eq]
          · have h := autoMerge2Go_eq rxk ryk false false
              (cs[0]'(by omega) >>> 1) 0 (a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))) 0 2 0
              ((cs[0]'(by omega) + R) >>> 1) 0 (a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))) 0 2 0
              (by decide) (by decide) (by decide) (by decide) (le_refl _) (le_refl _) (le_refl _) (le_refl _) 2 0 0 #[] #[] rfl
            simpa only [Array.mkEmpty_eq, ↓reduceIte, Bool.false_eq_true, hu2] using h
          · have h := autoMerge2Go_eq rxk ryk false true
              (cs[0]'(by omega) >>> 1) 0 (a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))) 0 2 0
              ((cs[0]'(by omega) + R) >>> 1) ((cs[1]'(by omega) + R) >>> 1) (vs[0]'(by omega)) (vs[1]'(by omega))
              (if (cs[0]'(by omega) + R) &&& 1 == 0 then 0 else 1) (if (cs[1]'(by omega) + R) &&& 1 == 0 then 0 else 1)
              (by decide) (by decide) (by split_ifs <;> decide) (by split_ifs <;> decide)
              (le_refl _) (le_refl _) (le_refl _) (le_refl _) 3 0 0 #[] #[] rfl
            simpa only [Array.mkEmpty_eq, ↓reduceIte, Bool.false_eq_true, hu2, hu01] using h
          · have h := autoMerge2Go_eq rxk ryk true false
              (cs[0]'(by omega) >>> 1) (cs[1]'(by omega) >>> 1) (vs[0]'(by omega)) (vs[1]'(by omega))
              (if cs[0]'(by omega) &&& 1 == 0 then 0 else 1) (if cs[1]'(by omega) &&& 1 == 0 then 0 else 1)
              ((cs[0]'(by omega) + R) >>> 1) 0 (a2 (vs[0]'(by omega)) (m2B ryk (a2 (vs[0]'(by omega)) (vs[1]'(by omega))))) 0 2 0
              (by split_ifs <;> decide) (by split_ifs <;> decide) (by decide) (by decide)
              (le_refl _) (le_refl _) (le_refl _) (le_refl _) 3 0 0 #[] #[] rfl
            simpa only [Array.mkEmpty_eq, ↓reduceIte, Bool.false_eq_true, hu2, hu01] using h
          · have h := autoMerge2Go_eq rxk ryk true true
              (cs[0]'(by omega) >>> 1) (cs[1]'(by omega) >>> 1) (vs[0]'(by omega)) (vs[1]'(by omega))
              (if cs[0]'(by omega) &&& 1 == 0 then 0 else 1) (if cs[1]'(by omega) &&& 1 == 0 then 0 else 1)
              ((cs[0]'(by omega) + R) >>> 1) ((cs[1]'(by omega) + R) >>> 1) (vs[0]'(by omega)) (vs[1]'(by omega))
              (if (cs[0]'(by omega) + R) &&& 1 == 0 then 0 else 1) (if (cs[1]'(by omega) + R) &&& 1 == 0 then 0 else 1)
              (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> decide)
              (le_refl _) (le_refl _) (le_refl _) (le_refl _) 4 0 0 #[] #[] rfl
            simpa only [Array.mkEmpty_eq, ↓reduceIte, Bool.false_eq_true, hu01] using h
        · rw [dite_eq_right h2]
  · unfold autoStepP2B
    rw [dite_eq_right hvs]

private def halfList (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) : List (ℕ × FE2 × UInt8) :=
  if hi : i < n then
    let c := cs[i]
    let v := vs[i]
    let d := c + sh
    if d &&& 1 == 0 then
      let pair := if hi1 : i + 1 < n then cs[i + 1] == c + 1 else false
      if hp : pair then
        have hi1' : i + 1 < n := by dsimp only [pair] at hp; split at hp <;> [assumption; simp at hp]
        (d >>> 1, a2 v (m2Prepared prepY (a2 v vs[i + 1])), (2 : UInt8)) ::
          halfList cs vs prepY sh n (i + 2) hcs hvs
      else
        (d >>> 1, v, (0 : UInt8)) :: halfList cs vs prepY sh n (i + 1) hcs hvs
    else
      (d >>> 1, v, (1 : UInt8)) :: halfList cs vs prepY sh n (i + 1) hcs hvs
  else []
termination_by n - i

private theorem halfList_pair (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (hi : i < n)
    (hev : (((cs[i] + sh) &&& 1) == 0) = true)
    (hp : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true) :
    halfList cs vs prepY sh n i hcs hvs =
      ((cs[i] + sh) >>> 1, a2 vs[i] (m2Prepared prepY (a2 vs[i] (vs[i + 1]'(by have hi1 : i + 1 < n := (by by_contra hno; simp [hno] at hp); omega)))), (2 : UInt8)) ::
        halfList cs vs prepY sh n (i + 2) hcs hvs := by
  rw [halfList, dite_eq_left hi]; dsimp only; rw [ite_eq_left hev, dite_eq_left hp]

private theorem halfList_even (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (hi : i < n)
    (hev : (((cs[i] + sh) &&& 1) == 0) = true)
    (hp : ¬ (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true) :
    halfList cs vs prepY sh n i hcs hvs =
      ((cs[i] + sh) >>> 1, vs[i], (0 : UInt8)) :: halfList cs vs prepY sh n (i + 1) hcs hvs := by
  rw [halfList, dite_eq_left hi]; dsimp only; rw [ite_eq_left hev, dite_eq_right hp]

private theorem halfList_odd (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (hi : i < n)
    (hev : ¬ (((cs[i] + sh) &&& 1) == 0) = true) :
    halfList cs vs prepY sh n i hcs hvs =
      ((cs[i] + sh) >>> 1, vs[i], (1 : UInt8)) :: halfList cs vs prepY sh n (i + 1) hcs hvs := by
  rw [halfList, dite_eq_left hi]; dsimp only; rw [ite_eq_right hev]

private theorem halfList_cons (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n i : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (hi : i < n) :
    ∃ x k rest, halfList cs vs prepY sh n i hcs hvs = ((cs[i] + sh) >>> 1, x, k) :: rest := by
  by_cases hev : (((cs[i] + sh) &&& 1) == 0) = true
  · by_cases hp : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
    · exact ⟨_, _, _, halfList_pair cs vs prepY sh n i hcs hvs hi hev hp⟩
    · exact ⟨_, _, _, halfList_even cs vs prepY sh n i hcs hvs hi hev hp⟩
  · exact ⟨_, _, _, halfList_odd cs vs prepY sh n i hcs hvs hi hev⟩

private def mergeList (sp : StepPre) (la lb : List (ℕ × FE2 × UInt8))
    (oc : Array ℕ) (ov : Array FE2) : Array ℕ × Array FE2 :=
  match la, lb with
  | [], [] => (oc, ov)
  | (a, x, k) :: la', [] =>
    mergeList sp la' [] (oc.push a)
      (ov.push (if k == 2 then m2Prepared sp.prepX1 x else m2PreparedRight x (if k == 0 then sp.prep00 else sp.prep01)))
  | [], (b, y, k') :: lb' =>
    mergeList sp [] lb' (oc.push b)
      (ov.push (if k' == 2 then m2Prepared sp.prepX y else m2PreparedRight y (if k' == 0 then sp.prep10 else sp.prep11)))
  | (a, x, k) :: la', (b, y, k') :: lb' =>
    if a < b then
      mergeList sp la' ((b, y, k') :: lb') (oc.push a)
        (ov.push (if k == 2 then m2Prepared sp.prepX1 x else m2PreparedRight x (if k == 0 then sp.prep00 else sp.prep01)))
    else if b < a then
      mergeList sp ((a, x, k) :: la') lb' (oc.push b)
        (ov.push (if k' == 2 then m2Prepared sp.prepX y else m2PreparedRight y (if k' == 0 then sp.prep10 else sp.prep11)))
    else
      let v :=
        if k != 2 && k' != 2 then
          m2PreparedAdd2 x (if k == 0 then sp.prep00 else sp.prep01) y (if k' == 0 then sp.prep10 else sp.prep11)
        else
          let A := if k == 2 then x else if k == 0 then m2Prepared sp.prepY1 x else m2Prepared sp.prepY x
          let B := if k' == 2 then y else if k' == 0 then m2Prepared sp.prepY1 y else m2Prepared sp.prepY y
          a2 A (m2Prepared sp.prepX (a2 A B))
      mergeList sp la' lb' (oc.push a) (ov.push v)
termination_by la.length + lb.length

private theorem mergeList_cons_nil (sp : StepPre) (a : ℕ) (x : FE2) (k : UInt8)
    (la' : List (ℕ × FE2 × UInt8)) (oc : Array ℕ) (ov : Array FE2) :
    mergeList sp ((a, x, k) :: la') [] oc ov =
      mergeList sp la' [] (oc.push a)
        (ov.push (if k == 2 then m2Prepared sp.prepX1 x else m2PreparedRight x (if k == 0 then sp.prep00 else sp.prep01))) := by
  conv_lhs => unfold mergeList

private theorem mergeList_nil_cons (sp : StepPre) (b : ℕ) (y : FE2) (k' : UInt8)
    (lb' : List (ℕ × FE2 × UInt8)) (oc : Array ℕ) (ov : Array FE2) :
    mergeList sp [] ((b, y, k') :: lb') oc ov =
      mergeList sp [] lb' (oc.push b)
        (ov.push (if k' == 2 then m2Prepared sp.prepX y else m2PreparedRight y (if k' == 0 then sp.prep10 else sp.prep11))) := by
  conv_lhs => unfold mergeList

private theorem mergeList_cons_cons (sp : StepPre) (a : ℕ) (x : FE2) (k : UInt8) (la' : List (ℕ × FE2 × UInt8))
    (b : ℕ) (y : FE2) (k' : UInt8) (lb' : List (ℕ × FE2 × UInt8)) (oc : Array ℕ) (ov : Array FE2) :
    mergeList sp ((a, x, k) :: la') ((b, y, k') :: lb') oc ov =
      if a < b then
        mergeList sp la' ((b, y, k') :: lb') (oc.push a)
          (ov.push (if k == 2 then m2Prepared sp.prepX1 x else m2PreparedRight x (if k == 0 then sp.prep00 else sp.prep01)))
      else if b < a then
        mergeList sp ((a, x, k) :: la') lb' (oc.push b)
          (ov.push (if k' == 2 then m2Prepared sp.prepX y else m2PreparedRight y (if k' == 0 then sp.prep10 else sp.prep11)))
      else
        let v :=
          if k != 2 && k' != 2 then
            m2PreparedAdd2 x (if k == 0 then sp.prep00 else sp.prep01) y (if k' == 0 then sp.prep10 else sp.prep11)
          else
            let A := if k == 2 then x else if k == 0 then m2Prepared sp.prepY1 x else m2Prepared sp.prepY x
            let B := if k' == 2 then y else if k' == 0 then m2Prepared sp.prepY1 y else m2Prepared sp.prepY y
            a2 A (m2Prepared sp.prepX (a2 A B))
        mergeList sp la' lb' (oc.push a) (ov.push v) := by
  conv_lhs => unfold mergeList

private def zip3From (ts : Array ℕ) (vs : Array FE2) (ks : ByteArray) (i : ℕ)
    (hv : ts.size ≤ vs.size) (hk : ts.size ≤ ks.size) : List (ℕ × FE2 × UInt8) :=
  if hi : i < ts.size then
    (ts[i], vs[i]'(by omega), ks[i]'(by omega)) :: zip3From ts vs ks (i + 1) hv hk
  else []
termination_by ts.size - i

private theorem autoHalfGo_halfList (cs : Array ℕ) (vs : Array FE2) (prepY : PreparedField) (sh n : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    ∀ d i ts xs ks, n - i = d → ts.size = xs.size → ts.size = ks.size →
      let r := autoHalfGo cs vs prepY sh n i hcs hvs ts xs ks
      r.1.toList = ts.toList ++ (halfList cs vs prepY sh n i hcs hvs).map (·.1) ∧
      r.2.1.toList = xs.toList ++ (halfList cs vs prepY sh n i hcs hvs).map (·.2.1) ∧
      r.2.2.data.toList = ks.data.toList ++ (halfList cs vs prepY sh n i hcs hvs).map (·.2.2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i ts xs ks hd hx hk
    dsimp only
    by_cases hi : i < n
    · rw [autoHalfGo, halfList, dite_eq_left hi, dite_eq_left hi]
      dsimp only
      by_cases hev : ((cs[i] + sh) &&& 1 == 0) = true
      · rw [ite_eq_left hev, ite_eq_left hev]
        by_cases hp : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
        · rw [dite_eq_left hp, dite_eq_left hp]
          have hi1 : i + 1 < n := by by_contra hno; simp [hno] at hp
          obtain ⟨h1, h2, h3⟩ := ih (n - (i + 2)) (by omega) (i + 2)
            (ts.push ((cs[i] + sh) >>> 1))
            (xs.push (a2 vs[i] (m2Prepared prepY (a2 vs[i] vs[i + 1]))))
            (ks.push 2)
            rfl (by simp [hx]) (by simp [ByteArray.size_push, hk])
          refine ⟨?_, ?_, ?_⟩
          · rw [h1]; simp [Array.toList_push, List.append_assoc]
          · rw [h2]; simp [Array.toList_push, List.append_assoc]
          · rw [h3]; simp [ByteArray.data_push, Array.toList_push, List.append_assoc]
        · rw [dite_eq_right hp, dite_eq_right hp]
          obtain ⟨h1, h2, h3⟩ := ih (n - (i + 1)) (by omega) (i + 1)
            (ts.push ((cs[i] + sh) >>> 1))
            (xs.push vs[i])
            (ks.push 0)
            rfl (by simp [hx]) (by simp [ByteArray.size_push, hk])
          refine ⟨?_, ?_, ?_⟩
          · rw [h1]; simp [Array.toList_push, List.append_assoc]
          · rw [h2]; simp [Array.toList_push, List.append_assoc]
          · rw [h3]; simp [ByteArray.data_push, Array.toList_push, List.append_assoc]
      · rw [ite_eq_right hev, ite_eq_right hev]
        obtain ⟨h1, h2, h3⟩ := ih (n - (i + 1)) (by omega) (i + 1)
          (ts.push ((cs[i] + sh) >>> 1))
          (xs.push vs[i])
          (ks.push 1)
          rfl (by simp [hx]) (by simp [ByteArray.size_push, hk])
        refine ⟨?_, ?_, ?_⟩
        · rw [h1]; simp [Array.toList_push, List.append_assoc]
        · rw [h2]; simp [Array.toList_push, List.append_assoc]
        · rw [h3]; simp [ByteArray.data_push, Array.toList_push, List.append_assoc]
    · rw [autoHalfGo, halfList, dite_eq_right hi, dite_eq_right hi]
      simp

private theorem zip3From_eq_of_eq (ts : Array ℕ) (vs : Array FE2) (ks : ByteArray)
    (hv : ts.size ≤ vs.size) (hk : ts.size ≤ ks.size) (l : List (ℕ × FE2 × UInt8))
    (h1 : ts.toList = l.map (·.1)) (h2 : vs.toList = l.map (·.2.1)) (h3 : ks.data.toList = l.map (·.2.2)) :
    ∀ d i, ts.size - i = d → i ≤ ts.size → zip3From ts vs ks i hv hk = l.drop i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd hle
    by_cases hi : i < ts.size
    · have hl : i < l.length := by
        have : ts.toList.length = l.length := by rw [h1, List.length_map]
        simpa using hi.trans_eq (by simpa using this)
      rw [zip3From, dite_eq_left hi, ih (ts.size - (i + 1)) (by omega) (i + 1) rfl (by omega)]
      rw [List.drop_eq_getElem_cons hl]
      congr 1
      have ht : ts[i] = l[i].1 := by
        have := congrArg (fun xs => xs[i]?) h1
        simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hi, List.getElem?_map,
          List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at this
        exact this
      have hx : vs[i]'(by omega) = l[i].2.1 := by
        have := congrArg (fun xs => xs[i]?) h2
        simp only [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : i < vs.size), List.getElem?_map,
          List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at this
        exact this
      have hkx : ks[i]'(by omega) = l[i].2.2 := by
        have := congrArg (fun xs => xs[i]?) h3
        have hki : i < ks.data.size := by show i < ks.size; omega
        simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hki, List.getElem?_map,
          List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at this
        exact this
      rw [ht, hx, hkx]
    · rw [zip3From, dite_eq_right hi]
      have hl : l.length ≤ i := by
        have : ts.toList.length = l.length := by rw [h1, List.length_map]
        have : ts.size = l.length := by simpa using this
        omega
      rw [List.drop_eq_nil_of_le hl]

private theorem autoMergeGo_mergeList (sp : StepPre) (ta tb : Array ℕ) (va vb : Array FE2)
    (ka kb : ByteArray) (hva : ta.size ≤ va.size) (hvb : tb.size ≤ vb.size)
    (hka : ta.size ≤ ka.size) (hkb : tb.size ≤ kb.size) :
    ∀ d i j oc ov, (ta.size - i) + (tb.size - j) = d →
      autoMergeGo sp.prepX sp.prepX1 sp.prepY sp.prepY1 sp.prep00 sp.prep01 sp.prep10 sp.prep11
          ta tb va vb ka kb hva hvb hka hkb i j oc ov =
        mergeList sp (zip3From ta va ka i hva hka) (zip3From tb vb kb j hvb hkb) oc ov := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j oc ov hd
    rw [autoMergeGo_step]
    by_cases hi : i < ta.size <;> by_cases hj : j < tb.size
    · have hza : zip3From ta va ka i hva hka =
          (ta[i], va[i]'(by omega), ka[i]'(by omega)) :: zip3From ta va ka (i + 1) hva hka := by
        rw [zip3From, dite_eq_left hi]
      have hzb : zip3From tb vb kb j hvb hkb =
          (tb[j], vb[j]'(by omega), kb[j]'(by omega)) :: zip3From tb vb kb (j + 1) hvb hkb := by
        rw [zip3From, dite_eq_left hj]
      rw [dite_eq_left hi, dite_eq_left hj, hza, hzb]
      dsimp only
      rw [mergeList]
      by_cases hlt1 : ta[i] < tb[j]
      · rw [ite_eq_left hlt1, ite_eq_left hlt1, ← hzb]
        exact ih _ (by omega) (i + 1) j _ _ rfl
      · rw [ite_eq_right hlt1, ite_eq_right hlt1]
        by_cases hlt2 : tb[j] < ta[i]
        · rw [ite_eq_left hlt2, ite_eq_left hlt2, ← hza]
          exact ih _ (by omega) i (j + 1) _ _ rfl
        · rw [ite_eq_right hlt2, ite_eq_right hlt2]
          exact ih _ (by omega) (i + 1) (j + 1) _ _ rfl
    · have hza : zip3From ta va ka i hva hka =
          (ta[i], va[i]'(by omega), ka[i]'(by omega)) :: zip3From ta va ka (i + 1) hva hka := by
        rw [zip3From, dite_eq_left hi]
      have hzb : zip3From tb vb kb j hvb hkb = [] := by rw [zip3From, dite_eq_right hj]
      rw [dite_eq_left hi, dite_eq_right hj, hza, hzb, mergeList, ← hzb]
      exact ih _ (by omega) (i + 1) j _ _ rfl
    · have hza : zip3From ta va ka i hva hka = [] := by rw [zip3From, dite_eq_right hi]
      have hzb : zip3From tb vb kb j hvb hkb =
          (tb[j], vb[j]'(by omega), kb[j]'(by omega)) :: zip3From tb vb kb (j + 1) hvb hkb := by
        rw [zip3From, dite_eq_left hj]
      rw [dite_eq_right hi, dite_eq_left hj, hza, hzb, mergeList, ← hza]
      exact ih _ (by omega) i (j + 1) _ _ rfl
    · have hza : zip3From ta va ka i hva hka = [] := by rw [zip3From, dite_eq_right hi]
      have hzb : zip3From tb vb kb j hvb hkb = [] := by rw [zip3From, dite_eq_right hj]
      rw [dite_eq_right hi, dite_eq_right hj, hza, hzb, mergeList]

private theorem stepPre_pairA (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk) (v0 v1 : FE2) :
    m2PreparedAdd2 v0 sp.prep00 v1 sp.prep01 =
      m2Prepared sp.prepX1 (a2 v0 (m2Prepared sp.prepY (a2 v0 v1))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd2_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]
  ring

private theorem stepPre_pairB (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk) (v0 v1 : FE2) :
    m2PreparedAdd2 v0 sp.prep10 v1 sp.prep11 =
      m2Prepared sp.prepX (a2 v0 (m2Prepared sp.prepY (a2 v0 v1))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd2_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]
  ring

private theorem stepPre_pairAB (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk) (v0 v0' v1 v1' : FE2) :
    m2PreparedAdd4 v0 sp.prep00 v0' sp.prep01 v1 sp.prep10 v1' sp.prep11 =
      (let A := a2 v0 (m2Prepared sp.prepY (a2 v0 v0'))
       let B := a2 v1 (m2Prepared sp.prepY (a2 v1 v1'))
       a2 A (m2Prepared sp.prepX (a2 A B))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd4_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]
  ring

private theorem stepPre_pairA_oneB_true (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (v0 v0' v1 : FE2) :
    m2PreparedAdd3 v0 sp.prep00 v0' sp.prep01 v1 sp.prep10 =
      (let A := a2 v0 (m2Prepared sp.prepY (a2 v0 v0'))
       a2 A (m2Prepared sp.prepX (a2 A (m2Prepared sp.prepY1 v1)))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd3_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]; ring

private theorem stepPre_pairA_oneB_false (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (v0 v0' v1 : FE2) :
    m2PreparedAdd3 v0 sp.prep00 v0' sp.prep01 v1 sp.prep11 =
      (let A := a2 v0 (m2Prepared sp.prepY (a2 v0 v0'))
       a2 A (m2Prepared sp.prepX (a2 A (m2Prepared sp.prepY v1)))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd3_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]; ring

private theorem stepPre_oneA_pairB_true (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (v0 v1 v1' : FE2) :
    m2PreparedAdd3 v0 sp.prep00 v1 sp.prep10 v1' sp.prep11 =
      (let B := a2 v1 (m2Prepared sp.prepY (a2 v1 v1'))
       a2 (m2Prepared sp.prepY1 v0) (m2Prepared sp.prepX (a2 (m2Prepared sp.prepY1 v0) B))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd3_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]; ring

private theorem stepPre_oneA_pairB_false (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (v0 v1 v1' : FE2) :
    m2PreparedAdd3 v0 sp.prep01 v1 sp.prep10 v1' sp.prep11 =
      (let B := a2 v1 (m2Prepared sp.prepY (a2 v1 v1'))
       a2 (m2Prepared sp.prepY v0) (m2Prepared sp.prepX (a2 (m2Prepared sp.prepY v0) B))) := by
  rw [hsp]; simp only [mkStepPre, m2PreparedAdd3_eq, m2PreparedRight_eq, m2Prepared_eq, m2B_fun, m2_fun, a2_fun]; ring

private theorem autoMergeDirectGo_eq_TT (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (cs : Array ℕ) (vs : Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hlt1 : ¬ cs[i] >>> 1 < (cs[j] + R) >>> 1) (hlt2 : ¬ (cs[j] + R) >>> 1 < cs[i] >>> 1)
    (hevA : ((cs[i] &&& 1) == 0) = true) (hevB : (((cs[j] + R) &&& 1) == 0) = true)
    (oc : Array ℕ) (ov : Array FE2)
    (ih : ∀ m < (n - i) + (n - j), ∀ (i' j' : ℕ) (oc' : Array ℕ) (ov' : Array FE2),
      n - i' + (n - j') = m →
        autoMergeDirectGo sp cs vs n R hcs hvs i' j' oc' ov' =
          mergeList sp (halfList cs vs sp.prepY 0 n i' hcs hvs) (halfList cs vs sp.prepY R n j' hcs hvs) oc' ov') :
    (let c0 := cs[i]; let c1 := cs[j]; let d1 := c1 + R; let v0 := vs[i]; let v1 := vs[j]
     let evenA := (c0 &&& 1) == 0; let evenB := (d1 &&& 1) == 0
     let pairA := evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)
     let pairB := evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)
     if hpA : pairA then
       have hi1 : i + 1 < n := by by_contra hno; simp [pairA, hno] at hpA
       if hpB : pairB then
         have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 2) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd4_ni v0 sp.prep00 vs[i + 1] sp.prep01 v1 sp.prep10 vs[j + 1] sp.prep11))
       else
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 1) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd3_ni v0 sp.prep00 vs[i + 1] sp.prep01
             v1 (if evenB then sp.prep10 else sp.prep11)))
     else if hpB : pairB then
       have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 2) (oc.push (c0 >>> 1))
         (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
           v1 sp.prep10 vs[j + 1] sp.prep11))
     else
       let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
         v1 (if evenB then sp.prep10 else sp.prep11)
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 1) (oc.push (c0 >>> 1)) (ov.push v)) =
      mergeList sp (halfList cs vs sp.prepY 0 n i hcs hvs) (halfList cs vs sp.prepY R n j hcs hvs) oc ov := by
  dsimp only
  simp only [m2PreparedAdd2_ni_eq, m2PreparedAdd3_ni_eq, m2PreparedAdd4_ni_eq,
    stepPre_pairAB sp hsp, ite_eq_left hevA, ite_eq_left hevB]
  have hevA0 : (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
  by_cases hpA : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true <;>
    by_cases hpB : (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false) = true
  · have hpa : ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevA, hpA⟩
    have hpb : (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevB, hpB⟩
    rw [dite_eq_left hpa, dite_eq_left hpb,
      halfList_pair cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_pair cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
    exact ih _ (by omega) (i + 2) (j + 2) _ _ rfl
  · have hpa : ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevA, hpA⟩
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hpB (Bool.and_eq_true_iff.mp h).2
    rw [dite_eq_left hpa, dite_eq_right hpb,
      halfList_pair cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_even cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and,
      show ((0 : UInt8) == 2) = false from rfl, Bool.false_eq_true, stepPre_pairA_oneB_true sp hsp]
    exact ih _ (by omega) (i + 2) (j + 1) _ _ rfl
  · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hpA (Bool.and_eq_true_iff.mp h).2
    have hpb : (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevB, hpB⟩
    rw [dite_eq_right hpa, dite_eq_left hpb,
      halfList_even cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_pair cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false,
      show ((0 : UInt8) == 2) = false from rfl, Bool.false_eq_true, stepPre_oneA_pairB_true sp hsp]
    exact ih _ (by omega) (i + 1) (j + 2) _ _ rfl
  · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hpA (Bool.and_eq_true_iff.mp h).2
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hpB (Bool.and_eq_true_iff.mp h).2
    rw [dite_eq_right hpa, dite_eq_right hpb,
      halfList_even cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_even cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte, Bool.not_false, Bool.and_self]
    exact ih _ (by omega) (i + 1) (j + 1) _ _ rfl

private theorem autoMergeDirectGo_eq_TF (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (cs : Array ℕ) (vs : Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hlt1 : ¬ cs[i] >>> 1 < (cs[j] + R) >>> 1) (hlt2 : ¬ (cs[j] + R) >>> 1 < cs[i] >>> 1)
    (hevA : ((cs[i] &&& 1) == 0) = true) (hevB : ¬ (((cs[j] + R) &&& 1) == 0) = true)
    (oc : Array ℕ) (ov : Array FE2)
    (ih : ∀ m < (n - i) + (n - j), ∀ (i' j' : ℕ) (oc' : Array ℕ) (ov' : Array FE2),
      n - i' + (n - j') = m →
        autoMergeDirectGo sp cs vs n R hcs hvs i' j' oc' ov' =
          mergeList sp (halfList cs vs sp.prepY 0 n i' hcs hvs) (halfList cs vs sp.prepY R n j' hcs hvs) oc' ov') :
    (let c0 := cs[i]; let c1 := cs[j]; let d1 := c1 + R; let v0 := vs[i]; let v1 := vs[j]
     let evenA := (c0 &&& 1) == 0; let evenB := (d1 &&& 1) == 0
     let pairA := evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)
     let pairB := evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)
     if hpA : pairA then
       have hi1 : i + 1 < n := by by_contra hno; simp [pairA, hno] at hpA
       if hpB : pairB then
         have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 2) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd4_ni v0 sp.prep00 vs[i + 1] sp.prep01 v1 sp.prep10 vs[j + 1] sp.prep11))
       else
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 1) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd3_ni v0 sp.prep00 vs[i + 1] sp.prep01
             v1 (if evenB then sp.prep10 else sp.prep11)))
     else if hpB : pairB then
       have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 2) (oc.push (c0 >>> 1))
         (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
           v1 sp.prep10 vs[j + 1] sp.prep11))
     else
       let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
         v1 (if evenB then sp.prep10 else sp.prep11)
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 1) (oc.push (c0 >>> 1)) (ov.push v)) =
      mergeList sp (halfList cs vs sp.prepY 0 n i hcs hvs) (halfList cs vs sp.prepY R n j hcs hvs) oc ov := by
  dsimp only
  simp only [m2PreparedAdd2_ni_eq, m2PreparedAdd3_ni_eq, m2PreparedAdd4_ni_eq,
    stepPre_pairAB sp hsp, ite_eq_left hevA, ite_eq_right hevB]
  have hevA0 : (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
  by_cases hpA : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
  · have hpa : ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevA, hpA⟩
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hevB (Bool.and_eq_true_iff.mp h).1
    rw [dite_eq_left hpa, dite_eq_right hpb,
      halfList_pair cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_odd cs vs sp.prepY R n j hcs hvs hj hevB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and,
      show ((1 : UInt8) == 2) = false from rfl, show ((1 : UInt8) == 0) = false from rfl,
      Bool.false_eq_true, stepPre_pairA_oneB_false sp hsp]
    exact ih _ (by omega) (i + 2) (j + 1) _ _ rfl
  · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hpA (Bool.and_eq_true_iff.mp h).2
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hevB (Bool.and_eq_true_iff.mp h).1
    rw [dite_eq_right hpa, dite_eq_right hpb,
      halfList_even cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
      halfList_odd cs vs sp.prepY R n j hcs hvs hj hevB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_iff_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, Bool.not_false, Bool.and_self]
    exact ih _ (by omega) (i + 1) (j + 1) _ _ rfl

private theorem autoMergeDirectGo_eq_FT (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (cs : Array ℕ) (vs : Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hlt1 : ¬ cs[i] >>> 1 < (cs[j] + R) >>> 1) (hlt2 : ¬ (cs[j] + R) >>> 1 < cs[i] >>> 1)
    (hevA : ¬ ((cs[i] &&& 1) == 0) = true) (hevB : (((cs[j] + R) &&& 1) == 0) = true)
    (oc : Array ℕ) (ov : Array FE2)
    (ih : ∀ m < (n - i) + (n - j), ∀ (i' j' : ℕ) (oc' : Array ℕ) (ov' : Array FE2),
      n - i' + (n - j') = m →
        autoMergeDirectGo sp cs vs n R hcs hvs i' j' oc' ov' =
          mergeList sp (halfList cs vs sp.prepY 0 n i' hcs hvs) (halfList cs vs sp.prepY R n j' hcs hvs) oc' ov') :
    (let c0 := cs[i]; let c1 := cs[j]; let d1 := c1 + R; let v0 := vs[i]; let v1 := vs[j]
     let evenA := (c0 &&& 1) == 0; let evenB := (d1 &&& 1) == 0
     let pairA := evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)
     let pairB := evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)
     if hpA : pairA then
       have hi1 : i + 1 < n := by by_contra hno; simp [pairA, hno] at hpA
       if hpB : pairB then
         have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 2) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd4_ni v0 sp.prep00 vs[i + 1] sp.prep01 v1 sp.prep10 vs[j + 1] sp.prep11))
       else
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 1) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd3_ni v0 sp.prep00 vs[i + 1] sp.prep01
             v1 (if evenB then sp.prep10 else sp.prep11)))
     else if hpB : pairB then
       have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 2) (oc.push (c0 >>> 1))
         (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
           v1 sp.prep10 vs[j + 1] sp.prep11))
     else
       let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
         v1 (if evenB then sp.prep10 else sp.prep11)
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 1) (oc.push (c0 >>> 1)) (ov.push v)) =
      mergeList sp (halfList cs vs sp.prepY 0 n i hcs hvs) (halfList cs vs sp.prepY R n j hcs hvs) oc ov := by
  dsimp only
  simp only [m2PreparedAdd2_ni_eq, m2PreparedAdd3_ni_eq, m2PreparedAdd4_ni_eq,
    stepPre_pairAB sp hsp, ite_eq_right hevA, ite_eq_left hevB]
  have hevA0 : ¬ (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
  by_cases hpB : (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false) = true
  · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hevA (Bool.and_eq_true_iff.mp h).1
    have hpb : (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hevB, hpB⟩
    rw [dite_eq_right hpa, dite_eq_left hpb,
      halfList_odd cs vs sp.prepY 0 n i hcs hvs hi hevA0,
      halfList_pair cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false,
      show ((1 : UInt8) == 2) = false from rfl, show ((1 : UInt8) == 0) = false from rfl,
      Bool.false_eq_true, stepPre_oneA_pairB_false sp hsp]
    exact ih _ (by omega) (i + 1) (j + 2) _ _ rfl
  · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hevA (Bool.and_eq_true_iff.mp h).1
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hpB (Bool.and_eq_true_iff.mp h).2
    rw [dite_eq_right hpa, dite_eq_right hpb,
      halfList_odd cs vs sp.prepY 0 n i hcs hvs hi hevA0,
      halfList_even cs vs sp.prepY R n j hcs hvs hj hevB hpB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_iff_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, Bool.not_false, Bool.and_self]
    exact ih _ (by omega) (i + 1) (j + 1) _ _ rfl

private theorem autoMergeDirectGo_eq_branch (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (cs : Array ℕ) (vs : Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hlt1 : ¬ cs[i] >>> 1 < (cs[j] + R) >>> 1) (hlt2 : ¬ (cs[j] + R) >>> 1 < cs[i] >>> 1)
    (oc : Array ℕ) (ov : Array FE2)
    (ih : ∀ m < (n - i) + (n - j), ∀ (i' j' : ℕ) (oc' : Array ℕ) (ov' : Array FE2),
      n - i' + (n - j') = m →
        autoMergeDirectGo sp cs vs n R hcs hvs i' j' oc' ov' =
          mergeList sp (halfList cs vs sp.prepY 0 n i' hcs hvs) (halfList cs vs sp.prepY R n j' hcs hvs) oc' ov') :
    (let c0 := cs[i]
     let c1 := cs[j]
     let d1 := c1 + R
     let v0 := vs[i]
     let v1 := vs[j]
     let evenA := (c0 &&& 1) == 0
     let evenB := (d1 &&& 1) == 0
     let pairA := evenA && (if hi1 : i + 1 < n then cs[i + 1] == c0 + 1 else false)
     let pairB := evenB && (if hj1 : j + 1 < n then cs[j + 1] == c1 + 1 else false)
     if hpA : pairA then
       have hi1 : i + 1 < n := by by_contra hno; simp [pairA, hno] at hpA
       if hpB : pairB then
         have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 2) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd4_ni v0 sp.prep00 vs[i + 1] sp.prep01 v1 sp.prep10 vs[j + 1] sp.prep11))
       else
         autoMergeDirectGo sp cs vs n R hcs hvs (i + 2) (j + 1) (oc.push (c0 >>> 1))
           (ov.push (m2PreparedAdd3_ni v0 sp.prep00 vs[i + 1] sp.prep01
             v1 (if evenB then sp.prep10 else sp.prep11)))
     else if hpB : pairB then
       have hj1 : j + 1 < n := by by_contra hno; simp [pairB, hno] at hpB
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 2) (oc.push (c0 >>> 1))
         (ov.push (m2PreparedAdd3_ni v0 (if evenA then sp.prep00 else sp.prep01)
           v1 sp.prep10 vs[j + 1] sp.prep11))
     else
       let v := m2PreparedAdd2_ni v0 (if evenA then sp.prep00 else sp.prep01)
         v1 (if evenB then sp.prep10 else sp.prep11)
       autoMergeDirectGo sp cs vs n R hcs hvs (i + 1) (j + 1) (oc.push (c0 >>> 1)) (ov.push v)) =
      mergeList sp (halfList cs vs sp.prepY 0 n i hcs hvs) (halfList cs vs sp.prepY R n j hcs hvs) oc ov := by
  by_cases hevA : ((cs[i] &&& 1) == 0) = true <;>
    by_cases hevB : (((cs[j] + R) &&& 1) == 0) = true
  · exact autoMergeDirectGo_eq_TT sp hsp cs vs n R hcs hvs i j hi hj hlt1 hlt2 hevA hevB oc ov ih
  · exact autoMergeDirectGo_eq_TF sp hsp cs vs n R hcs hvs i j hi hj hlt1 hlt2 hevA hevB oc ov ih
  · exact autoMergeDirectGo_eq_FT sp hsp cs vs n R hcs hvs i j hi hj hlt1 hlt2 hevA hevB oc ov ih
  · dsimp only
    simp only [m2PreparedAdd2_ni_eq, ite_eq_right hevA, ite_eq_right hevB]
    have hevA0 : ¬ (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
    have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
      fun h => hevA (Bool.and_eq_true_iff.mp h).1
    have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
      fun h => hevB (Bool.and_eq_true_iff.mp h).1
    rw [dite_eq_right hpa, dite_eq_right hpb,
      halfList_odd cs vs sp.prepY 0 n i hcs hvs hi hevA0,
      halfList_odd cs vs sp.prepY R n j hcs hvs hj hevB,
      mergeList_cons_cons]
    simp only [Nat.add_zero] at hlt1 hlt2 ⊢
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    simp only [bne, beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte, Bool.not_false, Bool.and_self]
    exact ih _ (by omega) (i + 1) (j + 1) _ _ rfl

private theorem autoMergeDirectGo_mergeList (sp : StepPre) (hsp : sp = mkStepPre sp.rxk sp.ryk)
    (cs : Array ℕ) (vs : Array FE2) (n R : ℕ)
    (hcs : n ≤ cs.size) (hvs : n ≤ vs.size) :
    ∀ d i j oc ov, (n - i) + (n - j) = d →
      autoMergeDirectGo sp cs vs n R hcs hvs i j oc ov =
        mergeList sp (halfList cs vs sp.prepY 0 n i hcs hvs) (halfList cs vs sp.prepY R n j hcs hvs) oc ov := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j oc ov hd
    rw [autoMergeDirectGo]
    by_cases hi : i < n <;> by_cases hj : j < n
    · rw [dite_eq_left hi, dite_eq_left hj]
      dsimp only
      by_cases hlt1 : cs[i] >>> 1 < (cs[j] + R) >>> 1
      · obtain ⟨xb, kb, lb', hhb_step⟩ := halfList_cons cs vs sp.prepY R n j hcs hvs hj
        rw [ite_eq_left hlt1]
        by_cases hevA : ((cs[i] &&& 1) == 0) = true
        · have hevA0 : (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
          rw [ite_eq_left hevA]
          by_cases hpA : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
          · have hpa : ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
              Bool.and_eq_true_iff.mpr ⟨hevA, hpA⟩
            rw [dite_eq_left hpa, halfList_pair cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
              hhb_step, mergeList_cons_cons]
            simp only [Nat.add_zero, ite_eq_left hlt1, ← hhb_step, beq_self_eq_true, ↓reduceIte,
              m2PreparedAdd2_ni_eq, stepPre_pairA sp hsp]
            exact ih _ (by omega) (i + 2) j _ _ rfl
          · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
              fun h => hpA (Bool.and_eq_true_iff.mp h).2
            rw [dite_eq_right hpa, halfList_even cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
              hhb_step, mergeList_cons_cons]
            simp only [Nat.add_zero, ite_eq_left hlt1, ← hhb_step, beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte,
              m2PreparedRight_ni_eq]
            exact ih _ (by omega) (i + 1) j _ _ rfl
        · have hevA0 : ¬ (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
          rw [ite_eq_right hevA]
          have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
            fun h => hevA (Bool.and_eq_true_iff.mp h).1
          rw [dite_eq_right hpa, halfList_odd cs vs sp.prepY 0 n i hcs hvs hi hevA0,
            hhb_step, mergeList_cons_cons]
          simp only [Nat.add_zero, ite_eq_left hlt1, ← hhb_step, beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte,
            m2PreparedRight_ni_eq]
          exact ih _ (by omega) (i + 1) j _ _ rfl
      · rw [ite_eq_right hlt1]
        by_cases hlt2 : (cs[j] + R) >>> 1 < cs[i] >>> 1
        · obtain ⟨xa, ka, la', hha_step⟩ := halfList_cons cs vs sp.prepY 0 n i hcs hvs hi
          simp only [Nat.add_zero] at hha_step
          rw [ite_eq_left hlt2]
          by_cases hevB : (((cs[j] + R) &&& 1) == 0) = true
          · rw [ite_eq_left hevB]
            by_cases hpB : (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false) = true
            · have hpb : (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
                Bool.and_eq_true_iff.mpr ⟨hevB, hpB⟩
              rw [dite_eq_left hpb, hha_step, halfList_pair cs vs sp.prepY R n j hcs hvs hj hevB hpB,
                mergeList_cons_cons, ite_eq_right hlt1, ite_eq_left hlt2, ← hha_step]
              simp only [beq_self_eq_true, ↓reduceIte, m2PreparedAdd2_ni_eq, stepPre_pairB sp hsp]
              exact ih _ (by omega) i (j + 2) _ _ rfl
            · have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
                fun h => hpB (Bool.and_eq_true_iff.mp h).2
              rw [dite_eq_right hpb, hha_step, halfList_even cs vs sp.prepY R n j hcs hvs hj hevB hpB,
                mergeList_cons_cons, ite_eq_right hlt1, ite_eq_left hlt2, ← hha_step]
              simp only [beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
              exact ih _ (by omega) i (j + 1) _ _ rfl
          · rw [ite_eq_right hevB]
            have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
              fun h => hevB (Bool.and_eq_true_iff.mp h).1
            rw [dite_eq_right hpb, hha_step, halfList_odd cs vs sp.prepY R n j hcs hvs hj hevB,
              mergeList_cons_cons, ite_eq_right hlt1, ite_eq_left hlt2, ← hha_step]
            simp only [beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
            exact ih _ (by omega) i (j + 1) _ _ rfl
        · rw [ite_eq_right hlt2]
          exact autoMergeDirectGo_eq_branch sp hsp cs vs n R hcs hvs i j hi hj hlt1 hlt2 oc ov
            (fun m hm => ih m (hd ▸ hm))
    · have hhb_nil : halfList cs vs sp.prepY R n j hcs hvs = [] := by rw [halfList, dite_eq_right hj]
      rw [dite_eq_left hi, dite_eq_right hj, hhb_nil]
      dsimp only
      by_cases hevA : ((cs[i] &&& 1) == 0) = true
      · have hevA0 : (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
        rw [ite_eq_left hevA]
        by_cases hpA : (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false) = true
        · have hpa : ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
            Bool.and_eq_true_iff.mpr ⟨hevA, hpA⟩
          rw [dite_eq_left hpa, halfList_pair cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
            mergeList_cons_nil, ← hhb_nil]
          simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte, m2PreparedAdd2_ni_eq, stepPre_pairA sp hsp]
          exact ih _ (by omega) (i + 2) j _ _ rfl
        · have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
            fun h => hpA (Bool.and_eq_true_iff.mp h).2
          rw [dite_eq_right hpa, halfList_even cs vs sp.prepY 0 n i hcs hvs hi hevA0 hpA,
            mergeList_cons_nil, ← hhb_nil]
          simp only [Nat.add_zero, beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
          exact ih _ (by omega) (i + 1) j _ _ rfl
      · have hevA0 : ¬ (((cs[i] + 0) &&& 1) == 0) = true := by simpa using hevA
        rw [ite_eq_right hevA]
        have hpa : ¬ ((cs[i] &&& 1 == 0) && (if hi1 : i + 1 < n then cs[i + 1] == cs[i] + 1 else false)) = true :=
          fun h => hevA (Bool.and_eq_true_iff.mp h).1
        rw [dite_eq_right hpa, halfList_odd cs vs sp.prepY 0 n i hcs hvs hi hevA0,
          mergeList_cons_nil, ← hhb_nil]
        simp only [Nat.add_zero, beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
        exact ih _ (by omega) (i + 1) j _ _ rfl
    · have hha_nil : halfList cs vs sp.prepY 0 n i hcs hvs = [] := by rw [halfList, dite_eq_right hi]
      rw [dite_eq_right hi, dite_eq_left hj, hha_nil]
      dsimp only
      by_cases hevB : (((cs[j] + R) &&& 1) == 0) = true
      · rw [ite_eq_left hevB]
        by_cases hpB : (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false) = true
        · have hpb : (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
            Bool.and_eq_true_iff.mpr ⟨hevB, hpB⟩
          rw [dite_eq_left hpb, halfList_pair cs vs sp.prepY R n j hcs hvs hj hevB hpB,
            mergeList_nil_cons, ← hha_nil]
          simp only [beq_self_eq_true, ↓reduceIte, m2PreparedAdd2_ni_eq, stepPre_pairB sp hsp]
          exact ih _ (by omega) i (j + 2) _ _ rfl
        · have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
            fun h => hpB (Bool.and_eq_true_iff.mp h).2
          rw [dite_eq_right hpb, halfList_even cs vs sp.prepY R n j hcs hvs hj hevB hpB,
            mergeList_nil_cons, ← hha_nil]
          simp only [beq_iff_eq, OfNat.zero_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
          exact ih _ (by omega) i (j + 1) _ _ rfl
      · rw [ite_eq_right hevB]
        have hpb : ¬ (((cs[j] + R) &&& 1 == 0) && (if hj1 : j + 1 < n then cs[j + 1] == cs[j] + 1 else false)) = true :=
          fun h => hevB (Bool.and_eq_true_iff.mp h).1
        rw [dite_eq_right hpb, halfList_odd cs vs sp.prepY R n j hcs hvs hj hevB,
          mergeList_nil_cons, ← hha_nil]
        simp only [beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte, m2PreparedRight_ni_eq]
        exact ih _ (by omega) i (j + 1) _ _ rfl
    · have hha_nil : halfList cs vs sp.prepY 0 n i hcs hvs = [] := by rw [halfList, dite_eq_right hi]
      have hhb_nil : halfList cs vs sp.prepY R n j hcs hvs = [] := by rw [halfList, dite_eq_right hj]
      rw [dite_eq_right hi, dite_eq_right hj, hha_nil, hhb_nil, mergeList]

theorem autoStepP2BPre_eq (R : ℕ) (rxk ryk : FE2) (cs : Array ℕ) (vs : Array FE2) :
    autoStepP2BPre R (mkStepPre rxk ryk) cs vs = autoStepP2B R rxk ryk cs vs := by
  unfold autoStepP2BPre autoStepP2B
  dsimp only
  by_cases hvs : cs.size ≤ vs.size
  · rw [dite_eq_left hvs, dite_eq_left hvs]
    by_cases h0 : cs.size = 0
    · simp [h0]
    · rw [dite_eq_right h0, dite_eq_right h0]
      by_cases h1 : cs.size = 1
      · rw [dite_eq_left h1, dite_eq_left h1]
        dsimp only [mkStepPre]
        simp only [m2PreparedAdd2_ni_eq, m2PreparedRight_ni_eq, m2PreparedAdd2_eq, ← apply_ite prepareField, m2PreparedRight_eq]
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : cs.size = 2
        · rw [dite_eq_left h2, dite_eq_left h2]
          dsimp only [mkStepPre]
          simp only [m2PairVal_eq]
        · rw [dite_eq_right h2, dite_eq_right h2]
          set sp := mkStepPre rxk ryk
          set ha := autoHalfGo cs vs sp.prepY 0 cs.size 0 (le_refl cs.size) hvs
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
          set hb := autoHalfGo cs vs sp.prepY R cs.size 0 (le_refl cs.size) hvs
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
          have ha_sz := autoHalfGo_sizes cs vs sp.prepY 0 cs.size (le_refl cs.size) hvs cs.size 0
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
            (Nat.sub_zero cs.size) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
          have hb_sz := autoHalfGo_sizes cs vs sp.prepY R cs.size (le_refl cs.size) hvs cs.size 0
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
            (Nat.sub_zero cs.size) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
          have haL := autoHalfGo_halfList cs vs sp.prepY 0 cs.size (le_refl cs.size) hvs cs.size 0
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
            (Nat.sub_zero cs.size) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
          have hbL := autoHalfGo_halfList cs vs sp.prepY R cs.size (le_refl cs.size) hvs cs.size 0
            (Array.mkEmpty cs.size) (Array.mkEmpty cs.size) (ByteArray.emptyWithCapacity cs.size)
            (Nat.sub_zero cs.size) rfl (by simp [Array.mkEmpty_eq, ByteArray.size])
          have hba_empty : (ByteArray.emptyWithCapacity cs.size).data.toList = [] := rfl
          have hzA : zip3From ha.1 ha.2.1 ha.2.2 0 (le_of_eq ha_sz.1) (le_of_eq ha_sz.2) =
              halfList cs vs sp.prepY 0 cs.size 0 (le_refl cs.size) hvs := by
            have hz := zip3From_eq_of_eq ha.1 ha.2.1 ha.2.2 (le_of_eq ha_sz.1) (le_of_eq ha_sz.2)
              (halfList cs vs sp.prepY 0 cs.size 0 (le_refl cs.size) hvs)
              (by simpa [ha, Array.mkEmpty_eq] using haL.1)
              (by simpa [ha, Array.mkEmpty_eq] using haL.2.1)
              (by simpa [ha, hba_empty] using haL.2.2)
              ha.1.size 0 (Nat.sub_zero _) (Nat.zero_le _)
            simpa using hz
          have hzB : zip3From hb.1 hb.2.1 hb.2.2 0 (le_of_eq hb_sz.1) (le_of_eq hb_sz.2) =
              halfList cs vs sp.prepY R cs.size 0 (le_refl cs.size) hvs := by
            have hz := zip3From_eq_of_eq hb.1 hb.2.1 hb.2.2 (le_of_eq hb_sz.1) (le_of_eq hb_sz.2)
              (halfList cs vs sp.prepY R cs.size 0 (le_refl cs.size) hvs)
              (by simpa [hb, Array.mkEmpty_eq] using hbL.1)
              (by simpa [hb, Array.mkEmpty_eq] using hbL.2.1)
              (by simpa [hb, hba_empty] using hbL.2.2)
              hb.1.size 0 (Nat.sub_zero _) (Nat.zero_le _)
            simpa using hz
          have hmg := autoMergeGo_mergeList sp ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
            (le_of_eq ha_sz.1) (le_of_eq hb_sz.1) (le_of_eq ha_sz.2) (le_of_eq hb_sz.2)
            (ha.1.size + hb.1.size) 0 0 (Array.mkEmpty (ha.1.size + hb.1.size))
            (Array.mkEmpty (ha.1.size + hb.1.size)) rfl
          have hdirectU : (if h32 : cs.size < 268435456 ∧ R < 268435456 then
                autoMergeDirectUGo sp cs vs cs.size R (USize.ofNat cs.size) (USize.ofNat R)
                  (str_usize_toNat_ofNat_lt cs.size (by omega)) (str_usize_toNat_ofNat_lt R (by omega))
                  h32.1 h32.2 (le_refl cs.size) hvs 0 0 (by simp) (by simp)
                  (Array.mkEmpty (2 * cs.size)) (Array.mkEmpty (2 * cs.size))
              else
                autoMergeDirectGo sp cs vs cs.size R (le_refl cs.size) hvs 0 0
                  (Array.mkEmpty (2 * cs.size)) (Array.mkEmpty (2 * cs.size))) =
              autoMergeDirectGo sp cs vs cs.size R (le_refl cs.size) hvs 0 0
                (Array.mkEmpty (2 * cs.size)) (Array.mkEmpty (2 * cs.size)) := by
            split
            · rename_i h32
              rw [autoMergeDirectUGo_eq sp cs vs cs.size R (USize.ofNat cs.size) (USize.ofNat R)
                (str_usize_toNat_ofNat_lt cs.size (by omega)) (str_usize_toNat_ofNat_lt R (by omega))
                h32.1 h32.2 (le_refl cs.size) hvs (cs.size + cs.size) 0 0 (by simp) (by simp) _ _
                (by simp [USize.toNat_zero]), USize.toNat_zero]
            · rfl
          rw [hdirectU, autoMergeDirectGo_mergeList sp rfl cs vs cs.size R (le_refl cs.size) hvs (cs.size + cs.size) 0 0 _ _ rfl]
          have hmg' : autoMergeGo sp.prepX sp.prepX1 sp.prepY sp.prepY1 sp.prep00 sp.prep01 sp.prep10 sp.prep11
              ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 (le_of_eq ha_sz.1) (le_of_eq hb_sz.1)
              (le_of_eq ha_sz.2) (le_of_eq hb_sz.2) 0 0
              (Array.mkEmpty (ha.1.size + hb.1.size)) (Array.mkEmpty (ha.1.size + hb.1.size)) =
              mergeList sp (halfList cs vs sp.prepY 0 cs.size 0 (le_refl cs.size) hvs)
                (halfList cs vs sp.prepY R cs.size 0 (le_refl cs.size) hvs) #[] #[] := by
            rw [hmg, hzA, hzB, Array.mkEmpty_eq, Array.mkEmpty_eq]
          rw [Array.mkEmpty_eq, Array.mkEmpty_eq]
          exact hmg'.symm
  · rw [dite_eq_right hvs, dite_eq_right hvs]; rfl

theorem runAuto2B_eq (P : Pt2) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × FE2)) :
    runAuto2B P xs R st = runAuto2 P xs R st := by
  unfold runAuto2B runAuto2; simp only [autoStepP2B_eq]

private def runAuto2BCSGo (P : Pt2) (p0 n R k : ℕ) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  if k < n then
    let r := autoStepP2B R (P.rx.getD (p0 + k) 0) (P.ry.getD k 0) cs vs
    runAuto2BCSGo P p0 n R (k + 1) r.1 r.2
  else (cs, vs)
termination_by n - k

/-- Split-array `runAuto2B` over contiguous slots `[p0, p0 + n)` with zero initial/final `Array (ℕ × FE2)` churn. -/
@[inline] def runAuto2BCS (P : Pt2) (p0 n R : ℕ) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  runAuto2BCSGo P p0 n R 0 cs vs

/-- Precompute all `(p0, k)` `StepPre` rows for `m, b` once per `(m, b)` pair. -/
def mkStepTabs (m b : List FE2) : Array (Array StepPre) :=
  let rx := m.toArray
  let ry := b.toArray
  Array.ofFn (n := rx.size) fun p0 =>
    Array.ofFn (n := min ry.size (rx.size - p0.1)) fun k =>
      mkStepPre (rx.getD (p0.1 + k.1) 0) (ry.getD k.1 0)

private def runAuto2BCSPreGo (row : Array StepPre) (n R k : ℕ) (cs : Array ℕ) (vs : Array FE2)
    (hn : n ≤ row.size) : Array ℕ × Array FE2 :=
  if hk : k < n then
    let r := autoStepP2BPre R row[k] cs vs
    runAuto2BCSPreGo row n R (k + 1) r.1 r.2 hn
  else (cs, vs)
termination_by n - k

/-- `runAuto2BCS` using precomputed `stepTabs` (zero `m2B rxk ryk` and zero `prepareField` in hot loop). -/
@[inline] def runAuto2BCSPre (stepTabs : Array (Array StepPre)) (P : Pt2) (p0 n R : ℕ)
    (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  if hp : p0 < stepTabs.size then
    let row := stepTabs[p0]
    if hn : n ≤ row.size then runAuto2BCSPreGo row n R 0 cs vs hn
    else runAuto2BCSGo P p0 n R 0 cs vs
  else runAuto2BCSGo P p0 n R 0 cs vs

private theorem runAuto2BCSPreGo_eq (P : Pt2) (p0 n R : ℕ) (row : Array StepPre)
    (hn : n ≤ row.size)
    (hrow : ∀ k < n, row.getD k (mkStepPre 0 0) = mkStepPre (P.rx.getD (p0 + k) 0) (P.ry.getD k 0)) :
    ∀ d k (cs : Array ℕ) (vs : Array FE2), n - k = d → k ≤ n →
      runAuto2BCSPreGo row n R k cs vs hn = runAuto2BCSGo P p0 n R k cs vs
  | 0, k, cs, vs, hd, hle => by
    rw [runAuto2BCSPreGo, runAuto2BCSGo, dite_eq_right (by omega), ite_eq_right (by omega)]
  | d + 1, k, cs, vs, hd, hle => by
    have hk : k < n := by omega
    have hkrow : k < row.size := by omega
    have hget : row[k] = mkStepPre (P.rx.getD (p0 + k) 0) (P.ry.getD k 0) := by
      have hg := hrow k hk
      simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkrow, Option.getD_some] using hg
    rw [runAuto2BCSPreGo, runAuto2BCSGo, dite_eq_left hk, ite_eq_left hk]
    dsimp only
    rw [hget, autoStepP2BPre_eq]
    exact runAuto2BCSPreGo_eq P p0 n R row hn hrow d (k + 1) _ _ (by omega) (by omega)

theorem runAuto2BCSPre_eq (m b : List FE2) (p0 n R : ℕ) (cs : Array ℕ) (vs : Array FE2) :
    runAuto2BCSPre (mkStepTabs m b) ⟨#[], m.toArray, b.toArray⟩ p0 n R cs vs =
      runAuto2BCS ⟨#[], m.toArray, b.toArray⟩ p0 n R cs vs := by
  unfold runAuto2BCSPre runAuto2BCS
  split
  · rename_i hp
    dsimp only
    split
    · rename_i hn
      refine runAuto2BCSPreGo_eq ⟨#[], m.toArray, b.toArray⟩ p0 n R _ hn (fun k hk => ?_) n 0 cs vs rfl (by omega)
      have hp' : p0 < m.toArray.size := by simpa [mkStepTabs] using hp
      have hn' : k < min b.toArray.size (m.toArray.size - p0) := by
        have : n ≤ min b.toArray.size (m.toArray.size - p0) := by
          simpa [mkStepTabs, Array.getElem_ofFn] using hn
        omega
      simp only [mkStepTabs, Array.getD_eq_getD_getElem?, Array.getElem_ofFn]
      rw [Array.getElem?_eq_getElem (by simpa using hn'), Option.getD_some, Array.getElem_ofFn]
    · rfl
  · rfl

private theorem str_foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

private theorem runAuto2BCSGo_eq (P : Pt2) (p0 n R : ℕ) :
    ∀ d k (cs : Array ℕ) (vs : Array FE2), n - k = d → k ≤ n →
      runAuto2BCSGo P p0 n R k cs vs =
        (List.range' k (n - k) 1).foldl
          (fun b j => autoStepP2B R (P.rx.getD (p0 + j) 0) (P.ry.getD j 0) b.1 b.2) (cs, vs)
  | 0, k, cs, vs, hd, hk => by
    rw [runAuto2BCSGo, ite_eq_right (by omega), hd, List.range'_zero, List.foldl_nil]
  | d + 1, k, cs, vs, hd, hk => by
    have hkn : k < n := by omega
    rw [runAuto2BCSGo, ite_eq_left hkn, show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]
    exact runAuto2BCSGo_eq P p0 n R d (k + 1) _ _ (by omega) (by omega)

theorem runAuto2BCS_eq (P : Pt2) (p0 n R : ℕ) (cs : Array ℕ) (vs : Array FE2) (hsz : cs.size = vs.size) :
    (let r := runAuto2BCS P p0 n R cs vs
     (Array.range r.1.size).map fun i => (r.1.getD i 0, r.2.getD i 0)) =
      runAuto2B P ((Array.range n).map (p0 + ·)) R
        ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0)) := by
  have hcs : (((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0)).map (·.1)) = cs := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_range]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2]
  have hvs : (((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0)).map (·.2)) = vs := by
    apply Array.ext
    · simp [hsz]
    · intro i hi1 hi2
      simp only [Array.getElem_map, Array.getElem_range]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2]
  unfold runAuto2BCS runAuto2B
  rw [runAuto2BCSGo_eq P p0 n R n 0 cs vs (Nat.sub_zero n) (Nat.zero_le n)]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel_right, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, Array.size_map, Array.size_range, hcs, hvs, pure_bind,
    Prod.mk.eta]
  have hloop :
      (List.range' 0 n 1).foldl
          (fun b k => autoStepP2B R (P.rx.getD (p0 + k) 0) (P.ry.getD k 0) b.1 b.2) (cs, vs) =
      (List.range' 0 n 1).foldl
          (fun b k => autoStepP2B R (P.rx.getD (((Array.range n).map (p0 + ·)).getD k 0) 0) (P.ry.getD k 0) b.1 b.2)
          (cs, vs) := by
    refine str_foldl_congr_mem (List.range' 0 n 1) _ _ (fun k hk b => ?_) (cs, vs)
    have hkn : k < n := by
      have hk' := List.mem_range'.mp hk
      omega
    have hget : ((Array.range n).map (p0 + ·)).getD k 0 = p0 + k := by
      simp [hkn]
    rw [hget]
  simp only [hloop]
  rfl

/-- Index-based `hgGo` directly over split `(cs, vs)` arrays (eliminates `.toList` allocation). -/
@[specialize] def hgGoCS (lo hi : ℕ → FE2) (M : ℕ) (cs : Array ℕ) (vs : Array FE2)
    (i : ℕ) (h : ℕ) (g s : FE2) : FE2 :=
  if i < cs.size then
    let c := cs.getD i 0
    let v := vs.getD i 0
    if c / M = h then hgGoCS lo hi M cs vs (i + 1) h (g + mulE v (lo (c % M))) s
    else hgGoCS lo hi M cs vs (i + 1) (c / M) (mulE v (lo (c % M))) (s + mulE (hi h) g)
  else s + mulE (hi h) g
termination_by cs.size - i

private theorem hgGoCS_eq_sum (lo hi : ℕ → FE2) (M : ℕ) (cs : Array ℕ) (vs : Array FE2) :
    ∀ (d i : ℕ) (h : ℕ) (g s : FE2), cs.size - i = d →
      hgGoCS lo hi M cs vs i h g s =
        s + hi h * g + ((List.range' i (cs.size - i)).map fun k =>
          vs.getD k 0 * (lo (cs.getD k 0 % M) * hi (cs.getD k 0 / M))).sum
  | 0, i, h, g, s, hd => by
    rw [hgGoCS, ite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.sum_nil, mulE_eq, add_zero]
  | d + 1, i, h, g, s, hd => by
    have his : i < cs.size := by omega
    rw [hgGoCS, ite_eq_left his, show cs.size - i = (cs.size - (i + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, List.sum_cons]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem his, Option.getD_some]
    split
    · rename_i hc
      rw [hgGoCS_eq_sum lo hi M cs vs d (i + 1) h _ s (by omega), mulE_eq, hc]
      simp only [Array.getD_eq_getD_getElem?]; ring
    · rw [hgGoCS_eq_sum lo hi M cs vs d (i + 1) _ _ _ (by omega), mulE_eq, mulE_eq]
      simp only [Array.getD_eq_getD_getElem?]; ring

theorem hgGoCS_eq (lo hi : ℕ → FE2) (M : ℕ) (cs : Array ℕ) (vs : Array FE2) :
    hgGoCS lo hi M cs vs 0 0 0 0 =
      hgGo lo hi M ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0)).toList 0 0 0 := by
  rw [hgGoCS_eq_sum lo hi M cs vs _ 0 0 0 0 rfl, hgGo_eq]
  simp only [Nat.sub_zero, ← List.range_eq_range', Array.toList_map, Array.toList_range,
    List.map_map, Function.comp_def]

/-- Closure-free, div/mod-free `hgGoCS` when `F.n ≤ 11` (`M = 1 <<< sh`) using prebuilt `loArr`/`hiArr`. -/
@[specialize] def hgGoCSSh (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh mask : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (cs : Array ℕ) (vs : Array FE2) (hsz : cs.size = vs.size)
    (i : ℕ) (h : ℕ) (g s : FE2) : FE2 :=
  if hc : i < cs.size then
    let c := cs[i]
    let v := vs[i]'(by omega)
    let cHi := c >>> sh
    let cLo := c &&& mask
    let loV := if hlo : cLo < loLim then loArr[cLo]'(Nat.lt_of_lt_of_le hlo hLo) else lo cLo
    let term := mulE v loV
    if cHi = h then
      hgGoCSSh lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz (i + 1) h (g + term) s
    else
      let hiV := if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h
      hgGoCSSh lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz (i + 1) cHi term (s + mulE hiV g)
  else
    let hiV := if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h
    s + mulE hiV g
termination_by cs.size - i

private theorem hgGoCSSh_eq (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh mask : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (hMask : mask = (1 <<< sh) - 1)
    (hloEq : ∀ j (hj : j < loLim), loArr[j]'(Nat.lt_of_lt_of_le hj hLo) = lo j)
    (hhiEq : ∀ j (hj : j < hiLim), hiArr[j]'(Nat.lt_of_lt_of_le hj hHi) = hi j)
    (cs : Array ℕ) (vs : Array FE2) (hsz : cs.size = vs.size) :
    ∀ (d i : ℕ) (h : ℕ) (g s : FE2), cs.size - i = d →
      hgGoCSSh lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz i h g s =
        hgGoCS lo hi (1 <<< sh) cs vs i h g s
  | 0, i, h, g, s, hd => by
    rw [hgGoCSSh, hgGoCS, dite_eq_right (by omega), if_neg (by omega)]
    dsimp only
    by_cases hhi : h < hiLim
    · rw [dite_eq_left hhi, hhiEq h hhi]
    · rw [dite_eq_right hhi]
  | d + 1, i, h, g, s, hd => by
    have his : i < cs.size := by omega
    have hiv : i < vs.size := by omega
    rw [hgGoCSSh, hgGoCS, dite_eq_left his, if_pos his]
    dsimp only
    have hcs : cs[i] = cs.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem his]
    have hvs : vs[i]'hiv = vs.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiv]
    have hdiv : cs[i] >>> sh = cs[i] / (1 <<< sh) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hmod : cs[i] &&& mask = cs[i] % (1 <<< sh) := by
      rw [hMask, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hloV : (if hlo : cs[i] &&& mask < loLim then
          loArr[cs[i] &&& mask]'(Nat.lt_of_lt_of_le hlo hLo)
        else lo (cs[i] &&& mask)) = lo (cs[i] % (1 <<< sh)) := by
      rw [hmod]
      by_cases hlo : cs[i] % (1 <<< sh) < loLim
      · rw [dite_eq_left hlo, hloEq _ hlo]
      · rw [dite_eq_right hlo]
    rw [hloV, hdiv, hcs, hvs]
    by_cases hceq : cs.getD i 0 / (1 <<< sh) = h
    · rw [ite_eq_left hceq, ite_eq_left hceq]
      exact hgGoCSSh_eq lo hi loArr hiArr loLim hiLim sh mask hLo hHi hMask hloEq hhiEq cs vs hsz
        d (i + 1) h _ s (by omega)
    · rw [ite_eq_right hceq, ite_eq_right hceq]
      have hhiV : (if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h) = hi h := by
        by_cases hhi : h < hiLim
        · rw [dite_eq_left hhi, hhiEq h hhi]
        · rw [dite_eq_right hhi]
      rw [hhiV]
      exact hgGoCSSh_eq lo hi loArr hiArr loLim hiLim sh mask hLo hHi hMask hloEq hhiEq cs vs hsz
        d (i + 1) _ _ _ (by omega)

@[inline] def hgGoCSFast (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh M : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (le11 : Bool) (cs : Array ℕ) (vs : Array FE2) : FE2 :=
  if hsz : cs.size = vs.size then
    if le11 then
      hgGoCSSh lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1) hLo hHi cs vs hsz 0 0 0 0
    else
      hgGoCS lo hi M cs vs 0 0 0 0
  else
    hgGoCS lo hi M cs vs 0 0 0 0

theorem hgGoCSFast_eq (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh M : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (le11 : Bool) (hM : le11 = true → M = 1 <<< sh)
    (hloEq : le11 = true → ∀ j (hj : j < loLim), loArr[j]'(Nat.lt_of_lt_of_le hj hLo) = lo j)
    (hhiEq : le11 = true → ∀ j (hj : j < hiLim), hiArr[j]'(Nat.lt_of_lt_of_le hj hHi) = hi j)
    (cs : Array ℕ) (vs : Array FE2) :
    hgGoCSFast lo hi loArr hiArr loLim hiLim sh M hLo hHi le11 cs vs =
      hgGoCS lo hi M cs vs 0 0 0 0 := by
  unfold hgGoCSFast
  split
  · rename_i hsz
    by_cases h11 : le11 = true
    · rw [ite_eq_left h11, hgGoCSSh_eq lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1) hLo hHi rfl
        (hloEq h11) (hhiEq h11) cs vs hsz _ 0 0 0 0 rfl, hM h11]
    · rw [ite_eq_right h11]
  · rfl

/-- **The grouped value off a shared row table** (`initS`). -/
@[specialize] def SRunF.valGS (F : SRunF) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2) : FE2 :=
  hgGo lo hi M (runAuto2B ⟨#[], m.toArray, b.toArray⟩ F.toSRun.xs F.R (F.initS fa fx m)).toList 0 0 0

theorem SRunF.valGS_eq (F : SRunF) (hok : F.okB = true) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2)
    (hm : m.length = 20) (hfx : ∀ z, fx z = eqAtF (m.drop (F.p + F.n)) z) :
    F.valGS fa fx lo hi M m b = F.valG fa lo hi M m b := by
  unfold SRunF.valGS SRunF.valG
  rw [runAuto2B_eq, F.initS_eq hok fa fx m hm hfx]

/-! ## The finals' weights -/

/-- **`eq(b[n…], ·)` off kernels**: `lo` over `b[n, 11)` (built per `n`), `hi` over `b[11, 21)` (shared). -/
def yTab (lo hi : Array FE2) (b : List FE2) (n z : ℕ) : FE2 :=
  lo.getD (z % 2 ^ (11 - n)) 0 * klF hi (2 ^ 10) (b.drop 11) (z / 2 ^ (11 - n))

theorem yTab_eq (b : List FE2) (hb : b.length = 21) (n : ℕ) (hn : n ≤ 11) (z : ℕ) :
    yTab (kerF ((b.drop n).take (11 - n))) (kerF (b.drop 11)) b n z = eqAtF (b.drop n) z := by
  have hl : ((b.drop n).take (11 - n)).length = 11 - n := by simp; omega
  have hd : (b.drop n).drop (11 - n) = b.drop 11 := by rw [List.drop_drop]; congr 1; omega
  unfold yTab
  rw [kerF_getD _ _ (by rw [hl]; exact Nat.mod_lt _ (by positivity)),
    klF_eq _ _ _ (Or.inl ⟨kerF_eq _, by simp [hb]⟩)]
  conv_rhs => rw [← List.take_append_drop (11 - n) (b.drop n), eqAtF_append, hl, hd,
    eqAtF_mod ((b.drop n).take (11 - n)), hl]

/-! ## A loop's factored run (a hint; `ptsCheck` checks the expansion) -/

/-- **The factored run of a loop's strided reads** `(c, o, r, w)`: slots `xb + r·2^(a+n) + k₁ + 2^a·k₂`, words
`w + R₁·k₁ + R·k₂`, rows below `2^hb`, `xb` aligned to `2^(a+n+hb)`. -/
def strLoopF (xb a n hb R₁ R : ℕ) (reads : List (FE2 × ℕ × ℕ × ℕ)) : SRunF :=
  let atoms := reads.zipIdx.flatMap fun (rd, e) => (List.range (2 ^ a)).map fun k => (rd.2.2.2 + R₁ * k, e, k)
  let srt := atoms.mergeSort fun u v => decide (u.1 ≤ v.1)
  let grp := srt.foldr (fun u (acc : List (ℕ × List (ℕ × ℕ))) =>
    match acc with
    | (s, l) :: rest => if s = u.1 then (s, u.2 :: l) :: rest else (u.1, [u.2]) :: acc
    | [] => [(u.1, [u.2])]) []
  ⟨a, n, R, hb, xb / 2 ^ (a + n + hb), (reads.map fun rd => (rd.1, rd.2.1, rd.2.2.1)).toArray,
    (grp.map fun g => (g.1, g.2.toArray)).toArray⟩

end Lvm6.V
