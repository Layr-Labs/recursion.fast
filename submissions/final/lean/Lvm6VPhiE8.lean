-- New for lvm6 (PHIV8): `PT.eval8`, the class evaluator of `Φ_Q` with its hot sums of products unreduced
-- (`Lvm6VPhiU`): one finish per sum instead of three reversals and two reductions per product. Downstream of
-- `Lvm6VPhiPT`; every twin has an `_eq` (or `fin_`) lemma to PHIV7's form, and
-- **`PT.eval8_eq : P.eval8 pt = P.eval pt`**.
import PackedBundle0235
import Lvm6VPhiU

/-!
# `PT.eval8`

* Buckets: `bkGoU` (a bucket's groups, `Σ key·Σ members` unreduced), `bkSumU`, **`bkSumU_eq`** (`= bkSum`);
  `flatSumK8`, `rsumK8`, `CTpl.val8` with their `_eq` lemmas to PHIV7's `flatSumK`, `rsumK`, `CTpl.val2`.
* Gathers: `GK.colU` (a column, a single line without the inner loop), **`GK.valW8`** (columns, groups and rows
  unreduced), **`GK.valW8_eq`** (`= GK.valW`).
* Kernels: `kSumSt`, `kerMargLo`, `kerMargHi` (word sums), **`kerMargLo_kerF`**, **`kerMargHi_kerF`** (a kernel's
  marginal is the kernel of the other coordinates); `kTabG`, `gKa`, `gKb`, `gSf` with `_eq` lemmas (the prefix and
  segment tables off the shared kernels, no products).
* Strided runs: `SRunF.initS8`, `SRunF.valGS8` (`= valGS`): no `toSRun`, `mulE`, the atoms unreduced.
* Singles: `flushSumU` (**`flushSumU_eq`**, any order), `sglSumK8` (`= sglSumK`).
* Wiring: `PT.kval8`, `PT.evalW8` (`= PT.evalW7` given the shared kernels), **`PT.eval8`**, **`PT.eval8_eq`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Buckets -/

/-- **A bucket's groups from `g` on**, `Σ key·Σ members` unreduced in six words (PHIV7's `bkGo` reduces three `FK`
products a group). -/
@[specialize] def bkGoU (b : FBk) (KV MV : Array FE2) (KK MK : Array ℕ) (fk fm : ℕ → FE2) (g : ℕ)
    (l0 l1 lm h0 h1 hm : UInt64) : U6 :=
  if g < b.gk.size then
    let sm := memGo MV MK fm b.mm (b.off.getD (g + 1) 0) (b.off.getD g 0) 0 0
    let u := m2U (rd KV KK fk (b.gk.getD g 0)) sm
    bkGoU b KV MV KK MK fk fm (g + 1) (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1)
      (hm ^^^ u.hm)
  else ⟨l0, l1, lm, h0, h1, hm⟩
termination_by b.gk.size - g

theorem fin_bkGoU (b : FBk) (KV MV : Array FE2) (KK MK : Array ℕ) (fk fm : ℕ → FE2) :
    ∀ (d g : ℕ) (l0 l1 lm h0 h1 hm : UInt64), b.gk.size - g = d →
      (bkGoU b KV MV KK MK fk fm g l0 l1 lm h0 h1 hm).fin = (U6.mk l0 l1 lm h0 h1 hm).fin +
        ((List.range' g (b.gk.size - g)).map fun g' =>
          rd KV KK fk (b.gk.getD g' 0) * ((b.mem g').map fun j => rd MV MK fm (b.mm.getD j 0)).sum).sum
  | 0, g, l0, l1, lm, h0, h1, hm, hd => by
    rw [bkGoU, if_neg (by omega), hd]; simp
  | d + 1, g, l0, l1, lm, h0, h1, hm, hd => by
    rw [bkGoU, if_pos (by omega)]
    dsimp only
    have hs := memGo_eq MV MK fm b.mm (b.off.getD (g + 1) 0) _ (b.off.getD g 0) 0 0 rfl
    rw [show (⟨0, 0⟩ : FE2) = 0 from rfl, zero_add] at hs
    generalize hu : m2U (rd KV KK fk (b.gk.getD g 0)) (memGo MV MK fm b.mm (b.off.getD (g + 1) 0) (b.off.getD g 0) 0 0)
      = u
    rw [fin_bkGoU b KV MV KK MK fk fm d (g + 1) _ _ _ _ _ _ (by omega),
      show U6.mk (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm) =
        (U6.mk l0 l1 lm h0 h1 hm).add u from rfl, fin_add, ← hu, fin_m2U_eq, hs,
      show b.gk.size - g = (b.gk.size - (g + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]
    simp only [FBk.mem, add_assoc]

/-- A bucket's sum, keys and members by `byRow`, unreduced. -/
@[specialize] def bkSumU (b : FBk) (SK WK : Array ℕ) (SV WV : Array FE2) (fs fw : ℕ → FE2) : FE2 :=
  if b.byRow then (bkGoU b SV WV SK WK fs fw 0 0 0 0 0 0 0).fin else (bkGoU b WV SV WK SK fw fs 0 0 0 0 0 0 0).fin

theorem bkSumU_eq (b : FBk) (SK WK : Array ℕ) (SV WV : Array FE2) (fs fw : ℕ → FE2) :
    bkSumU b SK WK SV WV fs fw = bkSum b SK WK SV WV fs fw := by
  unfold bkSumU bkSum
  split <;> rw [fin_bkGoU _ _ _ _ _ _ _ _ 0 _ _ _ _ _ _ rfl, bkGo_zero, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl,
    fin_zero, zero_add, List.range_eq_range', Nat.sub_zero]

/-! ## Singles -/

/-- **The grouped fold, unreduced**: the run's inner sum `Σ g t` and the outer sum `Σ F r (inner)` in six words
each; at a change of group the inner sum is finished once and `F` applied. -/
@[specialize] def flushGoU {α : Type} (es : Array α) (same : α → α → Bool) (g : α → U6) (F : α → FE2 → U6)
    (i : ℕ) (r : α) (a0 a1 am b0 b1 bm c0 c1 cm d0 d1 dm : UInt64) : U6 :=
  if h : i < es.size then
    let t := es[i]
    let u := g t
    if same r t then
      flushGoU es same g F (i + 1) r (a0 ^^^ u.l0) (a1 ^^^ u.l1) (am ^^^ u.lm) (b0 ^^^ u.h0) (b1 ^^^ u.h1)
        (bm ^^^ u.hm) c0 c1 cm d0 d1 dm
    else
      let w := F r (U6.mk a0 a1 am b0 b1 bm).fin
      flushGoU es same g F (i + 1) t u.l0 u.l1 u.lm u.h0 u.h1 u.hm (c0 ^^^ w.l0) (c1 ^^^ w.l1) (cm ^^^ w.lm)
        (d0 ^^^ w.h0) (d1 ^^^ w.h1) (dm ^^^ w.hm)
  else (U6.mk c0 c1 cm d0 d1 dm).add (F r (U6.mk a0 a1 am b0 b1 bm).fin)
termination_by es.size - i

/-- **`Σ_t F t (g t)`, grouped and unreduced.** -/
@[specialize] def flushSumU {α : Type} (es : Array α) (same : α → α → Bool) (g : α → U6) (F : α → FE2 → U6) :
    FE2 :=
  if h : 0 < es.size then
    let u := g es[0]
    (flushGoU es same g F 1 es[0] u.l0 u.l1 u.lm u.h0 u.h1 u.hm 0 0 0 0 0 0).fin
  else 0

section GroupedU

variable {α : Type} (es : Array α) (same : α → α → Bool) (g : α → U6) (F : α → FE2 → U6)
  (hadd : ∀ r x y, (F r (x + y)).fin = (F r x).fin + (F r y).fin)
  (hsame : ∀ r t, same r t = true → ∀ v, (F r v).fin = (F t v).fin)

include hadd hsame in
theorem fin_flushGoU : ∀ (d i : ℕ) (r : α) (a0 a1 am b0 b1 bm c0 c1 cm d0 d1 dm : UInt64), es.size - i = d →
    (flushGoU es same g F i r a0 a1 am b0 b1 bm c0 c1 cm d0 d1 dm).fin =
      (U6.mk c0 c1 cm d0 d1 dm).fin + (F r (U6.mk a0 a1 am b0 b1 bm).fin).fin +
        ((es.toList.drop i).map fun t => (F t (g t).fin).fin).sum
  | 0, i, r, a0, a1, am, b0, b1, bm, c0, c1, cm, d0, d1, dm, hd => by
    rw [flushGoU, dif_neg (by omega), List.drop_eq_nil_of_le (by simp; omega), fin_add]
    simp
  | d + 1, i, r, a0, a1, am, b0, b1, bm, c0, c1, cm, d0, d1, dm, hd => by
    have hi : i < es.size := by omega
    rw [flushGoU, dif_pos hi, List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    split
    · rename_i hs
      rw [fin_flushGoU d (i + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        show U6.mk (a0 ^^^ (g es[i]).l0) (a1 ^^^ (g es[i]).l1) (am ^^^ (g es[i]).lm) (b0 ^^^ (g es[i]).h0)
          (b1 ^^^ (g es[i]).h1) (bm ^^^ (g es[i]).hm) = (U6.mk a0 a1 am b0 b1 bm).add (g es[i]) from rfl,
        fin_add, hadd, hsame r es[i] hs ((g es[i]).fin)]
      abel
    · rw [fin_flushGoU d (i + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega),
        show U6.mk (c0 ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).l0) (c1 ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).l1)
          (cm ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).lm) (d0 ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).h0)
          (d1 ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).h1) (dm ^^^ (F r (U6.mk a0 a1 am b0 b1 bm).fin).hm) =
          (U6.mk c0 c1 cm d0 d1 dm).add (F r (U6.mk a0 a1 am b0 b1 bm).fin) from rfl, fin_add]
      abel

include hadd hsame in
/-- **The unreduced grouped fold is the plain sum**, whatever the order of `es`. -/
theorem flushSumU_eq : flushSumU es same g F = (es.toList.map fun t => (F t (g t).fin).fin).sum := by
  unfold flushSumU
  split
  · rename_i h
    have hc := List.drop_eq_getElem_cons (l := es.toList) (i := 0) (by simpa using h)
    rw [List.drop_zero] at hc
    dsimp only
    rw [fin_flushGoU es same g F hadd hsame _ 1 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
      show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
    conv_rhs => rw [hc]
    simp [Array.getElem_toList]
  · rename_i h
    have h0 : es.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
    simp [h0]

end GroupedU

/-- PHIV8: **the singles grouped and unreduced**: per single `fs(x)·(c·lw(y))` unreduced (one product at `c = 1`),
per group `fa(o)·(hw(key)·Σ)` with the last product unreduced. -/
@[specialize] def sglSumK8 (sg : Array CSgl) (fa fs : ℕ → FE2) (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  flushSumU sg (fun r t => r.o == t.o && key r.y == key t.y)
    (fun t => m2U (fs t.x) (if isOne t.c then lw t.y else mulE t.c (lw t.y)))
    (fun r v => m2U (fa r.o) (mulE (hw (key r.y)) v))

theorem sglSumK8_eq (sg : Array CSgl) (fa fs : ℕ → FE2) (key : ℕ → ℕ) (hw lw : ℕ → FE2) :
    sglSumK8 sg fa fs key hw lw = sglSumK sg fa fs key hw lw := by
  unfold sglSumK8 sglSumK
  have hsame : ∀ (r t : CSgl), (r.o == t.o && key r.y == key t.y) = true → ∀ v : FE2,
      mulE (fa r.o) (mulE (hw (key r.y)) v) = mulE (fa t.o) (mulE (hw (key t.y)) v) := by
    intro r t hs v
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [hs.1, hs.2]
  have hU := flushSumU_eq sg (fun r t => r.o == t.o && key r.y == key t.y)
    (fun t => m2U (fs t.x) (if isOne t.c then lw t.y else mulE t.c (lw t.y)))
    (fun r v => m2U (fa r.o) (mulE (hw (key r.y)) v))
    (fun r x y => by simp only [fin_m2U_eq, mulE_eq]; ring)
    (fun r t hs v => by rw [fin_m2U_eq, fin_m2U_eq, ← mulE_eq, ← mulE_eq, hsame r t hs v])
  have h7 := flushSum_eq sg (fun r t => r.o == t.o && key r.y == key t.y)
    (fun t => cmulO t.c (mulE (fs t.x) (lw t.y))) (fun r v => mulE (fa r.o) (mulE (hw (key r.y)) v))
    (fun r x y => by simp only [mulE_eq]; ring) hsame
  rw [hU, h7]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [fin_m2U_eq, fin_m2U_eq, cmulO_eq]
  simp only [mulE_eq]
  split
  · rename_i h
    rw [isOne_eq _ h, one_mul]
  · ring

/-- PHIV8: `flatSumK` with the buckets and singles unreduced. -/
@[specialize] def flatSumK8 (ft : FCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov : ℕ → FE2) (SV CV OV : Array FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  (List.range 8).foldl (fun s β =>
    if (ft.bk.getD β default).gk.size = 0 then s else
    s + mulE (fa (β / 2)) (if β % 2 == 1 then mulE T (bkSumU (ft.bk.getD β default) ft.slots ft.als SV CV fs fcv)
      else bkSumU (ft.bk.getD β default) ft.slots ft.ods SV OV fs fov)) 0 +
    sglSumK8 ft.sgl fa fs key hw lw

theorem flatSumK8_eq (ft : FCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov : ℕ → FE2) (SV CV OV : Array FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) :
    flatSumK8 ft fa T fs fcv fov SV CV OV key hw lw = flatSumK ft fa T fs fcv fov SV CV OV key hw lw := by
  unfold flatSumK8 flatSumK
  refine congrArg₂ (· + ·) ?_ (sglSumK8_eq _ _ _ _ _ _)
  refine congrArg (fun f => List.foldl f 0 (List.range 8)) (funext fun s => funext fun β => ?_)
  split
  · rfl
  · simp only [bkSumU_eq, mulE_eq]
    split <;> simp

/-- PHIV8: `rsumK` with `flatSumK8`. -/
@[specialize] def rsumK8 (rc : RCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (ms bs : List FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  let needS := rc.fc.bk.any fun b => !b.byRow && decide (0 < b.gk.size)
  let needC := rc.fc.bk.any fun b => b.byRow
  let fl := flatSumK8 rc.fc fa T fs fcv fov (if needS = true then rc.fc.slots.map fs else #[])
    (if needC = true then rc.fc.als.map fcv else #[]) (if needC = true then rc.fc.ods.map fov else #[]) key hw lw
  if rc.wr.size = 0 then fl
  else
    let hz := hzip ms bs
    fl + rc.wr.foldl (fun s r => s + runSumH hz fa T fs fcv fw ms bs r) 0

theorem rsumK8_eq (rc : RCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (ms bs : List FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) :
    rsumK8 rc fa T fs fcv fov fw ms bs key hw lw = rsumK rc fa T fs fcv fov fw ms bs key hw lw := by
  unfold rsumK8 rsumK
  simp only [flatSumK8_eq]

/-- PHIV8: `CTpl.val2` with `rsumK8`. -/
@[specialize] def CTpl.val8 (k : CTpl) (fa : ℕ → FE2) (m b : List FE2) (ka kb : Array (Array FE2 × ℕ))
    (fcvR fwR hwR lwR : ℕ → FE2) : FE2 :=
  let T := twT b
  let bt := b.take k.bb
  let b0 := b.headD 0
  let xt := ka.getD k.a (#[], 0)
  let yt := kb.getD k.bb (#[], 0)
  let xlo : ℕ → FE2 := fun i => klF xt.1 xt.2 (m.take k.a) i
  let ytl : ℕ → FE2 := fun c => klF yt.1 yt.2 bt.tail c
  let ylo : ℕ → FE2 := fun w => mulE (if w % 2 = 1 then b0 else 1 + b0) (ytl (w / 2))
  let yod : ℕ → FE2 := fun c => ylo (2 * c + 1) + KT.mX (ylo (2 * c + 2))
  let hw0 : ℕ → FE2 := fun q => if q = 1 then b0 else 1 + b0
  let lw0 : ℕ → FE2 := fun w => ytl (w / 2)
  clsCombF2 k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (rsumK8 k.t0 fa T xlo ytl yod ylo (m.take k.a) bt.tail (· % 2) hw0 lw0)
    (rsumK8 k.t1 fa T xlo ytl yod ylo (m.take k.a) bt.tail (· % 2) hw0 lw0)
    (rsumK8 k.t2 fa T xlo fcvR (fun c => fwR (2 * c + 1) + KT.mX (fwR (2 * c + 2))) fwR (m.take k.a) b.tail (· / 2048)
      hwR lwR)

theorem CTpl.val8_eq (k : CTpl) (fa : ℕ → FE2) (m b : List FE2) (ka kb : Array (Array FE2 × ℕ))
    (fcvR fwR hwR lwR : ℕ → FE2) : k.val8 fa m b ka kb fcvR fwR hwR lwR = k.val2 fa m b ka kb fcvR fwR hwR lwR := by
  unfold CTpl.val8 CTpl.val2
  simp only [rsumK8_eq]

/-! ## Affine kinds -/

/-- PHIV8: `AK.rowW2` with unreduced `flushSumU` and `m2UK` for base-field coefficients. -/
@[specialize] def AK.rowW8 (fa fw : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) (es : Array AE) : FE2 :=
  flushSumU es (fun r t => r.fx == t.fx && r.o == t.o && (t.fx || (r.ek == t.ek && hk r.ek r.y == hk t.ek t.y)))
    (fun t =>
      let w := if t.fx then fw t.y else wlo t.ek t.y
      if t.c.im.val = 0 then
        if t.c.re.val = 1 then U6.ofE w else m2UK t.c.re.val w
      else if t.c.re.val = 0 ∧ t.c.im.val = 1 then U6.ofE (KT.mX w)
      else m2U t.c w)
    (fun r v => if r.fx then m2U (fa r.o) (mul1 S v) else m2U (faw r.o r.ek) (mulE (whi r.ek (hk r.ek r.y)) v))

theorem AK.rowW8_eq (fa fw : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) (es : Array AE) :
    AK.rowW8 fa fw faw wlo hk whi S es = AK.rowW2 fa fw faw wlo hk whi S es := by
  unfold AK.rowW8 AK.rowW2
  have hsame : ∀ (r t : AE),
      (r.fx == t.fx && r.o == t.o && (t.fx || (r.ek == t.ek && hk r.ek r.y == hk t.ek t.y))) = true →
      ∀ v : FE2,
        (if r.fx then mulE (fa r.o) (mul1 S v) else mulE (faw r.o r.ek) (mulE (whi r.ek (hk r.ek r.y)) v)) =
        (if t.fx then mulE (fa t.o) (mul1 S v) else mulE (faw t.o t.ek) (mulE (whi t.ek (hk t.ek t.y)) v)) := by
    intro r t hs v
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hs
    obtain ⟨⟨hfx, ho⟩, hh⟩ := hs
    by_cases hf : t.fx
    · simp only [hfx, hf, ho, ↓reduceIte]
    · rcases hh with hh | ⟨hek, hh⟩
      · exact absurd hh hf
      · simp only [hfx, hf, ho, Bool.false_eq_true, ↓reduceIte]
        rw [hh, hek]
  have hU := flushSumU_eq es
    (fun r t => r.fx == t.fx && r.o == t.o && (t.fx || (r.ek == t.ek && hk r.ek r.y == hk t.ek t.y)))
    (fun t =>
      let w := if t.fx then fw t.y else wlo t.ek t.y
      if t.c.im.val = 0 then
        if t.c.re.val = 1 then U6.ofE w else m2UK t.c.re.val w
      else if t.c.re.val = 0 ∧ t.c.im.val = 1 then U6.ofE (KT.mX w)
      else m2U t.c w)
    (fun r v => if r.fx then m2U (fa r.o) (mul1 S v) else m2U (faw r.o r.ek) (mulE (whi r.ek (hk r.ek r.y)) v))
    (fun r x y => by split <;> simp only [fin_m2U_eq, mul1_eq, mulE_eq] <;> ring)
    (fun r t hs v => by
      have h := hsame r t hs v
      by_cases hr : r.fx <;> by_cases ht : t.fx <;>
        simp only [hr, ht, Bool.false_eq_true, ↓reduceIte, fin_m2U_eq] at h ⊢ <;>
        simpa only [mulE_eq] using h)
  have h2 := flushSum_eq es
    (fun r t => r.fx == t.fx && r.o == t.o && (t.fx || (r.ek == t.ek && hk r.ek r.y == hk t.ek t.y)))
    (fun t => mul1 t.c (if t.fx then fw t.y else wlo t.ek t.y))
    (fun r v => if r.fx then mulE (fa r.o) (mul1 S v) else mulE (faw r.o r.ek) (mulE (whi r.ek (hk r.ek r.y)) v))
    (fun r x y => by split <;> simp only [mulE_eq, mul1_eq] <;> ring) hsame
  rw [hU, h2]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have hg : (let w := if t.fx then fw t.y else wlo t.ek t.y
      if t.c.im.val = 0 then
        if t.c.re.val = 1 then U6.ofE w else m2UK t.c.re.val w
      else if t.c.re.val = 0 ∧ t.c.im.val = 1 then U6.ofE (KT.mX w)
      else m2U t.c w).fin = mul1 t.c (if t.fx then fw t.y else wlo t.ek t.y) := by
    rw [mul1_eq]
    generalize hw : (if t.fx then fw t.y else wlo t.ek t.y) = w
    obtain ⟨⟨r⟩, ⟨i⟩⟩ := t.c
    dsimp only
    split
    · rename_i hi; subst hi
      split
      · rename_i hr; subst hr; rw [fin_ofE]; exact (one_mul _).symm
      · exact fin_m2UK_eq r _
    · split
      · rename_i hx; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact KT.mX_eq _
      · exact fin_m2U_eq _ _
  rw [hg]
  by_cases hf : t.fx <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, fin_m2U_eq, mulE_eq]

/-- PHIV8: `AK.valW2` with unreduced row accumulation (`sumArrU`) and `AK.rowW8`. -/
@[specialize] def AK.valW8 (k : AK) (fa fw mx : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) : FE2 :=
  sumArrU k.rows fun r => m2U (mx r.1) (AK.rowW8 fa fw faw wlo hk whi S r.2)

theorem AK.valW8_eq (k : AK) (fa fw mx : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) :
    k.valW8 fa fw mx faw wlo hk whi S = k.valW2 fa fw mx faw wlo hk whi S := by
  unfold AK.valW8 AK.valW2
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [fin_m2U_eq, mulE_eq, AK.rowW8_eq]

/-- PHIV8: `AK.valK2` using unreduced `AK.valW8`. -/
@[specialize] def AK.valK8 (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 : Array FE2) (MH BH : Array FE2 × ℕ) : FE2 :=
  let K := k.a + k.L
  let pa := 2 ^ k.a
  let pK := 2 ^ K
  let sK := 2 ^ (11 - K)
  let cs := k.ds.map (AKS.of k.L)
  let c0 := AKS.of k.L 0
  let Dv := k.ds.map (k.D m b)
  let nd := k.ds.size
  let fdw := ((List.range (4 * nd)).map fun j => mulE (fa (j % 4)) (rd Dv k.ds (k.D m b) (j / 4))).toArray
  k.valW8 fa fw (fun x => mul1 (ktG ka m k.a (x % pa)) (sufTs m sm MH K sK (x / pK)))
    (fun o i => if o < 4 ∧ i < nd then fdw.getD (4 * i + o) 0 else mulE (fa o) (rd Dv k.ds (k.D m b) i))
    (fun i y => let c := cs.getD i c0; preT b kb mt B11 c.e (y % c.pe))
    (fun i y => y / (cs.getD i c0).pq)
    (fun i h => let c := cs.getD i c0; sufTs b sb BH c.q c.s h)
    (k.SF m)

theorem AK.valK8_eq (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 : Array FE2) (MH BH : Array FE2 × ℕ) :
    k.valK8 fa m b fw ka kb mt sm sb B11 MH BH = k.valK2 fa m b fw ka kb mt sm sb B11 MH BH := by
  unfold AK.valK8 AK.valK2
  dsimp only
  exact k.valW8_eq _ _ _ _ _ _ _ _

/-! ## Gathers -/

theorem goSum_zero (f : ℕ → FE2) (a b : ℕ) : goSum f a b 0 = ((List.range' a (b - a)).map f).sum := by
  rw [goSum_eq f b _ a 0 rfl, zero_add]

/-- A gather line, `coef t·xlo(lj[t])` unreduced: `cmulK`'s cheap shapes (`1`, `X`, a base-field coefficient)
reduced as before, a general coefficient unreduced. -/
@[inline] def GK.lineU (g : GK) (xlo : ℕ → FE2) (t : ℕ) : U6 :=
  let k := g.lk.getD t 0
  let x := xlo (g.lj.getD t 0)
  if k = 0 then U6.ofE x
  else
    let c := rdE g.cv (k - 1)
    if c.im.val = 0 then (if c.re.val = 1 then U6.ofE x else m2UK c.re.val x)
    else if c.re.val = 0 ∧ c.im.val = 1 then U6.ofE (KT.mX x)
    else m2U c x

theorem GK.lineU_fin (g : GK) (xlo : ℕ → FE2) (t : ℕ) : (g.lineU xlo t).fin = g.cmul t (xlo (g.lj.getD t 0)) := by
  unfold GK.lineU
  rw [GK.cmul_eq, GK.coef]
  dsimp only
  split
  · rw [fin_ofE, one_mul]
  · generalize hc : rdE g.cv (g.lk.getD t 0 - 1) = c
    obtain ⟨⟨r⟩, ⟨i⟩⟩ := c
    dsimp only
    split
    · rename_i hi; subst hi
      split
      · rename_i hr; subst hr; rw [fin_ofE]; exact (one_mul _).symm
      · exact fin_m2UK_eq r _
    · split
      · rename_i hx; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact KT.mX_eq _
      · exact fin_m2U_eq _ _

/-- **A gather column**, `ylo(cw[c])·Σ_t coef t·xlo(lj[t])` unreduced; a single line without the inner loop, the
lines of a longer column unreduced. -/
@[inline] def GK.colU (g : GK) (xlo ylo : ℕ → FE2) (c : ℕ) : U6 :=
  let s := g.co.getD c 0
  let e := g.co.getD (c + 1) 0
  let y := ylo (g.cw.getD c 0)
  m2U y (if s + 1 = e then g.cmul s (xlo (g.lj.getD s 0)) else sumU (g.lineU xlo) s e)

theorem GK.colU_fin (g : GK) (xlo ylo : ℕ → FE2) (c : ℕ) :
    (g.colU xlo ylo c).fin =
      ylo (g.cw.getD c 0) *
        goSum (fun t => g.cmul t (xlo (g.lj.getD t 0))) (g.co.getD c 0) (g.co.getD (c + 1) 0) 0 := by
  unfold GK.colU
  dsimp only
  rw [fin_m2U_eq]
  congr 1
  split
  · rename_i h
    rw [← h, goSum_zero, Nat.add_sub_cancel_left, List.range'_one, List.map_singleton, List.sum_singleton]
  · rw [sumU_eq, goSum_zero]
    simp only [GK.lineU_fin]

/-- The forward and reversed operands of the three carry-less products in a field multiplication. -/
structure GatherFactor where
  re : UInt64
  im : UInt64
  mix : UInt64
  reversedRe : UInt64
  reversedIm : UInt64
  reversedMix : UInt64

@[inline] def prepareGatherFactor (a : FE2) : GatherFactor :=
  let r := a.re.val
  let i := a.im.val
  let rr := rev64 r
  let ri := rev64 i
  ⟨r, i, r ^^^ i, rr, ri, rr ^^^ ri⟩

@[inline] def multiplyGatherFactors (a b : GatherFactor) : U6 :=
  ⟨bmul64 a.re b.re, bmul64 a.im b.im, bmul64 a.mix b.mix,
    bmul64 a.reversedRe b.reversedRe, bmul64 a.reversedIm b.reversedIm, bmul64 a.reversedMix b.reversedMix⟩

theorem multiplyGatherFactors_eq (a b : FE2) :
    multiplyGatherFactors (prepareGatherFactor a) (prepareGatherFactor b) = m2U a b := rfl

def gf0 : GatherFactor := ⟨0, 0, 0, 0, 0, 0⟩

@[specialize] private def dotGFArrGo (A B : Array GatherFactor) (offA offB n : ℕ)
    (hA : offA + n ≤ A.size) (hB : offB + n ≤ B.size) (i : ℕ)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h : i < n then
    let a := A[offA + i]'(by omega)
    let b := B[offB + i]'(by omega)
    dotGFArrGo A B offA offB n hA hB (i + 1)
      (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ bmul64 a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
      (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ bmul64 a.reversedIm b.reversedIm)
      (hm ^^^ bmul64 a.reversedMix b.reversedMix)
  else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
termination_by n - i

theorem usize_toNat_ofNat_lt (n : ℕ) (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  exact @USize.toNat_ofNat_of_lt n (Nat.lt_of_lt_of_le h hs)

theorem usize_toNat_one : (1 : USize).toNat = 1 :=
  usize_toNat_ofNat_lt 1 (by decide)

theorem usize_toNat_two : (2 : USize).toNat = 2 :=
  usize_toNat_ofNat_lt 2 (by decide)

theorem usize_toNat_add_one (x : USize) (hx : x.toNat + 1 < 4294967296) :
    (x + 1).toNat = x.toNat + 1 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, usize_toNat_one, Nat.mod_eq_of_lt (by change x.toNat + 1 < USize.size; omega)]

theorem usize_toNat_add_two (x : USize) (hx : x.toNat + 2 < 4294967296) :
    (x + 2).toNat = x.toNat + 2 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, usize_toNat_two, Nat.mod_eq_of_lt (by change x.toNat + 2 < USize.size; omega)]

theorem usize_toNat_sub_one (r : USize) (hr : 1 ≤ r.toNat) :
    (r - 1).toNat = r.toNat - 1 := by
  have hlt : r.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size r
  rw [USize.toNat_sub, usize_toNat_one,
    show 2 ^ System.Platform.numBits - 1 + r.toNat = (r.toNat - 1) + 2 ^ System.Platform.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem usize_32_le_numBits : 32 ≤ System.Platform.numBits := by
  have hs : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by simpa [USize.size] using USize.le_size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs

theorem usize_toNat_shr_lt (a s : USize) (hs : s.toNat < 32) :
    (a >>> s).toNat = a.toNat >>> s.toNat := by
  have hnb : 32 ≤ System.Platform.numBits := usize_32_le_numBits
  rw [USize.toNat_shiftRight, Nat.mod_eq_of_lt (by omega)]

theorem usize_toNat_mul_lt (a b : USize) (h : a.toNat * b.toNat < 4294967296) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h hs)]

-- Projection by a base-field factor has zero imaginary word.
@[inline] private def imagProduct (x y : UInt64) : UInt64 :=
  if y == 0 then 0 else bmul64 x y

private theorem imagProduct_eq (x y : UInt64) : imagProduct x y = bmul64 x y := by
  by_cases h : y = 0
  · simp [imagProduct, h, bmul64]
  · simp [imagProduct, h]

@[specialize] private def dotGFArrUGo (A B : @& Array GatherFactor) (iA iB rem : USize)
    (hA : iA.toNat + rem.toNat ≤ A.size) (hB : iB.toNat + rem.toNat ≤ B.size)
    (hLA : A.size < 1073741824) (hLB : B.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hiA1 : (iA + 1).toNat = iA.toNat + 1 := usize_toNat_add_one iA (by omega)
    have hiB1 : (iB + 1).toNat = iB.toNat + 1 := usize_toNat_add_one iB (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let a := A.uget iA (by omega)
    let b := B.uget iB (by omega)
    dotGFArrUGo A B (iA + 1) (iB + 1) (rem - 1) (by omega) (by omega) hLA hLB
      (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ imagProduct a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
      (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ imagProduct a.reversedIm b.reversedIm)
      (hm ^^^ bmul64 a.reversedMix b.reversedMix)
termination_by rem.toNat

private theorem dotGFArrUGo_eq (A B : Array GatherFactor) (hLA : A.size < 1073741824) (hLB : B.size < 1073741824) :
    ∀ (d : ℕ) (iA iB rem : USize) (hA : iA.toNat + rem.toNat ≤ A.size) (hB : iB.toNat + rem.toNat ≤ B.size)
      (l0 l1 lm h0 h1 hm : UInt64), rem.toNat = d →
      dotGFArrUGo A B iA iB rem hA hB hLA hLB l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((List.range' 0 rem.toNat).map fun z =>
            (multiplyGatherFactors (A.getD (iA.toNat + z) gf0) (B.getD (iB.toNat + z) gf0)).fin).sum := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro iA iB rem hA hB l0 l1 lm h0 h1 hm hd
    rw [dotGFArrUGo]
    by_cases h0r : (rem == 0) = true
    · rw [dite_eq_left h0r]
      have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [hrz, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
    · rw [dite_eq_right h0r]
      have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hiA1 : (iA + 1).toNat = iA.toNat + 1 := usize_toNat_add_one iA (by omega)
      have hiB1 : (iB + 1).toNat = iB.toNat + 1 := usize_toNat_add_one iB (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [ih (rem - 1).toNat (by omega) (iA + 1) (iB + 1) (rem - 1) _ _ _ _ _ _ _ _ rfl]
      simp only [Array.uget, imagProduct_eq]
      have ha : A[iA.toNat]'(by omega) = A.getD (iA.toNat + 0) gf0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show iA.toNat < A.size by omega)]
      have hb : B[iB.toNat]'(by omega) = B.getD (iB.toNat + 0) gf0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show iB.toNat < B.size by omega)]
      have hmap_shift : ∀ (f : ℕ → FE2) (n s : ℕ),
          (List.range' (s + 1) n).map f = (List.range' s n).map (fun z => f (z + 1)) := by
        intro f n
        induction n with
        | zero => intro s; simp
        | succ n ihn =>
          intro s
          rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, ihn (s + 1)]
      have hlist : (List.range' 0 rem.toNat).map (fun z =>
            (multiplyGatherFactors (A.getD (iA.toNat + z) gf0) (B.getD (iB.toNat + z) gf0)).fin) =
          (multiplyGatherFactors (A.getD (iA.toNat + 0) gf0) (B.getD (iB.toNat + 0) gf0)).fin ::
          ((List.range' 0 (rem - 1).toNat).map fun z =>
            (multiplyGatherFactors (A.getD ((iA + 1).toNat + z) gf0) (B.getD ((iB + 1).toNat + z) gf0)).fin) := by
        rw [show rem.toNat = (rem.toNat - 1) + 1 by omega, List.range'_succ, List.map_cons, ← hrm1, hmap_shift]
        refine congrArg (fun t => _ :: t) ?_
        apply List.map_congr_left
        intro z _
        simp only [hiA1, hiB1, Nat.add_assoc, Nat.add_comm 1 z]
      have hstep : (U6.mk (l0 ^^^ bmul64 (A[iA.toNat]'(by omega)).re (B[iB.toNat]'(by omega)).re)
          (l1 ^^^ bmul64 (A[iA.toNat]'(by omega)).im (B[iB.toNat]'(by omega)).im)
          (lm ^^^ bmul64 (A[iA.toNat]'(by omega)).mix (B[iB.toNat]'(by omega)).mix)
          (h0 ^^^ bmul64 (A[iA.toNat]'(by omega)).reversedRe (B[iB.toNat]'(by omega)).reversedRe)
          (h1 ^^^ bmul64 (A[iA.toNat]'(by omega)).reversedIm (B[iB.toNat]'(by omega)).reversedIm)
          (hm ^^^ bmul64 (A[iA.toNat]'(by omega)).reversedMix (B[iB.toNat]'(by omega)).reversedMix)).fin =
          (U6.mk l0 l1 lm h0 h1 hm).fin +
            (multiplyGatherFactors (A.getD (iA.toNat + 0) gf0) (B.getD (iB.toNat + 0) gf0)).fin := by
        rw [← fin_add, ha, hb]; rfl
      rw [hstep, hlist, List.sum_cons, add_assoc]

@[inline] def dotGFArr (A B : @& Array GatherFactor) (offA offB n : ℕ) : FE2 :=
  if h : offA + n ≤ A.size ∧ offB + n ≤ B.size then
    if h32 : A.size < 1073741824 ∧ B.size < 1073741824 then
      have hA : (USize.ofNat offA).toNat + (USize.ofNat n).toNat ≤ A.size := by
        rw [usize_toNat_ofNat_lt offA (by omega), usize_toNat_ofNat_lt n (by omega)]; exact h.1
      have hB : (USize.ofNat offB).toNat + (USize.ofNat n).toNat ≤ B.size := by
        rw [usize_toNat_ofNat_lt offB (by omega), usize_toNat_ofNat_lt n (by omega)]; exact h.2
      dotGFArrUGo A B (USize.ofNat offA) (USize.ofNat offB) (USize.ofNat n) hA hB h32.1 h32.2 0 0 0 0 0 0
    else
      dotGFArrGo A B offA offB n h.1 h.2 0 0 0 0 0 0 0
  else
    sumU (fun z => multiplyGatherFactors (A.getD (offA + z) gf0) (B.getD (offB + z) gf0)) 0 n

private theorem dotGFArrGo_eq (A B : Array GatherFactor) (offA offB n : ℕ)
    (hA : offA + n ≤ A.size) (hB : offB + n ≤ B.size) :
    ∀ (d i : ℕ) (l0 l1 lm h0 h1 hm : UInt64), n - i = d →
      dotGFArrGo A B offA offB n hA hB i l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((List.range' i (n - i)).map fun z =>
            (multiplyGatherFactors (A.getD (offA + z) gf0) (B.getD (offB + z) gf0)).fin).sum
  | 0, i, l0, l1, lm, h0, h1, hm, hd => by
    rw [dotGFArrGo, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
  | d + 1, i, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < n := by omega
    rw [dotGFArrGo, dite_eq_left hi]; dsimp only
    rw [dotGFArrGo_eq A B offA offB n hA hB d (i + 1) _ _ _ _ _ _ (by omega)]
    have ha : A[offA + i]'(by omega) = A.getD (offA + i) gf0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show offA + i < A.size by omega)]
    have hb : B[offB + i]'(by omega) = B.getD (offB + i) gf0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show offB + i < B.size by omega)]
    have hadd : U6.mk (l0 ^^^ bmul64 (A[offA + i]'(by omega)).re (B[offB + i]'(by omega)).re)
        (l1 ^^^ bmul64 (A[offA + i]'(by omega)).im (B[offB + i]'(by omega)).im)
        (lm ^^^ bmul64 (A[offA + i]'(by omega)).mix (B[offB + i]'(by omega)).mix)
        (h0 ^^^ bmul64 (A[offA + i]'(by omega)).reversedRe (B[offB + i]'(by omega)).reversedRe)
        (h1 ^^^ bmul64 (A[offA + i]'(by omega)).reversedIm (B[offB + i]'(by omega)).reversedIm)
        (hm ^^^ bmul64 (A[offA + i]'(by omega)).reversedMix (B[offB + i]'(by omega)).reversedMix) =
        (U6.mk l0 l1 lm h0 h1 hm).add (multiplyGatherFactors (A.getD (offA + i) gf0) (B.getD (offB + i) gf0)) := by
      rw [ha, hb]; rfl
    rw [hadd, fin_add, show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, add_assoc]

theorem dotGFArr_eq (A B : Array GatherFactor) (offA offB n : ℕ) :
    dotGFArr A B offA offB n =
      sumU (fun z => multiplyGatherFactors (A.getD (offA + z) gf0) (B.getD (offB + z) gf0)) 0 n := by
  unfold dotGFArr
  split
  · rename_i h
    split
    · rename_i h32
      have hA : (USize.ofNat offA).toNat = offA := usize_toNat_ofNat_lt offA (by omega)
      have hB : (USize.ofNat offB).toNat = offB := usize_toNat_ofNat_lt offB (by omega)
      have hn : (USize.ofNat n).toNat = n := usize_toNat_ofNat_lt n (by omega)
      rw [dotGFArrUGo_eq A B h32.1 h32.2 _ _ _ _ _ _ _ _ _ _ _ _ rfl, hA, hB, hn,
        sumU_eq, Nat.sub_zero, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
    · rw [dotGFArrGo_eq A B offA offB n h.1 h.2 _ 0 _ _ _ _ _ _ rfl, sumU_eq, Nat.sub_zero,
        show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
  · rfl

@[specialize] def prepareGatherGo (n : ℕ) (f : ℕ → FE2) (i : ℕ) (acc : Array GatherFactor) :
    Array GatherFactor :=
  if i < n then prepareGatherGo n f (i + 1) (acc.push (prepareGatherFactor (f i)))
  else acc
termination_by n - i

private theorem prepareGatherGo_eq (n : ℕ) (f : ℕ → FE2) :
    ∀ (d i : ℕ) (acc : Array GatherFactor), n - i = d → i ≤ n →
      (prepareGatherGo n f i acc).toList =
        acc.toList ++ (List.range' i (n - i)).map (fun j => prepareGatherFactor (f j))
  | 0, i, acc, hd, hi => by
    rw [prepareGatherGo, ite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    have hlt : i < n := by omega
    rw [prepareGatherGo, ite_eq_left hlt, prepareGatherGo_eq n f d (i + 1) _ (by omega) (by omega),
      show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]

@[inline] def prepareGather (n : ℕ) (f : ℕ → FE2) : Array GatherFactor :=
  prepareGatherGo n f 0 (Array.mkEmpty n)

theorem prepareGather_eq_ofFn (n : ℕ) (f : ℕ → FE2) :
    prepareGather n f = Array.ofFn (n := n) fun j => prepareGatherFactor (f j.val) := by
  apply Array.ext'
  rw [prepareGather, prepareGatherGo_eq n f n 0 _ (Nat.sub_zero n) (Nat.zero_le n)]
  simp only [Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_ofFn, List.getElem_range']

@[inline] def gatherFactorAt (f : ℕ → FE2) (a : Array GatherFactor) (j : ℕ) : GatherFactor :=
  if h : j < a.size then a[j] else prepareGatherFactor (f j)

theorem gatherFactorAt_eq (n : ℕ) (f : ℕ → FE2) (j : ℕ) :
    gatherFactorAt f (prepareGather n f) j = prepareGatherFactor (f j) := by
  rw [prepareGather_eq_ofFn]
  unfold gatherFactorAt
  split
  · simp
  · rfl

@[inline] def GK.preparedColumn (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor) (c : ℕ) : U6 :=
  let s := g.co.getD c 0
  let e := g.co.getD (c + 1) 0
  let y := gatherFactorAt ylo yp (g.cw.getD c 0)
  let x := if s + 1 = e then
    let j := g.lj.getD s 0
    if g.lk.getD s 0 = 0 then gatherFactorAt xlo xp j else prepareGatherFactor (g.cmul s (xlo j))
  else prepareGatherFactor (sumU (g.lineU xlo) s e)
  multiplyGatherFactors y x

theorem GK.preparedColumn_eq (g : GK) (xlo ylo : ℕ → FE2) (nx ny c : ℕ) :
    g.preparedColumn xlo ylo (prepareGather nx xlo) (prepareGather ny ylo) c = g.colU xlo ylo c := by
  unfold GK.preparedColumn GK.colU
  dsimp only
  simp only [gatherFactorAt_eq]
  split
  · split
    · rename_i hz
      rw [multiplyGatherFactors_eq, GK.cmul, if_pos hz]
    · exact multiplyGatherFactors_eq _ _
  · exact multiplyGatherFactors_eq _ _

/-- **The gather kind's value, unreduced**: per row `fa(o)·xhi(x₀/2^l)·Σ_h yhi(gh[h])·Σ_c (column)`, each sum
finished once. -/
@[specialize] def GK.valW8 (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  let xp := prepareGather (2 ^ min g.l 12) xlo
  let yp := prepareGather 2048 ylo
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (sumU (g.preparedColumn xlo ylo xp yp) (g.go.getD h 0) (g.go.getD (h + 1) 0)))
      r.2.2.1 r.2.2.2)

theorem GK.valW8_eq (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) :
    g.valW8 fa xlo xhi ylo yhi = g.valW fa xlo xhi ylo yhi := by
  unfold GK.valW8 GK.valW
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  simp only [GK.preparedColumn_eq, fin_m2U_eq, sumU_eq, goSum_zero, GK.colU_fin, mulE_eq]

/-! ## Strided runs -/

/-- PHIV8: `SRunF.initS` on `mulE` (not the out-of-line `FE2.mul`), `2^hb·xr` once, each group's atoms unreduced. -/
def SRunF.initS8 (F : SRunF) (fa fx : ℕ → FE2) (m : List FE2) : Array (ℕ × FE2) :=
  let L := kerF (m.take F.p)
  let xo := 2 ^ F.hb * F.xr
  let W := F.tpl.map fun t => mulE t.1 (mulE (fa t.2.1) (fx (t.2.2 + xo)))
  F.grp.map fun g => (g.1, sumArrU g.2 fun ek => m2U (W.getD ek.1 0) (L.getD ek.2 0))

theorem SRunF.initS8_eq (F : SRunF) (fa fx : ℕ → FE2) (m : List FE2) : F.initS8 fa fx m = F.initS fa fx m := by
  unfold SRunF.initS8 SRunF.initS
  dsimp only
  simp only [mulE_eq]
  refine Array.map_congr_left fun g _ => ?_
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  simp only [fin_m2U_eq]

theorem SRunF.xs_eq (F : SRunF) : F.toSRun.xs = (Array.range F.n).map (F.p + ·) := rfl

/-- PHIV8: `SRunF.valGS` without building `toSRun` (only its `xs` is read) and with `initS8`. -/
@[specialize] def SRunF.valGS8 (F : SRunF) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2) : FE2 :=
  hgGo lo hi M (runAuto2B ⟨#[], m.toArray, b.toArray⟩ ((Array.range F.n).map (F.p + ·)) F.R
    (F.initS8 fa fx m)).toList 0 0 0

theorem SRunF.valGS8_eq (F : SRunF) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2) :
    F.valGS8 fa fx lo hi M m b = F.valGS fa fx lo hi M m b := by
  unfold SRunF.valGS8 SRunF.valGS
  rw [SRunF.initS8_eq, SRunF.xs_eq]

/-- PHIV8: `SRunF.initS8` reusing prefix kernel `ka[F.p]` when present (eliminating repeated `kerF` rebuilds)
and using `mul1` for unit template coefficients. -/
def SRunF.initS8K (F : SRunF) (fa fx : ℕ → FE2) (m : List FE2) (ka : Array (Array FE2 × ℕ)) : Array (ℕ × FE2) :=
  let t := ka.getD F.p (#[], 0)
  let L := if t.1.size = 2 ^ F.p then t.1 else kerF (m.take F.p)
  let xo := 2 ^ F.hb * F.xr
  let W := F.tpl.map fun t => mul1 t.1 (mulE (fa t.2.1) (fx (t.2.2 + xo)))
  F.grp.map fun g => (g.1, sumArrU g.2 fun ek => m2U (W.getD ek.1 0) (L.getD ek.2 0))

theorem SRunF.initS8K_eq (F : SRunF) (fa fx : ℕ → FE2) (m : List FE2) (ka : Array (Array FE2 × ℕ))
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[]) :
    F.initS8K fa fx m ka = F.initS8 fa fx m := by
  have hL : (if (ka.getD F.p (#[], 0)).1.size = 2 ^ F.p then (ka.getD F.p (#[], 0)).1 else kerF (m.take F.p)) =
      kerF (m.take F.p) := by
    rcases hka F.p with h | h
    · rw [h]; split <;> rfl
    · rw [h]
      have hne : (0 : ℕ) ≠ 2 ^ F.p := Nat.ne_of_lt (Nat.two_pow_pos F.p)
      simp [hne]
  have hW : (F.tpl.map fun t => mul1 t.1 (mulE (fa t.2.1) (fx (t.2.2 + 2 ^ F.hb * F.xr)))) =
      F.tpl.map fun t => mulE t.1 (mulE (fa t.2.1) (fx (t.2.2 + 2 ^ F.hb * F.xr))) := by
    refine Array.map_congr_left fun t _ => ?_
    rw [mul1_eq, mulE_eq, mulE_eq]
  unfold SRunF.initS8K SRunF.initS8
  dsimp only
  rw [hL, hW]

/-- PHIV8: `SRunF.valGS8` reusing shared `ka` and pre-built `pt2 := ⟨#[], m.toArray, b.toArray⟩`. -/
@[specialize] def SRunF.valGS8K (F : SRunF) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m : List FE2)
    (ka : Array (Array FE2 × ℕ)) (pt2 : KT.Pt2) : FE2 :=
  hgGo lo hi M (runAuto2B pt2 ((Array.range F.n).map (F.p + ·)) F.R (F.initS8K fa fx m ka)).toList 0 0 0

theorem SRunF.valGS8K_eq (F : SRunF) (fa fx lo hi : ℕ → FE2) (M : ℕ) (m b : List FE2)
    (ka : Array (Array FE2 × ℕ))
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[]) :
    F.valGS8K fa fx lo hi M m ka ⟨#[], m.toArray, b.toArray⟩ = F.valGS8 fa fx lo hi M m b := by
  unfold SRunF.valGS8K SRunF.valGS8
  rw [F.initS8K_eq fa fx m ka hka]

private theorem mulGF_zero_right (a : GatherFactor) : multiplyGatherFactors a gf0 = U6.zero := by
  simp [multiplyGatherFactors, gf0, bmul64, U6.zero]

private theorem mulGF_zero_left (b : GatherFactor) : multiplyGatherFactors gf0 b = U6.zero := by
  simp [multiplyGatherFactors, gf0, bmul64, U6.zero]

@[specialize] private def sumEkU (WP LP : Array GatherFactor) (es : Array (ℕ × ℕ)) (i : ℕ)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h : i < es.size then
    let ek := es[i]
    if hwp : ek.1 < WP.size then
      if hlp : ek.2 < LP.size then
        let a := WP[ek.1]
        let b := LP[ek.2]
        sumEkU WP LP es (i + 1)
          (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ bmul64 a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
          (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ bmul64 a.reversedIm b.reversedIm)
          (hm ^^^ bmul64 a.reversedMix b.reversedMix)
      else sumEkU WP LP es (i + 1) l0 l1 lm h0 h1 hm
    else sumEkU WP LP es (i + 1) l0 l1 lm h0 h1 hm
  else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
termination_by es.size - i

private theorem sumEkU_go (WP LP : Array GatherFactor) (es : Array (ℕ × ℕ)) :
    ∀ (d i : ℕ) (l0 l1 lm h0 h1 hm : UInt64), es.size - i = d →
      sumEkU WP LP es i l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((es.toList.drop i).map fun ek =>
            (multiplyGatherFactors (WP.getD ek.1 gf0) (LP.getD ek.2 gf0)).fin).sum
  | 0, i, l0, l1, lm, h0, h1, hm, hd => by
    rw [sumEkU, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < es.size := by omega
    rw [sumEkU, dite_eq_left hi]
    dsimp only
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    by_cases hwp : es[i].1 < WP.size
    · rw [dite_eq_left hwp]
      by_cases hlp : es[i].2 < LP.size
      · rw [dite_eq_left hlp, sumEkU_go WP LP es d (i + 1) _ _ _ _ _ _ (by omega)]
        have ha : WP[es[i].1] = WP.getD es[i].1 gf0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwp]
        have hb : LP[es[i].2] = LP.getD es[i].2 gf0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlp]
        have hadd : U6.mk (l0 ^^^ bmul64 WP[es[i].1].re LP[es[i].2].re)
            (l1 ^^^ bmul64 WP[es[i].1].im LP[es[i].2].im)
            (lm ^^^ bmul64 WP[es[i].1].mix LP[es[i].2].mix)
            (h0 ^^^ bmul64 WP[es[i].1].reversedRe LP[es[i].2].reversedRe)
            (h1 ^^^ bmul64 WP[es[i].1].reversedIm LP[es[i].2].reversedIm)
            (hm ^^^ bmul64 WP[es[i].1].reversedMix LP[es[i].2].reversedMix) =
            (U6.mk l0 l1 lm h0 h1 hm).add (multiplyGatherFactors (WP.getD es[i].1 gf0) (LP.getD es[i].2 gf0)) := by
          rw [ha, hb]; rfl
        rw [hadd, fin_add, add_assoc]
      · rw [dite_eq_right hlp, sumEkU_go WP LP es d (i + 1) _ _ _ _ _ _ (by omega)]
        have hb : LP.getD es[i].2 gf0 = gf0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlp)]
        rw [hb, mulGF_zero_right, fin_zero, zero_add]
    · rw [dite_eq_right hwp, sumEkU_go WP LP es d (i + 1) _ _ _ _ _ _ (by omega)]
      have ha : WP.getD es[i].1 gf0 = gf0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hwp)]
      rw [ha, mulGF_zero_left, fin_zero, zero_add]

private theorem sumEkU_eq (WP LP : Array GatherFactor) (es : Array (ℕ × ℕ)) :
    sumEkU WP LP es 0 0 0 0 0 0 0 =
      sumArrU es fun ek => multiplyGatherFactors (WP.getD ek.1 gf0) (LP.getD ek.2 gf0) := by
  rw [sumEkU_go WP LP es _ 0 _ _ _ _ _ _ rfl, sumArrU_eq, List.drop_zero,
    show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]

private theorem sumEkU_singleton (WP LP : Array GatherFactor) (es : Array (ℕ × ℕ)) (h1 : es.size = 1) :
    (let ek := es[0]'(by omega)
     if hwp : ek.1 < WP.size then
       if hlp : ek.2 < LP.size then (multiplyGatherFactors WP[ek.1] LP[ek.2]).fin else 0
     else 0) = sumEkU WP LP es 0 0 0 0 0 0 0 := by
  rw [sumEkU_eq, sumArrU_eq]
  have hlist : es.toList = [es[0]'(by omega)] := by
    apply List.ext_getElem (by simp [h1])
    intro j hj _
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp
  rw [hlist, List.map_singleton, List.sum_singleton]
  dsimp only
  by_cases hwp : es[0].1 < WP.size
  · rw [dite_eq_left hwp]
    by_cases hlp : es[0].2 < LP.size
    · rw [dite_eq_left hlp]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwp, Array.getElem?_eq_getElem hlp]
    · rw [dite_eq_right hlp]
      have hb : LP.getD es[0].2 gf0 = gf0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlp)]
      rw [hb, mulGF_zero_right, fin_zero]
  · rw [dite_eq_right hwp]
    have ha : WP.getD es[0].1 gf0 = gf0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hwp)]
    rw [ha, mulGF_zero_left, fin_zero]

private def initCsVsGo (WP LP : Array GatherFactor) (grp : Array (ℕ × Array (ℕ × ℕ)))
    (i : ℕ) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  if h : i < grp.size then
    let g := grp[i]
    let v :=
      if h1 : g.2.size = 1 then
        let ek := g.2[0]'(by omega)
        if hwp : ek.1 < WP.size then
          if hlp : ek.2 < LP.size then (multiplyGatherFactors WP[ek.1] LP[ek.2]).fin else 0
        else 0
      else sumEkU WP LP g.2 0 0 0 0 0 0 0
    initCsVsGo WP LP grp (i + 1) (cs.push g.1) (vs.push v)
  else (cs, vs)
termination_by grp.size - i

private theorem initCsVsGo_fst (WP LP : Array GatherFactor) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    ∀ (d i : ℕ) (cs : Array ℕ) (vs : Array FE2), grp.size - i = d →
      (initCsVsGo WP LP grp i cs vs).1.toList = cs.toList ++ ((grp.toList.drop i).map (·.1))
  | 0, i, cs, vs, hd => by
    rw [initCsVsGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, cs, vs, hd => by
    have hi : i < grp.size := by omega
    rw [initCsVsGo, dite_eq_left hi, initCsVsGo_fst WP LP grp d (i + 1) _ _ (by omega)]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [Array.toList_push, List.append_assoc]

private theorem initCsVsGo_snd (WP LP : Array GatherFactor) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    ∀ (d i : ℕ) (cs : Array ℕ) (vs : Array FE2), grp.size - i = d →
      (initCsVsGo WP LP grp i cs vs).2.toList =
        vs.toList ++ ((grp.toList.drop i).map fun g => sumEkU WP LP g.2 0 0 0 0 0 0 0)
  | 0, i, cs, vs, hd => by
    rw [initCsVsGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, cs, vs, hd => by
    have hi : i < grp.size := by omega
    rw [initCsVsGo, dite_eq_left hi]; dsimp only
    rw [initCsVsGo_snd WP LP grp d (i + 1) _ _ (by omega)]
    have hv : (if h1 : grp[i].2.size = 1 then
        if hwp : grp[i].2[0].1 < WP.size then
          if hlp : grp[i].2[0].2 < LP.size then (multiplyGatherFactors WP[grp[i].2[0].1] LP[grp[i].2[0].2]).fin
          else 0
        else 0
      else sumEkU WP LP grp[i].2 0 0 0 0 0 0 0) = sumEkU WP LP grp[i].2 0 0 0 0 0 0 0 := by
      split
      · rename_i h1; exact sumEkU_singleton WP LP grp[i].2 h1
      · rfl
    rw [hv]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [Array.toList_push, List.append_assoc]

private theorem initCsVsGo_eq (WP LP : Array GatherFactor) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    initCsVsGo WP LP grp 0 (Array.mkEmpty grp.size) (Array.mkEmpty grp.size) =
      (grp.map (·.1), grp.map fun g =>
        sumArrU g.2 fun ek => multiplyGatherFactors (WP.getD ek.1 gf0) (LP.getD ek.2 gf0)) := by
  ext1
  · apply Array.ext'
    rw [initCsVsGo_fst WP LP grp _ 0 _ _ rfl, List.drop_zero, Array.toList_map]
    simp [Array.mkEmpty_eq]
  · apply Array.ext'
    rw [initCsVsGo_snd WP LP grp _ 0 _ _ rfl, List.drop_zero, Array.toList_map]
    simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append]
    exact List.map_congr_left fun g _ => sumEkU_eq WP LP g.2

@[specialize] private def sumEkZeroPGo (W : Array FE2) (es : Array (ℕ × ℕ)) (i : ℕ)
    (r im : UInt64) : FE2 :=
  if h : i < es.size then
    let ek := es[i]
    if ek.2 == 0 then
      if hw : ek.1 < W.size then
        let w := W[ek.1]
        sumEkZeroPGo W es (i + 1) (r ^^^ w.re.val) (im ^^^ w.im.val)
      else sumEkZeroPGo W es (i + 1) r im
    else sumEkZeroPGo W es (i + 1) r im
  else ⟨⟨r⟩, ⟨im⟩⟩
termination_by es.size - i

private theorem sumEkZeroPGo_go (W : Array FE2) (es : Array (ℕ × ℕ)) :
    ∀ (d i : ℕ) (r im : UInt64), es.size - i = d →
      sumEkZeroPGo W es i r im =
        (⟨⟨r⟩, ⟨im⟩⟩ : FE2) + ((es.toList.drop i).map fun ek => if ek.2 = 0 then W.getD ek.1 0 else 0).sum
  | 0, i, r, im, hd => by
    rw [sumEkZeroPGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, r, im, hd => by
    have hi : i < es.size := by omega
    rw [sumEkZeroPGo, dite_eq_left hi]; dsimp only
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    by_cases hek2 : es[i].2 = 0
    · have hb : (es[i].2 == 0) = true := by simp [hek2]
      rw [ite_eq_left hb, if_pos hek2]
      by_cases hw : es[i].1 < W.size
      · rw [dite_eq_left hw, sumEkZeroPGo_go W es d (i + 1) _ _ (by omega)]
        have hget : W[es[i].1] = W.getD es[i].1 0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw]
        rw [hget]
        rw [show (⟨⟨r ^^^ (W.getD es[i].1 0).re.val⟩, ⟨im ^^^ (W.getD es[i].1 0).im.val⟩⟩ : FE2) =
          ⟨⟨r⟩, ⟨im⟩⟩ + W.getD es[i].1 0 from rfl, add_assoc]
      · rw [dite_eq_right hw, sumEkZeroPGo_go W es d (i + 1) _ _ (by omega)]
        have hget : W.getD es[i].1 0 = 0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hw)]
        rw [hget, zero_add]
    · have hb : ¬ (es[i].2 == 0) = true := by simpa [beq_iff_eq] using hek2
      rw [ite_eq_right hb, if_neg hek2, sumEkZeroPGo_go W es d (i + 1) _ _ (by omega), zero_add]

private theorem sumEkZeroPGo_eq (W : Array FE2) (es : Array (ℕ × ℕ)) :
    sumEkZeroPGo W es 0 0 0 = (es.toList.map fun ek => if ek.2 = 0 then W.getD ek.1 0 else 0).sum := by
  rw [sumEkZeroPGo_go W es _ 0 0 0 rfl, List.drop_zero]
  exact zero_add _

private theorem sumEkZeroPGo_singleton (W : Array FE2) (es : Array (ℕ × ℕ)) (h1 : es.size = 1) :
    (let ek := es[0]'(by omega)
     if ek.2 == 0 then if hw : ek.1 < W.size then W[ek.1] else 0 else 0) = sumEkZeroPGo W es 0 0 0 := by
  rw [sumEkZeroPGo_eq]
  have hlist : es.toList = [es[0]'(by omega)] := by
    apply List.ext_getElem (by simp [h1])
    intro j hj _; have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp
  rw [hlist, List.map_singleton, List.sum_singleton]; dsimp only
  by_cases hek2 : es[0].2 = 0
  · simp only [hek2, beq_self_eq_true, ↓reduceIte]
    by_cases hw : es[0].1 < W.size
    · simp [hw, Array.getD_eq_getD_getElem?]
    · simp [hw, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hw)]
  · simp [hek2]

private def initCsVsZeroPGo (W : Array FE2) (grp : Array (ℕ × Array (ℕ × ℕ)))
    (i : ℕ) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 :=
  if h : i < grp.size then
    let g := grp[i]
    let v :=
      if h1 : g.2.size = 1 then
        let ek := g.2[0]'(by omega)
        if ek.2 == 0 then if hw : ek.1 < W.size then W[ek.1] else 0 else 0
      else sumEkZeroPGo W g.2 0 0 0
    initCsVsZeroPGo W grp (i + 1) (cs.push g.1) (vs.push v)
  else (cs, vs)
termination_by grp.size - i

private theorem initCsVsZeroPGo_fst (W : Array FE2) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    ∀ (d i : ℕ) (cs : Array ℕ) (vs : Array FE2), grp.size - i = d →
      (initCsVsZeroPGo W grp i cs vs).1.toList = cs.toList ++ ((grp.toList.drop i).map (·.1))
  | 0, i, cs, vs, hd => by
    rw [initCsVsZeroPGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, cs, vs, hd => by
    have hi : i < grp.size := by omega
    rw [initCsVsZeroPGo, dite_eq_left hi, initCsVsZeroPGo_fst W grp d (i + 1) _ _ (by omega)]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [Array.toList_push, List.append_assoc]

private theorem initCsVsZeroPGo_snd (W : Array FE2) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    ∀ (d i : ℕ) (cs : Array ℕ) (vs : Array FE2), grp.size - i = d →
      (initCsVsZeroPGo W grp i cs vs).2.toList =
        vs.toList ++ ((grp.toList.drop i).map fun g => sumEkZeroPGo W g.2 0 0 0)
  | 0, i, cs, vs, hd => by
    rw [initCsVsZeroPGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, cs, vs, hd => by
    have hi : i < grp.size := by omega
    rw [initCsVsZeroPGo, dite_eq_left hi]; dsimp only
    rw [initCsVsZeroPGo_snd W grp d (i + 1) _ _ (by omega)]
    have hv : (if h1 : grp[i].2.size = 1 then
        let ek := grp[i].2[0]'(by omega)
        if ek.2 == 0 then if hw : ek.1 < W.size then W[ek.1] else 0 else 0
      else sumEkZeroPGo W grp[i].2 0 0 0) = sumEkZeroPGo W grp[i].2 0 0 0 := by
      split
      · rename_i h1; exact sumEkZeroPGo_singleton W grp[i].2 h1
      · rfl
    rw [hv]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [Array.toList_push, List.append_assoc]

private theorem initCsVsZeroPGo_eq (W : Array FE2) (grp : Array (ℕ × Array (ℕ × ℕ))) :
    initCsVsZeroPGo W grp 0 (Array.mkEmpty grp.size) (Array.mkEmpty grp.size) =
      (grp.map (·.1), grp.map fun g =>
        (g.2.toList.map fun ek => if ek.2 = 0 then W.getD ek.1 0 else 0).sum) := by
  ext1
  · apply Array.ext'
    rw [initCsVsZeroPGo_fst W grp _ 0 _ _ rfl, List.drop_zero, Array.toList_map]
    simp [Array.mkEmpty_eq]
  · apply Array.ext'
    rw [initCsVsZeroPGo_snd W grp _ 0 _ _ rfl, List.drop_zero, Array.toList_map]
    simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append]
    exact List.map_congr_left fun g _ => sumEkZeroPGo_eq W g.2

private theorem prepareGather_getD_default (A : Array FE2) (j : ℕ) :
    (prepareGather A.size fun i => A.getD i 0).getD j gf0 = prepareGatherFactor (A.getD j 0) := by
  rw [prepareGather_eq_ofFn]
  by_cases hj : j < A.size
  · have hsz : j < (Array.ofFn (n := A.size) fun i => prepareGatherFactor (A.getD i.1 0)).size := by simpa using hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn]
  · have hsz : ¬ j < (Array.ofFn (n := A.size) fun i => prepareGatherFactor (A.getD i.1 0)).size := by simpa using hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hsz), Option.getD_none,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    rfl

private theorem prepareGather_getD_fn (n : ℕ) (f : ℕ → FE2) (j : ℕ) :
    (prepareGather n f).getD j gf0 = if j < n then prepareGatherFactor (f j) else gf0 := by
  rw [prepareGather_eq_ofFn]
  by_cases hj : j < n
  · have hsz : j < (Array.ofFn (n := n) fun i => prepareGatherFactor (f i.1)).size := by simpa using hj
    rw [if_pos hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn]
  · have hsz : ¬ j < (Array.ofFn (n := n) fun i => prepareGatherFactor (f i.1)).size := by simpa using hj
    rw [if_neg hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hsz), Option.getD_none]

@[inline] private def sufTsBit (p : List FE2) (t hi : Array FE2 × ℕ) (K sh mask v : ℕ) : FE2 :=
  if K ≤ 11 then
    mulE (klG t (v &&& mask) fun _ => eqAtF (sfSeg p K) (v &&& mask))
      (klG hi (v >>> sh) fun _ => eqAtF (p.drop 11) (v >>> sh))
  else klG t v fun _ => eqAtF (sfSeg p K) v

private theorem sufTsBit_eq (p : List FE2) (sm : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K : ℕ) :
    sufTsBit p (sm.getD K (#[], 0)) hi K (11 - K) ((1 <<< (11 - K)) - 1) =
      sufTs p sm hi K (2 ^ (11 - K)) := by
  funext v
  unfold sufTsBit sufTs
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

private theorem constHi_idx_arith (sh hb xr r sLoSz : ℕ)
    (hr : r < 2 ^ hb)
    (hxo : (((1 <<< hb) * xr) &&& ((1 <<< sh) - 1)) + (1 <<< hb) ≤ min (1 <<< sh) sLoSz) :
    let xo := (1 <<< hb) * xr
    let mask := (1 <<< sh) - 1
    (r + xo) &&& mask < sLoSz ∧ (r + xo) >>> sh = xo >>> sh := by
  dsimp only
  have hsh : 1 <<< sh = 2 ^ sh := by rw [Nat.shiftLeft_eq, one_mul]
  have hhb : 1 <<< hb = 2 ^ hb := by rw [Nat.shiftLeft_eq, one_mul]
  have hMpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  rw [hsh, hhb] at hxo ⊢
  rw [Nat.and_two_pow_sub_one_eq_mod] at hxo
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hmin1 : (2 ^ hb * xr) % 2 ^ sh + 2 ^ hb ≤ 2 ^ sh := le_trans hxo (Nat.min_le_left _ _)
  have hmin2 : (2 ^ hb * xr) % 2 ^ sh + 2 ^ hb ≤ sLoSz := le_trans hxo (Nat.min_le_right _ _)
  have hltM : (2 ^ hb * xr) % 2 ^ sh + r < 2 ^ sh := by omega
  have hsplit : r + 2 ^ hb * xr = 2 ^ sh * ((2 ^ hb * xr) / 2 ^ sh) + ((2 ^ hb * xr) % 2 ^ sh + r) := by
    have := Nat.div_add_mod (2 ^ hb * xr) (2 ^ sh)
    omega
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hltM, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hltM, add_zero]
  exact ⟨by omega, rfl⟩

@[specialize] private def prepareWConstHiGo (fa fx : ℕ → FE2) (at4 : Array FE2)
    (sLoP : Array GatherFactor) (c0 c1 c2 c3 : GatherFactor) (cHi : FE2)
    (mask sLoSz xo : ℕ) (hLoP : sLoSz ≤ sLoP.size)
    (tpl : Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array GatherFactor) : Array GatherFactor :=
  if h : i < tpl.size then
    let t := tpl[i]
    let o := t.2.1
    let idx := t.2.2 + xo
    let iLo := idx &&& mask
    let v :=
      if h1 : iLo < sLoSz then
        let cG :=
          if o == 0 then c0
          else if o == 1 then c1
          else if o == 2 then c2
          else if o == 3 then c3
          else prepareGatherFactor (mulE (fa o) cHi)
        (multiplyGatherFactors cG (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))).fin
      else
        let faV := if ho : o < at4.size then at4[o] else fa o
        mulE faV (fx idx)
    let w := mul1 t.1 v
    prepareWConstHiGo fa fx at4 sLoP c0 c1 c2 c3 cHi mask sLoSz xo hLoP tpl (i + 1)
      (acc.push (prepareGatherFactor w))
  else acc
termination_by tpl.size - i

private theorem prepareWConstHiGo_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2)
    (t MHp : Array FE2 × ℕ) (tP : Array GatherFactor)
    (K sh mask sLoSz sHiSz hb xo : ℕ) (hK : K ≤ 11) (hsh : sh = 11 - K) (hmask : mask = (1 <<< sh) - 1)
    (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (hLoP : sLoSz ≤ tP.size)
    (htP : ∀ j (hj : j < sLoSz), tP[j]'(Nat.lt_of_lt_of_le hj hLoP) =
      prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hiHi : xo >>> sh < sHiSz)
    (hxo : (xo &&& mask) + (1 <<< hb) ≤ min (1 <<< sh) sLoSz)
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (h4 : 4 ≤ at4.size)
    (tpl : Array (FE2 × ℕ × ℕ))
    (htpl : ∀ tp ∈ tpl.toList, tp.2.2 < 2 ^ hb)
    (hxo_eq : ∃ xr, xo = (1 <<< hb) * xr) :
    let cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hiHi hHi)
    let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
    let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
    let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
    let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array GatherFactor), tpl.size - i = d → i ≤ tpl.size →
      (prepareWConstHiGo fa fx at4 tP c0 c1 c2 c3 cHi mask sLoSz xo hLoP tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          prepareGatherFactor (mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo)))))
  | 0, i, acc, hd, hi => by
    dsimp only
    rw [prepareWConstHiGo, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    dsimp only
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareWConstHiGo, dite_eq_left hlt]; dsimp only
    rw [prepareWConstHiGo_eq fa at4 m t MHp tP K sh mask sLoSz sHiSz hb xo hK hsh hmask hLo hHi hLoN hHiN
        hLoP htP hiHi hxo hat4 h4 tpl htpl hxo_eq d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    set tp := tpl.getD i default
    have hmem : tp ∈ tpl.toList := by
      rw [← hget, ← Array.getElem_toList]
      exact List.getElem_mem (by simpa using hlt)
    have htp_hb : tp.2.2 < 2 ^ hb := htpl tp hmem
    obtain ⟨xr, hxr⟩ := hxo_eq
    have harith := constHi_idx_arith sh hb xr tp.2.2 sLoSz htp_hb
      (by rw [← hxr, ← hmask]; exact hxo)
    rw [← hxr, ← hmask] at harith
    obtain ⟨hiLo, hiHi_eq⟩ := harith
    rw [dite_eq_left hiLo]
    have hfa_at : ∀ o (ho : o < 4), at4[o]'(Nat.lt_of_lt_of_le ho h4) = fa o := fun o ho => by
      rw [← hat4 o (Nat.lt_of_lt_of_le ho h4), Array.getD_eq_getD_getElem? (xs := at4),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le ho h4), Option.getD_some]
    set cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hiHi hHi)
    have hcG : (if tp.2.1 == 0 then prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
        else if tp.2.1 == 1 then prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
        else if tp.2.1 == 2 then prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
        else if tp.2.1 == 3 then prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
        else prepareGatherFactor (mulE (fa tp.2.1) cHi)) =
        prepareGatherFactor (mulE (fa tp.2.1) cHi) := by
      by_cases h0 : tp.2.1 = 0
      · simp [h0, hfa_at 0 (by omega)]
      · by_cases h1 : tp.2.1 = 1
        · simp [h0, h1, hfa_at 1 (by omega)]
        · by_cases h2 : tp.2.1 = 2
          · simp [h0, h1, h2, hfa_at 2 (by omega)]
          · by_cases h3 : tp.2.1 = 3
            · simp [h0, h1, h2, h3, hfa_at 3 (by omega)]
            · simp [h0, h1, h2, h3]
    rw [hcG, htP _ hiLo, multiplyGatherFactors_eq, fin_m2U_eq]
    have hfx : sufTsBit m t MHp K sh mask (tp.2.2 + xo) =
        mulE (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo)) cHi := by
      unfold sufTsBit klG
      simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le hiLo hLoN, hiHi_eq, Nat.lt_of_lt_of_le hiHi hHiN]
      rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiLo hLo),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiHi hHi), Option.getD_some, Option.getD_some]
    rw [hfx, mulE_eq, mulE_eq, mulE_eq]
    have hmul : (fa tp.2.1 * cHi) * t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) =
        fa tp.2.1 * (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) * cHi) := by
      ring
    rw [hmul]

/-- `prepareW` fast path when `K ≤ 11`, `2^hb ≤ 2^sh ≤ sLoSz`, and `(xo >>> sh) + 1 < sHiSz`: every template
lands in `h0 := xo >>> sh` or `h0 + 1`, using precomputed `c00..c03` / `c10..c13` (1 `multiplyGatherFactors` per item). -/
private theorem twoHi_idx_arith (sh hb xr sLoSz r : ℕ)
    (hr : r < 2 ^ hb) (hle : 1 <<< hb ≤ 1 <<< sh) (hsLo : 1 <<< sh ≤ sLoSz) :
    let xo := (1 <<< hb) * xr
    let mask := (1 <<< sh) - 1
    (r + xo) &&& mask < sLoSz ∧ ((r + xo) >>> sh = xo >>> sh ∨ (r + xo) >>> sh = (xo >>> sh) + 1) := by
  dsimp only
  have hsh : 1 <<< sh = 2 ^ sh := by rw [Nat.shiftLeft_eq, one_mul]
  have hhb : 1 <<< hb = 2 ^ hb := by rw [Nat.shiftLeft_eq, one_mul]
  have hMpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  rw [hsh] at hle hsLo ⊢
  rw [hhb] at hle ⊢
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hsplit : r + 2 ^ hb * xr = 2 ^ sh * ((2 ^ hb * xr) / 2 ^ sh) + ((2 ^ hb * xr) % 2 ^ sh + r) := by
    have := Nat.div_add_mod (2 ^ hb * xr) (2 ^ sh)
    omega
  constructor
  · have hmod := Nat.mod_lt (r + 2 ^ hb * xr) hMpos
    omega
  · by_cases hlt : (2 ^ hb * xr) % 2 ^ sh + r < 2 ^ sh
    · left
      rw [hsplit, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hlt, add_zero]
    · right
      have hsub : (2 ^ hb * xr) % 2 ^ sh + r = 2 ^ sh + ((2 ^ hb * xr) % 2 ^ sh + r - 2 ^ sh) := by omega
      have hrem : (2 ^ hb * xr) % 2 ^ sh + r - 2 ^ sh < 2 ^ sh := by
        have := Nat.mod_lt (2 ^ hb * xr) hMpos
        omega
      have hsplit2 : r + 2 ^ hb * xr =
          2 ^ sh * ((2 ^ hb * xr) / 2 ^ sh + 1) + ((2 ^ hb * xr) % 2 ^ sh + r - 2 ^ sh) := by
        rw [hsplit, hsub, Nat.mul_add, Nat.mul_one]; omega
      rw [hsplit2, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hrem, add_zero]

@[specialize] private def prepareW2HiGo (fa fx : ℕ → FE2) (at4 : Array FE2)
    (sLoP : Array GatherFactor)
    (c00 c01 c02 c03 c10 c11 c12 c13 : GatherFactor) (cHi0 cHi1 : FE2)
    (h0 sh mask sLoSz xo : ℕ) (hLoP : sLoSz ≤ sLoP.size)
    (tpl : Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array GatherFactor) : Array GatherFactor :=
  if h : i < tpl.size then
    let t := tpl[i]
    let o := t.2.1
    let idx := t.2.2 + xo
    let iLo := idx &&& mask
    let iHi := idx >>> sh
    let v :=
      if h1 : iLo < sLoSz then
        let cG :=
          if iHi == h0 then
            if o == 0 then c00
            else if o == 1 then c01
            else if o == 2 then c02
            else if o == 3 then c03
            else prepareGatherFactor (mulE (fa o) cHi0)
          else
            if o == 0 then c10
            else if o == 1 then c11
            else if o == 2 then c12
            else if o == 3 then c13
            else prepareGatherFactor (mulE (fa o) cHi1)
        (multiplyGatherFactors cG (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))).fin
      else
        let faV := if ho : o < at4.size then at4[o] else fa o
        mulE faV (fx idx)
    let w := mul1 t.1 v
    prepareW2HiGo fa fx at4 sLoP c00 c01 c02 c03 c10 c11 c12 c13 cHi0 cHi1 h0 sh mask sLoSz xo hLoP
      tpl (i + 1) (acc.push (prepareGatherFactor w))
  else acc
termination_by tpl.size - i

private theorem prepareW2HiGo_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2)
    (t MHp : Array FE2 × ℕ) (tP : Array GatherFactor)
    (K sh mask sLoSz sHiSz hb xo : ℕ) (hK : K ≤ 11) (hsh : sh = 11 - K) (hmask : mask = (1 <<< sh) - 1)
    (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (hLoP : sLoSz ≤ tP.size)
    (htP : ∀ j (hj : j < sLoSz), tP[j]'(Nat.lt_of_lt_of_le hj hLoP) =
      prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hiHi : (xo >>> sh) + 1 < sHiSz)
    (hle : 1 <<< hb ≤ 1 <<< sh) (hsLo : 1 <<< sh ≤ sLoSz)
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (h4 : 4 ≤ at4.size)
    (tpl : Array (FE2 × ℕ × ℕ))
    (htpl : ∀ tp ∈ tpl.toList, tp.2.2 < 2 ^ hb)
    (hxo_eq : ∃ xr, xo = (1 <<< hb) * xr) :
    let h0 := xo >>> sh
    let cHi0 := MHp.1[h0]'(Nat.lt_of_lt_of_le (by omega) hHi)
    let cHi1 := MHp.1[h0 + 1]'(Nat.lt_of_lt_of_le hiHi hHi)
    let c00 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi0)
    let c01 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi0)
    let c02 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi0)
    let c03 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi0)
    let c10 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi1)
    let c11 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi1)
    let c12 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi1)
    let c13 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi1)
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array GatherFactor), tpl.size - i = d → i ≤ tpl.size →
      (prepareW2HiGo fa fx at4 tP c00 c01 c02 c03 c10 c11 c12 c13 cHi0 cHi1 h0 sh mask sLoSz xo hLoP
          tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          prepareGatherFactor (mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo)))))
  | 0, i, acc, hd, hi => by
    dsimp only
    rw [prepareW2HiGo, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    dsimp only
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareW2HiGo, dite_eq_left hlt]; dsimp only
    rw [prepareW2HiGo_eq fa at4 m t MHp tP K sh mask sLoSz sHiSz hb xo hK hsh hmask hLo hHi hLoN hHiN
        hLoP htP hiHi hle hsLo hat4 h4 tpl htpl hxo_eq d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    set tp := tpl.getD i default
    have hmem : tp ∈ tpl.toList := by
      rw [← hget, ← Array.getElem_toList]
      exact List.getElem_mem (by simpa using hlt)
    have htp_hb : tp.2.2 < 2 ^ hb := htpl tp hmem
    obtain ⟨xr, hxr⟩ := hxo_eq
    have harith := twoHi_idx_arith sh hb xr sLoSz tp.2.2 htp_hb hle hsLo
    rw [← hxr, ← hmask] at harith
    obtain ⟨hiLo, hhiCases⟩ := harith
    rw [dite_eq_left hiLo]
    have hfa_at : ∀ o (ho : o < 4), at4[o]'(Nat.lt_of_lt_of_le ho h4) = fa o := fun o ho => by
      rw [← hat4 o (Nat.lt_of_lt_of_le ho h4), Array.getD_eq_getD_getElem? (xs := at4),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le ho h4), Option.getD_some]
    set h0 := xo >>> sh
    set cHi0 := MHp.1[h0]'(Nat.lt_of_lt_of_le (by omega) hHi)
    set cHi1 := MHp.1[h0 + 1]'(Nat.lt_of_lt_of_le hiHi hHi)
    have hpick : ∀ (cHi : FE2) (o : ℕ),
        (if o == 0 then prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
         else if o == 1 then prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
         else if o == 2 then prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
         else if o == 3 then prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
         else prepareGatherFactor (mulE (fa o) cHi)) = prepareGatherFactor (mulE (fa o) cHi) := by
      intro cHi o
      by_cases o0 : o = 0
      · simp [o0, hfa_at 0 (by omega)]
      · by_cases o1 : o = 1
        · simp [o0, o1, hfa_at 1 (by omega)]
        · by_cases o2 : o = 2
          · simp [o0, o1, o2, hfa_at 2 (by omega)]
          · by_cases o3 : o = 3
            · simp [o0, o1, o2, o3, hfa_at 3 (by omega)]
            · simp [o0, o1, o2, o3]
    rcases hhiCases with hEq0 | hEq1
    · have hbeq : ((tp.2.2 + xo) >>> sh == h0) = true := by simp [hEq0, h0]
      rw [ite_eq_left hbeq, hpick cHi0 tp.2.1, htP _ hiLo, multiplyGatherFactors_eq, fin_m2U_eq]
      have hfx : sufTsBit m t MHp K sh mask (tp.2.2 + xo) =
          mulE (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo)) cHi0 := by
        unfold sufTsBit klG
        have hh0_hi : h0 < MHp.2 := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hiHi) hHiN
        have hh0_sz : h0 < MHp.1.size := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hiHi) hHi
        simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le hiLo hLoN, hEq0, hh0_hi]
        rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
          Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiLo hLo),
          Array.getElem?_eq_getElem hh0_sz, Option.getD_some, Option.getD_some]
      rw [hfx, mulE_eq, mulE_eq, mulE_eq]
      have hmul : (fa tp.2.1 * cHi0) * t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) =
          fa tp.2.1 * (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) * cHi0) := by ring
      rw [hmul]
    · have hne : (tp.2.2 + xo) >>> sh ≠ h0 := by omega
      have hbeq : ¬ ((tp.2.2 + xo) >>> sh == h0) = true := by simpa [beq_iff_eq] using hne
      rw [ite_eq_right hbeq, hpick cHi1 tp.2.1, htP _ hiLo, multiplyGatherFactors_eq, fin_m2U_eq]
      have hfx : sufTsBit m t MHp K sh mask (tp.2.2 + xo) =
          mulE (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo)) cHi1 := by
        unfold sufTsBit klG
        simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le hiLo hLoN, hEq1, Nat.lt_of_lt_of_le hiHi hHiN]
        rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
          Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiLo hLo),
          Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiHi hHi), Option.getD_some, Option.getD_some]
      rw [hfx, mulE_eq, mulE_eq, mulE_eq]
      have hmul : (fa tp.2.1 * cHi1) * t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) =
          fa tp.2.1 * (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) * cHi1) := by ring
      rw [hmul]

@[specialize] private def prepareWGo (fa fx : ℕ → FE2) (at4 sLo : Array FE2) (sLoP : Array GatherFactor)
    (sHi : Array FE2) (sHiP : Array GatherFactor)
    (le11 : Bool) (sh mask sLoSz sHiSz : ℕ) (hLo : sLoSz ≤ sLo.size) (hHi : sHiSz ≤ sHi.size)
    (xo : ℕ) (tpl : Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array GatherFactor) : Array GatherFactor :=
  if h : i < tpl.size then
    let t := tpl[i]
    let idx := t.2.2 + xo
    let faV := if ho : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1
    let fxV :=
      if le11 then
        let iLo := idx &&& mask
        let iHi := idx >>> sh
        if h1 : iLo < sLoSz then
          if h2 : iHi < sHiSz then
            if h1p : iLo < sLoP.size then
              if h2p : iHi < sHiP.size then
                (multiplyGatherFactors sLoP[iLo] sHiP[iHi]).fin
              else mulE (sLo[iLo]'(Nat.lt_of_lt_of_le h1 hLo)) (sHi[iHi]'(Nat.lt_of_lt_of_le h2 hHi))
            else mulE (sLo[iLo]'(Nat.lt_of_lt_of_le h1 hLo)) (sHi[iHi]'(Nat.lt_of_lt_of_le h2 hHi))
          else fx idx
        else fx idx
      else
        if h1 : idx < sLoSz then sLo[idx]'(Nat.lt_of_lt_of_le h1 hLo) else fx idx
    let v := mul1 t.1 (mulE faV fxV)
    prepareWGo fa fx at4 sLo sLoP sHi sHiP le11 sh mask sLoSz sHiSz hLo hHi xo tpl (i + 1)
      (acc.push (prepareGatherFactor v))
  else acc
termination_by tpl.size - i

private theorem prepareWGo_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2) (t MHp : Array FE2 × ℕ)
    (tP MHP : Array GatherFactor)
    (K sLoSz sHiSz : ℕ) (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (htP : ∀ j (hj : j < sLoSz) (hjp : j < tP.size),
      tP[j] = prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hMHP : ∀ j (hj : j < sHiSz) (hjp : j < MHP.size),
      MHP[j] = prepareGatherFactor (MHp.1[j]'(Nat.lt_of_lt_of_le hj hHi)))
    (xo : ℕ)
    (tpl : Array (FE2 × ℕ × ℕ))
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o) :
    let sh := 11 - K
    let mask := (1 <<< sh) - 1
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array GatherFactor), tpl.size - i = d → i ≤ tpl.size →
      (prepareWGo fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) sh mask sLoSz sHiSz hLo hHi xo tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          prepareGatherFactor (mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo)))))
  | 0, i, acc, hd, hi => by
    rw [prepareWGo, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareWGo, dite_eq_left hlt]; dsimp only
    rw [prepareWGo_eq fa at4 m t MHp tP MHP K sLoSz sHiSz hLo hHi hLoN hHiN htP hMHP xo tpl hat4
        d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    have hfaV : (if ho : (tpl.getD i default).2.1 < at4.size then at4[(tpl.getD i default).2.1]
        else fa (tpl.getD i default).2.1) = fa (tpl.getD i default).2.1 := by
      by_cases ho : (tpl.getD i default).2.1 < at4.size
      · rw [dite_eq_left ho, ← hat4 _ ho, Array.getD_eq_getD_getElem? (xs := at4),
          Array.getElem?_eq_getElem ho, Option.getD_some]
      · rw [dite_eq_right ho]
    have hfxV : (let idx := (tpl.getD i default).2.2 + xo
        let sh := 11 - K
        let mask := (1 <<< sh) - 1
        let fx := sufTsBit m t MHp K sh mask
        if decide (K ≤ 11) then
          if h1 : idx &&& mask < sLoSz then
            if h2 : idx >>> sh < sHiSz then
              if h1p : idx &&& mask < tP.size then
                if h2p : idx >>> sh < MHP.size then
                  (multiplyGatherFactors tP[idx &&& mask] MHP[idx >>> sh]).fin
                else mulE (t.1[idx &&& mask]'(Nat.lt_of_lt_of_le h1 hLo)) (MHp.1[idx >>> sh]'(Nat.lt_of_lt_of_le h2 hHi))
              else mulE (t.1[idx &&& mask]'(Nat.lt_of_lt_of_le h1 hLo)) (MHp.1[idx >>> sh]'(Nat.lt_of_lt_of_le h2 hHi))
            else fx idx
          else fx idx
        else
          if h1 : idx < sLoSz then t.1[idx]'(Nat.lt_of_lt_of_le h1 hLo) else fx idx) =
        sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1) ((tpl.getD i default).2.2 + xo) := by
      dsimp only
      by_cases hK : K ≤ 11
      · simp only [decide_eq_true hK, ↓reduceIte]
        by_cases h1 : ((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1) < sLoSz
        · rw [dite_eq_left h1]
          by_cases h2 : ((tpl.getD i default).2.2 + xo) >>> (11 - K) < sHiSz
          · rw [dite_eq_left h2]
            have hmul_raw : mulE (t.1[((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1)]'(Nat.lt_of_lt_of_le h1 hLo))
                (MHp.1[((tpl.getD i default).2.2 + xo) >>> (11 - K)]'(Nat.lt_of_lt_of_le h2 hHi)) =
                sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1) ((tpl.getD i default).2.2 + xo) := by
              unfold sufTsBit klG
              simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le h1 hLoN, Nat.lt_of_lt_of_le h2 hHiN]
              rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
                Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hLo),
                Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h2 hHi), Option.getD_some, Option.getD_some]
            by_cases h1p : ((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1) < tP.size
            · rw [dite_eq_left h1p]
              by_cases h2p : ((tpl.getD i default).2.2 + xo) >>> (11 - K) < MHP.size
              · rw [dite_eq_left h2p, htP _ h1 h1p, hMHP _ h2 h2p, multiplyGatherFactors_eq, fin_m2U_eq,
                  ← mulE_eq, hmul_raw]
              · rw [dite_eq_right h2p, hmul_raw]
            · rw [dite_eq_right h1p, hmul_raw]
          · rw [dite_eq_right h2]
        · rw [dite_eq_right h1]
      · simp only [hK, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (tpl.getD i default).2.2 + xo < sLoSz
        · rw [dite_eq_left h1]
          unfold sufTsBit klG
          simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le h1 hLoN]
          rw [Array.getD_eq_getD_getElem? (xs := t.1),
            Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hLo), Option.getD_some]
        · rw [dite_eq_right h1]
    exact congrArg (acc.toList ++ · :: _)
      (congrArg prepareGatherFactor (congrArg (mul1 (tpl.getD i default).1) (congrArg₂ mulE hfaV hfxV)))

@[inline] def mul1X (a b : @& FE2) : FE2 :=
  if isOne a then b
  else if a.re.val == 0 && a.im.val == 1 then KT.mX b
  else if isOne b then a
  else mulE a b

private theorem mul1X_eq (a b : FE2) : mul1X a b = mul1 a b := by
  unfold mul1X mul1
  split
  · rfl
  · split
    · rename_i hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      have ha : a = ⟨0, 1⟩ := by
        apply fe2_ext_val <;> [exact hx.1; exact hx.2]
      rw [KT.mX_eq, ha]
      by_cases hb : isOne b = true
      · rw [ite_eq_left hb, isOne_eq b hb, mul_one]
      · rw [ite_eq_right hb, mulE_eq]
    · rfl

@[inline] private def mul1XU (a : @& FE2) (br bi : UInt64) : FE2 :=
  if isOne a then ⟨⟨br⟩, ⟨bi⟩⟩
  else if a.re.val == 0 && a.im.val == 1 then ⟨⟨bi⟩, ⟨br ^^^ KT.mulXw bi⟩⟩
  else if br == 1 && bi == 0 then a
  else
    let ar := a.re.val; let ai := a.im.val
    let rar := rev64 ar; let rai := rev64 ai; let rbr := rev64 br; let rbi := rev64 bi
    let l0 := bmul64 ar br
    let l1 := bmul64 ai bi
    let lm := bmul64 (ar ^^^ ai) (br ^^^ bi)
    let h0 := bmul64 rar rbr
    let h1 := bmul64 rai rbi
    let hm := bmul64 (rar ^^^ rai) (rbr ^^^ rbi)
    let rl := l0 ^^^ l1
    let rh := rev64 (h0 ^^^ h1) >>> 1
    let p1h := rev64 h1 >>> 1
    let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
    ⟨⟨FK.reduce rl rh⟩,
      ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

private theorem mul1XU_eq (a : FE2) (br bi : UInt64) :
    mul1XU a br bi = mul1 a ⟨⟨br⟩, ⟨bi⟩⟩ := by
  unfold mul1XU mul1
  split
  · rfl
  · split
    · rename_i hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      have ha : a = ⟨0, 1⟩ := by
        apply fe2_ext_val <;> [exact hx.1; exact hx.2]
      have hmx : (⟨⟨bi⟩, ⟨br ^^^ KT.mulXw bi⟩⟩ : FE2) = ⟨0, 1⟩ * ⟨⟨br⟩, ⟨bi⟩⟩ := by
        change KT.mX ⟨⟨br⟩, ⟨bi⟩⟩ = _
        rw [KT.mX_eq]
      rw [hmx, ha]
      by_cases hb : isOne (⟨⟨br⟩, ⟨bi⟩⟩ : FE2) = true
      · rw [ite_eq_left hb, isOne_eq _ hb, mul_one]
      · rw [ite_eq_right hb, mulE_eq]
    · have his : (br == 1 && bi == 0) = isOne (⟨⟨br⟩, ⟨bi⟩⟩ : FE2) := rfl
      rw [his]
      split
      · rfl
      · unfold mulE m2B
        simp only [shl1_or_shr63]

@[inline] private def mul1XGF (t1 : @& FE2) (g1 g2 : @& GatherFactor) : FE2 :=
  let l0 := bmul64 g1.re g2.re
  let l1 := bmul64 g1.im g2.im
  let lm := bmul64 g1.mix g2.mix
  let h0 := bmul64 g1.reversedRe g2.reversedRe
  let h1 := bmul64 g1.reversedIm g2.reversedIm
  let hm := bmul64 g1.reversedMix g2.reversedMix
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  mul1XU t1 (FK.reduce rl rh)
    (FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63))))

private theorem mul1XGF_eq (t1 : FE2) (g1 g2 : GatherFactor) :
    mul1XGF t1 g1 g2 = mul1 t1 (multiplyGatherFactors g1 g2).fin := by
  unfold mul1XGF
  rw [mul1XU_eq]
  congr 1
  unfold U6.fin U6.finRe U6.finIm multiplyGatherFactors
  simp only [shl1_or_shr63]

private def prepareWConstHiFE2Go (fa fx : ℕ → FE2) (at4 : @& Array FE2)
    (sLoP : @& Array GatherFactor) (c0 c1 c2 c3 : @& GatherFactor) (cHi : @& FE2)
    (mask sLoSz xo : ℕ) (hLoP : sLoSz ≤ sLoP.size)
    (tpl : @& Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array FE2) : Array FE2 :=
  if h : i < tpl.size then
    let t := tpl[i]
    let o := t.2.1
    let idx := t.2.2 + xo
    let iLo := idx &&& mask
    let res :=
      if h1 : iLo < sLoSz then
        let cG :=
          if o == 0 then c0
          else if o == 1 then c1
          else if o == 2 then c2
          else if o == 3 then c3
          else prepareGatherFactor (mulE (fa o) cHi)
        mul1XGF t.1 cG (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
      else
        let faV := if ho : o < at4.size then at4[o] else fa o
        mul1X t.1 (mulE faV (fx idx))
    prepareWConstHiFE2Go fa fx at4 sLoP c0 c1 c2 c3 cHi mask sLoSz xo hLoP tpl (i + 1)
      (acc.push res)
  else acc
termination_by tpl.size - i

private def prepareWConstHiFE2UGo (fa fx : ℕ → FE2) (at4 : @& Array FE2)
    (sLoP : @& Array GatherFactor) (c0 c1 c2 c3 : @& GatherFactor) (cHi : @& FE2)
    (mask sLoSz xo : ℕ) (maskU sLoSzU xoU : USize)
    (hmask : mask < 268435456) (hsLo : sLoSz < 268435456) (hxo : xo < 268435456)
    (hmU : maskU = USize.ofNat mask) (hsU : sLoSzU = USize.ofNat sLoSz) (hxU : xoU = USize.ofNat xo)
    (hLoP : sLoSz ≤ sLoP.size) (hLoPSz : sLoP.size < 1073741824)
    (tpl : @& Array (FE2 × ℕ × ℕ)) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ tpl.size)
    (hT : tpl.size < 1073741824) (acc : Array FE2) : Array FE2 :=
  if h0r : rem == 0 then acc
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let t := tpl.uget i (by omega)
    let o := t.2.1
    let t22 := t.2.2
    let res :=
      if ht22 : t22 < 268435456 then
        let idxU := USize.ofNat t22 + xoU
        let iLoU := idxU &&& maskU
        if h1U : iLoU < sLoSzU then
          have hiLo : iLoU.toNat < sLoP.size := by
            have h1 : iLoU.toNat < sLoSzU.toNat := USize.lt_iff_toNat_lt.mp h1U
            rw [hsU, usize_toNat_ofNat_lt sLoSz (by omega)] at h1
            exact Nat.lt_of_lt_of_le h1 hLoP
          let cG :=
            if o == 0 then c0
            else if o == 1 then c1
            else if o == 2 then c2
            else if o == 3 then c3
            else prepareGatherFactor (mulE (fa o) cHi)
          mul1XGF t.1 cG (sLoP.uget iLoU hiLo)
        else
          let idx := t22 + xo
          let faV := if ho : o < at4.size then at4[o] else fa o
          mul1X t.1 (mulE faV (fx idx))
      else
        let idx := t22 + xo
        let iLo := idx &&& mask
        if h1 : iLo < sLoSz then
          let cG :=
            if o == 0 then c0
            else if o == 1 then c1
            else if o == 2 then c2
            else if o == 3 then c3
            else prepareGatherFactor (mulE (fa o) cHi)
          mul1XGF t.1 cG (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
        else
          let faV := if ho : o < at4.size then at4[o] else fa o
          mul1X t.1 (mulE faV (fx idx))
    prepareWConstHiFE2UGo fa fx at4 sLoP c0 c1 c2 c3 cHi mask sLoSz xo maskU sLoSzU xoU
      hmask hsLo hxo hmU hsU hxU hLoP hLoPSz tpl (i + 1) (rem - 1) (by omega) hT (acc.push res)
termination_by rem.toNat

private theorem prepareWConstHiFE2Go_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2)
    (t MHp : Array FE2 × ℕ) (tP : Array GatherFactor)
    (K sh mask sLoSz sHiSz hb xo : ℕ) (hK : K ≤ 11) (hsh : sh = 11 - K) (hmask : mask = (1 <<< sh) - 1)
    (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (hLoP : sLoSz ≤ tP.size)
    (htP : ∀ j (hj : j < sLoSz), tP[j]'(Nat.lt_of_lt_of_le hj hLoP) =
      prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hiHi : xo >>> sh < sHiSz)
    (hxo : (xo &&& mask) + (1 <<< hb) ≤ min (1 <<< sh) sLoSz)
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (h4 : 4 ≤ at4.size)
    (tpl : Array (FE2 × ℕ × ℕ))
    (htpl : ∀ tp ∈ tpl.toList, tp.2.2 < 2 ^ hb)
    (hxo_eq : ∃ xr, xo = (1 <<< hb) * xr) :
    let cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hiHi hHi)
    let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
    let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
    let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
    let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array FE2), tpl.size - i = d → i ≤ tpl.size →
      (prepareWConstHiFE2Go fa fx at4 tP c0 c1 c2 c3 cHi mask sLoSz xo hLoP tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo))))
  | 0, i, acc, hd, hi => by
    dsimp only
    rw [prepareWConstHiFE2Go, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    dsimp only
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareWConstHiFE2Go, dite_eq_left hlt]; dsimp only
    rw [prepareWConstHiFE2Go_eq fa at4 m t MHp tP K sh mask sLoSz sHiSz hb xo hK hsh hmask hLo hHi hLoN hHiN
        hLoP htP hiHi hxo hat4 h4 tpl htpl hxo_eq d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    set tp := tpl.getD i default
    have hmem : tp ∈ tpl.toList := by
      rw [← hget, ← Array.getElem_toList]
      exact List.getElem_mem (by simpa using hlt)
    have htp_hb : tp.2.2 < 2 ^ hb := htpl tp hmem
    obtain ⟨xr, hxr⟩ := hxo_eq
    have harith := constHi_idx_arith sh hb xr tp.2.2 sLoSz htp_hb
      (by rw [← hxr, ← hmask]; exact hxo)
    rw [← hxr, ← hmask] at harith
    obtain ⟨hiLo, hiHi_eq⟩ := harith
    rw [dite_eq_left hiLo]
    have hfa_at : ∀ o (ho : o < 4), at4[o]'(Nat.lt_of_lt_of_le ho h4) = fa o := fun o ho => by
      rw [← hat4 o (Nat.lt_of_lt_of_le ho h4), Array.getD_eq_getD_getElem? (xs := at4),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le ho h4), Option.getD_some]
    set cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hiHi hHi)
    have hcG : (if tp.2.1 == 0 then prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
        else if tp.2.1 == 1 then prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
        else if tp.2.1 == 2 then prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
        else if tp.2.1 == 3 then prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
        else prepareGatherFactor (mulE (fa tp.2.1) cHi)) =
        prepareGatherFactor (mulE (fa tp.2.1) cHi) := by
      by_cases h0 : tp.2.1 = 0
      · simp [h0, hfa_at 0 (by omega)]
      · by_cases h1 : tp.2.1 = 1
        · simp [h0, h1, hfa_at 1 (by omega)]
        · by_cases h2 : tp.2.1 = 2
          · simp [h0, h1, h2, hfa_at 2 (by omega)]
          · by_cases h3 : tp.2.1 = 3
            · simp [h0, h1, h2, h3, hfa_at 3 (by omega)]
            · simp [h0, h1, h2, h3]
    rw [hcG, htP _ hiLo, mul1XGF_eq, multiplyGatherFactors_eq, fin_m2U_eq]
    have hfx : sufTsBit m t MHp K sh mask (tp.2.2 + xo) =
        mulE (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo)) cHi := by
      unfold sufTsBit klG
      simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le hiLo hLoN, hiHi_eq, Nat.lt_of_lt_of_le hiHi hHiN]
      rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiLo hLo),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiHi hHi), Option.getD_some, Option.getD_some]
    rw [hfx, mulE_eq, mulE_eq, mulE_eq]
    have hmul : (fa tp.2.1 * cHi) * t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) =
        fa tp.2.1 * (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) * cHi) := by
      ring
    rw [hmul]

private theorem prepareWConstHiFE2UGo_eq (fa fx : ℕ → FE2) (at4 : Array FE2)
    (sLoP : Array GatherFactor) (c0 c1 c2 c3 : GatherFactor) (cHi : FE2)
    (mask sLoSz xo : ℕ) (maskU sLoSzU xoU : USize)
    (hmask : mask < 268435456) (hsLo : sLoSz < 268435456) (hxo : xo < 268435456)
    (hmU : maskU = USize.ofNat mask) (hsU : sLoSzU = USize.ofNat sLoSz) (hxU : xoU = USize.ofNat xo)
    (hLoP : sLoSz ≤ sLoP.size) (hLoPSz : sLoP.size < 1073741824)
    (tpl : Array (FE2 × ℕ × ℕ)) (hT : tpl.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = tpl.size) (acc : Array FE2), rem.toNat = d →
      prepareWConstHiFE2UGo fa fx at4 sLoP c0 c1 c2 c3 cHi mask sLoSz xo maskU sLoSzU xoU
          hmask hsLo hxo hmU hsU hxU hLoP hLoPSz tpl i rem (by omega) hT acc =
        prepareWConstHiFE2Go fa fx at4 sLoP c0 c1 c2 c3 cHi mask sLoSz xo hLoP tpl i.toNat acc := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem acc hd
    rw [prepareWConstHiFE2UGo, prepareWConstHiFE2Go]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < tpl.size by omega)]
      dsimp only [Array.uget]
      set t := tpl[i.toNat]
      have hres : (if ht22 : t.2.2 < 268435456 then
            let idxU := USize.ofNat t.2.2 + xoU
            let iLoU := idxU &&& maskU
            if h1U : iLoU < sLoSzU then
              have hiLo : iLoU.toNat < sLoP.size := by
                have h1 : iLoU.toNat < sLoSzU.toNat := USize.lt_iff_toNat_lt.mp h1U
                rw [hsU, usize_toNat_ofNat_lt sLoSz (by omega)] at h1
                exact Nat.lt_of_lt_of_le h1 hLoP
              let cG :=
                if t.2.1 == 0 then c0
                else if t.2.1 == 1 then c1
                else if t.2.1 == 2 then c2
                else if t.2.1 == 3 then c3
                else prepareGatherFactor (mulE (fa t.2.1) cHi)
              mul1XGF t.1 cG (sLoP.uget iLoU hiLo)
            else
              let idx := t.2.2 + xo
              let faV := if ho : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1
              mul1X t.1 (mulE faV (fx idx))
          else
            let idx := t.2.2 + xo
            let iLo := idx &&& mask
            if h1 : iLo < sLoSz then
              let cG :=
                if t.2.1 == 0 then c0
                else if t.2.1 == 1 then c1
                else if t.2.1 == 2 then c2
                else if t.2.1 == 3 then c3
                else prepareGatherFactor (mulE (fa t.2.1) cHi)
              mul1XGF t.1 cG (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
            else
              let faV := if ho : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1
              mul1X t.1 (mulE faV (fx idx))) =
          (if h1 : (t.2.2 + xo) &&& mask < sLoSz then
            let cG :=
              if t.2.1 == 0 then c0
              else if t.2.1 == 1 then c1
              else if t.2.1 == 2 then c2
              else if t.2.1 == 3 then c3
              else prepareGatherFactor (mulE (fa t.2.1) cHi)
            mul1XGF t.1 cG (sLoP[(t.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le h1 hLoP))
          else
            let faV := if ho : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1
            mul1X t.1 (mulE faV (fx (t.2.2 + xo)))) := by
        by_cases ht22 : t.2.2 < 268435456
        · rw [dite_eq_left ht22]
          dsimp only
          have hs_size : (4294967296 : ℕ) ≤ USize.size := USize.le_size
          have hidx_nat : (USize.ofNat t.2.2 + xoU).toNat = t.2.2 + xo := by
            rw [USize.toNat_add, hxU, usize_toNat_ofNat_lt t.2.2 (by omega), usize_toNat_ofNat_lt xo (by omega),
              Nat.mod_eq_of_lt (by change t.2.2 + xo < USize.size; omega)]
          have hiLo_nat : ((USize.ofNat t.2.2 + xoU) &&& maskU).toNat = (t.2.2 + xo) &&& mask := by
            rw [USize.toNat_and, hidx_nat, hmU, usize_toNat_ofNat_lt mask (by omega)]
          have hcmp : ((USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU) ↔ ((t.2.2 + xo) &&& mask < sLoSz) := by
            rw [USize.lt_iff_toNat_lt, hiLo_nat, hsU, usize_toNat_ofNat_lt sLoSz (by omega)]
          by_cases h1 : (t.2.2 + xo) &&& mask < sLoSz
          · have h1U : (USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU := hcmp.mpr h1
            rw [dite_eq_left h1U, dite_eq_left h1]
            dsimp only [Array.uget]
            congr 2
          · have h1U : ¬ (USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU := fun h => h1 (hcmp.mp h)
            rw [dite_eq_right h1U, dite_eq_right h1]
        · rw [dite_eq_right ht22]
      dsimp only [Array.uget, t] at hres
      rw [hres, ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ rfl, hi1]

private theorem multiHi_idx_arith (sh hb xr sLoSz sHiSz r : ℕ)
    (hsh_le : sh ≤ hb) (hr : r < 2 ^ hb) (hsLo : 1 <<< sh ≤ sLoSz)
    (hiHi : (((1 <<< hb) * xr) >>> sh) + (1 <<< (hb - sh)) ≤ sHiSz) :
    let xo := (1 <<< hb) * xr
    let mask := (1 <<< sh) - 1
    (r + xo) &&& mask < sLoSz ∧ (r + xo) >>> sh = (xo >>> sh) + (r >>> sh) ∧
      r >>> sh < 1 <<< (hb - sh) := by
  dsimp only
  have hsh : 1 <<< sh = 2 ^ sh := by rw [Nat.shiftLeft_eq, one_mul]
  have hhb : 1 <<< hb = 2 ^ hb := by rw [Nat.shiftLeft_eq, one_mul]
  have hdiff : 1 <<< (hb - sh) = 2 ^ (hb - sh) := by rw [Nat.shiftLeft_eq, one_mul]
  have hMpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  rw [hsh] at hsLo ⊢
  rw [hhb]
  rw [hdiff]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv_r : r / 2 ^ sh < 2 ^ (hb - sh) := by
    rw [Nat.div_lt_iff_lt_mul hMpos, ← Nat.pow_add, Nat.sub_add_cancel hsh_le]
    exact hr
  have hdvd : 2 ^ sh ∣ 2 ^ hb * xr := by
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hsh_le) xr
  obtain ⟨q, hq⟩ := hdvd
  have hq_eq : (2 ^ sh * q) / 2 ^ sh = q := Nat.mul_div_cancel_left q hMpos
  rw [hq, Nat.add_comm r (2 ^ sh * q), Nat.mul_add_mod, Nat.mul_add_div hMpos, hq_eq]
  exact ⟨Nat.lt_of_lt_of_le (Nat.mod_lt r hMpos) hsLo, rfl, hdiv_r⟩

private def mkCTabGo (at4 MHp1 : @& Array FE2) (h0 numHi q : ℕ) (h4 : 4 ≤ at4.size)
    (hHi : h0 + numHi ≤ MHp1.size) (acc : Array GatherFactor) : Array GatherFactor :=
  if hq : q < 4 * numHi then
    let c := prepareGatherFactor (mulE (at4[q % 4]'(Nat.lt_of_lt_of_le (Nat.mod_lt q (by omega)) h4))
      (MHp1[h0 + q / 4]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by omega)) h0) hHi)))
    mkCTabGo at4 MHp1 h0 numHi (q + 1) h4 hHi (acc.push c)
  else acc
termination_by 4 * numHi - q

private theorem mkCTabGo_eq (at4 MHp1 : Array FE2) (h0 numHi : ℕ) (h4 : 4 ≤ at4.size)
    (hHi : h0 + numHi ≤ MHp1.size) :
    ∀ (d q : ℕ) (acc : Array GatherFactor), 4 * numHi - q = d → q ≤ 4 * numHi →
      (mkCTabGo at4 MHp1 h0 numHi q h4 hHi acc).toList =
        acc.toList ++ ((List.range' q (4 * numHi - q)).map fun j =>
          prepareGatherFactor (mulE (at4.getD (j % 4) 0) (MHp1.getD (h0 + j / 4) 0)))
  | 0, q, acc, hd, hle => by
    rw [mkCTabGo, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, q, acc, hd, hle => by
    have hlt : q < 4 * numHi := by omega
    have hmod : at4[q % 4]'(Nat.lt_of_lt_of_le (Nat.mod_lt q (by omega)) h4) = at4.getD (q % 4) 0 := by
      have h1 : q % 4 < at4.size := Nat.lt_of_lt_of_le (Nat.mod_lt q (by omega)) h4
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1]
    have hdiv : MHp1[h0 + q / 4]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by omega)) h0) hHi) =
        MHp1.getD (h0 + q / 4) 0 := by
      have h1 : h0 + q / 4 < MHp1.size :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by omega)) h0) hHi
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1]
    rw [mkCTabGo, dite_eq_left hlt,
      mkCTabGo_eq at4 MHp1 h0 numHi h4 hHi d (q + 1) _ (by omega) (by omega),
      show 4 * numHi - q = (4 * numHi - (q + 1)) + 1 by omega, List.range'_succ, hmod, hdiv]
    simp [Array.toList_push, List.append_assoc]

private theorem mkCTabGo_eq_ofFn (at4 MHp1 : Array FE2) (h0 numHi : ℕ) (h4 : 4 ≤ at4.size)
    (hHi : h0 + numHi ≤ MHp1.size) :
    mkCTabGo at4 MHp1 h0 numHi 0 h4 hHi (Array.mkEmpty (4 * numHi)) =
      Array.ofFn (n := 4 * numHi) fun q =>
        prepareGatherFactor (mulE (at4[q.1 % 4]'(by omega)) (MHp1[h0 + q.1 / 4]'(by
          have hq : q.1 / 4 < numHi := Nat.div_lt_of_lt_mul (by omega)
          exact Nat.lt_of_lt_of_le (by omega) hHi))) := by
  apply Array.ext'
  rw [mkCTabGo_eq at4 MHp1 h0 numHi h4 hHi (4 * numHi) 0 _ (Nat.sub_zero _) (Nat.zero_le _)]
  simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  have hj : j < 4 * numHi := by simpa using hj1
  have h1 : j % 4 < at4.size := Nat.lt_of_lt_of_le (Nat.mod_lt j (by omega)) h4
  have h2 : h0 + j / 4 < MHp1.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by omega)) h0) hHi
  simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some]

private def prepareWMultiHiFE2Go (fa fx : ℕ → FE2) (at4 : @& Array FE2)
    (sLoP cTab : @& Array GatherFactor) (sh mask sLoSz xo : ℕ) (hLoP : sLoSz ≤ sLoP.size)
    (tpl : @& Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array FE2) : Array FE2 :=
  if h : i < tpl.size then
    let t := tpl[i]
    let o := t.2.1
    let idx := t.2.2 + xo
    let iLo := idx &&& mask
    let d := t.2.2 >>> sh
    let idxC := 4 * d + o
    let res :=
      if h1 : iLo < sLoSz then
        if ho : o < 4 then
          if hc : idxC < cTab.size then
            mul1XGF t.1 cTab[idxC] (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
          else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
        else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
      else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
    prepareWMultiHiFE2Go fa fx at4 sLoP cTab sh mask sLoSz xo hLoP tpl (i + 1)
      (acc.push res)
  else acc
termination_by tpl.size - i

private def prepareWMultiHiFE2UGo (fa fx : ℕ → FE2) (at4 : @& Array FE2)
    (sLoP cTab : @& Array GatherFactor) (sh mask sLoSz xo : ℕ)
    (shU maskU sLoSzU xoU cTabSzU : USize)
    (hsh : sh < 32) (hmask : mask < 268435456) (hsLo : sLoSz < 268435456) (hxo : xo < 268435456)
    (hshU : shU = USize.ofNat sh) (hmU : maskU = USize.ofNat mask)
    (hsU : sLoSzU = USize.ofNat sLoSz) (hxU : xoU = USize.ofNat xo)
    (hcU : cTabSzU = USize.ofNat cTab.size) (hcSz : cTab.size < 1073741824)
    (hLoP : sLoSz ≤ sLoP.size) (hLoPSz : sLoP.size < 1073741824)
    (tpl : @& Array (FE2 × ℕ × ℕ)) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ tpl.size)
    (hT : tpl.size < 1073741824) (acc : Array FE2) : Array FE2 :=
  if h0r : rem == 0 then acc
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let t := tpl.uget i (by omega)
    let o := t.2.1
    let t22 := t.2.2
    let res :=
      if ht22 : t22 < 268435456 then
        let t22U := USize.ofNat t22
        let idxU := t22U + xoU
        let iLoU := idxU &&& maskU
        if h1U : iLoU < sLoSzU then
          if ho : o < 4 then
            let dU := t22U >>> shU
            let idxCU := (4 : USize) * dU + USize.ofNat o
            if hcU' : idxCU < cTabSzU then
              have hiLo : iLoU.toNat < sLoP.size := by
                have h1 : iLoU.toNat < sLoSzU.toNat := USize.lt_iff_toNat_lt.mp h1U
                rw [hsU, usize_toNat_ofNat_lt sLoSz (by omega)] at h1
                exact Nat.lt_of_lt_of_le h1 hLoP
              have hiC : idxCU.toNat < cTab.size := by
                have h1 : idxCU.toNat < cTabSzU.toNat := USize.lt_iff_toNat_lt.mp hcU'
                rw [hcU, usize_toNat_ofNat_lt cTab.size (by omega)] at h1
                exact h1
              mul1XGF t.1 (cTab.uget idxCU hiC) (sLoP.uget iLoU hiLo)
            else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx (t22 + xo)))
          else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx (t22 + xo)))
        else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx (t22 + xo)))
      else
        let idx := t22 + xo
        let iLo := idx &&& mask
        let d := t22 >>> sh
        let idxC := 4 * d + o
        if h1 : iLo < sLoSz then
          if ho : o < 4 then
            if hc : idxC < cTab.size then
              mul1XGF t.1 cTab[idxC] (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
            else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
          else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
        else mul1X t.1 (mulE (if ho' : o < at4.size then at4[o] else fa o) (fx idx))
    prepareWMultiHiFE2UGo fa fx at4 sLoP cTab sh mask sLoSz xo shU maskU sLoSzU xoU cTabSzU
      hsh hmask hsLo hxo hshU hmU hsU hxU hcU hcSz hLoP hLoPSz tpl (i + 1) (rem - 1) (by omega) hT (acc.push res)
termination_by rem.toNat

private theorem prepareWMultiHiFE2Go_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2)
    (t MHp : Array FE2 × ℕ) (tP : Array GatherFactor)
    (K sh mask sLoSz sHiSz hb xo : ℕ) (hK : K ≤ 11) (hsh : sh = 11 - K) (hmask : mask = (1 <<< sh) - 1)
    (hsh_le : sh ≤ hb)
    (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (hLoP : sLoSz ≤ tP.size)
    (htP : ∀ j (hj : j < sLoSz), tP[j]'(Nat.lt_of_lt_of_le hj hLoP) =
      prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hsLo : 1 <<< sh ≤ sLoSz)
    (hiHi : (xo >>> sh) + (1 <<< (hb - sh)) ≤ sHiSz)
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (h4 : 4 ≤ at4.size)
    (tpl : Array (FE2 × ℕ × ℕ))
    (htpl : ∀ tp ∈ tpl.toList, tp.2.2 < 2 ^ hb)
    (hxo_eq : ∃ xr, xo = (1 <<< hb) * xr) :
    let numHi := 1 <<< (hb - sh)
    let cTab := Array.ofFn (n := 4 * numHi) fun q =>
      prepareGatherFactor (mulE (at4[q.1 % 4]'(by omega)) (MHp.1[(xo >>> sh) + (q.1 / 4)]'(by
        have hq : q.1 / 4 < numHi := Nat.div_lt_of_lt_mul (by omega)
        exact Nat.lt_of_lt_of_le (by omega) hHi)))
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array FE2), tpl.size - i = d → i ≤ tpl.size →
      (prepareWMultiHiFE2Go fa fx at4 tP cTab sh mask sLoSz xo hLoP tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo))))
  | 0, i, acc, hd, hi => by
    dsimp only
    rw [prepareWMultiHiFE2Go, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    dsimp only
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareWMultiHiFE2Go, dite_eq_left hlt]; dsimp only
    rw [prepareWMultiHiFE2Go_eq fa at4 m t MHp tP K sh mask sLoSz sHiSz hb xo hK hsh hmask hsh_le
        hLo hHi hLoN hHiN hLoP htP hsLo hiHi hat4 h4 tpl htpl hxo_eq d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    set tp := tpl.getD i default
    have hmem : tp ∈ tpl.toList := by
      rw [← hget, ← Array.getElem_toList]
      exact List.getElem_mem (by simpa using hlt)
    have htp_hb : tp.2.2 < 2 ^ hb := htpl tp hmem
    obtain ⟨xr, hxr⟩ := hxo_eq
    have harith := multiHi_idx_arith sh hb xr sLoSz sHiSz tp.2.2 hsh_le htp_hb hsLo (by rw [← hxr]; exact hiHi)
    rw [← hxr, ← hmask] at harith
    obtain ⟨hiLo, hhi_eq, hd_lt⟩ := harith
    rw [dite_eq_left hiLo]
    by_cases ho : tp.2.1 < 4
    · rw [dite_eq_left ho]
      have hc : 4 * (tp.2.2 >>> sh) + tp.2.1 < 4 * (1 <<< (hb - sh)) := by omega
      have hc' : 4 * (tp.2.2 >>> sh) + tp.2.1 < (Array.ofFn (n := 4 * (1 <<< (hb - sh))) fun q =>
          prepareGatherFactor (mulE (at4[q.1 % 4]'(by omega)) (MHp.1[(xo >>> sh) + (q.1 / 4)]'(by
            have hq : q.1 / 4 < 1 <<< (hb - sh) := Nat.div_lt_of_lt_mul (by omega)
            exact Nat.lt_of_lt_of_le (by omega) hHi)))).size := by
        simpa [Array.size_ofFn] using hc
      rw [dite_eq_left hc']
      simp only [Array.getElem_ofFn]
      have ho' : (tpl.getD i default).2.1 < 4 := ho
      have hd_lt' : (tpl.getD i default).2.2 >>> sh < 1 <<< (hb - sh) := hd_lt
      have hmod4 : (4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) % 4 =
          (tpl.getD i default).2.1 := by omega
      have hdiv4 : (4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) / 4 =
          (tpl.getD i default).2.2 >>> sh := by omega
      have hat_eq : at4[(4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) % 4]'(by omega) =
          fa tp.2.1 := by
        have h1 : (4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) % 4 < at4.size := by omega
        have h2 := hat4 _ h1
        rw [Array.getD_eq_getD_getElem? (xs := at4), Array.getElem?_eq_getElem h1, Option.getD_some] at h2
        rw [h2]; exact congrArg fa hmod4
      have hmh_eq : MHp.1[(xo >>> sh) + (4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) / 4]'(by
          have hq : (4 * ((tpl.getD i default).2.2 >>> sh) + (tpl.getD i default).2.1) / 4 < 1 <<< (hb - sh) := by omega
          exact Nat.lt_of_lt_of_le (by omega) hHi) =
          MHp.1[(xo >>> sh) + (tp.2.2 >>> sh)]'(Nat.lt_of_lt_of_le (by omega) hHi) := by
        congr 1; exact congrArg ((xo >>> sh) + ·) hdiv4
      rw [hat_eq, hmh_eq, htP _ hiLo, mul1XGF_eq, multiplyGatherFactors_eq, fin_m2U_eq]
      have hhi_sz : (xo >>> sh) + (tp.2.2 >>> sh) < MHp.1.size := Nat.lt_of_lt_of_le (by omega) hHi
      have hhi_n : (xo >>> sh) + (tp.2.2 >>> sh) < MHp.2 := Nat.lt_of_lt_of_le (by omega) hHiN
      have hfx : sufTsBit m t MHp K sh mask (tp.2.2 + xo) =
          mulE (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo))
            (MHp.1[(xo >>> sh) + (tp.2.2 >>> sh)]'hhi_sz) := by
        unfold sufTsBit klG
        simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le hiLo hLoN, hhi_eq, hhi_n]
        rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
          Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hiLo hLo),
          Array.getElem?_eq_getElem hhi_sz, Option.getD_some, Option.getD_some]
      rw [hfx, mulE_eq, mulE_eq, mulE_eq]
      have hmul : (fa tp.2.1 * MHp.1[(xo >>> sh) + (tp.2.2 >>> sh)]'hhi_sz) *
          t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) =
          fa tp.2.1 * (t.1[(tp.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le hiLo hLo) *
            MHp.1[(xo >>> sh) + (tp.2.2 >>> sh)]'hhi_sz) := by ring
      rw [hmul]
    · rw [dite_eq_right ho]
      have hfaV : (if ho' : tp.2.1 < at4.size then at4[tp.2.1] else fa tp.2.1) = fa tp.2.1 := by
        by_cases ho' : tp.2.1 < at4.size
        · rw [dite_eq_left ho', ← hat4 _ ho', Array.getD_eq_getD_getElem? (xs := at4),
            Array.getElem?_eq_getElem ho', Option.getD_some]
        · rw [dite_eq_right ho']
      rw [hfaV, mul1X_eq]

private theorem prepareWMultiHiFE2UGo_eq (fa fx : ℕ → FE2) (at4 : Array FE2)
    (sLoP cTab : Array GatherFactor) (sh mask sLoSz xo : ℕ)
    (shU maskU sLoSzU xoU cTabSzU : USize)
    (hsh : sh < 32) (hmask : mask < 268435456) (hsLo : sLoSz < 268435456) (hxo : xo < 268435456)
    (hshU : shU = USize.ofNat sh) (hmU : maskU = USize.ofNat mask)
    (hsU : sLoSzU = USize.ofNat sLoSz) (hxU : xoU = USize.ofNat xo)
    (hcU : cTabSzU = USize.ofNat cTab.size) (hcSz : cTab.size < 1073741824)
    (hLoP : sLoSz ≤ sLoP.size) (hLoPSz : sLoP.size < 1073741824)
    (tpl : Array (FE2 × ℕ × ℕ)) (hT : tpl.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = tpl.size) (acc : Array FE2), rem.toNat = d →
      prepareWMultiHiFE2UGo fa fx at4 sLoP cTab sh mask sLoSz xo shU maskU sLoSzU xoU cTabSzU
          hsh hmask hsLo hxo hshU hmU hsU hxU hcU hcSz hLoP hLoPSz tpl i rem (by omega) hT acc =
        prepareWMultiHiFE2Go fa fx at4 sLoP cTab sh mask sLoSz xo hLoP tpl i.toNat acc := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem acc hd
    rw [prepareWMultiHiFE2UGo, prepareWMultiHiFE2Go]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < tpl.size by omega)]
      dsimp only [Array.uget]
      set t := tpl[i.toNat]
      have hres : (if ht22 : t.2.2 < 268435456 then
            let t22U := USize.ofNat t.2.2
            let idxU := t22U + xoU
            let iLoU := idxU &&& maskU
            if h1U : iLoU < sLoSzU then
              if ho : t.2.1 < 4 then
                let dU := t22U >>> shU
                let idxCU := (4 : USize) * dU + USize.ofNat t.2.1
                if hcU' : idxCU < cTabSzU then
                  have hiLo : iLoU.toNat < sLoP.size := by
                    have h1 : iLoU.toNat < sLoSzU.toNat := USize.lt_iff_toNat_lt.mp h1U
                    rw [hsU, usize_toNat_ofNat_lt sLoSz (by omega)] at h1
                    exact Nat.lt_of_lt_of_le h1 hLoP
                  have hiC : idxCU.toNat < cTab.size := by
                    have h1 : idxCU.toNat < cTabSzU.toNat := USize.lt_iff_toNat_lt.mp hcU'
                    rw [hcU, usize_toNat_ofNat_lt cTab.size (by omega)] at h1
                    exact h1
                  mul1XGF t.1 (cTab.uget idxCU hiC) (sLoP.uget iLoU hiLo)
                else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))
              else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))
            else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))
          else
            let idx := t.2.2 + xo
            let iLo := idx &&& mask
            let d := t.2.2 >>> sh
            let idxC := 4 * d + t.2.1
            if h1 : iLo < sLoSz then
              if ho : t.2.1 < 4 then
                if hc : idxC < cTab.size then
                  mul1XGF t.1 cTab[idxC] (sLoP[iLo]'(Nat.lt_of_lt_of_le h1 hLoP))
                else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx idx))
              else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx idx))
            else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx idx))) =
          (if h1 : (t.2.2 + xo) &&& mask < sLoSz then
            if ho : t.2.1 < 4 then
              if hc : 4 * (t.2.2 >>> sh) + t.2.1 < cTab.size then
                mul1XGF t.1 cTab[4 * (t.2.2 >>> sh) + t.2.1] (sLoP[(t.2.2 + xo) &&& mask]'(Nat.lt_of_lt_of_le h1 hLoP))
              else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))
            else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))
          else mul1X t.1 (mulE (if ho' : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1) (fx (t.2.2 + xo)))) := by
        by_cases ht22 : t.2.2 < 268435456
        · rw [dite_eq_left ht22]
          dsimp only
          have hs_size : (4294967296 : ℕ) ≤ USize.size := USize.le_size
          have ht22U : (USize.ofNat t.2.2).toNat = t.2.2 := usize_toNat_ofNat_lt t.2.2 (by omega)
          have hidx_nat : (USize.ofNat t.2.2 + xoU).toNat = t.2.2 + xo := by
            rw [USize.toNat_add, hxU, ht22U, usize_toNat_ofNat_lt xo (by omega),
              Nat.mod_eq_of_lt (by change t.2.2 + xo < USize.size; omega)]
          have hiLo_nat : ((USize.ofNat t.2.2 + xoU) &&& maskU).toNat = (t.2.2 + xo) &&& mask := by
            rw [USize.toNat_and, hidx_nat, hmU, usize_toNat_ofNat_lt mask (by omega)]
          have hcmp : ((USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU) ↔ ((t.2.2 + xo) &&& mask < sLoSz) := by
            rw [USize.lt_iff_toNat_lt, hiLo_nat, hsU, usize_toNat_ofNat_lt sLoSz (by omega)]
          by_cases h1 : (t.2.2 + xo) &&& mask < sLoSz
          · have h1U : (USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU := hcmp.mpr h1
            rw [dite_eq_left h1U, dite_eq_left h1]
            by_cases ho : t.2.1 < 4
            · rw [dite_eq_left ho, dite_eq_left ho]
              have hshU' : shU.toNat = sh := by rw [hshU, usize_toNat_ofNat_lt sh (by omega)]
              have hdU_nat : (USize.ofNat t.2.2 >>> shU).toNat = t.2.2 >>> sh := by
                rw [usize_toNat_shr_lt _ _ (by rw [hshU']; exact hsh), ht22U, hshU']
              have hd_le : t.2.2 >>> sh ≤ t.2.2 := by
                rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
              have h4u : (4 : USize).toNat = 4 := usize_toNat_ofNat_lt 4 (by decide)
              have h4d_nat : ((4 : USize) * (USize.ofNat t.2.2 >>> shU)).toNat = 4 * (t.2.2 >>> sh) := by
                rw [usize_toNat_mul_lt _ _ (by rw [h4u, hdU_nat]; omega), h4u, hdU_nat]
              have hidxC_nat : ((4 : USize) * (USize.ofNat t.2.2 >>> shU) + USize.ofNat t.2.1).toNat =
                  4 * (t.2.2 >>> sh) + t.2.1 := by
                rw [USize.toNat_add, h4d_nat, usize_toNat_ofNat_lt t.2.1 (by omega),
                  Nat.mod_eq_of_lt (by change 4 * (t.2.2 >>> sh) + t.2.1 < USize.size; omega)]
              have hcmpC : ((4 : USize) * (USize.ofNat t.2.2 >>> shU) + USize.ofNat t.2.1 < cTabSzU) ↔
                  (4 * (t.2.2 >>> sh) + t.2.1 < cTab.size) := by
                rw [USize.lt_iff_toNat_lt, hidxC_nat, hcU, usize_toNat_ofNat_lt cTab.size (by omega)]
              by_cases hc : 4 * (t.2.2 >>> sh) + t.2.1 < cTab.size
              · have hcU' : (4 : USize) * (USize.ofNat t.2.2 >>> shU) + USize.ofNat t.2.1 < cTabSzU := hcmpC.mpr hc
                rw [dite_eq_left hcU', dite_eq_left hc]
                dsimp only [Array.uget]
                congr 2
              · have hcU' : ¬ (4 : USize) * (USize.ofNat t.2.2 >>> shU) + USize.ofNat t.2.1 < cTabSzU :=
                  fun h => hc (hcmpC.mp h)
                rw [dite_eq_right hcU', dite_eq_right hc]
            · rw [dite_eq_right ho, dite_eq_right ho]
          · have h1U : ¬ (USize.ofNat t.2.2 + xoU) &&& maskU < sLoSzU := fun h => h1 (hcmp.mp h)
            rw [dite_eq_right h1U, dite_eq_right h1]
        · rw [dite_eq_right ht22]
      dsimp only [Array.uget, t] at hres
      rw [hres, ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ rfl, hi1]

private def prepareWFE2Go (fa fx : ℕ → FE2) (at4 sLo : Array FE2) (sLoP : Array GatherFactor)
    (sHi : Array FE2) (sHiP : Array GatherFactor)
    (le11 : Bool) (sh mask sLoSz sHiSz : ℕ) (hLo : sLoSz ≤ sLo.size) (hHi : sHiSz ≤ sHi.size)
    (xo : ℕ) (tpl : Array (FE2 × ℕ × ℕ)) (i : ℕ) (acc : Array FE2) : Array FE2 :=
  if h : i < tpl.size then
    let t := tpl[i]
    let idx := t.2.2 + xo
    let faV := if ho : t.2.1 < at4.size then at4[t.2.1] else fa t.2.1
    let fxV :=
      if le11 then
        let iLo := idx &&& mask
        let iHi := idx >>> sh
        if h1 : iLo < sLoSz then
          if h2 : iHi < sHiSz then
            if h1p : iLo < sLoP.size then
              if h2p : iHi < sHiP.size then
                (multiplyGatherFactors sLoP[iLo] sHiP[iHi]).fin
              else mulE (sLo[iLo]'(Nat.lt_of_lt_of_le h1 hLo)) (sHi[iHi]'(Nat.lt_of_lt_of_le h2 hHi))
            else mulE (sLo[iLo]'(Nat.lt_of_lt_of_le h1 hLo)) (sHi[iHi]'(Nat.lt_of_lt_of_le h2 hHi))
          else fx idx
        else fx idx
      else
        if h1 : idx < sLoSz then sLo[idx]'(Nat.lt_of_lt_of_le h1 hLo) else fx idx
    prepareWFE2Go fa fx at4 sLo sLoP sHi sHiP le11 sh mask sLoSz sHiSz hLo hHi xo tpl (i + 1)
      (acc.push (mul1 t.1 (mulE faV fxV)))
  else acc
termination_by tpl.size - i

private theorem prepareWFE2Go_eq (fa : ℕ → FE2) (at4 : Array FE2) (m : List FE2) (t MHp : Array FE2 × ℕ)
    (tP MHP : Array GatherFactor)
    (K sLoSz sHiSz : ℕ) (hLo : sLoSz ≤ t.1.size) (hHi : sHiSz ≤ MHp.1.size)
    (hLoN : sLoSz ≤ t.2) (hHiN : sHiSz ≤ MHp.2)
    (htP : ∀ j (hj : j < sLoSz) (hjp : j < tP.size),
      tP[j] = prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj hLo)))
    (hMHP : ∀ j (hj : j < sHiSz) (hjp : j < MHP.size),
      MHP[j] = prepareGatherFactor (MHp.1[j]'(Nat.lt_of_lt_of_le hj hHi)))
    (xo : ℕ)
    (tpl : Array (FE2 × ℕ × ℕ))
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o) :
    let sh := 11 - K
    let mask := (1 <<< sh) - 1
    let fx := sufTsBit m t MHp K sh mask
    ∀ (d i : ℕ) (acc : Array FE2), tpl.size - i = d → i ≤ tpl.size →
      (prepareWFE2Go fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) sh mask sLoSz sHiSz hLo hHi xo tpl i acc).toList =
        acc.toList ++ ((List.range' i (tpl.size - i)).map fun j =>
          let tp := tpl.getD j default
          mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + xo))))
  | 0, i, acc, hd, hi => by
    rw [prepareWFE2Go, dite_eq_right (by omega), hd, List.range'_zero, List.map_nil, List.append_nil]
  | d + 1, i, acc, hd, hi => by
    have hlt : i < tpl.size := by omega
    have hget : tpl[i] = tpl.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [prepareWFE2Go, dite_eq_left hlt]; dsimp only
    rw [prepareWFE2Go_eq fa at4 m t MHp tP MHP K sLoSz sHiSz hLo hHi hLoN hHiN htP hMHP xo tpl hat4
        d (i + 1) _ (by omega) (by omega),
      show tpl.size - i = (tpl.size - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons,
      Array.toList_push, List.append_assoc, List.singleton_append]
    simp only [hget]
    have hfaV : (if ho : (tpl.getD i default).2.1 < at4.size then at4[(tpl.getD i default).2.1]
        else fa (tpl.getD i default).2.1) = fa (tpl.getD i default).2.1 := by
      by_cases ho : (tpl.getD i default).2.1 < at4.size
      · rw [dite_eq_left ho, ← hat4 _ ho, Array.getD_eq_getD_getElem? (xs := at4),
          Array.getElem?_eq_getElem ho, Option.getD_some]
      · rw [dite_eq_right ho]
    have hfxV : (let idx := (tpl.getD i default).2.2 + xo
        let sh := 11 - K
        let mask := (1 <<< sh) - 1
        let fx := sufTsBit m t MHp K sh mask
        if decide (K ≤ 11) then
          if h1 : idx &&& mask < sLoSz then
            if h2 : idx >>> sh < sHiSz then
              if h1p : idx &&& mask < tP.size then
                if h2p : idx >>> sh < MHP.size then
                  (multiplyGatherFactors tP[idx &&& mask] MHP[idx >>> sh]).fin
                else mulE (t.1[idx &&& mask]'(Nat.lt_of_lt_of_le h1 hLo)) (MHp.1[idx >>> sh]'(Nat.lt_of_lt_of_le h2 hHi))
              else mulE (t.1[idx &&& mask]'(Nat.lt_of_lt_of_le h1 hLo)) (MHp.1[idx >>> sh]'(Nat.lt_of_lt_of_le h2 hHi))
            else fx idx
          else fx idx
        else
          if h1 : idx < sLoSz then t.1[idx]'(Nat.lt_of_lt_of_le h1 hLo) else fx idx) =
        sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1) ((tpl.getD i default).2.2 + xo) := by
      dsimp only
      by_cases hK : K ≤ 11
      · simp only [decide_eq_true hK, ↓reduceIte]
        by_cases h1 : ((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1) < sLoSz
        · rw [dite_eq_left h1]
          by_cases h2 : ((tpl.getD i default).2.2 + xo) >>> (11 - K) < sHiSz
          · rw [dite_eq_left h2]
            have hmul_raw : mulE (t.1[((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1)]'(Nat.lt_of_lt_of_le h1 hLo))
                (MHp.1[((tpl.getD i default).2.2 + xo) >>> (11 - K)]'(Nat.lt_of_lt_of_le h2 hHi)) =
                sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1) ((tpl.getD i default).2.2 + xo) := by
              unfold sufTsBit klG
              simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le h1 hLoN, Nat.lt_of_lt_of_le h2 hHiN]
              rw [Array.getD_eq_getD_getElem? (xs := t.1), Array.getD_eq_getD_getElem? (xs := MHp.1),
                Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hLo),
                Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h2 hHi), Option.getD_some, Option.getD_some]
            by_cases h1p : ((tpl.getD i default).2.2 + xo) &&& ((1 <<< (11 - K)) - 1) < tP.size
            · rw [dite_eq_left h1p]
              by_cases h2p : ((tpl.getD i default).2.2 + xo) >>> (11 - K) < MHP.size
              · rw [dite_eq_left h2p, htP _ h1 h1p, hMHP _ h2 h2p, multiplyGatherFactors_eq, fin_m2U_eq,
                  ← mulE_eq, hmul_raw]
              · rw [dite_eq_right h2p, hmul_raw]
            · rw [dite_eq_right h1p, hmul_raw]
          · rw [dite_eq_right h2]
        · rw [dite_eq_right h1]
      · simp only [hK, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (tpl.getD i default).2.2 + xo < sLoSz
        · rw [dite_eq_left h1]
          unfold sufTsBit klG
          simp only [hK, ↓reduceIte, Nat.lt_of_lt_of_le h1 hLoN]
          rw [Array.getD_eq_getD_getElem? (xs := t.1),
            Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1 hLo), Option.getD_some]
        · rw [dite_eq_right h1]
    exact congrArg (acc.toList ++ · :: _)
      (congrArg (mul1 (tpl.getD i default).1) (congrArg₂ mulE hfaV hfxV))

/-- PHIV8: split-array `SRunF.initS8K` returning `(cs, vs)` directly, using `F.p = 0` zero-`prepareGather`
path (89.4% of `SRunF`s) and `multiHi` precomputed `cTab` (`K ≤ 11`, `sh ≤ F.hb`). -/
@[inline] def SRunF.initS8CS (F : SRunF) (fa fx : ℕ → FE2) (at4 : Array FE2)
    (t : Array FE2 × ℕ) (tP : Array GatherFactor) (MHp : Array FE2 × ℕ) (MHP : Array GatherFactor)
    (m : List FE2) (ka : Array (Array FE2 × ℕ)) (kaP : Array (Array GatherFactor)) : Array ℕ × Array FE2 :=
  let K := F.p + F.n
  let sh := 11 - K
  let mask := (1 <<< sh) - 1
  let xo := (1 <<< F.hb) * F.xr
  let sLoSz := min t.1.size t.2
  let sHiSz := min MHp.1.size MHp.2
  if hp0 : F.p = 0 then
    let W :=
      if hConst : K ≤ 11 ∧ (xo &&& mask) + (1 <<< F.hb) ≤ min (1 <<< sh) sLoSz ∧ xo >>> sh < sHiSz ∧
          sLoSz ≤ tP.size ∧ 4 ≤ at4.size then
        let cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
        let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
        let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
        let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
        let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
        if hU : mask < 268435456 ∧ sLoSz < 268435456 ∧ xo < 268435456 ∧
            tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
          have hrem : (0 : USize).toNat + (USize.ofNat F.tpl.size).toNat ≤ F.tpl.size := by
            rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add]
          prepareWConstHiFE2UGo fa fx at4 tP c0 c1 c2 c3 cHi mask sLoSz xo
            (USize.ofNat mask) (USize.ofNat sLoSz) (USize.ofNat xo)
            hU.1 hU.2.1 hU.2.2.1 rfl rfl rfl hConst.2.2.2.1 hU.2.2.2.1 F.tpl
            0 (USize.ofNat F.tpl.size) hrem hU.2.2.2.2 (Array.mkEmpty F.tpl.size)
        else
          prepareWConstHiFE2Go fa fx at4 tP c0 c1 c2 c3 cHi mask sLoSz xo hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
      else if hMulti : K ≤ 11 ∧ sh ≤ F.hb ∧ 1 <<< sh ≤ sLoSz ∧
          (xo >>> sh) + (1 <<< (F.hb - sh)) ≤ sHiSz ∧ sLoSz ≤ tP.size ∧ 4 ≤ at4.size then
        let numHi := 1 <<< (F.hb - sh)
        let cTab := mkCTabGo at4 MHp.1 (xo >>> sh) numHi 0 hMulti.2.2.2.2.2
          (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _)) (Array.mkEmpty (4 * numHi))
        if hU : sh < 32 ∧ mask < 268435456 ∧ sLoSz < 268435456 ∧ xo < 268435456 ∧
            cTab.size < 1073741824 ∧ tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
          have hrem : (0 : USize).toNat + (USize.ofNat F.tpl.size).toNat ≤ F.tpl.size := by
            rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add]
          prepareWMultiHiFE2UGo fa fx at4 tP cTab sh mask sLoSz xo
            (USize.ofNat sh) (USize.ofNat mask) (USize.ofNat sLoSz) (USize.ofNat xo) (USize.ofNat cTab.size)
            hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1 rfl rfl rfl rfl rfl hU.2.2.2.2.1
            hMulti.2.2.2.2.1 hU.2.2.2.2.2.1 F.tpl 0 (USize.ofNat F.tpl.size) hrem hU.2.2.2.2.2.2
            (Array.mkEmpty F.tpl.size)
        else
          prepareWMultiHiFE2Go fa fx at4 tP cTab sh mask sLoSz xo hMulti.2.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
      else
        prepareWFE2Go fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) sh mask
          sLoSz sHiSz (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          xo F.tpl 0 (Array.mkEmpty F.tpl.size)
    initCsVsZeroPGo W F.grp 0 (Array.mkEmpty F.grp.size) (Array.mkEmpty F.grp.size)
  else
    let lp0 := kaP.getD F.p #[]
    let LP := if lp0.size = 2 ^ F.p then lp0 else
      let tk := ka.getD F.p (#[], 0)
      let L := if tk.1.size = 2 ^ F.p then tk.1 else kerF (m.take F.p)
      prepareGather L.size fun i => L.getD i 0
    let WP :=
      if hConst : K ≤ 11 ∧ (xo &&& mask) + (1 <<< F.hb) ≤ min (1 <<< sh) sLoSz ∧ xo >>> sh < sHiSz ∧
          sLoSz ≤ tP.size ∧ 4 ≤ at4.size then
        let cHi := MHp.1[xo >>> sh]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
        let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
        let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
        let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
        let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
        prepareWConstHiGo fa fx at4 tP c0 c1 c2 c3 cHi mask sLoSz xo hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
      else if hTwoHi : K ≤ 11 ∧ 1 <<< F.hb ≤ 1 <<< sh ∧ 1 <<< sh ≤ sLoSz ∧ (xo >>> sh) + 1 < sHiSz ∧
          sLoSz ≤ tP.size ∧ 4 ≤ at4.size then
        let h0 := xo >>> sh
        let cHi0 := MHp.1[h0]'(Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hTwoHi.2.2.2.1) (Nat.min_le_left _ _))
        let cHi1 := MHp.1[h0 + 1]'(Nat.lt_of_lt_of_le hTwoHi.2.2.2.1 (Nat.min_le_left _ _))
        let c00 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi0)
        let c01 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi0)
        let c02 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi0)
        let c03 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi0)
        let c10 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi1)
        let c11 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi1)
        let c12 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi1)
        let c13 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi1)
        prepareW2HiGo fa fx at4 tP c00 c01 c02 c03 c10 c11 c12 c13 cHi0 cHi1 h0 sh mask sLoSz xo
          hTwoHi.2.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
      else
        prepareWGo fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) sh mask
          sLoSz sHiSz (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          xo F.tpl 0 (Array.mkEmpty F.tpl.size)
    initCsVsGo WP LP F.grp 0 (Array.mkEmpty F.grp.size) (Array.mkEmpty F.grp.size)

theorem SRunF.initS8CS_eq (F : SRunF) (fa : ℕ → FE2) (at4 : Array FE2)
    (t : Array FE2 × ℕ) (tP : Array GatherFactor) (MHp : Array FE2 × ℕ) (MHP : Array GatherFactor)
    (m : List FE2) (ka : Array (Array FE2 × ℕ)) (kaP : Array (Array GatherFactor))
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[])
    (hkaP : ∀ k, kaP.getD k #[] =
      (let tk := (ka.getD k (#[], 0)).1
       if tk.size = 0 then #[] else prepareGather tk.size fun i => tk.getD i 0))
    (htP : ∀ j (hj : j < min t.1.size t.2) (hjp : j < tP.size),
      tP[j] = prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))))
    (hMHP : ∀ j (hj : j < min MHp.1.size MHp.2) (hjp : j < MHP.size),
      MHP[j] = prepareGatherFactor (MHp.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))))
    (htpl : ∀ tp ∈ F.tpl.toList, tp.2.2 < 2 ^ F.hb) :
    let K := F.p + F.n
    let fx := sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1)
    (let p := F.initS8CS fa fx at4 t tP MHp MHP m ka kaP
     (Array.range p.1.size).map fun i => (p.1.getD i 0, p.2.getD i 0)) =
      F.initS8 fa fx m := by
  intro K fx
  have hxo_pow : (1 <<< F.hb) * F.xr = 2 ^ F.hb * F.xr := by rw [Nat.shiftLeft_eq, one_mul]
  set W := F.tpl.map fun tp => mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))
  have hW_eq : ∀ (W' : Array FE2), W'.toList = F.tpl.toList.map (fun tp =>
        mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))) → W' = W := by
    intro W' hL; apply Array.ext'; rw [hL]; simp [W]
  by_cases hp0 : F.p = 0
  · have hW0 :
      (if hConst : K ≤ 11 ∧ ((1 <<< F.hb) * F.xr &&& ((1 <<< (11 - K)) - 1)) + (1 <<< F.hb) ≤
              min (1 <<< (11 - K)) (min t.1.size t.2) ∧
            ((1 <<< F.hb) * F.xr) >>> (11 - K) < min MHp.1.size MHp.2 ∧
            min t.1.size t.2 ≤ tP.size ∧ 4 ≤ at4.size then
          let cHi := MHp.1[((1 <<< F.hb) * F.xr) >>> (11 - K)]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
          let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
          let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
          let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
          let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
          if hU : ((1 <<< (11 - K)) - 1) < 268435456 ∧ (min t.1.size t.2) < 268435456 ∧
              ((1 <<< F.hb) * F.xr) < 268435456 ∧ tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
            prepareWConstHiFE2UGo fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2)
              ((1 <<< F.hb) * F.xr) (USize.ofNat ((1 <<< (11 - K)) - 1)) (USize.ofNat (min t.1.size t.2))
              (USize.ofNat ((1 <<< F.hb) * F.xr)) hU.1 hU.2.1 hU.2.2.1 rfl rfl rfl
              hConst.2.2.2.1 hU.2.2.2.1 F.tpl 0 (USize.ofNat F.tpl.size)
              (by rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add])
              hU.2.2.2.2 (Array.mkEmpty F.tpl.size)
          else
            prepareWConstHiFE2Go fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2)
              ((1 <<< F.hb) * F.xr) hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
        else if hMulti : K ≤ 11 ∧ 11 - K ≤ F.hb ∧ 1 <<< (11 - K) ≤ min t.1.size t.2 ∧
            (((1 <<< F.hb) * F.xr) >>> (11 - K)) + (1 <<< (F.hb - (11 - K))) ≤ min MHp.1.size MHp.2 ∧
            min t.1.size t.2 ≤ tP.size ∧ 4 ≤ at4.size then
          let numHi := 1 <<< (F.hb - (11 - K))
          let cTab := mkCTabGo at4 MHp.1 (((1 <<< F.hb) * F.xr) >>> (11 - K)) numHi 0
            hMulti.2.2.2.2.2 (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _))
            (Array.mkEmpty (4 * numHi))
          if hU : 11 - K < 32 ∧ ((1 <<< (11 - K)) - 1) < 268435456 ∧
              min t.1.size t.2 < 268435456 ∧ (1 <<< F.hb) * F.xr < 268435456 ∧
              cTab.size < 1073741824 ∧ tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
            prepareWMultiHiFE2UGo fa fx at4 tP cTab (11 - K) ((1 <<< (11 - K)) - 1)
              (min t.1.size t.2) ((1 <<< F.hb) * F.xr)
              (USize.ofNat (11 - K)) (USize.ofNat ((1 <<< (11 - K)) - 1))
              (USize.ofNat (min t.1.size t.2)) (USize.ofNat ((1 <<< F.hb) * F.xr))
              (USize.ofNat cTab.size)
              hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1 rfl rfl rfl rfl rfl hU.2.2.2.2.1
              hMulti.2.2.2.2.1 hU.2.2.2.2.2.1 F.tpl 0 (USize.ofNat F.tpl.size)
              (by rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add])
              hU.2.2.2.2.2.2 (Array.mkEmpty F.tpl.size)
          else
            prepareWMultiHiFE2Go fa fx at4 tP cTab (11 - K) ((1 <<< (11 - K)) - 1)
              (min t.1.size t.2) ((1 <<< F.hb) * F.xr) hMulti.2.2.2.2.1 F.tpl 0
              (Array.mkEmpty F.tpl.size)
        else
          prepareWFE2Go fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) (11 - K) ((1 <<< (11 - K)) - 1)
            (min t.1.size t.2) (min MHp.1.size MHp.2) (Nat.min_le_left _ _) (Nat.min_le_left _ _)
            ((1 <<< F.hb) * F.xr) F.tpl 0 (Array.mkEmpty F.tpl.size)) = W := by
      apply hW_eq
      split
      · rename_i hConst
        have hWconstU :
            (if hU : ((1 <<< (11 - K)) - 1) < 268435456 ∧ (min t.1.size t.2) < 268435456 ∧
                ((1 <<< F.hb) * F.xr) < 268435456 ∧ tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
              let cHi := MHp.1[((1 <<< F.hb) * F.xr) >>> (11 - K)]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
              let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
              let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
              let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
              let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
              prepareWConstHiFE2UGo fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2)
                ((1 <<< F.hb) * F.xr) (USize.ofNat ((1 <<< (11 - K)) - 1)) (USize.ofNat (min t.1.size t.2))
                (USize.ofNat ((1 <<< F.hb) * F.xr)) hU.1 hU.2.1 hU.2.2.1 rfl rfl rfl
                hConst.2.2.2.1 hU.2.2.2.1 F.tpl 0 (USize.ofNat F.tpl.size)
                (by rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add])
                hU.2.2.2.2 (Array.mkEmpty F.tpl.size)
            else
              let cHi := MHp.1[((1 <<< F.hb) * F.xr) >>> (11 - K)]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
              let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
              let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
              let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
              let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
              prepareWConstHiFE2Go fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2)
                ((1 <<< F.hb) * F.xr) hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)) =
            (let cHi := MHp.1[((1 <<< F.hb) * F.xr) >>> (11 - K)]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
             let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
             let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
             let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
             let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
             prepareWConstHiFE2Go fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2)
               ((1 <<< F.hb) * F.xr) hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)) := by
          split
          · rename_i hU
            have hsz : (USize.ofNat F.tpl.size).toNat = F.tpl.size := usize_toNat_ofNat_lt F.tpl.size (by omega)
            rw [prepareWConstHiFE2UGo_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU.1 hU.2.1 hU.2.2.1
              rfl rfl rfl hConst.2.2.2.1 hU.2.2.2.1 F.tpl hU.2.2.2.2
              F.tpl.size 0 (USize.ofNat F.tpl.size)
              (by rw [USize.toNat_zero, hsz, Nat.zero_add]) _ hsz,
              USize.toNat_zero]
          · rfl
        rw [hWconstU, prepareWConstHiFE2Go_eq fa at4 m t MHp tP K (11 - K) ((1 <<< (11 - K)) - 1)
          (min t.1.size t.2) (min MHp.1.size MHp.2) F.hb ((1 <<< F.hb) * F.xr)
          hConst.1 rfl rfl (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
          hConst.2.2.2.1 (fun j hj => htP j hj (Nat.lt_of_lt_of_le hj hConst.2.2.2.1))
          hConst.2.2.1 hConst.2.1 hat4 hConst.2.2.2.2 F.tpl htpl ⟨F.xr, rfl⟩
          F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
        simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, hxo_pow]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
          Option.getD_some, Array.getElem_toList]; rfl
      · split
        · rename_i hMulti
          have hcTabEq : mkCTabGo at4 MHp.1 (((1 <<< F.hb) * F.xr) >>> (11 - K)) (1 <<< (F.hb - (11 - K))) 0
                hMulti.2.2.2.2.2 (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _))
                (Array.mkEmpty (4 * (1 <<< (F.hb - (11 - K))))) =
              Array.ofFn (n := 4 * (1 <<< (F.hb - (11 - K)))) fun q =>
                prepareGatherFactor (mulE (at4[q.1 % 4]'(by omega))
                  (MHp.1[(((1 <<< F.hb) * F.xr) >>> (11 - K)) + (q.1 / 4)]'(by
                    have hq : q.1 / 4 < 1 <<< (F.hb - (11 - K)) := Nat.div_lt_of_lt_mul (by omega)
                    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _)
                      (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _))))) :=
            mkCTabGo_eq_ofFn at4 MHp.1 (((1 <<< F.hb) * F.xr) >>> (11 - K)) (1 <<< (F.hb - (11 - K)))
              hMulti.2.2.2.2.2 (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _))
          have hWmultiU :
              (let numHi := 1 <<< (F.hb - (11 - K))
               let cTab := mkCTabGo at4 MHp.1 (((1 <<< F.hb) * F.xr) >>> (11 - K)) numHi 0
                 hMulti.2.2.2.2.2 (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _))
                 (Array.mkEmpty (4 * numHi))
               if hU : 11 - K < 32 ∧ ((1 <<< (11 - K)) - 1) < 268435456 ∧
                   min t.1.size t.2 < 268435456 ∧ (1 <<< F.hb) * F.xr < 268435456 ∧
                   cTab.size < 1073741824 ∧ tP.size < 1073741824 ∧ F.tpl.size < 1073741824 then
                 prepareWMultiHiFE2UGo fa fx at4 tP cTab (11 - K) ((1 <<< (11 - K)) - 1)
                   (min t.1.size t.2) ((1 <<< F.hb) * F.xr)
                   (USize.ofNat (11 - K)) (USize.ofNat ((1 <<< (11 - K)) - 1))
                   (USize.ofNat (min t.1.size t.2)) (USize.ofNat ((1 <<< F.hb) * F.xr))
                   (USize.ofNat cTab.size)
                   hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1 rfl rfl rfl rfl rfl hU.2.2.2.2.1
                   hMulti.2.2.2.2.1 hU.2.2.2.2.2.1 F.tpl 0 (USize.ofNat F.tpl.size)
                   (by rw [USize.toNat_zero, usize_toNat_ofNat_lt F.tpl.size (by omega), Nat.zero_add])
                   hU.2.2.2.2.2.2 (Array.mkEmpty F.tpl.size)
               else
                 prepareWMultiHiFE2Go fa fx at4 tP cTab (11 - K) ((1 <<< (11 - K)) - 1)
                   (min t.1.size t.2) ((1 <<< F.hb) * F.xr) hMulti.2.2.2.2.1 F.tpl 0
                   (Array.mkEmpty F.tpl.size)) =
              (let numHi := 1 <<< (F.hb - (11 - K))
               let cTab := Array.ofFn (n := 4 * numHi) fun q =>
                 prepareGatherFactor (mulE (at4[q.1 % 4]'(by omega))
                   (MHp.1[(((1 <<< F.hb) * F.xr) >>> (11 - K)) + (q.1 / 4)]'(by
                     have hq : q.1 / 4 < numHi := Nat.div_lt_of_lt_mul (by omega)
                     exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _)
                       (Nat.le_trans hMulti.2.2.2.1 (Nat.min_le_left _ _)))))
               prepareWMultiHiFE2Go fa fx at4 tP cTab (11 - K) ((1 <<< (11 - K)) - 1)
                 (min t.1.size t.2) ((1 <<< F.hb) * F.xr) hMulti.2.2.2.2.1 F.tpl 0
                 (Array.mkEmpty F.tpl.size)) := by
            dsimp only
            split
            · rename_i hU
              have hsz : (USize.ofNat F.tpl.size).toNat = F.tpl.size := usize_toNat_ofNat_lt F.tpl.size (by omega)
              rw [prepareWMultiHiFE2UGo_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1
                rfl rfl rfl rfl rfl hU.2.2.2.2.1 hMulti.2.2.2.2.1 hU.2.2.2.2.2.1 F.tpl hU.2.2.2.2.2.2
                F.tpl.size 0 (USize.ofNat F.tpl.size)
                (by rw [USize.toNat_zero, hsz, Nat.zero_add]) _ hsz,
                USize.toNat_zero, hcTabEq]
            · rw [hcTabEq]
          rw [hWmultiU, prepareWMultiHiFE2Go_eq fa at4 m t MHp tP K (11 - K) ((1 <<< (11 - K)) - 1)
            (min t.1.size t.2) (min MHp.1.size MHp.2) F.hb ((1 <<< F.hb) * F.xr)
            hMulti.1 rfl rfl hMulti.2.1 (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
            hMulti.2.2.2.2.1 (fun j hj => htP j hj (Nat.lt_of_lt_of_le hj hMulti.2.2.2.2.1))
            hMulti.2.2.1 hMulti.2.2.2.1 hat4 hMulti.2.2.2.2.2 F.tpl htpl ⟨F.xr, rfl⟩
            F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
          simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, hxo_pow]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
            Option.getD_some, Array.getElem_toList]; rfl
        · rw [prepareWFE2Go_eq fa at4 m t MHp tP MHP K (min t.1.size t.2) (min MHp.1.size MHp.2)
            (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
            htP hMHP ((1 <<< F.hb) * F.xr) F.tpl hat4 F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
          simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, hxo_pow]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
            Option.getD_some, Array.getElem_toList]; rfl
    unfold SRunF.initS8CS SRunF.initS8
    dsimp only
    rw [dite_eq_left hp0]
    rw [hW0, initCsVsZeroPGo_eq]
    have hker0 : kerF (m.take F.p) = #[1] := by simp [hp0, kerF]
    apply Array.ext (by simp)
    intro i hi1 hi2
    have hi : i < F.grp.size := by simpa using hi2
    simp only [Array.getElem_map, Array.getElem_range]
    have hcs : (F.grp.map (·.1)).getD i 0 = F.grp[i].1 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
    have hvs : (F.grp.map fun g =>
        (g.2.toList.map fun ek => if ek.2 = 0 then W.getD ek.1 0 else 0).sum).getD i 0 =
        (F.grp[i].2.toList.map fun ek => if ek.2 = 0 then W.getD ek.1 0 else 0).sum := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
    rw [hcs, hvs]
    congr 1
    rw [sumArrU_eq]
    congr 1
    refine List.map_congr_left fun ek _ => ?_
    rw [fin_m2U_eq, hker0]
    have hWek : W.getD ek.1 0 = (F.tpl.map fun tp => mulE tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))).getD ek.1 0 := by
      congr 1; apply Array.ext (by simp [W]) (fun j hj1 _ => by simp [W, mul1_eq, mulE_eq])
    rw [hWek]
    by_cases hek2 : ek.2 = 0
    · simp [hek2]
    · simp [hek2, Array.getD_eq_getD_getElem?]
  · have hL : (if (ka.getD F.p (#[], 0)).1.size = 2 ^ F.p then (ka.getD F.p (#[], 0)).1 else kerF (m.take F.p)) =
        kerF (m.take F.p) := by
      rcases hka F.p with h | h
      · rw [h]; split <;> rfl
      · rw [h]
        have hne : (0 : ℕ) ≠ 2 ^ F.p := Nat.ne_of_lt (Nat.two_pow_pos F.p)
        simp [hne]
    have hLP : (if (kaP.getD F.p #[]).size = 2 ^ F.p then kaP.getD F.p #[] else
        prepareGather (if (ka.getD F.p (#[], 0)).1.size = 2 ^ F.p then (ka.getD F.p (#[], 0)).1 else kerF (m.take F.p)).size
          fun i => (if (ka.getD F.p (#[], 0)).1.size = 2 ^ F.p then (ka.getD F.p (#[], 0)).1 else kerF (m.take F.p)).getD i 0) =
        prepareGather (kerF (m.take F.p)).size fun i => (kerF (m.take F.p)).getD i 0 := by
      rw [hL, hkaP F.p]
      dsimp only
      rcases hka F.p with h | h
      · rw [h]
        by_cases hsz : (kerF (m.take F.p)).size = 2 ^ F.p
        · simp [hsz, prepareGather_eq_ofFn]
        · simp [prepareGather_eq_ofFn]
      · rw [h]
        simp [Nat.ne_of_lt (Nat.two_pow_pos F.p), prepareGather_eq_ofFn]
    have hWP : (if hConst : K ≤ 11 ∧ ((1 <<< F.hb) * F.xr &&& ((1 <<< (11 - K)) - 1)) + (1 <<< F.hb) ≤ min (1 <<< (11 - K)) (min t.1.size t.2) ∧
            ((1 <<< F.hb) * F.xr) >>> (11 - K) < min MHp.1.size MHp.2 ∧
            min t.1.size t.2 ≤ tP.size ∧ 4 ≤ at4.size then
          let cHi := MHp.1[((1 <<< F.hb) * F.xr) >>> (11 - K)]'(Nat.lt_of_lt_of_le hConst.2.2.1 (Nat.min_le_left _ _))
          let c0 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi)
          let c1 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi)
          let c2 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi)
          let c3 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi)
          prepareWConstHiGo fa fx at4 tP c0 c1 c2 c3 cHi ((1 <<< (11 - K)) - 1) (min t.1.size t.2) ((1 <<< F.hb) * F.xr)
            hConst.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
        else if hTwoHi : K ≤ 11 ∧ 1 <<< F.hb ≤ 1 <<< (11 - K) ∧ 1 <<< (11 - K) ≤ min t.1.size t.2 ∧
            (((1 <<< F.hb) * F.xr) >>> (11 - K)) + 1 < min MHp.1.size MHp.2 ∧
            min t.1.size t.2 ≤ tP.size ∧ 4 ≤ at4.size then
          let h0 := ((1 <<< F.hb) * F.xr) >>> (11 - K)
          let cHi0 := MHp.1[h0]'(Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hTwoHi.2.2.2.1) (Nat.min_le_left _ _))
          let cHi1 := MHp.1[h0 + 1]'(Nat.lt_of_lt_of_le hTwoHi.2.2.2.1 (Nat.min_le_left _ _))
          let c00 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi0)
          let c01 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi0)
          let c02 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi0)
          let c03 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi0)
          let c10 := prepareGatherFactor (mulE (at4[0]'(by omega)) cHi1)
          let c11 := prepareGatherFactor (mulE (at4[1]'(by omega)) cHi1)
          let c12 := prepareGatherFactor (mulE (at4[2]'(by omega)) cHi1)
          let c13 := prepareGatherFactor (mulE (at4[3]'(by omega)) cHi1)
          prepareW2HiGo fa fx at4 tP c00 c01 c02 c03 c10 c11 c12 c13 cHi0 cHi1 h0 (11 - K) ((1 <<< (11 - K)) - 1)
            (min t.1.size t.2) ((1 <<< F.hb) * F.xr) hTwoHi.2.2.2.2.1 F.tpl 0 (Array.mkEmpty F.tpl.size)
        else
          prepareWGo fa fx at4 t.1 tP MHp.1 MHP (decide (K ≤ 11)) (11 - K) ((1 <<< (11 - K)) - 1)
            (min t.1.size t.2) (min MHp.1.size MHp.2) (Nat.min_le_left _ _) (Nat.min_le_left _ _)
            ((1 <<< F.hb) * F.xr) F.tpl 0 (Array.mkEmpty F.tpl.size)) =
        prepareGather F.tpl.size fun i =>
          let tp := F.tpl.getD i default
          mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr))) := by
      apply Array.ext'
      rw [prepareGather_eq_ofFn]
      split
      · rename_i hConst
        rw [prepareWConstHiGo_eq fa at4 m t MHp tP K (11 - K) ((1 <<< (11 - K)) - 1)
          (min t.1.size t.2) (min MHp.1.size MHp.2) F.hb ((1 <<< F.hb) * F.xr)
          hConst.1 rfl rfl (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
          hConst.2.2.2.1 (fun j hj => htP j hj (Nat.lt_of_lt_of_le hj hConst.2.2.2.1))
          hConst.2.2.1 hConst.2.1 hat4 hConst.2.2.2.2 F.tpl htpl ⟨F.xr, rfl⟩
          F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
        simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn, hxo_pow]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
          Option.getD_some]
        rfl
      · split
        · rename_i hTwoHi
          rw [prepareW2HiGo_eq fa at4 m t MHp tP K (11 - K) ((1 <<< (11 - K)) - 1)
            (min t.1.size t.2) (min MHp.1.size MHp.2) F.hb ((1 <<< F.hb) * F.xr)
            hTwoHi.1 rfl rfl (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
            hTwoHi.2.2.2.2.1 (fun j hj => htP j hj (Nat.lt_of_lt_of_le hj hTwoHi.2.2.2.2.1))
            hTwoHi.2.2.2.1 hTwoHi.2.1 hTwoHi.2.2.1 hat4 hTwoHi.2.2.2.2.2 F.tpl htpl ⟨F.xr, rfl⟩
            F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
          simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn, hxo_pow]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
            Option.getD_some]
          rfl
        · rw [prepareWGo_eq fa at4 m t MHp tP MHP K (min t.1.size t.2) (min MHp.1.size MHp.2)
            (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
            htP hMHP ((1 <<< F.hb) * F.xr) F.tpl hat4 F.tpl.size 0 _ (Nat.sub_zero F.tpl.size) (Nat.zero_le _)]
          simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn, hxo_pow]
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1 : j < F.tpl.size),
            Option.getD_some]
          rfl
    unfold SRunF.initS8CS SRunF.initS8
    dsimp only
    rw [dite_eq_right hp0]
    rw [hLP, hWP, initCsVsGo_eq]
    set W2 := F.tpl.map fun tp => mulE tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < F.grp.size := by simpa using hi2
      simp only [Array.getElem_map, Array.getElem_range]
      have hcs : (F.grp.map (·.1)).getD i 0 = F.grp[i].1 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
      have hvs : (F.grp.map fun g => sumArrU g.2 fun ek =>
          multiplyGatherFactors ((prepareGather F.tpl.size fun j =>
              let tp := F.tpl.getD j default; mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))).getD ek.1 gf0)
            ((prepareGather (kerF (m.take F.p)).size fun j => (kerF (m.take F.p)).getD j 0).getD ek.2 gf0)).getD i 0 =
          sumArrU F.grp[i].2 fun ek => multiplyGatherFactors ((prepareGather F.tpl.size fun j =>
              let tp := F.tpl.getD j default; mul1 tp.1 (mulE (fa tp.2.1) (fx (tp.2.2 + 2 ^ F.hb * F.xr)))).getD ek.1 gf0)
            ((prepareGather (kerF (m.take F.p)).size fun j => (kerF (m.take F.p)).getD j 0).getD ek.2 gf0) := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
      rw [hcs, hvs]
      congr 1
      rw [sumArrU_eq, sumArrU_eq]
      congr 1
      refine List.map_congr_left fun ek _ => ?_
      rw [prepareGather_getD_fn, prepareGather_getD_default]
      by_cases hek : ek.1 < F.tpl.size
      · rw [ite_eq_left hek, multiplyGatherFactors_eq]
        simp only [W2, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hek,
          Option.map_some, Option.getD_some, mul1_eq, mulE_eq]
      · have hW0 : W2.getD ek.1 0 = 0 := by
          simp only [W2, Array.getD_eq_getD_getElem?, Array.getElem?_map,
            Array.getElem?_eq_none (Nat.le_of_not_lt hek), Option.map_none, Option.getD_none]
        rw [ite_eq_right hek, hW0]
        change (multiplyGatherFactors gf0 (prepareGatherFactor ((kerF (m.take F.p)).getD ek.2 0))).fin =
          (m2U 0 ((kerF (m.take F.p)).getD ek.2 0)).fin
        rw [show gf0 = prepareGatherFactor 0 from rfl, multiplyGatherFactors_eq]

@[specialize] private def hgGoCSShU (lo hi : ℕ → FE2) (loArr hiArr : @& Array FE2)
    (loLim hiLim sh mask : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (cs : @& Array ℕ) (vs : @& Array FE2) (hsz : cs.size = vs.size)
    (i : ℕ) (h : ℕ) (gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm : UInt64) : FE2 :=
  if hc : i < cs.size then
    let c := cs[i]
    let v := vs[i]'(by omega)
    let cHi := c >>> sh
    let cLo := c &&& mask
    let loV := if hlo : cLo < loLim then loArr[cLo]'(Nat.lt_of_lt_of_le hlo hLo) else lo cLo
    let tu := m2U v loV
    if cHi = h then
      hgGoCSShU lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz (i + 1) h
        (gl0 ^^^ tu.l0) (gl1 ^^^ tu.l1) (glm ^^^ tu.lm) (gh0 ^^^ tu.h0) (gh1 ^^^ tu.h1) (ghm ^^^ tu.hm)
        sl0 sl1 slm sh0 sh1 shm
    else
      let hiV := if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h
      let g := U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩
      let su := m2U hiV g
      hgGoCSShU lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz (i + 1) cHi
        tu.l0 tu.l1 tu.lm tu.h0 tu.h1 tu.hm
        (sl0 ^^^ su.l0) (sl1 ^^^ su.l1) (slm ^^^ su.lm) (sh0 ^^^ su.h0) (sh1 ^^^ su.h1) (shm ^^^ su.hm)
  else
    let hiV := if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h
    let g := U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩
    (U6.add ⟨sl0, sl1, slm, sh0, sh1, shm⟩ (m2U hiV g)).fin
termination_by cs.size - i

private theorem hgGoCSShU_eq (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh mask : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (hMask : mask = (1 <<< sh) - 1)
    (hloEq : ∀ j (hj : j < loLim), loArr[j]'(Nat.lt_of_lt_of_le hj hLo) = lo j)
    (hhiEq : ∀ j (hj : j < hiLim), hiArr[j]'(Nat.lt_of_lt_of_le hj hHi) = hi j)
    (cs : Array ℕ) (vs : Array FE2) (hsz : cs.size = vs.size) :
    ∀ (d i : ℕ) (h : ℕ) (gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm : UInt64), cs.size - i = d →
      hgGoCSShU lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz i h
          gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm =
        hgGoCS lo hi (1 <<< sh) cs vs i h
          (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin (U6.mk sl0 sl1 slm sh0 sh1 shm).fin
  | 0, i, h, gl0, gl1, glm, gh0, gh1, ghm, sl0, sl1, slm, sh0, sh1, shm, hd => by
    rw [hgGoCSShU, hgGoCS, dite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    by_cases hhi : h < hiLim
    · rw [dite_eq_left hhi, hhiEq h hhi, fin_add, fin_m2U_eq, ← mulE_eq]
    · rw [dite_eq_right hhi, fin_add, fin_m2U_eq, ← mulE_eq]
  | d + 1, i, h, gl0, gl1, glm, gh0, gh1, ghm, sl0, sl1, slm, sh0, sh1, shm, hd => by
    have his : i < cs.size := by omega
    have hiv : i < vs.size := by omega
    rw [hgGoCSShU, hgGoCS, dite_eq_left his, ite_eq_left his]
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
    · rw [ite_eq_left hceq, ite_eq_left hceq,
        hgGoCSShU_eq lo hi loArr hiArr loLim hiLim sh mask hLo hHi hMask hloEq hhiEq cs vs hsz
          d (i + 1) h _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
      have hg : U6.mk (gl0 ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l0)
          (gl1 ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l1)
          (glm ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).lm)
          (gh0 ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h0)
          (gh1 ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h1)
          (ghm ^^^ (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).hm) =
          (U6.mk gl0 gl1 glm gh0 gh1 ghm).add (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))) := rfl
      rw [hg, fin_add, fin_m2U_eq, ← mulE_eq]
    · rw [ite_eq_right hceq, ite_eq_right hceq]
      have hhiV : (if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h) = hi h := by
        by_cases hhi : h < hiLim
        · rw [dite_eq_left hhi, hhiEq h hhi]
        · rw [dite_eq_right hhi]
      rw [hhiV, hgGoCSShU_eq lo hi loArr hiArr loLim hiLim sh mask hLo hHi hMask hloEq hhiEq cs vs hsz
          d (i + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
      have ht : (U6.mk (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l0
          (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l1
          (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).lm
          (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h0
          (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h1
          (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).hm).fin =
          mulE (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh)) := by
        have hm : U6.mk (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l0
            (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).l1
            (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).lm
            (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h0
            (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).h1
            (m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh))).hm =
            m2U (vs.getD i 0) (lo (cs.getD i 0 % 1 <<< sh)) := rfl
        rw [hm, fin_m2U_eq, mulE_eq]
      have hs : U6.mk (sl0 ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).l0)
          (sl1 ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).l1)
          (slm ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).lm)
          (sh0 ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).h0)
          (sh1 ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).h1)
          (shm ^^^ (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin).hm) =
          (U6.mk sl0 sl1 slm sh0 sh1 shm).add (m2U (hi h) (U6.mk gl0 gl1 glm gh0 gh1 ghm).fin) := rfl
      rw [ht, hs, fin_add, fin_m2U_eq, ← mulE_eq]

@[specialize] private def hgGoCSShExactU (hi : ℕ → FE2) (loArr hiArr : @& Array FE2)
    (loLim hiLim sh mask : ℕ) (shU maskU : USize)
    (hsh : sh < 32) (hmask : mask < 1073741824) (hshU : shU = USize.ofNat sh) (hmU : maskU = USize.ofNat mask)
    (hMask : mask = (1 <<< sh) - 1) (hExact : 1 <<< sh ≤ loLim)
    (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (hLo32 : loArr.size < 1073741824) (hHi32 : hiArr.size < 1073741824)
    (cs : @& Array ℕ) (vs : @& Array FE2) (hsz : cs.size = vs.size) (hC32 : cs.size < 1073741824)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ cs.size) (h : ℕ)
    (gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    let g := U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩
    if hhi : h < hiLim then
      if hh32 : h < 1073741824 then
        have hhiU : (USize.ofNat h).toNat < hiArr.size := by
          rw [usize_toNat_ofNat_lt h (by omega)]; exact Nat.lt_of_lt_of_le hhi hHi
        (U6.add ⟨sl0, sl1, slm, sh0, sh1, shm⟩ (m2U (hiArr.uget (USize.ofNat h) hhiU) g)).fin
      else (U6.add ⟨sl0, sl1, slm, sh0, sh1, shm⟩ (m2U (hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi)) g)).fin
    else (U6.add ⟨sl0, sl1, slm, sh0, sh1, shm⟩ (m2U (hi h) g)).fin
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let c := cs.uget i (by omega)
    let v := vs.uget i (by omega)
    let cHi := c >>> sh
    let cLo := c &&& mask
    have hcLo_lt : cLo < loArr.size := by
      have hm : c &&& mask < 1 <<< sh := by
        rw [hMask, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt c (Nat.two_pow_pos sh)
      exact Nat.lt_of_lt_of_le hm (Nat.le_trans hExact hLo)
    let tu :=
      if hc32 : c < 1073741824 then
        let cLoU := USize.ofNat c &&& maskU
        have hcLoU_lt : cLoU.toNat < loArr.size := by
          have h1 : cLoU.toNat = c &&& mask := by
            rw [USize.toNat_and, usize_toNat_ofNat_lt c (by omega), hmU, usize_toNat_ofNat_lt mask (by omega)]
          rw [h1]; exact hcLo_lt
        m2U v (loArr.uget cLoU hcLoU_lt)
      else m2U v (loArr[cLo]'hcLo_lt)
    if cHi = h then
      hgGoCSShExactU hi loArr hiArr loLim hiLim sh mask shU maskU hsh hmask hshU hmU hMask hExact
        hLo hHi hLo32 hHi32 cs vs hsz hC32 (i + 1) (rem - 1) (by omega) h
        (gl0 ^^^ tu.l0) (gl1 ^^^ tu.l1) (glm ^^^ tu.lm) (gh0 ^^^ tu.h0) (gh1 ^^^ tu.h1) (ghm ^^^ tu.hm)
        sl0 sl1 slm sh0 sh1 shm
    else
      let g := U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩
      let su :=
        if hhi : h < hiLim then
          if hh32 : h < 1073741824 then
            have hhiU : (USize.ofNat h).toNat < hiArr.size := by
              rw [usize_toNat_ofNat_lt h (by omega)]; exact Nat.lt_of_lt_of_le hhi hHi
            m2U (hiArr.uget (USize.ofNat h) hhiU) g
          else m2U (hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi)) g
        else m2U (hi h) g
      hgGoCSShExactU hi loArr hiArr loLim hiLim sh mask shU maskU hsh hmask hshU hmU hMask hExact
        hLo hHi hLo32 hHi32 cs vs hsz hC32 (i + 1) (rem - 1) (by omega) cHi
        tu.l0 tu.l1 tu.lm tu.h0 tu.h1 tu.hm
        (sl0 ^^^ su.l0) (sl1 ^^^ su.l1) (slm ^^^ su.lm) (sh0 ^^^ su.h0) (sh1 ^^^ su.h1) (shm ^^^ su.hm)
termination_by rem.toNat

private theorem hgGoCSShExactU_eq (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh mask : ℕ) (shU maskU : USize)
    (hsh : sh < 32) (hmask : mask < 1073741824) (hshU : shU = USize.ofNat sh) (hmU : maskU = USize.ofNat mask)
    (hMask : mask = (1 <<< sh) - 1) (hExact : 1 <<< sh ≤ loLim)
    (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (hLo32 : loArr.size < 1073741824) (hHi32 : hiArr.size < 1073741824)
    (cs : Array ℕ) (vs : Array FE2) (hsz : cs.size = vs.size) (hC32 : cs.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = cs.size) (h : ℕ)
      (gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm : UInt64), rem.toNat = d →
      hgGoCSShExactU hi loArr hiArr loLim hiLim sh mask shU maskU hsh hmask hshU hmU hMask hExact
          hLo hHi hLo32 hHi32 cs vs hsz hC32 i rem (by omega) h gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm =
        hgGoCSShU lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz i.toNat h
          gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem h gl0 gl1 glm gh0 gh1 ghm sl0 sl1 slm sh0 sh1 shm hd
    rw [hgGoCSShExactU, hgGoCSShU]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r]
      conv_rhs => rw [dite_eq_right (by omega)]
      dsimp only
      by_cases hhi : h < hiLim
      · rw [dite_eq_left hhi]
        conv_rhs => rw [dite_eq_left hhi]
        by_cases hh32 : h < 1073741824
        · rw [dite_eq_left hh32]
          dsimp only [Array.uget]
          have hhiU : (USize.ofNat h).toNat = h := usize_toNat_ofNat_lt h (by omega)
          simp only [hhiU]
        · rw [dite_eq_right hh32]
      · rw [dite_eq_right hhi]
        conv_rhs => rw [dite_eq_right hhi]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < cs.size by omega)]
      dsimp only [Array.uget]
      set c := cs[i.toNat]
      set v := vs[i.toNat]'(by omega)
      have hcLo_lim : c &&& mask < loLim := by
        have hm : c &&& mask < 1 <<< sh := by
          rw [hMask, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt c (Nat.two_pow_pos sh)
        exact Nat.lt_of_lt_of_le hm hExact
      have htu : (if hc32 : c < 1073741824 then
            let cLoU := USize.ofNat c &&& maskU
            have hcLoU_lt : cLoU.toNat < loArr.size := by
              have h1 : cLoU.toNat = c &&& mask := by
                rw [USize.toNat_and, usize_toNat_ofNat_lt c (by omega), hmU, usize_toNat_ofNat_lt mask (by omega)]
              rw [h1]; exact Nat.lt_of_lt_of_le hcLo_lim hLo
            m2U v (loArr.uget cLoU hcLoU_lt)
          else m2U v (loArr[c &&& mask]'(Nat.lt_of_lt_of_le hcLo_lim hLo))) =
          m2U v (if hlo : c &&& mask < loLim then loArr[c &&& mask]'(Nat.lt_of_lt_of_le hlo hLo) else lo (c &&& mask)) := by
        rw [dite_eq_left hcLo_lim]
        by_cases hc32 : c < 1073741824
        · rw [dite_eq_left hc32]
          dsimp only [Array.uget]
          have h1 : (USize.ofNat c &&& maskU).toNat = c &&& mask := by
            rw [USize.toNat_and, usize_toNat_ofNat_lt c (by omega), hmU, usize_toNat_ofNat_lt mask (by omega)]
          congr 2
        · rw [dite_eq_right hc32]
      dsimp only [Array.uget, c, v] at htu
      rw [htu]
      by_cases hceq : c >>> sh = h
      · rw [ite_eq_left hceq, ite_eq_left hceq,
          ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) h _ _ _ _ _ _ _ _ _ _ _ _ rfl, hi1]
      · rw [ite_eq_right hceq, ite_eq_right hceq]
        have hsu : (if hhi : h < hiLim then
              if hh32 : h < 1073741824 then
                have hhiU : (USize.ofNat h).toNat < hiArr.size := by
                  rw [usize_toNat_ofNat_lt h (by omega)]; exact Nat.lt_of_lt_of_le hhi hHi
                m2U (hiArr.uget (USize.ofNat h) hhiU) (U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩)
              else m2U (hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi)) (U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩)
            else m2U (hi h) (U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩)) =
            m2U (if hhi : h < hiLim then hiArr[h]'(Nat.lt_of_lt_of_le hhi hHi) else hi h)
              (U6.fin ⟨gl0, gl1, glm, gh0, gh1, ghm⟩) := by
          by_cases hhi : h < hiLim
          · rw [dite_eq_left hhi, dite_eq_left hhi]
            by_cases hh32 : h < 1073741824
            · rw [dite_eq_left hh32]
              dsimp only [Array.uget]
              have hhiU : (USize.ofNat h).toNat = h := usize_toNat_ofNat_lt h (by omega)
              simp only [hhiU]
            · rw [dite_eq_right hh32]
          · rw [dite_eq_right hhi, dite_eq_right hhi]
        dsimp only [Array.uget] at hsu
        rw [hsu, ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) (c >>> sh) _ _ _ _ _ _ _ _ _ _ _ _ rfl, hi1]

@[inline] private def hgGoCSFastU (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh M : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (le11 : Bool) (cs : Array ℕ) (vs : Array FE2) : FE2 :=
  if hsz : cs.size = vs.size then
    if le11 then
      let mask := (1 <<< sh) - 1
      if hEx : 1 <<< sh ≤ loLim ∧ sh < 32 ∧ mask < 1073741824 ∧
          loArr.size < 1073741824 ∧ hiArr.size < 1073741824 ∧ cs.size < 1073741824 then
        have hrem : (0 : USize).toNat + (USize.ofNat cs.size).toNat ≤ cs.size := by
          rw [USize.toNat_zero, usize_toNat_ofNat_lt cs.size (by omega), Nat.zero_add]
        hgGoCSShExactU hi loArr hiArr loLim hiLim sh mask (USize.ofNat sh) (USize.ofNat mask)
          hEx.2.1 hEx.2.2.1 rfl rfl rfl hEx.1 hLo hHi hEx.2.2.2.1 hEx.2.2.2.2.1 cs vs hsz hEx.2.2.2.2.2
          0 (USize.ofNat cs.size) hrem 0 0 0 0 0 0 0 0 0 0 0 0 0
      else
        hgGoCSShU lo hi loArr hiArr loLim hiLim sh mask hLo hHi cs vs hsz 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    else
      hgGoCS lo hi M cs vs 0 0 0 0
  else
    hgGoCS lo hi M cs vs 0 0 0 0

private theorem hgGoCSFastU_eq (lo hi : ℕ → FE2) (loArr hiArr : Array FE2)
    (loLim hiLim sh M : ℕ) (hLo : loLim ≤ loArr.size) (hHi : hiLim ≤ hiArr.size)
    (le11 : Bool) (hM : le11 = true → M = 1 <<< sh)
    (hloEq : le11 = true → ∀ j (hj : j < loLim), loArr[j]'(Nat.lt_of_lt_of_le hj hLo) = lo j)
    (hhiEq : le11 = true → ∀ j (hj : j < hiLim), hiArr[j]'(Nat.lt_of_lt_of_le hj hHi) = hi j)
    (cs : Array ℕ) (vs : Array FE2) :
    hgGoCSFastU lo hi loArr hiArr loLim hiLim sh M hLo hHi le11 cs vs =
      hgGoCS lo hi M cs vs 0 0 0 0 := by
  unfold hgGoCSFastU
  split
  · rename_i hsz
    by_cases h11 : le11 = true
    · rw [ite_eq_left h11]
      have hU : (if hEx : 1 <<< sh ≤ loLim ∧ sh < 32 ∧ (1 <<< sh) - 1 < 1073741824 ∧
              loArr.size < 1073741824 ∧ hiArr.size < 1073741824 ∧ cs.size < 1073741824 then
            hgGoCSShExactU hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1)
              (USize.ofNat sh) (USize.ofNat ((1 <<< sh) - 1)) hEx.2.1 hEx.2.2.1 rfl rfl rfl hEx.1
              hLo hHi hEx.2.2.2.1 hEx.2.2.2.2.1 cs vs hsz hEx.2.2.2.2.2
              0 (USize.ofNat cs.size)
              (by rw [USize.toNat_zero, usize_toNat_ofNat_lt cs.size (by omega), Nat.zero_add])
              0 0 0 0 0 0 0 0 0 0 0 0 0
          else
            hgGoCSShU lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1) hLo hHi cs vs hsz
              0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
          hgGoCSShU lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1) hLo hHi cs vs hsz
            0 0 0 0 0 0 0 0 0 0 0 0 0 0 := by
        split
        · rename_i hEx
          have hcsz : (USize.ofNat cs.size).toNat = cs.size := usize_toNat_ofNat_lt cs.size (by omega)
          rw [hgGoCSShExactU_eq lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1)
            (USize.ofNat sh) (USize.ofNat ((1 <<< sh) - 1)) hEx.2.1 hEx.2.2.1 rfl rfl rfl hEx.1
            hLo hHi hEx.2.2.2.1 hEx.2.2.2.2.1 cs vs hsz hEx.2.2.2.2.2
            cs.size 0 (USize.ofNat cs.size) (by rw [USize.toNat_zero, hcsz, Nat.zero_add]) _ _ _ _ _ _ _ _ _ _ _ _ _ hcsz,
            USize.toNat_zero]
        · rfl
      rw [hU, hgGoCSShU_eq lo hi loArr hiArr loLim hiLim sh ((1 <<< sh) - 1) hLo hHi rfl
        (hloEq h11) (hhiEq h11) cs vs hsz _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl,
        show (U6.mk 0 0 0 0 0 0).fin = 0 from fin_zero, hM h11]
    · rw [ite_eq_right h11]
  · rfl

section AlignedRuns
open Lvm Lvm.E2V Lvm.Typed Lvm.Typed.K Lvm.Typed.KT

-- An aligned stride-one run never generates a carry across the block.
-- Its low-bit weight is independent of the starting block.
private def blockWeight (A B : ℕ → FE2) : List ℕ → FE2
  | [] => 1
  | k :: ks => mulE (1 + A k + B k) (blockWeight A B ks)

private theorem blockWeight_eq (A B g : ℕ → FE2) (ks : List ℕ) (c : ℕ)
    (hc : c % 2 ^ ks.length = 0) :
    auto_Tc 1 A B ks g c = blockWeight A B ks * g (c / 2 ^ ks.length) := by
  induction ks generalizing c with
  | nil => simp [auto_Tc, blockWeight]
  | cons k ks ih =>
    rw [List.length_cons, pow_succ'] at hc ⊢
    have hc' : c % 2 = 0 := by
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero hc))
    have ht : c / 2 % 2 ^ ks.length = 0 := by
      rw [← Nat.mod_mul_right_div_self, hc, Nat.zero_div]
    rw [auto_Tc, auto_T, blockWeight, mulE_eq, show (c+1)/2 = c/2 by omega, ih _ ht,
      ← Nat.div_div_eq_div_mul]
    simp only [auto_e, hc', show (c+1)%2 = 1 by omega, ite_true, ite_eq_right (by decide : ¬ (0:ℕ) = 1), kt_sub2]
    have h : (A k * B k) + (A k * B k) = 0 := by rw [← kt_sub2, sub_self]
    linear_combination h * blockWeight A B ks * g (c / 2 / 2 ^ ks.length)

private theorem block_sum (P : Pt2) (xs : Array ℕ) (cs : Array ℕ) (vs : Array FE2)
    (g : ℕ → FE2) (ha : cs.all (fun c => c % 2 ^ xs.size == 0) = true) :
    ((runAuto2B P xs 1 ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0))).toList.map
        fun cv => cv.2 * g cv.1).sum =
      blockWeight (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0) (List.range' 0 xs.size) *
      auto_S (cs.map (· / 2 ^ xs.size)) vs g := by
  rw [runAuto2B_eq, runAuto2_eqG]
  unfold runAutoG
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hn : [:xs.size].size = xs.size := by simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
  rw [hn, auto_out, auto_fold 1 (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0), auto_init,
    auto_out]
  unfold auto_S
  rw [Array.size_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hc := Array.all_eq_true.mp ha i hi'
  simp only [beq_iff_eq] at hc
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi',
    Option.map_some, Option.getD_some]
  rw [blockWeight_eq _ _ _ _ _ (by simpa using hc), List.length_range']
  ring

-- With zero stride the slot weights sum to one. The word weight
-- depends only on the starting address modulo the block size.
private def stationaryValues (P : Pt2) (n : ℕ) (cs : Array ℕ) (vs : Array FE2) : Array FE2 :=
  let tab := kerF ((List.range' 0 n).map fun i => P.ry.getD i 0)
  (Array.range cs.size).map fun i =>
    mulE (vs.getD i 0) (tab.getD (cs.getD i 0 % 2 ^ n) 0)

private theorem stationary_sum (P : Pt2) (xs : Array ℕ) (cs : Array ℕ) (vs : Array FE2)
    (g : ℕ → FE2) :
    ((runAuto2B P xs 0 ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0))).toList.map
        fun cv => cv.2 * g cv.1).sum =
      auto_S (cs.map (· / 2 ^ xs.size)) (stationaryValues P xs.size cs vs) g := by
  rw [runAuto2B_eq, runAuto2_eqG]
  unfold runAutoG
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hn : [:xs.size].size = xs.size := by simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
  rw [hn, auto_out, auto_fold 0 (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0), auto_init,
    auto_out]
  unfold auto_S
  rw [Array.size_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  let a := (List.range' 0 xs.size).map fun k => P.rx.getD (xs.getD k 0) 0
  let b := (List.range' 0 xs.size).map fun k => P.ry.getD k 0
  have ha := eqSum_one a
  rw [auto_listsum, show a.length = xs.size by simp [a]] at ha
  have hb : cs[i] % 2 ^ xs.size < 2 ^ b.length := by
    simpa [b] using Nat.mod_lt cs[i] (show 0 < 2 ^ xs.size by positivity)
  rw [auto_Tc_eq]
  simp only [stationaryValues, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem (show i < (Array.range cs.size).size by simpa),
    Array.getElem_range, Option.map_some, Option.getD_some, zero_mul, add_zero, eqWG_eqAtF,
    ← Finset.sum_mul, mulE_eq]
  have hk := kerF_getD b _ hb
  simp only [Array.getD_eq_getD_getElem?] at hk ha
  simp only [a, b, Array.getD_eq_getD_getElem?] at ha hk
  rw [ha, hk, one_mul, mul_assoc]



-- Two adjacent starting addresses share the slot interpolation. Stride
-- two shifts each slot bit onto the next word bit, leaving only the last
-- slot bit to select a high word.
private def adjacent (A B g : ℕ → FE2) (q k : ℕ) : List ℕ → FE2
  | [] => let v := g q
          v + mulE (A k) (v + g (q + 1))
  | j :: js => mulE (1 + A k + B j) (adjacent A B g q j js)

private theorem adjacent_eq (A B g : ℕ → FE2) (q k : ℕ) (ks : List ℕ) (d : ℕ) (hd : d < 2) :
    auto_Tc 2 A B (k :: ks) g (q * 2 ^ (ks.length + 1) + d) =
      auto_e (B k) d * adjacent A B g q k ks := by
  induction ks generalizing k d with
  | nil =>
    simp only [List.length_nil, zero_add, pow_one, auto_Tc, auto_T, adjacent, mulE_eq,
      show (q*2+d)/2 = q by omega, show (q*2+d+2)/2 = q+1 by omega, auto_e,
      show (q*2+d)%2 = d%2 by omega, show (q*2+d+2)%2 = d%2 by omega, kt_sub2]
    ring
  | cons j js ih =>
    let z := q * 2 ^ (js.length + 1)
    rw [List.length_cons, pow_succ _ (js.length+1), ← Nat.mul_assoc]
    change auto_Tc 2 A B (k::j::js) g (z*2+d) = _
    rw [auto_Tc, auto_T, show (z*2+d)/2 = z+0 by omega, show (z*2+d+2)/2 = z+1 by omega,
      ih j 0 (by decide), ih j 1 (by decide), adjacent, mulE_eq]
    simp only [auto_e, show (z*2+d)%2 = d%2 by omega, show (z*2+d+2)%2 = d%2 by omega,
      show (0:ℕ)%2 = 0 by decide, show (1:ℕ)%2 = 1 by decide, ite_true,
      ite_eq_right (by decide : ¬ (0:ℕ) = 1), kt_sub2]
    have h : (A k * B j) + (A k * B j) = 0 := by rw [← kt_sub2, sub_self]
    linear_combination h * (if d%2 = 1 then B k else 1 + B k) * adjacent A B g q j js

private def pairRun (P : Pt2) (xs : Array ℕ) (cs : Array ℕ) (vs : Array FE2) (g : ℕ → FE2) : FE2 :=
  let v := vs.getD 0 0
  let value := v + mulE (P.ry.getD 0 0) (v + vs.getD 1 0)
  mulE value (adjacent (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0)
    g (cs.getD 0 0 / 2 ^ xs.size) 0 (List.range' 1 (xs.size - 1)))

private theorem pairRun_eq (P : Pt2) (xs : Array ℕ) (cs : Array ℕ) (vs : Array FE2)
    (g : ℕ → FE2) (hn : 0 < xs.size) (hs : cs.size = 2)
    (hc : cs.getD 0 0 % 2 ^ xs.size = 0) (hp : cs.getD 1 0 = cs.getD 0 0 + 1) :
    ((runAuto2B P xs 2 ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0))).toList.map
        fun cv => cv.2 * g cv.1).sum = pairRun P xs cs vs g := by
  rw [runAuto2B_eq, runAuto2_eqG]
  unfold runAutoG
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hr : [:xs.size].size = xs.size := by simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
  rw [hr, auto_out, auto_fold 2 (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0), auto_init,
    auto_out]
  let q := cs.getD 0 0 / 2 ^ xs.size
  let A := fun k => P.rx.getD (xs.getD k 0) 0
  let B := fun k => P.ry.getD k 0
  have hw (d : ℕ) (hd : d < 2) := adjacent_eq A B g q 0 (List.range' 1 (xs.size-1)) d hd
  have hq : q * 2 ^ xs.size = cs.getD 0 0 := by
    unfold q
    rw [Nat.mul_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc)]
  have he : List.range' 0 xs.size = 0 :: List.range' 1 (xs.size - 1) := by
    cases t : xs.size with
    | zero => omega
    | succ k => rw [List.range'_succ]; rfl
  simp only [List.length_range', Nat.sub_add_cancel hn, hq, ← he] at hw
  have h0 := hw 0 (by decide)
  rw [Nat.add_zero] at h0
  unfold auto_S
  rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp, h0, hw 1 (by decide)]
  simp only [pairRun, auto_e, A, B, q, kt_sub2, mulE_eq, Nat.zero_mod, Nat.mod_eq_of_lt (by decide : 1 < 2),
    ite_true, ite_eq_right (by decide : ¬ (0:ℕ) = 1)]
  ring

@[inline] private def runBlocks (tabs : Array (Array StepPre)) (P : Pt2)
    (p n R : ℕ) (cs : Array ℕ) (vs : Array FE2) (g : ℕ → FE2) (finish : Array ℕ → Array FE2 → FE2) : FE2 :=
  if R = 2 ∧ 0 < n ∧ n ≤ 20 ∧ cs.size = 2 ∧ cs.getD 0 0 % 2 ^ n = 0 ∧ cs.getD 1 0 = cs.getD 0 0 + 1 then
    pairRun P ((Array.range n).map (p + ·)) cs vs g
  else if R = 0 ∧ 0 < n ∧ n ≤ 6 ∧ 16 ≤ cs.size then
    finish (cs.map (· / 2 ^ n)) (stationaryValues P n cs vs)
  else if R = 1 ∧ 0 < n ∧ n ≤ 20 ∧ 8 ≤ cs.size ∧ cs.all (fun c => c % 2 ^ n == 0) = true then
    let xs := (Array.range n).map (p + ·)
    let w := blockWeight (fun k => P.rx.getD (xs.getD k 0) 0) (fun k => P.ry.getD k 0) (List.range' 0 n)
    mulE w (finish (cs.map (· / 2 ^ n)) vs)
  else
    let (keys, vals) := runAuto2BCSPre tabs P p n R cs vs
    finish keys vals

private theorem runBlocks_eq (m b : List FE2) (p n R : ℕ) (cs : Array ℕ) (vs : Array FE2)
    (finish : Array ℕ → Array FE2 → FE2) (lo hi : ℕ → FE2) (M : ℕ)
    (hs : cs.size = vs.size)
    (hf : ∀ c v, finish c v = hgGoCS lo hi M c v 0 0 0 0) :
    runBlocks (mkStepTabs m b) ⟨#[], m.toArray, b.toArray⟩ p n R cs vs (fun z => lo (z % M) * hi (z / M)) finish =
    hgGo lo hi M (runAuto2B ⟨#[], m.toArray, b.toArray⟩ ((Array.range n).map (p + ·)) R
        ((Array.range cs.size).map fun i => (cs.getD i 0, vs.getD i 0))).toList 0 0 0 := by
  unfold runBlocks
  split
  · rename_i h
    obtain ⟨rfl, hn, _, hsz, hc, hp⟩ := h
    rw [hgGo_eq, mul_zero, add_zero, zero_add]
    exact (pairRun_eq _ _ _ _ (fun z => lo (z % M) * hi (z / M)) (by simpa) hsz (by simpa using hc) hp).symm
  split
  · rename_i h
    obtain ⟨rfl, _, _, _⟩ := h
    let xs := (Array.range n).map (p + ·)
    have hx : xs.size = n := by simp [xs]
    have he := stationary_sum ⟨#[], m.toArray, b.toArray⟩ xs cs vs
      (fun z => lo (z % M) * hi (z / M))
    rw [hx] at he
    rw [hf, hgGoCS_eq, hgGo_eq, hgGo_eq]
    simp only [mul_zero, add_zero, zero_add]
    rw [← auto_out] at he
    exact he.symm
  split
  · rename_i h
    obtain ⟨rfl, _, _, _, ha⟩ := h
    let xs := (Array.range n).map (p + ·)
    have hx : xs.size = n := by simp [xs]
    have he := block_sum ⟨#[], m.toArray, b.toArray⟩ xs cs vs
      (fun z => lo (z % M) * hi (z / M)) (by rwa [hx])
    rw [hx] at he
    rw [hf, hgGoCS_eq, hgGo_eq, hgGo_eq, mulE_eq]
    simp only [mul_zero, add_zero, zero_add]
    rw [← auto_out] at he
    exact he.symm
  · dsimp only
    rw [hf, hgGoCS_eq, runAuto2BCSPre_eq, runAuto2BCS_eq _ _ _ _ _ _ hs]

end AlignedRuns

/-- PHIV8: zero-alloc `SRunF.valGS8K` via `initS8CS` + `runAuto2BCSPre` + `hgGoCSFastU`.
Marked `@[noinline]` so it compiles once instead of 4×6,500 lines across `PT.kval8P` callers. -/
@[noinline] def SRunF.valGS8KP (F : @& SRunF) (fa : ℕ → FE2) (at4 : @& Array FE2)
    (fx : ℕ → FE2) (t : @& Array FE2 × ℕ) (tP : @& Array GatherFactor)
    (MHp : @& Array FE2 × ℕ) (MHP : @& Array GatherFactor) (lo hi : ℕ → FE2)
    (loTab BHp : @& Array FE2 × ℕ) (M : ℕ)
    (m : @& List FE2) (ka : @& Array (Array FE2 × ℕ)) (kaP : @& Array (Array GatherFactor))
    (stepTabs : @& Array (Array StepPre)) (pt2 : @& KT.Pt2) : FE2 :=
  let (cs0, vs0) := F.initS8CS fa fx at4 t tP MHp MHP m ka kaP
  runBlocks stepTabs pt2 F.p F.n F.R cs0 vs0 (fun z => lo (z % M) * hi (z / M)) fun cs vs =>
  hgGoCSFastU lo hi loTab.1 BHp.1 (min loTab.1.size loTab.2) (min BHp.1.size BHp.2) (11 - F.n) M
    (Nat.min_le_left _ _) (Nat.min_le_left _ _) (decide (F.n ≤ 11)) cs vs

theorem SRunF.valGS8KP_eq (F : SRunF) (fa : ℕ → FE2) (at4 : Array FE2)
    (t : Array FE2 × ℕ) (tP : Array GatherFactor) (MHp : Array FE2 × ℕ) (MHP : Array GatherFactor)
    (lo hi : ℕ → FE2) (loTab BHp : Array FE2 × ℕ) (M : ℕ)
    (m b : List FE2) (ka : Array (Array FE2 × ℕ)) (kaP : Array (Array GatherFactor))
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[])
    (hkaP : ∀ k, kaP.getD k #[] =
      (let tk := (ka.getD k (#[], 0)).1
       if tk.size = 0 then #[] else prepareGather tk.size fun i => tk.getD i 0))
    (htP : ∀ j (hj : j < min t.1.size t.2) (hjp : j < tP.size),
      tP[j] = prepareGatherFactor (t.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))))
    (hMHP : ∀ j (hj : j < min MHp.1.size MHp.2) (hjp : j < MHP.size),
      MHP[j] = prepareGatherFactor (MHp.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))))
    (htpl : ∀ tp ∈ F.tpl.toList, tp.2.2 < 2 ^ F.hb)
    (hM : decide (F.n ≤ 11) = true → M = 1 <<< (11 - F.n))
    (hloEq : decide (F.n ≤ 11) = true → ∀ j (hj : j < min loTab.1.size loTab.2),
      loTab.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)) = lo j)
    (hhiEq : decide (F.n ≤ 11) = true → ∀ j (hj : j < min BHp.1.size BHp.2),
      BHp.1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)) = hi j) :
    let K := F.p + F.n
    let fx := sufTsBit m t MHp K (11 - K) ((1 <<< (11 - K)) - 1)
    F.valGS8KP fa at4 fx t tP MHp MHP lo hi loTab BHp M m ka kaP (mkStepTabs m b) ⟨#[], m.toArray, b.toArray⟩ =
      F.valGS8 fa fx lo hi M m b := by
  intro K fx
  unfold SRunF.valGS8KP SRunF.valGS8
  dsimp only
  have hsz : (F.initS8CS fa fx at4 t tP MHp MHP m ka kaP).1.size =
      (F.initS8CS fa fx at4 t tP MHp MHP m ka kaP).2.size := by
    dsimp only [SRunF.initS8CS]
    by_cases hp0 : F.p = 0
    · rw [dite_eq_left hp0, initCsVsZeroPGo_eq]; simp
    · rw [dite_eq_right hp0, initCsVsGo_eq]; simp
  rw [runBlocks_eq _ _ _ _ _ _ _ _ lo hi M hsz
    (fun c v => hgGoCSFastU_eq _ _ _ _ _ _ _ _ _ _ _ hM hloEq hhiEq c v),
    F.initS8CS_eq fa at4 t tP MHp MHP m ka kaP hat4 hka hkaP htP hMHP htpl]

/-- `sufT` with `2^(11 - K)` given. -/
theorem sufTs_eq (p : List FE2) (st : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K v : ℕ) :
    sufTs p st hi K (2 ^ (11 - K)) v = sufT p st hi K v := rfl

/-! ## Kernels by marginals

A kernel's marginal over its low (high) coordinates is the kernel of the other coordinates, since `eq` sums to `1`
over a cube (`sum_eqAtF`). The tables of the segments `m[K, 11)`, `m[K, 20)` (`K > 11`), `b[K, …)` and of the prefixes
`m[0, k)`, `b[1, k)` are therefore sums of the shared kernels `K11`, `MH`, `B11`, `BH`, `B12` (word `xor`s), not
`2^(len+1)` products each. -/

/-- `⟨r, i⟩ + Σ_{j<c} T[s + d·j]`, on the words. -/
def kSumSt (T : Array FE2) (s d : ℕ) : ℕ → UInt64 → UInt64 → FE2
  | 0, r, i => ⟨⟨r⟩, ⟨i⟩⟩
  | c + 1, r, i =>
    let v := T.getD (s + d * c) 0
    kSumSt T s d c (r ^^^ v.re.val) (i ^^^ v.im.val)

theorem kSumSt_eq (T : Array FE2) (s d : ℕ) : ∀ (c : ℕ) (r i : UInt64),
    kSumSt T s d c r i = ⟨⟨r⟩, ⟨i⟩⟩ + ∑ j ∈ Finset.range c, T.getD (s + d * j) 0
  | 0, r, i => by simp [kSumSt]
  | c + 1, r, i => by
    rw [kSumSt, kSumSt_eq T s d c, Finset.sum_range_succ,
      show (⟨⟨r ^^^ (T.getD (s + d * c) 0).re.val⟩, ⟨i ^^^ (T.getD (s + d * c) 0).im.val⟩⟩ : FE2) =
        ⟨⟨r⟩, ⟨i⟩⟩ + T.getD (s + d * c) 0 from rfl]
    abel

/-- The marginal over the low `k` coordinates: `n` entries, entry `j` the sum of the block `[j·2^k, (j+1)·2^k)`. -/
def kerMargLo (T : Array FE2) (k n : ℕ) : Array FE2 :=
  let p := 2 ^ k
  (Array.range n).map fun j => kSumSt T (j * p) 1 p 0 0

/-- The marginal over the high coordinates: `n` entries, entry `i` the sum of `T[i + n·j]`, `j < c`. -/
def kerMargHi (T : Array FE2) (n c : ℕ) : Array FE2 := (Array.range n).map fun i => kSumSt T i n c 0 0

theorem size_foldl_kerStep : ∀ (ρ : List FE2) (a0 : Array FE2),
    (ρ.foldl kerStep a0).size = a0.size * 2 ^ ρ.length
  | [], a0 => by simp
  | r :: ρ, a0 => by
    rw [List.foldl_cons, size_foldl_kerStep ρ, kerStep_eq, Array.size_append, Array.size_map, Array.size_map,
      List.length_cons, pow_succ]
    ring

theorem kerF_size (ρ : List FE2) : (kerF ρ).size = 2 ^ ρ.length := by
  rw [kerF, size_foldl_kerStep]
  simp

theorem kerF_getElem (ρ : List FE2) (i : ℕ) (h : i < (kerF ρ).size) : (kerF ρ)[i] = eqAtF ρ i := by
  rw [← kerF_getD ρ i (by rwa [kerF_size] at h)]
  simp [Array.getD, h]

theorem fe2_zero_mk : (⟨⟨0⟩, ⟨0⟩⟩ : FE2) = 0 := rfl

/-- **The low marginal of a kernel** is the kernel of the high coordinates. -/
theorem kerMargLo_kerF (ρ1 ρ2 : List FE2) : kerMargLo (kerF (ρ1 ++ ρ2)) ρ1.length (2 ^ ρ2.length) = kerF ρ2 := by
  apply Array.ext
  · simp [kerMargLo, kerF_size]
  · intro j h1 h2
    have hj : j < 2 ^ ρ2.length := by simpa [kerMargLo] using h1
    simp only [kerMargLo, Array.getElem_map, Array.getElem_range]
    rw [kSumSt_eq, fe2_zero_mk, zero_add, kerF_getElem]
    have hterm : ∀ i ∈ Finset.range (2 ^ ρ1.length),
        (kerF (ρ1 ++ ρ2)).getD (j * 2 ^ ρ1.length + 1 * i) 0 = eqAtF ρ1 i * eqAtF ρ2 j := by
      intro i hi
      have hi' : i < 2 ^ ρ1.length := Finset.mem_range.mp hi
      have hb : j * 2 ^ ρ1.length + 1 * i < 2 ^ (ρ1 ++ ρ2).length := by
        rw [List.length_append, pow_add]
        calc j * 2 ^ ρ1.length + 1 * i < j * 2 ^ ρ1.length + 2 ^ ρ1.length := by omega
          _ = 2 ^ ρ1.length * (j + 1) := by ring
          _ ≤ 2 ^ ρ1.length * 2 ^ ρ2.length := Nat.mul_le_mul_left _ hj
      rw [kerF_getD _ _ hb, eqAtF_append, eqAtF_mod ρ1,
        show (j * 2 ^ ρ1.length + 1 * i) % 2 ^ ρ1.length = i by
          rw [one_mul, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi'],
        show (j * 2 ^ ρ1.length + 1 * i) / 2 ^ ρ1.length = j by
          rw [one_mul, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi', add_zero]]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Lvm6.sum_eqAtF, one_mul]

/-- **The high marginal of a kernel** is the kernel of the low coordinates. -/
theorem kerMargHi_kerF (ρ1 ρ2 : List FE2) : kerMargHi (kerF (ρ1 ++ ρ2)) (2 ^ ρ1.length) (2 ^ ρ2.length) = kerF ρ1 := by
  apply Array.ext
  · simp [kerMargHi, kerF_size]
  · intro i h1 h2
    have hi : i < 2 ^ ρ1.length := by simpa [kerMargHi] using h1
    simp only [kerMargHi, Array.getElem_map, Array.getElem_range]
    rw [kSumSt_eq, fe2_zero_mk, zero_add, kerF_getElem]
    have hterm : ∀ j ∈ Finset.range (2 ^ ρ2.length),
        (kerF (ρ1 ++ ρ2)).getD (i + 2 ^ ρ1.length * j) 0 = eqAtF ρ1 i * eqAtF ρ2 j := by
      intro j hj
      have hj' : j < 2 ^ ρ2.length := Finset.mem_range.mp hj
      have hb : i + 2 ^ ρ1.length * j < 2 ^ (ρ1 ++ ρ2).length := by
        rw [List.length_append, pow_add]
        calc i + 2 ^ ρ1.length * j < 2 ^ ρ1.length + 2 ^ ρ1.length * j := by omega
          _ = 2 ^ ρ1.length * (j + 1) := by ring
          _ ≤ 2 ^ ρ1.length * 2 ^ ρ2.length := Nat.mul_le_mul_left _ hj'
      rw [kerF_getD _ _ hb, eqAtF_append, eqAtF_mod ρ1,
        show (i + 2 ^ ρ1.length * j) % 2 ^ ρ1.length = i by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi],
        show (i + 2 ^ ρ1.length * j) / 2 ^ ρ1.length = j by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add]]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Lvm6.sum_eqAtF, mul_one]

/-- A table of kernels by index `k < 22` (`segTab f` is the instance `g := kerF ∘ f`, and `kerTabS2`, `kbTabS` are
instances too, each equal after unfolding). -/
def kTabG (len : ℕ → ℕ) (g : ℕ → Array FE2) (ks : List ℕ) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k => if k ∈ ks then (g k, 2 ^ len k) else (#[], 0)).toArray

theorem kTabG_congr (len : ℕ → ℕ) (g g' : ℕ → Array FE2) (ks : List ℕ) (h : ∀ k, g k = g' k) :
    kTabG len g ks = kTabG len g' ks := by
  rw [show g = g' from funext h]

/-- The prefix kernels `m[0, k)`: `K11` at `11`, one step past it at `12`, its high marginal below `11`. -/
def gKa (ρ : List FE2) (K11 : Array FE2) (k : ℕ) : Array FE2 :=
  if k = 11 then K11 else if k = 12 ∧ 12 ≤ ρ.length then kerStep K11 (ρ.getD 11 0)
  else if k < 11 ∧ 11 ≤ ρ.length then kerMargHi K11 (2 ^ k) (2 ^ (11 - k)) else kerF (ρ.take k)

theorem gKa_eq (ρ : List FE2) (K11 : Array FE2) (hK : K11 = kerF (ρ.take 11)) (k : ℕ) :
    gKa ρ K11 k = if k = 11 then K11 else if k = 12 ∧ 12 ≤ ρ.length then kerStep K11 (ρ.getD 11 0)
      else kerF (ρ.take k) := by
  unfold gKa
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i h
        have h1 : (ρ.take k).length = k := by simp; omega
        have h2 : ((ρ.take 11).drop k).length = 11 - k := by simp; omega
        have hs : ρ.take 11 = ρ.take k ++ (ρ.take 11).drop k := by
          conv_lhs => rw [← List.take_append_drop k (ρ.take 11)]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hm := kerMargHi_kerF (ρ.take k) ((ρ.take 11).drop k)
        rw [h1, h2, ← hs] at hm
        rw [hK, hm]
      · rfl

/-- The twin-word prefix kernels `b[1, k)`: `B12` at `12`, its high marginal for `1 ≤ k < 12`. -/
def gKb (b : List FE2) (B12 : Array FE2) (k : ℕ) : Array FE2 :=
  if k = 12 then B12 else if 1 ≤ k ∧ k < 12 ∧ 12 ≤ b.length then kerMargHi B12 (2 ^ (k - 1)) (2 ^ (12 - k))
  else kerF (b.take k).tail

theorem gKb_eq (b : List FE2) (B12 : Array FE2) (hB : B12 = kerF (b.take 12).tail) (k : ℕ) :
    gKb b B12 k = if k = 12 then B12 else kerF (b.take k).tail := by
  unfold gKb
  split
  · rfl
  · split
    · rename_i h
      have ht : ∀ j, (b.take j).tail = (b.drop 1).take (j - 1) := fun j => by
        cases b with
        | nil => simp
        | cons x xs => cases j <;> simp
      have h1 : ((b.drop 1).take (k - 1)).length = k - 1 := by simp; omega
      have h2 : (((b.drop 1).take 11).drop (k - 1)).length = 12 - k := by simp; omega
      have hs : (b.drop 1).take 11 = (b.drop 1).take (k - 1) ++ ((b.drop 1).take 11).drop (k - 1) := by
        conv_lhs => rw [← List.take_append_drop (k - 1) ((b.drop 1).take 11)]
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hm := kerMargHi_kerF ((b.drop 1).take (k - 1)) (((b.drop 1).take 11).drop (k - 1))
      rw [h1, h2, ← hs] at hm
      rw [hB, ht, ht, show 12 - 1 = 11 from rfl, hm]
    · rfl

/-- The suffix-segment kernels `sfSeg p K`: low marginals of `P11 = eq(p[0, 11))` (`K ≤ 11`) or of
`PH = eq(p[11, …))` (`K > 11`). -/
def gSf (p : List FE2) (P11 PH : Array FE2) (K : ℕ) : Array FE2 :=
  if K ≤ 11 ∧ 11 ≤ p.length then kerMargLo P11 K (2 ^ (11 - K))
  else if 11 < K ∧ K ≤ p.length then kerMargLo PH (K - 11) (2 ^ (p.length - K)) else kerF (sfSeg p K)

theorem gSf_eq (p : List FE2) (P11 PH : Array FE2) (h11 : P11 = kerF (p.take 11)) (hH : PH = kerF (p.drop 11))
    (K : ℕ) : gSf p P11 PH K = kerF (sfSeg p K) := by
  unfold gSf
  split
  · rename_i h
    have h1 : (p.take K).length = K := by simp; omega
    have h2 : ((p.drop K).take (11 - K)).length = 11 - K := by simp; omega
    have hs : p.take 11 = p.take K ++ (p.drop K).take (11 - K) := by
      rw [← List.take_add, Nat.add_sub_cancel' h.1]
    have hm := kerMargLo_kerF (p.take K) ((p.drop K).take (11 - K))
    rw [h1, h2, ← hs] at hm
    rw [h11, hm, sfSeg, if_pos h.1]
  · split
    · rename_i _ h
      have h1 : ((p.drop 11).take (K - 11)).length = K - 11 := by simp; omega
      have h2 : (p.drop K).length = p.length - K := by simp
      have hs : p.drop 11 = (p.drop 11).take (K - 11) ++ p.drop K := by
        conv_lhs => rw [← List.take_append_drop (K - 11) (p.drop 11)]
        rw [List.drop_drop, Nat.add_sub_cancel' (by omega)]
      have hm := kerMargLo_kerF ((p.drop 11).take (K - 11)) (p.drop K)
      rw [h1, h2, ← hs] at hm
      rw [hH, hm, sfSeg, if_neg (by omega)]
    · rfl

/-! ## The evaluator -/

theorem kTabG_gKa_valid (m : List FE2) (K11 : Array FE2) (hK : K11 = kerF (m.take 11)) (ks : List ℕ) (k : ℕ) :
    ((kTabG (fun j => (m.take j).length) (gKa m K11) ks).getD k (#[], 0)).1 = kerF (m.take k) ∨
    ((kTabG (fun j => (m.take j).length) (gKa m K11) ks).getD k (#[], 0)).1 = #[] := by
  unfold kTabG
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · left
      rw [gKa_eq m K11 hK k]
      split
      · rename_i hk11; subst hk11; exact hK
      · split
        · rename_i h12
          obtain ⟨rfl, hlen⟩ := h12
          rw [hK]
          have h12t : m.take 12 = m.take 11 ++ [m.getD 11 0] := by
            rw [show (12 : ℕ) = 11 + 1 from rfl, List.take_add_one,
              List.getElem?_eq_getElem (by omega : 11 < m.length)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 11 < m.length)]
          dsimp only
          rw [h12t]
          unfold kerF
          rw [List.foldl_append]
          rfl
        · rfl
    · right; rfl
  · right; simp [Array.getD, hk]

/-- PHIV8: `PT.kval7` with affine kinds (`AK.valK8`), strided runs (`SRunF.valGS8K` reusing `ka` & `pt2`),
and gathers unreduced. -/
@[specialize] def PT.kval8 (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) : FE2 :=
  let MHp := kpair (m.drop 11) MH
  let BHp := kpair (b.drop 11) BH
  let pt2 : KT.Pt2 := ⟨#[], m.toArray, b.toArray⟩
  P.ak.foldl (fun s k => s + k.valK8 fa m b fw ka kb mt sm sb B11 MHp BHp) 0 +
    P.str.foldl (fun s F =>
      let K := F.p + F.n
      let sK := 2 ^ (11 - K)
      s + F.valGS8K fa (sufTs m sm MHp K sK) (sufL b sb F.n) (sufH b sb BHp F.n) (sufM F.n) m ka pt2) 0 +
    P.gk.foldl (fun s g =>
      let xt := ka.getD g.l (#[], 0)
      s + g.valW8 fa (fun i => klG xt i fun _ => eqAtF (m.take g.l) i) (sufT m sm MHp g.l) (fun w => B11.getD w 0)
        (fun v => klG BHp v fun _ => eqAtF (b.drop 11) v)) 0 +
    P.bk.foldl (fun s k => s + k.valW fa m b) 0

theorem PT.kval8_eq (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2)
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[]) :
    P.kval8 fa m b fw ka kb mt sm sb B11 MH BH = P.kval7 fa m b fw ka kb mt sm sb B11 MH BH := by
  unfold PT.kval8 PT.kval7
  simp only [AK.valK8_eq, SRunF.valGS8K_eq _ _ _ _ _ _ _ _ _ hka, SRunF.valGS8_eq, GK.valW8_eq, sufTs_eq]
  rfl

/-- PHIV8: `PT.kval7` with `SRunF.valGS8KP`, pre-prepared `kaP`, `smP`, `MHP`, `stepTabs`, and `at4`. -/
@[specialize] def PT.kval8P (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (at4 : Array FE2) (ka : Array (Array FE2 × ℕ)) (kaP : Array (Array GatherFactor))
    (stepTabs : Array (Array StepPre))
    (kb mt sm : Array (Array FE2 × ℕ)) (smP : Array (Array GatherFactor))
    (sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) (MHP : Array GatherFactor) : FE2 :=
  let MHp := kpair (m.drop 11) MH
  let BHp := kpair (b.drop 11) BH
  let pt2 : KT.Pt2 := ⟨#[], m.toArray, b.toArray⟩
  P.ak.foldl (fun s k => s + k.valK8 fa m b fw ka kb mt sm sb B11 MHp BHp) 0 +
    P.str.foldl (fun s F =>
      let K := F.p + F.n
      let sh := 11 - K
      let mask := (1 <<< sh) - 1
      let t := sm.getD K (#[], 0)
      let tP := smP.getD K #[]
      s + F.valGS8KP fa at4 (sufTsBit m t MHp K sh mask) t tP MHp MHP
        (sufL b sb F.n) (sufH b sb BHp F.n) (sb.getD F.n (#[], 0)) BHp (sufM F.n)
        m ka kaP stepTabs pt2) 0 +
    P.gk.foldl (fun s g =>
      let xt := ka.getD g.l (#[], 0)
      s + g.valW8 fa (fun i => klG xt i fun _ => eqAtF (m.take g.l) i) (sufT m sm MHp g.l) (fun w => B11.getD w 0)
        (fun v => klG BHp v fun _ => eqAtF (b.drop 11) v)) 0 +
    P.bk.foldl (fun s k => s + k.valW fa m b) 0

private theorem str_foldl_congr_mem' {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

theorem PT.kval8P_eq (P : PT) (hstr : ∀ F ∈ P.str.toList, F.okB = true)
    (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (at4 : Array FE2) (ka : Array (Array FE2 × ℕ)) (kaP : Array (Array GatherFactor))
    (kb mt sm : Array (Array FE2 × ℕ)) (smP : Array (Array GatherFactor))
    (sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) (MHP : Array GatherFactor)
    (hat4 : ∀ o < at4.size, at4.getD o 0 = fa o)
    (hka : ∀ k, (ka.getD k (#[], 0)).1 = kerF (m.take k) ∨ (ka.getD k (#[], 0)).1 = #[])
    (hkaP : ∀ k, kaP.getD k #[] =
      (let t := (ka.getD k (#[], 0)).1
       if t.size = 0 then #[] else prepareGather t.size fun i => t.getD i 0))
    (hsmP : ∀ k, smP.getD k #[] =
      (let t := (sm.getD k (#[], 0)).1
       if t.size = 0 then #[] else prepareGather t.size fun i => t.getD i 0))
    (hMHP : MHP = prepareGather MH.size fun i => MH.getD i 0) :
    P.kval8P fa m b fw at4 ka kaP (mkStepTabs m b) kb mt sm smP sb B11 MH BH MHP =
      P.kval7 fa m b fw ka kb mt sm sb B11 MH BH := by
  unfold PT.kval8P PT.kval7
  simp only [AK.valK8_eq, GK.valW8_eq]
  have hstrEq : P.str.foldl (fun s F =>
      let K := F.p + F.n; let sh := 11 - K; let mask := (1 <<< sh) - 1
      let t := sm.getD K (#[], 0); let tP := smP.getD K #[]
      s + F.valGS8KP fa at4 (sufTsBit m t (kpair (m.drop 11) MH) K sh mask) t tP (kpair (m.drop 11) MH) MHP
        (sufL b sb F.n) (sufH b sb (kpair (b.drop 11) BH) F.n) (sb.getD F.n (#[], 0)) (kpair (b.drop 11) BH)
        (sufM F.n) m ka kaP (mkStepTabs m b) ⟨#[], m.toArray, b.toArray⟩) 0 =
      P.str.foldl (fun s F =>
        s + F.valGS fa (sufT m sm (kpair (m.drop 11) MH) (F.p + F.n))
          (sufL b sb F.n) (sufH b sb (kpair (b.drop 11) BH) F.n) (sufM F.n) m b) 0 := by
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine str_foldl_congr_mem' P.str.toList _ _ (fun F hF s => ?_) 0
    dsimp only
    have hFok := hstr F hF
    have htpl : ∀ tp ∈ F.tpl.toList, tp.2.2 < 2 ^ F.hb := by
      simp only [SRunF.okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hFok
      exact hFok.1.2
    have htP : ∀ j (hj : j < min (sm.getD (F.p + F.n) (#[], 0)).1.size (sm.getD (F.p + F.n) (#[], 0)).2)
        (hjp : j < (smP.getD (F.p + F.n) #[]).size),
        (smP.getD (F.p + F.n) #[])[j] =
          prepareGatherFactor ((sm.getD (F.p + F.n) (#[], 0)).1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))) := by
      intro j hj hjp
      have hj1 : j < (sm.getD (F.p + F.n) (#[], 0)).1.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hne : (sm.getD (F.p + F.n) (#[], 0)).1.size ≠ 0 := by omega
      have hsm_eq := hsmP (F.p + F.n)
      rw [if_neg hne] at hsm_eq
      have hget := congrArg (fun a => a.getD j gf0) hsm_eq
      rw [prepareGather_getD_fn, if_pos hj1,
        Array.getD_eq_getD_getElem? (xs := smP.getD (F.p + F.n) #[]),
        Array.getElem?_eq_getElem hjp, Option.getD_some,
        Array.getD_eq_getD_getElem? (xs := (sm.getD (F.p + F.n) (#[], 0)).1),
        Array.getElem?_eq_getElem hj1, Option.getD_some] at hget
      exact hget
    have hMHP' : ∀ j (hj : j < min (kpair (m.drop 11) MH).1.size (kpair (m.drop 11) MH).2)
        (hjp : j < MHP.size),
        MHP[j] = prepareGatherFactor ((kpair (m.drop 11) MH).1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))) := by
      intro j hj hjp
      have hj1 : j < MH.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hget := congrArg (fun a => a.getD j gf0) hMHP
      rw [prepareGather_getD_fn, if_pos hj1,
        Array.getD_eq_getD_getElem? (xs := MHP),
        Array.getElem?_eq_getElem hjp, Option.getD_some,
        Array.getD_eq_getD_getElem? (xs := MH),
        Array.getElem?_eq_getElem hj1, Option.getD_some] at hget
      exact hget
    have hM_fn : decide (F.n ≤ 11) = true → sufM F.n = 1 <<< (11 - F.n) := by
      intro hn
      have hn' : F.n ≤ 11 := of_decide_eq_true hn
      simp [sufM, hn', Nat.shiftLeft_eq]
    have hloEq : decide (F.n ≤ 11) = true →
        ∀ j (hj : j < min (sb.getD F.n (#[], 0)).1.size (sb.getD F.n (#[], 0)).2),
        (sb.getD F.n (#[], 0)).1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)) = sufL b sb F.n j := by
      intro hnd j hj
      have hn : F.n ≤ 11 := of_decide_eq_true hnd
      unfold sufL klG
      simp only [hn, ↓reduceIte, Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)]
      conv_rhs => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)),
        Option.getD_some]
    have hhiEq : decide (F.n ≤ 11) = true →
        ∀ j (hj : j < min (kpair (b.drop 11) BH).1.size (kpair (b.drop 11) BH).2),
        (kpair (b.drop 11) BH).1[j]'(Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)) =
          sufH b sb (kpair (b.drop 11) BH) F.n j := by
      intro hnd j hj
      have hn : F.n ≤ 11 := of_decide_eq_true hnd
      unfold sufH klG
      simp only [hn, ↓reduceIte, Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)]
      conv_rhs => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)),
        Option.getD_some]
    rw [SRunF.valGS8KP_eq (hat4 := hat4) (hka := hka) (hkaP := hkaP) (htP := htP) (hMHP := hMHP') (htpl := htpl)
        (hM := hM_fn) (hloEq := hloEq) (hhiEq := hhiEq),
      sufTsBit_eq, SRunF.valGS8_eq]
    rfl
  rw [hstrEq]
  rfl

/-- Precomputed deduplicated kernel-table index lists for a `PT` (or union of `PT`s). -/
structure PTKs where
  ka : List ℕ
  kb : List ℕ
  mt : List ℕ
  sm : List ℕ
  sb : List ℕ

/-- Deduplicated kernel indices required by `P` (including `SRunF.p ≤ 11` for `SRunF.initS8K`). -/
def PT.ksOf (P : PT) : PTKs where
  ka := (P.cls.toList.map CTpl.a ++
    (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none) ++
    P.gk.toList.map GK.l ++
    (P.str.toList.filterMap fun F => if F.p ≤ 11 then some F.p else none)).eraseDups
  kb := (P.cls.toList.map CTpl.bb ++ P.ak.toList.flatMap fun k => k.ds.toList.filter (· ≤ 12)).eraseDups
  mt := (P.ak.toList.flatMap fun k => k.ds.toList.filter (12 < ·)).eraseDups
  sm := ((P.ak.toList.map fun k => k.a + k.L) ++ P.gk.toList.map GK.l ++
    P.str.toList.map fun F => F.p + F.n).eraseDups
  sb := (P.ak.toList.flatMap (fun k => k.ds.toList.map (· + k.L)) ++ P.str.toList.map SRunF.n).eraseDups

/-- Union of two `PTKs` tables (for sharing one `PTTabs` build across `phiPlainNoGK6` and `phiPlainNoGKLeaf`). -/
def PTKs.merge (a b : PTKs) : PTKs where
  ka := (a.ka ++ b.ka).eraseDups
  kb := (a.kb ++ b.kb).eraseDups
  mt := (a.mt ++ b.mt).eraseDups
  sm := (a.sm ++ b.sm).eraseDups
  sb := (a.sb ++ b.sb).eraseDups

/-- Pre-built per-point kernel tables shared across `PT` evaluations on the same `(m, b)`. -/
structure PTTabs where
  ka : Array (Array FE2 × ℕ)
  kaP : Array (Array GatherFactor)
  kb : Array (Array FE2 × ℕ)
  mt : Array (Array FE2 × ℕ)
  sm : Array (Array FE2 × ℕ)
  smP : Array (Array GatherFactor)
  sb : Array (Array FE2 × ℕ)
  smLo : Array FE2
  MHP : Array GatherFactor
  stepTabs : Array (Array StepPre)

/-- Build `PTTabs` once for `(m, b)` off the shared `11`-bit and high kernels. -/
def mkPTTabs (ks : PTKs) (m b : List FE2) (K11 B12 B11 MH BH : Array FE2) : PTTabs :=
  let ka := kTabG (fun k => (m.take k).length) (gKa m K11) ks.ka
  let sm := kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ks.sm
  { ka := ka
    kaP := ka.map fun t => if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0
    kb := kTabG (fun k => (b.take k).tail.length) (gKb b B12) ks.kb
    mt := segTab (midSeg b) ks.mt
    sm := sm
    smP := sm.map fun t => if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0
    sb := kTabG (fun k => (sfSeg b k).length) (gSf b B11 BH) ks.sb
    smLo := K11
    MHP := prepareGather MH.size fun i => MH.getD i 0
    stepTabs := mkStepTabs m b }

/-- PHIV8: `PT.evalW8` consuming caller-supplied `PTTabs` (eliminates duplicate `kTabG`/`mkStepTabs` builds
and passes pre-prepared `tabs.kaP`, `tabs.smP`, `tabs.MHP`, `tabs.stepTabs`, and `at4` to `kval8P`). -/
@[specialize] def PT.evalW8With (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2)
    (tabs : PTTabs) (B11 MH BH : Array FE2) : FE2 :=
  let at4 : Array FE2 := #[fa 0, fa 1, fa 2, fa 3]
  P.cls.foldl (fun s k => s + k.val8 fa m b tabs.ka tabs.kb fcv fw (hwB b BH) (lwB B11)) 0 +
    P.kval8P fa m b fw at4 tabs.ka tabs.kaP tabs.stepTabs tabs.kb tabs.mt tabs.sm tabs.smP tabs.sb B11 MH BH tabs.MHP +
    rsumK8 P.rest fa (twT b) fs fcv (fun c => fw (2 * c + 1) + KT.mX (fw (2 * c + 2))) fw m b.tail (· / 2048)
      (hwB b BH) (lwB B11) +
    P.rk.valW fa fs fw fcv (twT b)

theorem PT.evalW8With_eq_sum (P : PT) (hok : P.okB = true) (ks : PTKs) (m b : List FE2)
    (hm : m.length = 20) (hb : b.length = 21) (fa fs fcv fw : ℕ → FE2)
    (hfs : ∀ x, fs x = eqAtF m x) (hfc : ∀ c, fcv c = eqAtF b.tail c) (hfw : ∀ y, fw y = eqAtF b y)
    (K11 B12 B11 MH BH : Array FE2)
    (hK : K11 = kerF (m.take 11)) (hB : B12 = kerF (b.take 12).tail)
    (hB11 : B11 = kerF (b.take 11)) (hMH : MH = kerF (m.drop 11)) (hBH : BH = kerF (b.drop 11)) :
    P.evalW8With m b fa fs fcv fw (mkPTTabs ks m b K11 B12 B11 MH BH) B11 MH BH =
      (P.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  have hsplit : ∀ y, fw y = hwB b BH (y / 2048) * lwB B11 y := fun y => by
    rw [hfw]; exact eq_split11 b (by omega) B11 BH hB11 hBH y
  have hkaV := kTabG_gKa_valid m K11 hK ks.ka
  have hkaEq : kTabG (fun k => (m.take k).length) (gKa m K11) ks.ka = kerTabS2 m ks.ka K11 := by
    rw [kTabG_congr _ _ _ _ (gKa_eq m K11 hK)]; rfl
  have hkbEq : kTabG (fun k => (b.take k).tail.length) (gKb b B12) ks.kb = kbTabS b ks.kb B12 := by
    rw [kTabG_congr _ _ _ _ (gKb_eq b B12 hB)]; rfl
  have hsmEq : kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ks.sm = segTab (sfSeg m) ks.sm := by
    rw [kTabG_congr _ _ _ _ (gSf_eq m K11 MH hK hMH)]; rfl
  have hsbEq : kTabG (fun k => (sfSeg b k).length) (gSf b B11 BH) ks.sb = segTab (sfSeg b) ks.sb := by
    rw [kTabG_congr _ _ _ _ (gSf_eq b B11 BH hB11 hBH)]; rfl
  have hkaP : ∀ k, ((kTabG (fun k => (m.take k).length) (gKa m K11) ks.ka).map fun t =>
        if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0).getD k #[] =
      (let t := ((kTabG (fun k => (m.take k).length) (gKa m K11) ks.ka).getD k (#[], 0)).1
       if t.size = 0 then #[] else prepareGather t.size fun i => t.getD i 0) := fun k => by
    set arr := kTabG (fun k => (m.take k).length) (gKa m K11) ks.ka
    by_cases hk : k < arr.size
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hk]
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  have hsmP : ∀ k, ((kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ks.sm).map fun t =>
        if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0).getD k #[] =
      (let t := ((kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ks.sm).getD k (#[], 0)).1
       if t.size = 0 then #[] else prepareGather t.size fun i => t.getD i 0) := fun k => by
    set arr := kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ks.sm
    by_cases hk : k < arr.size
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hk]
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  have hat4 : ∀ o < (#[fa 0, fa 1, fa 2, fa 3] : Array FE2).size,
      (#[fa 0, fa 1, fa 2, fa 3] : Array FE2).getD o 0 = fa o := fun o ho => by
    have ho4 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by simp at ho; omega
    rcases ho4 with rfl | rfl | rfl | rfl <;> rfl
  have hstr : ∀ F ∈ P.str.toList, F.okB = true := by
    simp only [PT.okB, PT.kok, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.2.1.1.2
  unfold PT.evalW8With mkPTTabs
  dsimp only
  rw [PT.kval8P_eq (hstr := hstr) (hat4 := hat4) (hka := hkaV) (hkaP := hkaP) (hsmP := hsmP) (hMHP := rfl), PT.kval7_eq]
  simp only [CTpl.val8_eq, CTpl.val2_eq _ _ _ _ _ _ _ _ _ _ hsplit, rsumK8_eq, rsumK_eq _ _ _ _ _ _ _ _ _ _ _ _ hsplit]
  rw [hkaEq, hkbEq, hsmEq, hsbEq]
  obtain rfl : fs = eqAtF m := funext hfs
  obtain rfl : fcv = eqAtF b.tail := funext hfc
  obtain rfl : fw = eqAtF b := funext hfw
  simp only [PT.okB, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hokc, hokk⟩ := hok
  unfold PT.ents
  rw [List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append,
    sum_map_flatMap, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg List.sum (List.map_congr_left fun k hk => ?_)) ?_) ?_) ?_
  · exact class_val_fa k m b hm hb (hokc k hk) fa _ _ (fun _ => rfl) (fun _ => rfl) _ _
      (ktFS2_eq _ _ _ hK) (kbTabS_ok _ _ _ hB)
  · exact kval_eq P hokk _ _ _ hm hb _ (fun _ => rfl) _ _ (ktFS2_eq _ _ _ hK)
      (kbTabS_ok _ _ _ hB) _ _ _ _ _ _ hB11 hMH hBH
  · exact rsum_eq _ _ _ _ _ _ (twin_al _ hbne) (fun c => by rw [mX_xF]) _ _ (fun x => rfl) (fun c => rfl) _
  · exact P.rk.valW_eq _ _ _ _ _ (twin_al _ hbne)

/-- PHIV8: `PT.evalW7` with the unreduced twins and the kernel tables by marginals (`gKa`, `gKb`, `gSf`). -/
@[specialize] def PT.evalW8 (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2) :
    FE2 :=
  let ka := kTabG (fun k => (m.take k).length) (gKa m K11) (P.cls.toList.map CTpl.a ++
    (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none) ++ P.gk.toList.map GK.l)
  let kb := kTabG (fun k => (b.take k).tail.length) (gKb b B12)
    (P.cls.toList.map CTpl.bb ++ P.ak.toList.flatMap fun k => k.ds.toList.filter (· ≤ 12))
  let mt := segTab (midSeg b) (P.ak.toList.flatMap fun k => k.ds.toList.filter (12 < ·))
  let sm := kTabG (fun k => (sfSeg m k).length) (gSf m K11 MH) ((P.ak.toList.map fun k => k.a + k.L) ++
    P.gk.toList.map GK.l ++ P.str.toList.map fun F => F.p + F.n)
  let sb := kTabG (fun k => (sfSeg b k).length) (gSf b B11 BH)
    (P.ak.toList.flatMap (fun k => k.ds.toList.map (· + k.L)) ++ P.str.toList.map SRunF.n)
  P.cls.foldl (fun s k => s + k.val8 fa m b ka kb fcv fw (hwB b BH) (lwB B11)) 0 +
    P.kval8 fa m b fw ka kb mt sm sb B11 MH BH +
    rsumK8 P.rest fa (twT b) fs fcv (fun c => fw (2 * c + 1) + KT.mX (fw (2 * c + 2))) fw m b.tail (· / 2048)
      (hwB b BH) (lwB B11) +
    P.rk.valW fa fs fw fcv (twT b)

theorem PT.evalW8_eq (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2)
    (hK : K11 = kerF (m.take 11)) (hB : B12 = kerF (b.take 12).tail) (hB11 : B11 = kerF (b.take 11))
    (hMH : MH = kerF (m.drop 11)) (hBH : BH = kerF (b.drop 11)) :
    P.evalW8 m b fa fs fcv fw K11 B12 B11 MH BH = P.evalW7 m b fa fs fcv fw K11 B12 B11 MH BH := by
  unfold PT.evalW8 PT.evalW7
  dsimp only
  have hkaV := kTabG_gKa_valid m K11 hK (P.cls.toList.map CTpl.a ++
    (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none) ++ P.gk.toList.map GK.l)
  rw [PT.kval8_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hkaV,
    kTabG_congr _ _ _ _ (gKa_eq m K11 hK), kTabG_congr _ _ _ _ (gKb_eq b B12 hB),
    kTabG_congr _ _ _ _ (gSf_eq m K11 MH hK hMH), kTabG_congr _ _ _ _ (gSf_eq b B11 BH hB11 hBH)]
  simp only [CTpl.val8_eq, rsumK8_eq]
  rfl

theorem PT.evalW8With_eq_evalW8 (P : PT) (hok : P.okB = true) (ks : PTKs) (m b : List FE2)
    (hm : m.length = 20) (hb : b.length = 21) (fa fs fcv fw : ℕ → FE2)
    (hfs : ∀ x, fs x = eqAtF m x) (hfc : ∀ c, fcv c = eqAtF b.tail c) (hfw : ∀ y, fw y = eqAtF b y)
    (K11 B12 B11 MH BH : Array FE2)
    (hK : K11 = kerF (m.take 11)) (hB : B12 = kerF (b.take 12).tail)
    (hB11 : B11 = kerF (b.take 11)) (hMH : MH = kerF (m.drop 11)) (hBH : BH = kerF (b.drop 11)) :
    P.evalW8With m b fa fs fcv fw (mkPTTabs ks m b K11 B12 B11 MH BH) B11 MH BH =
      P.evalW8 m b fa fs fcv fw K11 B12 B11 MH BH := by
  rw [P.evalW8With_eq_sum hok ks m b hm hb fa fs fcv fw hfs hfc hfw K11 B12 B11 MH BH hK hB hB11 hMH hBH,
    P.evalW8_eq m b fa fs fcv fw K11 B12 B11 MH BH hK hB hB11 hMH hBH,
    P.evalW7_eq m b fa fs fcv fw K11 B12 B11 MH BH (fun y => by rw [hfw]; exact eq_split11 b (by omega) B11 BH hB11 hBH y),
    evalW_eq_fa P hok m b hm hb fa fs fcv fw hfs hfc hfw K11 B12 B11 MH BH hK hB hB11 hMH hBH]

/-- **PHIV8: the class evaluator of `Φ_Q` with its sums unreduced** (`PT.eval7` with the PHIV8 twins). -/
def PT.eval8 (P : PT) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let m := (pt.drop 2).take 20
    let b := pt.drop 22
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let sm := mkSEqF m
    let st := mkSEqF b.tail
    let sb := mkSEqF b
    P.evalW8 m b (fun o => if h : o < at4.size then at4[o] else eqAtF a o) (fun x => sm.atI m x)
      (fun c => st.atI b.tail c) (fun y => sb.atI b y) sm.lo st.lo sb.lo sm.hi sb.hi
  else ((P.ents.map toIdx).map fun e => e.1 * eqAtF pt e.2).sum

/-- **`PT.eval8 = PT.eval`**, for every table and every point. -/
theorem PT.eval8_eq (P : PT) (pt : List FE2) : P.eval8 pt = P.eval pt := by
  rw [← PT.eval7_eq]
  unfold PT.eval8 PT.eval7
  split
  · dsimp only
    refine PT.evalW8_eq _ _ _ _ _ _ _ _ _ _ _ _ rfl ?_ rfl rfl rfl
    show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail
    cases pt.drop 22 <;> simp
  · rfl

end Lvm6.V
