import LvmQLinkSound

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! The predecessor or cap answer can have a different storage stride
from the incoming query when the signed trace groups queries by layer. -/

def priorBase (P projected l : Nat) : Nat := if l = 3 then projected else P + l

def priorStride (prior projection : List Nat) (l : Nat) : List Nat :=
  if l = 3 then projection else prior

def nodeLaneStrided (L R P projected : Nat) (s prior projection : List Nat) (β g : Opd) (l : Nat) : List LRow :=
  [⟨.lin 1 0, .K, [.abs ⟨.K, L + l, s⟩, .abs ⟨.K, R + l, s⟩]⟩,
   ⟨.muladd, .K, [β, .cur (2 + 4 * l), .abs ⟨.K, L + l, s⟩]⟩,
   ⟨.lin 1 0, .K, [.cur (3 + 4 * l), .abs ⟨.K, priorBase P projected l, priorStride prior projection l⟩]⟩,
   ⟨.assert0, .K, [.cur (4 + 4 * l), g]⟩]

/-- **The node template**: the length lane `len` is 64, and on each of the four lanes the previous
answer `P` is the half (`L` or `R`) the bit `β` selects; `z` gates every assertion. Lane operands move
with strides `s`, the bit with `sb`, the gate with `sz`. -/
def nodeTplStrided (len L R P projected : Nat) (s prior projection : List Nat) (bt : Nat) (sb : List Nat) (z : Nat) (sz : List Nat) : List LRow :=
  let β : Opd := .abs ⟨.K, bt, sb⟩
  let g : Opd := .abs ⟨.K, z, sz⟩
  [⟨.lin 0 (kOf 64), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩] ++
    nodeLaneStrided L R P projected s prior projection β g 0 ++ nodeLaneStrided L R P projected s prior projection β g 1 ++ nodeLaneStrided L R P projected s prior projection β g 2 ++ nodeLaneStrided L R P projected s prior projection β g 3

def nodeLoopStrided (dims : List Nat) (len L R P projected : Nat) (s prior projection : List Nat) (bt : Nat) (sb : List Nat) (z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz)
  pure ()

theorem nodeLoop_specStrided {c : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {len L R P projected bt z : Nat}
    {s prior projection sb sz : List Nat}
    (h : SegsHold c M p (nodeLoopStrided dims len L R P projected s prior projection bt sb z sz p).2)
    (hA : SegsAssert M p (nodeLoopStrided dims len L R P projected s prior projection bt sb z sz p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb : M.k (bt + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + dot sb (unflat dims jf)) = 1) :
    M.k (len + dot s (unflat dims jf)) = kOf 64 ∧ ∀ l < 4, M.k (priorBase P projected l + dot (priorStride prior projection l) (unflat dims jf)) =
      if M.k (bt + dot sb (unflat dims jf)) = 1 then M.k (R + l + dot s (unflat dims jf))
      else M.k (L + l + dot s (unflat dims jf)) := by
  simp only [nodeLoopStrided, hold_bind, assert_bind] at h hA
  have hR := fun t (ht : t < 18) => loop_rel h.1 hjf (t := t) (by simp [nodeTplStrided, nodeLaneStrided]; (clear * - ht; omega))
  have hS := fun t (ht : t < 18) => loop_assert hA.1 hjf (t := t) (by simp [nodeTplStrided, nodeLaneStrided]; (clear * - ht; omega))
  have hd : (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.dims = dims := rfl
  have vK : ∀ (b : Nat) (st : List Nat), (Opd.abs ⟨.K, b, st⟩).val M (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1 jf = FE.ofK (M.k (b + dot st (unflat dims jf))) :=
    fun b st => by rw [Opd.val_absK, hd]
  have vc : ∀ t, (Opd.cur t).val M (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1 jf = ((loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  -- a gated zero
  have hzero : ∀ t, t + 1 < 18 → (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) rfl (hR 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) rfl _ h0)
  · have key : ∀ (lv : Nat), lv < 4 →
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (2 + 4 * lv) default = ⟨.lin 1 0, .K, [.abs ⟨.K, L + lv, s⟩, .abs ⟨.K, R + lv, s⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (3 + 4 * lv) default = ⟨.muladd, .K, [.abs ⟨.K, bt, sb⟩, .cur (2 + 4 * lv), .abs ⟨.K, L + lv, s⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (4 + 4 * lv) default = ⟨.lin 1 0, .K, [.cur (3 + 4 * lv), .abs ⟨.K, priorBase P projected lv, priorStride prior projection lv⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (4 + 4 * lv + 1) default = ⟨.assert0, .K, [.cur (4 + 4 * lv), .abs ⟨.K, z, sz⟩]⟩ := by
      intro lv hlv; interval_cases lv <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := key l hl
    have e1 := lrel_lin k1 (hR _ (by (clear * - hl; omega)))
    have e2 := lrel_muladd k2 (hR _ (by (clear * - hl; omega)))
    have e3 := lrel_lin k3 (hR _ (by (clear * - hl; omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, ofK_one, one_mul, ofK_zero, add_zero] at e1 e2 e3
    rw [e1] at e2; rw [e2] at e3
    rw [← ofK_add, ← ofK_mul, ← ofK_add, ← ofK_add] at e3
    have hd0 := hzero (4 + 4 * l) (by (clear * - hl; omega)) k4 _ e3
    have hP := (char2_eq hd0).symm
    rw [hP]
    rcases hb with h0 | h1
    · rw [h0]; simp [show (0 : FK) ≠ 1 from by decide]
    · rw [h1, if_pos rfl, one_mul]
      generalize M.k (L + l + dot s (unflat dims jf)) = a
      have : a + M.k (R + l + dot s (unflat dims jf)) + a = M.k (R + l + dot s (unflat dims jf)) + (a + a) := by ring
      rw [this, FK.add_self, add_zero]

/-- One bit-doubling step of the shared indicator tree: given `vs` of length `m` and bit `b`,
emits `2 * m` rows (`hi = v * b`, `lo = v + hi`) and returns `(rows, loOps, hiOps)`. -/
def eqStep (b zeroOp : Opd) : Nat → List Opd → List LRow × List Opd × List Opd
  | _, [] => ([], [], [])
  | base, v :: vs =>
    let rest := eqStep b zeroOp (base + 2) vs
    ([⟨.muladd, .K, [v, b, zeroOp]⟩, ⟨.lin 1 0, .K, [v, .cur base]⟩] ++ rest.1,
     .cur (base + 1) :: rest.2.1,
     .cur base :: rest.2.2)

theorem eqStep_lengths (b zeroOp : Opd) :
    ∀ (base : Nat) (vs : List Opd),
      (eqStep b zeroOp base vs).1.length = 2 * vs.length ∧
      (eqStep b zeroOp base vs).2.1.length = vs.length ∧
      (eqStep b zeroOp base vs).2.2.length = vs.length
  | _, [] => ⟨rfl, rfl, rfl⟩
  | base, _ :: vs => by
    have ih := eqStep_lengths b zeroOp (base + 2) vs
    simp only [eqStep, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Shared 1D indicator tree over `k ≥ 1` bits at `bt + 0 .. bt + k - 1` (LSB first):
emits `2 * 2 ^ k - 3` rows (`1` row at `k = 1`) and returns `2 ^ k` operands `eq[0 .. 2^k - 1]`. -/
def eqBuild (bt : Nat) (sb : List Nat) (zeroOp : Opd) : Nat → Nat → List LRow × List Opd
  | 0, _ => ([], [])
  | 1, base =>
    let b0 : Opd := .abs ⟨.K, bt, sb⟩
    ([⟨.lin 0 1, .K, [b0, b0]⟩], [.cur base, b0])
  | k + 2, base =>
    let prev := eqBuild bt sb zeroOp (k + 1) base
    let b : Opd := .abs ⟨.K, bt + (k + 1), sb⟩
    let step := eqStep b zeroOp (base + prev.1.length) prev.2
    (prev.1 ++ step.1, step.2.1 ++ step.2.2)

theorem eqBuild_ops_length (bt : Nat) (sb : List Nat) (zeroOp : Opd) :
    ∀ (k base : Nat), 1 ≤ k → (eqBuild bt sb zeroOp k base).2.length = 2 ^ k
  | 0, _, hk => by omega
  | 1, _, _ => rfl
  | k + 2, base, _ => by
    have ih := eqBuild_ops_length bt sb zeroOp (k + 1) base (by omega)
    have hst := eqStep_lengths (.abs ⟨.K, bt + (k + 1), sb⟩) zeroOp
      (base + (eqBuild bt sb zeroOp (k + 1) base).1.length) (eqBuild bt sb zeroOp (k + 1) base).2
    simp only [eqBuild, List.length_append]
    rw [hst.2.1, hst.2.2, ih, show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]

/-- One row of the 2D indicator outer product: multiplies fixed `h` by every `lo ∈ loOps`. -/
def eqOuterRow (h zeroOp : Opd) : Nat → List Opd → List LRow × List Opd
  | _, [] => ([], [])
  | base, lo :: los =>
    let rest := eqOuterRow h zeroOp (base + 1) los
    (⟨.muladd, .K, [h, lo, zeroOp]⟩ :: rest.1, .cur base :: rest.2)

theorem eqOuterRow_lengths (h zeroOp : Opd) :
    ∀ (base : Nat) (los : List Opd),
      (eqOuterRow h zeroOp base los).1.length = los.length ∧
      (eqOuterRow h zeroOp base los).2.length = los.length
  | _, [] => ⟨rfl, rfl⟩
  | base, _ :: los => by
    have ih := eqOuterRow_lengths h zeroOp (base + 1) los
    simp only [eqOuterRow, List.length_cons]
    omega

/-- 2D indicator outer product `eq[ih * |loOps| + il] = hiOps[ih] * loOps[il]` (`|hiOps| * |loOps|` rows). -/
def eqOuter (loOps : List Opd) (zeroOp : Opd) : Nat → List Opd → List LRow × List Opd
  | _, [] => ([], [])
  | base, h :: hs =>
    let r := eqOuterRow h zeroOp base loOps
    let rest := eqOuter loOps zeroOp (base + r.1.length) hs
    (r.1 ++ rest.1, r.2 ++ rest.2)

theorem eqOuter_lengths (loOps : List Opd) (zeroOp : Opd) :
    ∀ (base : Nat) (his : List Opd),
      (eqOuter loOps zeroOp base his).1.length = his.length * loOps.length ∧
      (eqOuter loOps zeroOp base his).2.length = his.length * loOps.length
  | _, [] => ⟨by simp [eqOuter], by simp [eqOuter]⟩
  | base, h :: his => by
    have hr := eqOuterRow_lengths h zeroOp base loOps
    have ih := eqOuter_lengths loOps zeroOp (base + (eqOuterRow h zeroOp base loOps).1.length) his
    simp only [eqOuter, List.length_append, List.length_cons]
    rw [ih.1, ih.2, hr.1, hr.2, Nat.succ_mul]
    omega

/-- 2D-factored shared indicator builder over `c ≥ 1` bits (`c1 = c / 2`, `c2 = c - c1`).
Emits `2^c + 2*(2^c1 + 2^c2) - 6` rows for `c ≥ 2` (`1` row for `c = 1`), zero `.readd`. -/
def eqBuild2D (bt : Nat) (sb : List Nat) (zeroOp : Opd) (c base : Nat) : List LRow × List Opd :=
  if c < 2 then
    eqBuild bt sb zeroOp c base
  else
    let c1 := c / 2
    let c2 := c - c1
    let lo := eqBuild bt sb zeroOp c1 base
    let hi := eqBuild (bt + c1) sb zeroOp c2 (base + lo.1.length)
    let prod := eqOuter lo.2 zeroOp (base + lo.1.length + hi.1.length) hi.2
    (lo.1 ++ hi.1 ++ prod.1, prod.2)

theorem eqBuild2D_ops_length (bt : Nat) (sb : List Nat) (zeroOp : Opd) (c base : Nat) (hc : 1 ≤ c) :
    (eqBuild2D bt sb zeroOp c base).2.length = 2 ^ c := by
  unfold eqBuild2D
  split_ifs with hlt
  · exact eqBuild_ops_length bt sb zeroOp c base hc
  · dsimp only
    have hc1 : 1 ≤ c / 2 := by omega
    have hc2 : 1 ≤ c - c / 2 := by omega
    rw [(eqOuter_lengths ..).2, eqBuild_ops_length _ _ _ _ _ hc2, eqBuild_ops_length _ _ _ _ _ hc1,
      ← Nat.pow_add, show c - c / 2 + c / 2 = c by omega]

/-- Inner-product accumulator `∑ idx, eq[idx] * cap[idx][l]` (`2^c` `.muladd` rows). -/
def dotAcc (lo : Nat) : Nat → Opd → Nat → List Opd → List LRow × Opd
  | _, acc, _, [] => ([], acc)
  | idx, acc, base, e :: es =>
    let rest := dotAcc lo (idx + 1) (.cur base) (base + 1) es
    (⟨.muladd, .K, [e, .abs ⟨.K, lo + 4 * idx, []⟩, acc]⟩ :: rest.1, rest.2)

theorem dotAcc_length (lo : Nat) :
    ∀ (idx : Nat) (acc : Opd) (base : Nat) (es : List Opd),
      (dotAcc lo idx acc base es).1.length = es.length
  | _, _, _, [] => rfl
  | idx, acc, base, _ :: es => by
    simp only [dotAcc, List.length_cons, dotAcc_length]

/-- One lane of a `2^c`-to-1 cap check using shared indicator operands `eqOps` (`2^c + 2` rows). -/
def dotLane (eqOps : List Opd) (lo A : Nat) (answer : List Nat) (zeroOp g : Opd) (base l : Nat) : List LRow :=
  let d := dotAcc (lo + l) 0 zeroOp base eqOps
  let k := base + d.1.length
  d.1 ++ [⟨.lin 1 0, .K, [d.2, .abs ⟨.K, A + l, answer⟩]⟩, ⟨.assert0, .K, [.cur k, g]⟩]

theorem dotLane_length (eqOps : List Opd) (lo A : Nat) (answer : List Nat) (zeroOp g : Opd) (base l : Nat) :
    (dotLane eqOps lo A answer zeroOp g base l).length = eqOps.length + 2 := by
  simp only [dotLane, List.length_append, List.length_cons, List.length_nil, dotAcc_length]

/-- Inline `2^c`-to-1 Merkle cap check via `capTpl2D` (2D-factored shared-eq MUX, zero `.readd`):
row length check, constant-zero row, shared 2D indicator tensor, and 4 inner-product lanes
(`5 * 2^c + 2*(2^(c/2) + 2^(c - c/2)) + 5` rows for `c ≥ 2`). -/
def capTplStrided (lenL row A lo _rlo _m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat) (sz : List Nat) :
    List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let zeroOp : Opd := .cur 2
  let eq := eqBuild2D bt sb zeroOp c 3
  let b0 := 3 + eq.1.length
  let laneLen := eq.2.length + 2
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
   ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.lin 1 0, .K, [g, g]⟩] ++ eq.1 ++
    dotLane eq.2 lo A answer zeroOp g b0 0 ++
    dotLane eq.2 lo A answer zeroOp g (b0 + laneLen) 1 ++
    dotLane eq.2 lo A answer zeroOp g (b0 + 2 * laneLen) 2 ++
    dotLane eq.2 lo A answer zeroOp g (b0 + 3 * laneLen) 3

def capLoopStrided (dims : List Nat) (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz)
  pure ()

private theorem bitSum_add (M : Mem) (bt : Nat) (st J : List Nat) (c1 : Nat) :
    ∀ c2, bitSum M bt st J (c1 + c2) =
      bitSum M bt st J c1 + 2 ^ c1 * bitSum M (bt + c1) st J c2
  | 0 => by simp [bitSum]
  | c2 + 1 => by
    rw [show c1 + (c2 + 1) = (c1 + c2) + 1 by omega, bitSum_succ, bitSum_add M bt st J c1 c2,
      bitSum_succ, Nat.mul_add, ← Nat.add_assoc, show bt + c1 + c2 = bt + (c1 + c2) by omega]
    split_ifs <;> simp [Nat.pow_add, Nat.add_assoc]

private theorem eqStep_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {b zeroOp : Opd} {bVal : FK} {jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum)
    (hz : zeroOp.val M (loop dims tpl p).1 jf = FE.ofK 0)
    (hbv : b.val M (loop dims tpl p).1 jf = FE.ofK bVal) (hb : bVal = 0 ∨ bVal = 1) :
    ∀ (base : Nat) (vs : List Opd) (f : Nat → FK),
      (∀ j < vs.length, (vs.getD j zeroOp).val M (loop dims tpl p).1 jf = FE.ofK (f j)) →
      base + 2 * vs.length ≤ tpl.length →
      (∀ i < 2 * vs.length, tpl.getD (base + i) default = (eqStep b zeroOp base vs).1.getD i default) →
      (∀ j < vs.length, ((eqStep b zeroOp base vs).2.1.getD j zeroOp).val M (loop dims tpl p).1 jf =
        FE.ofK (if bVal = 1 then 0 else f j)) ∧
      (∀ j < vs.length, ((eqStep b zeroOp base vs).2.2.getD j zeroOp).val M (loop dims tpl p).1 jf =
        FE.ofK (if bVal = 1 then f j else 0))
  | _, [], _, _, _, _ => ⟨fun _ hj => by simp at hj, fun _ hj => by simp at hj⟩
  | base, v :: vs, f, hvs, hfit, hslice => by
    have h01 : (0 : FK) ≠ 1 := by decide
    have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf = ((loop dims tpl p).1.cell t jf).val M :=
      fun t => Opd.val_cur _ _ hjf t
    have hv0 : v.val M (loop dims tpl p).1 jf = FE.ofK (f 0) := by
      simpa using hvs 0 (by simp)
    have hr0 : (loop dims tpl p).1.tpl.getD base default = ⟨.muladd, .K, [v, b, zeroOp]⟩ := by
      show tpl.getD base default = _
      have h := hslice 0 (by simp)
      simpa [eqStep] using h
    have hr1 : (loop dims tpl p).1.tpl.getD (base + 1) default = ⟨.lin 1 0, .K, [v, .cur base]⟩ := by
      show tpl.getD (base + 1) default = _
      have h := hslice 1 (by simp; omega)
      simpa [eqStep] using h
    have e0 := lrel_muladd hr0 (hR base (by simp at hfit; omega))
    have e1 := lrel_lin hr1 (hR (base + 1) (by simp at hfit; omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vc, hv0, hbv, hz, ofK_one, one_mul,
      ofK_zero, add_zero] at e0 e1
    rw [e0] at e1
    rw [← ofK_mul] at e0
    rw [← ofK_mul, ← ofK_add] at e1
    have hhi0 : ((loop dims tpl p).1.cell base jf).val M = FE.ofK (if bVal = 1 then f 0 else 0) := by
      rw [e0]; rcases hb with rfl | rfl
      · simp [h01]
      · simp
    have hlo0 : ((loop dims tpl p).1.cell (base + 1) jf).val M = FE.ofK (if bVal = 1 then 0 else f 0) := by
      rw [e1]; rcases hb with rfl | rfl
      · simp [h01]
      · simp [FK.add_self]
    have hrest_slice : ∀ i < 2 * vs.length,
        tpl.getD (base + 2 + i) default = (eqStep b zeroOp (base + 2) vs).1.getD i default := by
      intro i hi
      have h := hslice (i + 2) (by simp; omega)
      rw [show base + 2 + i = base + (i + 2) by omega, h]
      simp only [eqStep, List.cons_append, List.nil_append, List.getD_cons_succ]
    have ih := eqStep_spec hR hjf hz hbv hb (base + 2) vs (fun j => f (j + 1))
      (fun j hj => by simpa using hvs (j + 1) (by simp; omega))
      (by simp at hfit; omega) hrest_slice
    constructor
    · intro j hj
      cases j with
      | zero => simp only [eqStep, List.getD_cons_zero, vc, hlo0]
      | succ j =>
        simp only [eqStep, List.getD_cons_succ]
        exact ih.1 j (by simp at hj; omega)
    · intro j hj
      cases j with
      | zero => simp only [eqStep, List.getD_cons_zero, vc, hhi0]
      | succ j =>
        simp only [eqStep, List.getD_cons_succ]
        exact ih.2 j (by simp at hj; omega)

private theorem eqBuild_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {bt : Nat} {sb : List Nat} {zeroOp : Opd} {jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum)
    (hz : zeroOp.val M (loop dims tpl p).1 jf = FE.ofK 0) :
    ∀ (k base : Nat), 1 ≤ k →
      (∀ y < k, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1) →
      base + (eqBuild bt sb zeroOp k base).1.length ≤ tpl.length →
      (∀ i < (eqBuild bt sb zeroOp k base).1.length,
        tpl.getD (base + i) default = (eqBuild bt sb zeroOp k base).1.getD i default) →
      ∀ j < 2 ^ k, ((eqBuild bt sb zeroOp k base).2.getD j zeroOp).val M (loop dims tpl p).1 jf =
        FE.ofK (if j = bitSum M bt sb (unflat dims jf) k then 1 else 0)
  | 0, _, hk, _, _, _, _, _ => by omega
  | 1, base, _, hb, hfit, hslice, j, hj => by
    have h01 : (0 : FK) ≠ 1 := by decide
    have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf = ((loop dims tpl p).1.cell t jf).val M :=
      fun t => Opd.val_cur _ _ hjf t
    have vb0 : (Opd.abs ⟨.K, bt, sb⟩).val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (bt + 0 + dot sb (unflat dims jf))) := by
      rw [Opd.val_absK]; rfl
    have hr0 : (loop dims tpl p).1.tpl.getD base default =
        ⟨.lin 0 1, .K, [.abs ⟨.K, bt, sb⟩, .abs ⟨.K, bt, sb⟩]⟩ := by
      show tpl.getD base default = _
      simpa [eqBuild] using hslice 0 (by simp [eqBuild])
    have e0 := lrel_lin hr0 (hR base (by simp [eqBuild] at hfit; omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb0, ofK_zero, zero_mul, add_zero] at e0
    rw [← ofK_add] at e0
    have hbs : bitSum M bt sb (unflat dims jf) 1 =
        if M.k (bt + 0 + dot sb (unflat dims jf)) = 1 then 1 else 0 := by
      simp [bitSum]
    have hbit := hb 0 (by omega)
    simp only [Nat.add_zero] at hbit hbs
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simp only [eqBuild, List.getD_cons_zero, vc, e0, hbs]
      rcases hbit with h0 | h1
      · simp [h0, h01]
      · simp [h1, FK.add_self]
    · simp only [eqBuild, List.getD_cons_succ, List.getD_cons_zero, vb0, hbs, Nat.add_zero]
      rcases hbit with h0 | h1
      · simp [h0, h01]
      · simp [h1]
  | k + 2, base, _, hb, hfit, hslice, j, hj => by
    set prev := eqBuild bt sb zeroOp (k + 1) base
    set b : Opd := .abs ⟨.K, bt + (k + 1), sb⟩
    set step := eqStep b zeroOp (base + prev.1.length) prev.2
    have hprev_ops : prev.2.length = 2 ^ (k + 1) := eqBuild_ops_length bt sb zeroOp (k + 1) base (by omega)
    have hstep_lens := eqStep_lengths b zeroOp (base + prev.1.length) prev.2
    have hrows : (eqBuild bt sb zeroOp (k + 2) base).1 = prev.1 ++ step.1 := rfl
    have hops : (eqBuild bt sb zeroOp (k + 2) base).2 = step.2.1 ++ step.2.2 := rfl
    have hlen : (eqBuild bt sb zeroOp (k + 2) base).1.length = prev.1.length + step.1.length :=
      List.length_append
    have hslice_prev : ∀ i < prev.1.length, tpl.getD (base + i) default = prev.1.getD i default := by
      intro i hi
      rw [hslice i (by omega), hrows, List.getD_append _ _ _ _ hi]
    have hslice_step : ∀ i < 2 * prev.2.length,
        tpl.getD (base + prev.1.length + i) default = step.1.getD i default := by
      intro i hi
      rw [show base + prev.1.length + i = base + (prev.1.length + i) by omega,
        hslice (prev.1.length + i) (by rw [hlen, hstep_lens.1]; omega), hrows,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    have hprev_eq : (eqBuild bt sb zeroOp (k + 1) base).1.length = prev.1.length := rfl
    have hstep_eq : step.1.length = 2 * prev.2.length := hstep_lens.1
    have ih := eqBuild_spec hR hjf hz (k + 1) base (by omega) (fun y hy => hb y (by omega))
      (by omega) hslice_prev
    have hbv : b.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (bt + (k + 1) + dot sb (unflat dims jf))) := by
      rw [Opd.val_absK]; rfl
    have hst := eqStep_spec hR hjf hz hbv (hb (k + 1) (by omega)) (base + prev.1.length) prev.2
      (fun idx => if idx = bitSum M bt sb (unflat dims jf) (k + 1) then 1 else 0)
      (fun idx hidx => ih idx (by omega))
      (by omega) hslice_step
    have hlt_bs : bitSum M bt sb (unflat dims jf) (k + 1) < 2 ^ (k + 1) := bitSum_lt ..
    have hbs : bitSum M bt sb (unflat dims jf) (k + 2) =
        bitSum M bt sb (unflat dims jf) (k + 1) +
          if M.k (bt + (k + 1) + dot sb (unflat dims jf)) = 1 then 2 ^ (k + 1) else 0 :=
      bitSum_succ ..
    rw [hops, hbs]
    by_cases hlow : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [hstep_lens.2.1, hprev_ops]; exact hlow)]
      rw [hst.1 j (by rw [hprev_ops]; exact hlow)]
      congr 1
      by_cases hbit : M.k (bt + (k + 1) + dot sb (unflat dims jf)) = 1
      · simp [hbit, show j ≠ bitSum M bt sb (unflat dims jf) (k + 1) + 2 ^ (k + 1) by omega]
      · simp [hbit]
    · have hge : step.2.1.length ≤ j := by rw [hstep_lens.2.1, hprev_ops]; omega
      have hsub : j - step.2.1.length < prev.2.length := by
        rw [hstep_lens.2.1, hprev_ops]; rw [Nat.pow_succ] at hj; omega
      rw [List.getD_append_right _ _ _ _ hge, hst.2 _ hsub, hstep_lens.2.1, hprev_ops]
      congr 1
      by_cases hbit : M.k (bt + (k + 1) + dot sb (unflat dims jf)) = 1
      · rw [if_pos hbit, if_pos hbit]
        by_cases heq : j - 2 ^ (k + 1) = bitSum M bt sb (unflat dims jf) (k + 1)
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega)]
      · rw [if_neg hbit, if_neg hbit, Nat.add_zero, if_neg (by omega)]

private theorem eqOuterRow_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {h zeroOp : Opd} {hv : FK} {jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum)
    (hz : zeroOp.val M (loop dims tpl p).1 jf = FE.ofK 0)
    (hhv : h.val M (loop dims tpl p).1 jf = FE.ofK hv) :
    ∀ (base : Nat) (los : List Opd) (fl : Nat → FK),
      (∀ il < los.length, (los.getD il zeroOp).val M (loop dims tpl p).1 jf = FE.ofK (fl il)) →
      base + los.length ≤ tpl.length →
      (∀ i < los.length, tpl.getD (base + i) default = (eqOuterRow h zeroOp base los).1.getD i default) →
      ∀ il < los.length, ((eqOuterRow h zeroOp base los).2.getD il zeroOp).val M (loop dims tpl p).1 jf =
        FE.ofK (hv * fl il)
  | _, [], _, _, _, _, _, hil => by simp at hil
  | base, lo :: los, fl, hlos, hfit, hslice, il, hil => by
    have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf = ((loop dims tpl p).1.cell t jf).val M :=
      fun t => Opd.val_cur _ _ hjf t
    cases il with
    | zero =>
      have hlo0 : lo.val M (loop dims tpl p).1 jf = FE.ofK (fl 0) := by simpa using hlos 0 (by simp)
      have hr0 : (loop dims tpl p).1.tpl.getD base default = ⟨.muladd, .K, [h, lo, zeroOp]⟩ := by
        show tpl.getD base default = _
        simpa [eqOuterRow] using hslice 0 (by simp)
      have e0 := lrel_muladd hr0 (hR base (by simp at hfit; omega))
      simp only [List.getD_cons_zero, List.getD_cons_succ, hhv, hlo0, hz, ofK_zero, add_zero] at e0
      rw [← ofK_mul] at e0
      simp only [eqOuterRow, List.getD_cons_zero, vc, e0]
    | succ il =>
      have hrest_slice : ∀ i < los.length,
          tpl.getD (base + 1 + i) default = (eqOuterRow h zeroOp (base + 1) los).1.getD i default := by
        intro i hi
        have h' := hslice (i + 1) (by simp; omega)
        rw [show base + 1 + i = base + (i + 1) by omega, h']
        simp only [eqOuterRow, List.getD_cons_succ]
      simp only [eqOuterRow, List.getD_cons_succ]
      exact eqOuterRow_spec hR hjf hz hhv (base + 1) los (fun k => fl (k + 1))
        (fun k hk => by simpa using hlos (k + 1) (by simp; omega))
        (by simp at hfit; omega) hrest_slice il (by simp at hil; omega)

private theorem eqOuter_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {loOps : List Opd} {zeroOp : Opd} {fl : Nat → FK} {jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum)
    (hz : zeroOp.val M (loop dims tpl p).1 jf = FE.ofK 0)
    (hloPos : 0 < loOps.length)
    (hlos : ∀ il < loOps.length, (loOps.getD il zeroOp).val M (loop dims tpl p).1 jf = FE.ofK (fl il)) :
    ∀ (base : Nat) (his : List Opd) (fh : Nat → FK),
      (∀ ih < his.length, (his.getD ih zeroOp).val M (loop dims tpl p).1 jf = FE.ofK (fh ih)) →
      base + his.length * loOps.length ≤ tpl.length →
      (∀ i < his.length * loOps.length,
        tpl.getD (base + i) default = (eqOuter loOps zeroOp base his).1.getD i default) →
      ∀ idx < his.length * loOps.length,
        ((eqOuter loOps zeroOp base his).2.getD idx zeroOp).val M (loop dims tpl p).1 jf =
          FE.ofK (fh (idx / loOps.length) * fl (idx % loOps.length))
  | _, [], _, _, _, _, _, hidx => by simp at hidx
  | base, h :: his, fh, hhis, hfit, hslice, idx, hidx => by
    set r := eqOuterRow h zeroOp base loOps
    set rest := eqOuter loOps zeroOp (base + r.1.length) his
    have hrl := eqOuterRow_lengths h zeroOp base loOps
    have hrestl := eqOuter_lengths loOps zeroOp (base + r.1.length) his
    have htot : (h :: his).length * loOps.length = loOps.length + his.length * loOps.length := by
      simp [Nat.succ_mul, Nat.add_comm]
    by_cases hlt : idx < loOps.length
    · have hdiv : idx / loOps.length = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % loOps.length = idx := Nat.mod_eq_of_lt hlt
      have hsr : ∀ i < loOps.length, tpl.getD (base + i) default = r.1.getD i default := by
        intro i hi
        rw [hslice i (by omega)]
        exact List.getD_append _ _ _ _ (by rw [hrl.1]; exact hi)
      have hh0 : h.val M (loop dims tpl p).1 jf = FE.ofK (fh 0) := by simpa using hhis 0 (by simp)
      change ((r.2 ++ rest.2).getD idx zeroOp).val M (loop dims tpl p).1 jf = _
      rw [List.getD_append _ _ _ _ (by rw [hrl.2]; exact hlt), hdiv, hmod]
      exact eqOuterRow_spec hR hjf hz hh0 base loOps fl hlos (by omega) hsr idx hlt
    · have hge : r.2.length ≤ idx := by rw [hrl.2]; omega
      have hsub : idx - loOps.length < his.length * loOps.length := by omega
      have hsrest : ∀ i < his.length * loOps.length,
          tpl.getD (base + r.1.length + i) default = rest.1.getD i default := by
        intro i hi
        rw [show base + r.1.length + i = base + (r.1.length + i) by omega,
          hslice (r.1.length + i) (by rw [hrl.1]; omega)]
        change (r.1 ++ rest.1).getD (r.1.length + i) default = _
        rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      have ih := eqOuter_spec hR hjf hz hloPos hlos (base + r.1.length) his (fun k => fh (k + 1))
        (fun k hk => by simpa using hhis (k + 1) (by simp; omega))
        (by rw [hrl.1]; omega) hsrest (idx - loOps.length) hsub
      change ((r.2 ++ rest.2).getD idx zeroOp).val M (loop dims tpl p).1 jf = _
      rw [List.getD_append_right _ _ _ _ hge, hrl.2, ih]
      have hdiv : idx / loOps.length = (idx - loOps.length) / loOps.length + 1 := by
        have h1 : idx = (idx - loOps.length) + loOps.length := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hloPos]
      have hmod : idx % loOps.length = (idx - loOps.length) % loOps.length := by
        have h1 : idx = (idx - loOps.length) + loOps.length := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      rw [hdiv, hmod]

private theorem eqBuild2D_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {bt : Nat} {sb : List Nat} {zeroOp : Opd} {c base jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum)
    (hz : zeroOp.val M (loop dims tpl p).1 jf = FE.ofK 0)
    (hc : 1 ≤ c)
    (hb : ∀ y < c, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1)
    (hfit : base + (eqBuild2D bt sb zeroOp c base).1.length ≤ tpl.length)
    (hslice : ∀ i < (eqBuild2D bt sb zeroOp c base).1.length,
      tpl.getD (base + i) default = (eqBuild2D bt sb zeroOp c base).1.getD i default) :
    ∀ idx < 2 ^ c, ((eqBuild2D bt sb zeroOp c base).2.getD idx zeroOp).val M (loop dims tpl p).1 jf =
      FE.ofK (if idx = bitSum M bt sb (unflat dims jf) c then 1 else 0) := by
  unfold eqBuild2D at hfit hslice ⊢
  split_ifs at hfit hslice ⊢ with hlt
  · exact eqBuild_spec hR hjf hz c base hc hb hfit hslice
  · dsimp only at hfit hslice ⊢
    set c1 := c / 2
    set c2 := c - c1
    set lo := eqBuild bt sb zeroOp c1 base
    set hi := eqBuild (bt + c1) sb zeroOp c2 (base + lo.1.length)
    set prod := eqOuter lo.2 zeroOp (base + lo.1.length + hi.1.length) hi.2
    have hc1 : 1 ≤ c1 := by omega
    have hc2 : 1 ≤ c2 := by omega
    have hc12 : c1 + c2 = c := by omega
    have hlo_ops : lo.2.length = 2 ^ c1 := eqBuild_ops_length bt sb zeroOp c1 base hc1
    have hhi_ops : hi.2.length = 2 ^ c2 := eqBuild_ops_length (bt + c1) sb zeroOp c2 _ hc2
    have hprod_l : prod.1.length = hi.2.length * lo.2.length ∧ prod.2.length = hi.2.length * lo.2.length :=
      eqOuter_lengths lo.2 zeroOp (base + lo.1.length + hi.1.length) hi.2
    have hlo_eq : (eqBuild bt sb zeroOp c1 base).1.length = lo.1.length := rfl
    have hlo2_eq : (eqBuild bt sb zeroOp c1 base).2.length = lo.2.length := rfl
    have hhi_eq : (eqBuild (bt + c1) sb zeroOp c2 (base + lo.1.length)).1.length = hi.1.length := rfl
    have htot_l : (lo.1 ++ hi.1 ++ prod.1).length = lo.1.length + hi.1.length + prod.1.length := by
      simp [List.length_append, Nat.add_assoc]
    have hsl_lo : ∀ i < lo.1.length, tpl.getD (base + i) default = lo.1.getD i default := by
      intro i hi'
      rw [hslice i (by omega), List.append_assoc, List.getD_append _ _ _ _ hi']
    have hsl_hi : ∀ i < hi.1.length, tpl.getD (base + lo.1.length + i) default = hi.1.getD i default := by
      intro i hi'
      rw [show base + lo.1.length + i = base + (lo.1.length + i) by omega,
        hslice (lo.1.length + i) (by omega), getD_app2 hi']
    have hsl_prod : ∀ i < hi.2.length * lo.2.length,
        tpl.getD (base + lo.1.length + hi.1.length + i) default = prod.1.getD i default := by
      intro i hi'
      rw [show base + lo.1.length + hi.1.length + i = base + (lo.1.length + hi.1.length + i) by omega,
        hslice (lo.1.length + hi.1.length + i) (by omega), getD_app3]
    have hspec_lo := eqBuild_spec hR hjf hz c1 base hc1 (fun y hy => hb y (by omega))
      (by omega) hsl_lo
    have hspec_hi := eqBuild_spec hR hjf hz c2 (base + lo.1.length) hc2
      (fun y hy => by
        rw [show bt + c1 + y = bt + (c1 + y) by omega]
        exact hb (c1 + y) (by omega))
      (by omega) hsl_hi
    have hspec_prod := eqOuter_spec hR hjf hz (by rw [hlo_ops]; exact Nat.two_pow_pos c1)
      (fun il hil => hspec_lo il (by rw [← hlo_ops]; exact hil))
      (base + lo.1.length + hi.1.length) hi.2
      (fun ih => if ih = bitSum M (bt + c1) sb (unflat dims jf) c2 then 1 else 0)
      (fun ih hih => hspec_hi ih (by rw [← hhi_ops]; exact hih))
      (by rw [hlo2_eq]; omega) hsl_prod
    intro idx hidx
    have hidx' : idx < hi.2.length * lo.2.length := by
      rw [hhi_ops, hlo_ops, ← Nat.pow_add, show c2 + c1 = c by omega]; exact hidx
    rw [hspec_prod idx hidx', hlo2_eq, hlo_ops]
    congr 1
    have hba : bitSum M bt sb (unflat dims jf) c =
        bitSum M bt sb (unflat dims jf) c1 + 2 ^ c1 * bitSum M (bt + c1) sb (unflat dims jf) c2 := by
      rw [← hc12]; exact bitSum_add ..
    have hbs1 : bitSum M bt sb (unflat dims jf) c1 < 2 ^ c1 := bitSum_lt ..
    have hdm : 2 ^ c1 * (idx / 2 ^ c1) + idx % 2 ^ c1 = idx := Nat.div_add_mod idx (2 ^ c1)
    have hmod_lt : idx % 2 ^ c1 < 2 ^ c1 := Nat.mod_lt idx (Nat.two_pow_pos c1)
    rw [hba]
    by_cases h1 : idx / 2 ^ c1 = bitSum M (bt + c1) sb (unflat dims jf) c2
    · rw [h1] at hdm
      by_cases h2 : idx % 2 ^ c1 = bitSum M bt sb (unflat dims jf) c1
      · have heq : idx = bitSum M bt sb (unflat dims jf) c1 + 2 ^ c1 * bitSum M (bt + c1) sb (unflat dims jf) c2 := by omega
        rw [if_pos h1, if_pos h2, one_mul, if_pos heq]
      · have hne : idx ≠ bitSum M bt sb (unflat dims jf) c1 + 2 ^ c1 * bitSum M (bt + c1) sb (unflat dims jf) c2 := by omega
        rw [if_pos h1, if_neg h2, mul_zero, if_neg hne]
    · rw [if_neg h1, zero_mul, if_neg]
      intro heq
      have hq : idx / 2 ^ c1 = bitSum M (bt + c1) sb (unflat dims jf) c2 := by
        have hpos : 0 < 2 ^ c1 := Nat.two_pow_pos c1
        rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hbs1, Nat.zero_add]
      exact h1 hq

private theorem dotAcc_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {lo target jf : Nat} {zeroOp : Opd}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum) :
    ∀ (idx : Nat) (acc : Opd) (accV : FK) (base : Nat) (es : List Opd),
      acc.val M (loop dims tpl p).1 jf = FE.ofK accV →
      (∀ j < es.length, (es.getD j zeroOp).val M (loop dims tpl p).1 jf =
        FE.ofK (if idx + j = target then 1 else 0)) →
      base + es.length ≤ tpl.length →
      (∀ i < es.length, tpl.getD (base + i) default = (dotAcc lo idx acc base es).1.getD i default) →
      (dotAcc lo idx acc base es).2.val M (loop dims tpl p).1 jf =
        FE.ofK (accV + if idx ≤ target ∧ target < idx + es.length then M.k (lo + 4 * target) else 0)
  | idx, acc, accV, _, [], hacc, _, _, _ => by
    simp only [dotAcc, List.length_nil, Nat.add_zero]
    rw [hacc, if_neg (by omega), add_zero]
  | idx, acc, accV, base, e :: es, hacc, hes, hfit, hslice => by
    have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf = ((loop dims tpl p).1.cell t jf).val M :=
      fun t => Opd.val_cur _ _ hjf t
    have he0 : e.val M (loop dims tpl p).1 jf = FE.ofK (if idx = target then 1 else 0) := by
      simpa using hes 0 (by simp)
    have hcap0 : (Opd.abs ⟨.K, lo + 4 * idx, []⟩).val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + 4 * idx)) := by
      rw [Opd.val_absK]; rfl
    have hr0 : (loop dims tpl p).1.tpl.getD base default =
        ⟨.muladd, .K, [e, .abs ⟨.K, lo + 4 * idx, []⟩, acc]⟩ := by
      show tpl.getD base default = _
      simpa [dotAcc] using hslice 0 (by simp)
    have e0 := lrel_muladd hr0 (hR base (by simp at hfit; omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, he0, hcap0, hacc] at e0
    rw [← ofK_mul, ← ofK_add] at e0
    have hrest_slice : ∀ i < es.length,
        tpl.getD (base + 1 + i) default = (dotAcc lo (idx + 1) (.cur base) (base + 1) es).1.getD i default := by
      intro i hi
      have h' := hslice (i + 1) (by simp; omega)
      rw [show base + 1 + i = base + (i + 1) by omega, h']
      simp only [dotAcc, List.getD_cons_succ]
    have ih := dotAcc_spec hR hjf (idx + 1) (.cur base)
      ((if idx = target then 1 else 0) * M.k (lo + 4 * idx) + accV) (base + 1) es
      (by rw [vc, e0])
      (fun j hj => by
        rw [show idx + 1 + j = idx + (j + 1) by omega]
        simpa using hes (j + 1) (by simp; omega))
      (by simp at hfit; omega) hrest_slice
    change (dotAcc lo (idx + 1) (.cur base) (base + 1) es).2.val M (loop dims tpl p).1 jf = _
    rw [ih]
    congr 1
    simp only [List.length_cons]
    by_cases hhit : idx = target
    · subst hhit
      rw [if_pos rfl, one_mul, if_neg (by omega), add_zero, if_pos (by omega), add_comm]
    · rw [if_neg hhit, zero_mul, zero_add]
      have hiff : (idx + 1 ≤ target ∧ target < idx + 1 + es.length) ↔
          (idx ≤ target ∧ target < idx + (es.length + 1)) := by omega
      simp only [hiff]

private theorem capTplStrided_eq {lenL row A lo rlo m : Nat} {s answer : List Nat}
    {bt : Nat} {sb : List Nat} {c z : Nat} {sz : List Nat} {i : Nat}
    (hi : i < (eqBuild2D bt sb (.cur 2) c 3).1.length) :
    (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).getD (3 + i) default =
      (eqBuild2D bt sb (.cur 2) c 3).1.getD i default := by
  let g : Opd := .abs ⟨.K, z, sz⟩
  let h0 : List LRow :=
    [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
     ⟨.assert0, .K, [.cur 0, g]⟩, ⟨.lin 1 0, .K, [g, g]⟩]
  let eq := eqBuild2D bt sb (.cur 2) c 3
  let b0 := 3 + eq.1.length
  let laneLen := eq.2.length + 2
  let L0 := dotLane eq.2 lo A answer (.cur 2) g b0 0
  let L1 := dotLane eq.2 lo A answer (.cur 2) g (b0 + laneLen) 1
  let L2 := dotLane eq.2 lo A answer (.cur 2) g (b0 + 2 * laneLen) 2
  let L3 := dotLane eq.2 lo A answer (.cur 2) g (b0 + 3 * laneLen) 3
  change (h0 ++ eq.1 ++ L0 ++ L1 ++ L2 ++ L3).getD (3 + i) default = eq.1.getD i default
  rw [show h0 ++ eq.1 ++ L0 ++ L1 ++ L2 ++ L3 = h0 ++ eq.1 ++ (L0 ++ L1 ++ L2 ++ L3) by
    simp [List.append_assoc]]
  exact getD_app2 hi

private theorem capTplStrided_lane {lenL row A lo rlo m : Nat} {s answer : List Nat}
    {bt : Nat} {sb : List Nat} {c z : Nat} {sz : List Nat} {l i : Nat}
    (hl : l < 4) (hi : i < (eqBuild2D bt sb (.cur 2) c 3).2.length + 2) :
    let eq := eqBuild2D bt sb (.cur 2) c 3
    let b0 := 3 + eq.1.length
    let laneLen := eq.2.length + 2
    (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).getD (b0 + l * laneLen + i) default =
      (dotLane eq.2 lo A answer (.cur 2) (.abs ⟨.K, z, sz⟩) (b0 + l * laneLen) l).getD i default := by
  let g : Opd := .abs ⟨.K, z, sz⟩
  let h0 : List LRow :=
    [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
     ⟨.assert0, .K, [.cur 0, g]⟩, ⟨.lin 1 0, .K, [g, g]⟩]
  let eq := eqBuild2D bt sb (.cur 2) c 3
  let b0 := 3 + eq.1.length
  let laneLen := eq.2.length + 2
  let L0 := dotLane eq.2 lo A answer (.cur 2) g b0 0
  let L1 := dotLane eq.2 lo A answer (.cur 2) g (b0 + laneLen) 1
  let L2 := dotLane eq.2 lo A answer (.cur 2) g (b0 + 2 * laneLen) 2
  let L3 := dotLane eq.2 lo A answer (.cur 2) g (b0 + 3 * laneLen) 3
  have hL0 : L0.length = laneLen := dotLane_length ..
  have hL1 : L1.length = laneLen := dotLane_length ..
  have hL2 : L2.length = laneLen := dotLane_length ..
  have hL3 : L3.length = laneLen := dotLane_length ..
  change (h0 ++ eq.1 ++ L0 ++ L1 ++ L2 ++ L3).getD (b0 + l * laneLen + i) default = _
  interval_cases l
  · have he : b0 + 0 * laneLen + i = (h0 ++ eq.1).length + i := by simp [h0, b0]; omega
    rw [he, show h0 ++ eq.1 ++ L0 ++ L1 ++ L2 ++ L3 = (h0 ++ eq.1) ++ L0 ++ (L1 ++ L2 ++ L3) by
      simp [List.append_assoc], Nat.zero_mul, Nat.add_zero]
    exact getD_app2 (by rw [hL0]; exact hi)
  · have he : b0 + 1 * laneLen + i = (h0 ++ eq.1 ++ L0).length + i := by simp [h0, b0, hL0]; omega
    rw [he, show h0 ++ eq.1 ++ L0 ++ L1 ++ L2 ++ L3 = (h0 ++ eq.1 ++ L0) ++ L1 ++ (L2 ++ L3) by
      simp [List.append_assoc], Nat.one_mul]
    exact getD_app2 (by rw [hL1]; exact hi)
  · have he : b0 + 2 * laneLen + i = (h0 ++ eq.1 ++ L0 ++ L1).length + i := by
      simp [h0, b0, hL0, hL1]; omega
    rw [he]
    exact getD_app2 (by rw [hL2]; exact hi)
  · have he : b0 + 3 * laneLen + i = (h0 ++ eq.1 ++ L0 ++ L1 ++ L2).length + i := by
      simp [h0, b0, hL0, hL1, hL2]; omega
    rw [he, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- **A cap check**: with the gate `1` and Boolean cap bits, the leaf's length lane is the row length
and the four answer lanes are the cap node's lanes `lo + 4 · idx + l`, `idx` the bits' number. -/
theorem capLoop_specStrided {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {lenL row A lo rlo m bt c z : Nat}
    {s answer sb sz : List Nat}
    (h : SegsHold cx M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2)
    (hA : SegsAssert M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hc : 1 ≤ c) (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb : ∀ y < c, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1)
    {N : Nat} (_hinj : GInj N) (_hN : cx.cells .K ≤ N) (_hlo : lo + 4 * 2 ^ c ≤ N) :
    M.k (lenL + dot s (unflat dims jf)) = kOf row ∧ ∀ l < 4, M.k (A + l + dot answer (unflat dims jf)) =
      M.k (lo + 4 * bitSum M bt sb (unflat dims jf) c + l) := by
  simp only [capLoopStrided, hold_bind, assert_bind] at h hA
  set tpl := capTplStrided lenL row A lo rlo m s answer bt sb c z sz
  set eq := eqBuild2D bt sb (.cur 2) c 3
  set b0 := 3 + eq.1.length
  set laneLen := eq.2.length + 2
  have heq_ops : eq.2.length = 2 ^ c := eqBuild2D_ops_length bt sb (.cur 2) c 3 hc
  have hlen : tpl.length = b0 + 4 * laneLen := by
    simp only [tpl, capTplStrided, List.length_append, List.length_cons, List.length_nil,
      dotLane_length, b0, laneLen, eq]
    omega
  have hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t := fun t ht => loop_rel h.1 hjf (t := t) ht
  have hS : ∀ t < tpl.length, LAssert M (loop dims tpl p).1 jf t := fun t ht => loop_assert hA.1 hjf (t := t) ht
  have vK : ∀ (b : Nat) (st : List Nat),
      (Opd.abs ⟨.K, b, st⟩).val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (b + dot st (unflat dims jf))) := fun b st => by rw [Opd.val_absK]; rfl
  have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf =
      ((loop dims tpl p).1.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  have hzero : ∀ t, t + 1 < tpl.length →
      (loop dims tpl p).1.tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims tpl p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  have hzeroOp : (Opd.cur 2).val M (loop dims tpl p).1 jf = FE.ofK 0 := by
    have h2r : (loop dims tpl p).1.tpl.getD 2 default =
        ⟨.lin 1 0, .K, [.abs ⟨.K, z, sz⟩, .abs ⟨.K, z, sz⟩]⟩ := rfl
    have e2 := lrel_lin h2r (hR 2 (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_one, one_mul, ofK_zero, add_zero] at e2
    rw [vc, e2, ← ofK_add, FK.add_self]
  have heq1 : (eqBuild2D bt sb (.cur 2) c 3).1.length = eq.1.length := rfl
  have heq2 : (eqBuild2D bt sb (.cur 2) c 3).2.length = eq.2.length := rfl
  have heq_spec := eqBuild2D_spec hR hjf hzeroOp hc hb (by omega)
    (fun i hi => capTplStrided_eq hi)
  refine ⟨?_, fun l hl => ?_⟩
  · have h0r : (loop dims tpl p).1.tpl.getD 0 default =
        ⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩ := rfl
    have h1r : (loop dims tpl p).1.tpl.getD 1 default = ⟨.assert0, .K, [.cur 0, .abs ⟨.K, z, sz⟩]⟩ := rfl
    have h0 := lrel_lin h0r (hR 0 (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by omega) h1r _ h0)
  · let base := b0 + l * laneLen
    let d := dotAcc (lo + l) 0 (.cur 2) base eq.2
    let k := base + d.1.length
    have hdl : d.1.length = eq.2.length := dotAcc_length ..
    have hbase : base + laneLen ≤ tpl.length := by
      rw [hlen]
      have h1 : (l + 1) * laneLen ≤ 4 * laneLen := Nat.mul_le_mul_right _ (by omega)
      have h2 : (l + 1) * laneLen = l * laneLen + laneLen := Nat.succ_mul l laneLen
      dsimp only [base]; omega
    have hslice : ∀ i < eq.2.length, tpl.getD (base + i) default = d.1.getD i default := by
      intro i hi
      have h1 := capTplStrided_lane (lenL := lenL) (row := row) (A := A) (lo := lo) (rlo := rlo)
        (m := m) (s := s) (answer := answer) (bt := bt) (sb := sb) (c := c) (z := z) (sz := sz)
        hl (i := i) (by omega)
      dsimp only at h1
      change tpl.getD (base + i) default = _
      rw [h1]
      exact List.getD_append _ _ _ _ (by rw [hdl]; exact hi)
    have hdot := dotAcc_spec (lo := lo + l) (target := bitSum M bt sb (unflat dims jf) c)
      (zeroOp := .cur 2) hR hjf 0 (.cur 2) 0 base eq.2 hzeroOp
      (fun j hj => by simpa using heq_spec j (by rw [← heq_ops]; exact hj))
      (by omega) hslice
    have hbs_lt : bitSum M bt sb (unflat dims jf) c < eq.2.length := by
      rw [heq_ops]; exact bitSum_lt ..
    simp only [Nat.zero_le, Nat.zero_add, true_and, if_pos hbs_lt, zero_add] at hdot
    have hkl : (loop dims tpl p).1.tpl.getD k default =
        ⟨.lin 1 0, .K, [d.2, .abs ⟨.K, A + l, answer⟩]⟩ := by
      show tpl.getD (base + d.1.length) default = _
      have h1 := capTplStrided_lane (lenL := lenL) (row := row) (A := A) (lo := lo) (rlo := rlo)
        (m := m) (s := s) (answer := answer) (bt := bt) (sb := sb) (c := c) (z := z) (sz := sz)
        hl (i := d.1.length) (by omega)
      dsimp only at h1
      rw [h1]
      simp only [dotLane]
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
      rfl
    have hkl1 : (loop dims tpl p).1.tpl.getD (k + 1) default =
        ⟨.assert0, .K, [.cur k, .abs ⟨.K, z, sz⟩]⟩ := by
      have hk1 : k + 1 = base + (d.1.length + 1) := by dsimp only [k]; omega
      show tpl.getD (k + 1) default = _
      have h1 := capTplStrided_lane (lenL := lenL) (row := row) (A := A) (lo := lo) (rlo := rlo)
        (m := m) (s := s) (answer := answer) (bt := bt) (sb := sb) (c := c) (z := z) (sz := sz)
        hl (i := d.1.length + 1) (by omega)
      dsimp only at h1
      rw [hk1, h1]
      simp only [dotLane]
      have hle : (dotAcc (lo + l) 0 (.cur 2) base eq.2).1.length ≤ d.1.length + 1 := by
        change d.1.length ≤ d.1.length + 1; omega
      rw [List.getD_append_right _ _ _ _ hle]
      have hsub : d.1.length + 1 - (dotAcc (lo + l) 0 (.cur 2) base eq.2).1.length = 1 := by
        change d.1.length + 1 - d.1.length = 1; omega
      rw [hsub]
      rfl
    have hdot' : d.2.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + l + 4 * bitSum M bt sb (unflat dims jf) c)) := hdot
    have e := lrel_lin hkl (hR k (by dsimp only [k]; omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, hdot', ofK_one, one_mul, ofK_zero, add_zero] at e
    rw [← ofK_add] at e
    have hEq := (char2_eq (hzero k (by dsimp only [k]; omega) hkl1 _ e)).symm
    rw [hEq]
    exact congrArg M.k (by omega)

end Lvm.Loop.Build
