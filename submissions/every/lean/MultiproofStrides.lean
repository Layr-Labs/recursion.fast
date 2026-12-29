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

/-- Binary-tree inline MUX over `2^c` fixed `K` cells at `lo + 4 * idx` (`0 ≤ idx < 2^c`),
selected by the `c` bits at `bt + y` (`0 ≤ y < c`, LSB first), placed starting at template row `base`.
Emits `2 * (2 ^ c - 1)` rows and zero `.readd` rows. -/
def muxBuild (bt : Nat) (sb : List Nat) : Nat → Nat → Nat → List LRow × Opd
  | 0, lo, _ => ([], .abs ⟨.K, lo, []⟩)
  | c + 1, lo, base =>
    let r0 := muxBuild bt sb c lo base
    let r1 := muxBuild bt sb c (lo + 4 * 2 ^ c) (base + r0.1.length)
    let k := base + r0.1.length + r1.1.length
    let b : Opd := .abs ⟨.K, bt + c, sb⟩
    (r0.1 ++ r1.1 ++ [⟨.lin 1 0, .K, [r0.2, r1.2]⟩, ⟨.muladd, .K, [b, .cur k, r0.2]⟩], .cur (k + 1))

theorem muxBuild_length (bt : Nat) (sb : List Nat) :
    ∀ (c lo base : Nat), (muxBuild bt sb c lo base).1.length = 2 * (2 ^ c - 1)
  | 0, _, _ => rfl
  | c + 1, lo, base => by
    simp only [muxBuild, List.length_append, List.length_cons, List.length_nil, muxBuild_length]
    have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- One lane of a `2^c`-to-1 Merkle cap MUX (fixed cap cells at `lo + 4 * idx + l`, zero `.readd`). -/
def capLaneN (c A lo : Nat) (answer : List Nat) (bt : Nat) (sb : List Nat) (g : Opd) (l : Nat) : List LRow :=
  let base := 2 + l * (2 * 2 ^ c)
  let r := muxBuild bt sb c (lo + l) base
  let k := base + r.1.length
  r.1 ++ [⟨.lin 1 0, .K, [r.2, .abs ⟨.K, A + l, answer⟩]⟩, ⟨.assert0, .K, [.cur k, g]⟩]

theorem capLaneN_length (c A lo : Nat) (answer : List Nat) (bt : Nat) (sb : List Nat) (g : Opd) (l : Nat) :
    (capLaneN c A lo answer bt sb g l).length = 2 * 2 ^ c := by
  simp only [capLaneN, List.length_append, List.length_cons, List.length_nil, muxBuild_length]
  have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  omega

/-- Inline `2^c`-to-1 Merkle cap check (for any `c : Nat`): row length check plus 4-lane binary MUX (zero `.readd`). -/
def capTplStrided (lenL row A lo _rlo _m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat) (sz : List Nat) :
    List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩] ++
    capLaneN c A lo answer bt sb g 0 ++ capLaneN c A lo answer bt sb g 1 ++
    capLaneN c A lo answer bt sb g 2 ++ capLaneN c A lo answer bt sb g 3

theorem capTplStrided_length (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat)
    (c z : Nat) (sz : List Nat) :
    (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).length = 2 + 8 * 2 ^ c := by
  simp only [capTplStrided, List.length_append, List.length_cons, List.length_nil, capLaneN_length]
  ring

def capLoopStrided (dims : List Nat) (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz)
  pure ()

private theorem sel_fk (b u v : FK) (hb : b = 0 ∨ b = 1) :
    b * (u + v) + u = if b = 1 then v else u := by
  have h01 : (0 : FK) ≠ 1 := by decide
  rcases hb with rfl | rfl
  · simp [h01]
  · rw [if_pos rfl, one_mul]
    have : u + v + u = v + (u + u) := by ring
    rw [this, FK.add_self, add_zero]

private theorem muxBuild_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {tpl : List LRow}
    {bt : Nat} {sb : List Nat} {jf : Nat}
    (hR : ∀ t < tpl.length, LRel cx M (loop dims tpl p).1 jf t) (hjf : jf < 2 ^ dims.sum) :
    ∀ (c lo base : Nat),
      (∀ y < c, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1) →
      base + (muxBuild bt sb c lo base).1.length ≤ tpl.length →
      (∀ i < (muxBuild bt sb c lo base).1.length,
        tpl.getD (base + i) default = (muxBuild bt sb c lo base).1.getD i default) →
      (muxBuild bt sb c lo base).2.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + 4 * bitSum M bt sb (unflat dims jf) c))
  | 0, lo, _, _, _, _ => by
    simp only [muxBuild, bitSum, List.range_zero, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    rw [Opd.val_absK]
    rfl
  | c + 1, lo, base, hb, hfit, hslice => by
    set r0 := muxBuild bt sb c lo base
    set r1 := muxBuild bt sb c (lo + 4 * 2 ^ c) (base + r0.1.length)
    set k := base + r0.1.length + r1.1.length
    have hrows : (muxBuild bt sb (c + 1) lo base).1 =
        r0.1 ++ r1.1 ++ [⟨.lin 1 0, .K, [r0.2, r1.2]⟩,
          ⟨.muladd, .K, [.abs ⟨.K, bt + c, sb⟩, .cur k, r0.2]⟩] := rfl
    have hout : (muxBuild bt sb (c + 1) lo base).2 = .cur (k + 1) := rfl
    have hlen : (muxBuild bt sb (c + 1) lo base).1.length = r0.1.length + r1.1.length + 2 := by
      rw [hrows, List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_nil]
    have hslice0 : ∀ i < r0.1.length, tpl.getD (base + i) default = r0.1.getD i default := by
      intro i hi
      rw [hslice i (by omega), hrows, List.append_assoc, List.getD_append _ _ _ _ hi]
    have hslice1 : ∀ i < r1.1.length, tpl.getD (base + r0.1.length + i) default = r1.1.getD i default := by
      intro i hi
      rw [show base + r0.1.length + i = base + (r0.1.length + i) by omega,
        hslice (r0.1.length + i) (by omega), hrows, getD_app2 hi]
    have ih0 : r0.2.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + 4 * bitSum M bt sb (unflat dims jf) c)) :=
      muxBuild_spec hR hjf c lo base (fun y hy => hb y (by omega))
        (by change base + r0.1.length ≤ tpl.length; omega) hslice0
    have ih1 : r1.2.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + 4 * 2 ^ c + 4 * bitSum M bt sb (unflat dims jf) c)) :=
      muxBuild_spec hR hjf c (lo + 4 * 2 ^ c) (base + r0.1.length)
        (fun y hy => hb y (by omega))
        (by change base + r0.1.length + r1.1.length ≤ tpl.length; omega) hslice1
    have h0' : (r0.1 ++ r1.1 ++ ([⟨.lin 1 0, .K, [r0.2, r1.2]⟩,
        ⟨.muladd, .K, [.abs ⟨.K, bt + c, sb⟩, .cur k, r0.2]⟩] : List LRow)).getD (r0.1.length + r1.1.length + 0) default =
        ⟨.lin 1 0, .K, [r0.2, r1.2]⟩ := getD_app3
    have h1' : (r0.1 ++ r1.1 ++ ([⟨.lin 1 0, .K, [r0.2, r1.2]⟩,
        ⟨.muladd, .K, [.abs ⟨.K, bt + c, sb⟩, .cur k, r0.2]⟩] : List LRow)).getD (r0.1.length + r1.1.length + 1) default =
        ⟨.muladd, .K, [.abs ⟨.K, bt + c, sb⟩, .cur k, r0.2]⟩ := getD_app3
    have hrk : (loop dims tpl p).1.tpl.getD k default = ⟨.lin 1 0, .K, [r0.2, r1.2]⟩ := by
      show tpl.getD k default = _
      rw [show k = base + (r0.1.length + r1.1.length) by omega,
        hslice (r0.1.length + r1.1.length) (by omega), hrows]
      simpa only [Nat.add_zero] using h0'
    have hrk1 : (loop dims tpl p).1.tpl.getD (k + 1) default =
        ⟨.muladd, .K, [.abs ⟨.K, bt + c, sb⟩, .cur k, r0.2]⟩ := by
      show tpl.getD (k + 1) default = _
      rw [show k + 1 = base + (r0.1.length + r1.1.length + 1) by omega,
        hslice (r0.1.length + r1.1.length + 1) (by omega), hrows]
      exact h1'
    have e1 := lrel_lin hrk (hR k (by omega))
    have e2 := lrel_muladd hrk1 (hR (k + 1) (by omega))
    have vc : ∀ t, (Opd.cur t).val M (loop dims tpl p).1 jf = ((loop dims tpl p).1.cell t jf).val M :=
      fun t => Opd.val_cur _ _ hjf t
    have vb : (Opd.abs ⟨.K, bt + c, sb⟩).val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (bt + c + dot sb (unflat dims jf))) := by
      rw [Opd.val_absK]; rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, ofK_one, one_mul, ofK_zero, add_zero,
      vc, vb, ih0, ih1] at e1 e2
    rw [hout, vc, e2, e1, ← ofK_add, ← ofK_mul, ← ofK_add, sel_fk _ _ _ (hb c (by omega)), bitSum_succ]
    split_ifs with hbit
    · congr 2; ring
    · simp

private theorem capTplStrided_lane (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat)
    (c z : Nat) (sz : List Nat) {l i : Nat} (hl : l < 4) (hi : i < 2 * 2 ^ c) :
    (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).getD (2 + l * (2 * 2 ^ c) + i) default =
      (capLaneN c A lo answer bt sb (.abs ⟨.K, z, sz⟩) l).getD i default := by
  let g : Opd := .abs ⟨.K, z, sz⟩
  let h0 : List LRow := [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩]
  let L0 := capLaneN c A lo answer bt sb g 0
  let L1 := capLaneN c A lo answer bt sb g 1
  let L2 := capLaneN c A lo answer bt sb g 2
  let L3 := capLaneN c A lo answer bt sb g 3
  have hL0 : L0.length = 2 * 2 ^ c := capLaneN_length ..
  have hL1 : L1.length = 2 * 2 ^ c := capLaneN_length ..
  have hL2 : L2.length = 2 * 2 ^ c := capLaneN_length ..
  have hL3 : L3.length = 2 * 2 ^ c := capLaneN_length ..
  change (h0 ++ L0 ++ L1 ++ L2 ++ L3).getD (2 + l * (2 * 2 ^ c) + i) default = _
  interval_cases l
  · have he : 2 + 0 * (2 * 2 ^ c) + i = h0.length + i := by simp [h0]
    rw [he, show h0 ++ L0 ++ L1 ++ L2 ++ L3 = h0 ++ L0 ++ (L1 ++ L2 ++ L3) by simp [List.append_assoc]]
    exact getD_app2 (by rw [hL0]; exact hi)
  · have he : 2 + 1 * (2 * 2 ^ c) + i = (h0 ++ L0).length + i := by simp [h0, hL0]; omega
    rw [he, show h0 ++ L0 ++ L1 ++ L2 ++ L3 = (h0 ++ L0) ++ L1 ++ (L2 ++ L3) by simp [List.append_assoc]]
    exact getD_app2 (by rw [hL1]; exact hi)
  · have he : 2 + 2 * (2 * 2 ^ c) + i = (h0 ++ L0 ++ L1).length + i := by simp [h0, hL0, hL1]; omega
    rw [he]
    exact getD_app2 (by rw [hL2]; exact hi)
  · have he : 2 + 3 * (2 * 2 ^ c) + i = (h0 ++ L0 ++ L1 ++ L2).length + i := by simp [h0, hL0, hL1, hL2]; omega
    rw [he, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- **A cap check**: with the gate `1` and Boolean cap bits, the leaf's length lane is the row length
and the four answer lanes are the cap node's lanes `lo + 4 · idx + l`, `idx` the bits' number. -/
theorem capLoop_specStrided {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {lenL row A lo rlo m bt c z : Nat}
    {s answer sb sz : List Nat}
    (h : SegsHold cx M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2)
    (hA : SegsAssert M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (_hc : 1 ≤ c) (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb : ∀ y < c, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1)
    {N : Nat} (_hinj : GInj N) (_hN : cx.cells .K ≤ N) (_hlo : lo + 4 * 2 ^ c ≤ N) :
    M.k (lenL + dot s (unflat dims jf)) = kOf row ∧ ∀ l < 4, M.k (A + l + dot answer (unflat dims jf)) =
      M.k (lo + 4 * bitSum M bt sb (unflat dims jf) c + l) := by
  simp only [capLoopStrided, hold_bind, assert_bind] at h hA
  set tpl := capTplStrided lenL row A lo rlo m s answer bt sb c z sz
  have hlen : tpl.length = 2 + 8 * 2 ^ c := capTplStrided_length ..
  have hp2 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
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
  refine ⟨?_, fun l hl => ?_⟩
  · have h0r : (loop dims tpl p).1.tpl.getD 0 default =
        ⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩ := rfl
    have h1r : (loop dims tpl p).1.tpl.getD 1 default = ⟨.assert0, .K, [.cur 0, .abs ⟨.K, z, sz⟩]⟩ := rfl
    have h0 := lrel_lin h0r (hR 0 (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by omega) h1r _ h0)
  · let base := 2 + l * (2 * 2 ^ c)
    let r := muxBuild bt sb c (lo + l) base
    let k := base + r.1.length
    have hrl : r.1.length = 2 * (2 ^ c - 1) := muxBuild_length ..
    have hbase : base + 2 * 2 ^ c ≤ tpl.length := by
      rw [hlen]
      have h1 : (l + 1) * (2 * 2 ^ c) ≤ 4 * (2 * 2 ^ c) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (l + 1) * (2 * 2 ^ c) = l * (2 * 2 ^ c) + 2 * 2 ^ c := Nat.succ_mul l (2 * 2 ^ c)
      dsimp only [base]; omega
    have hslice : ∀ i < r.1.length, tpl.getD (base + i) default = r.1.getD i default := by
      intro i hi
      have h1 := capTplStrided_lane lenL row A lo rlo m s answer bt sb c z sz hl (i := i) (by omega)
      rw [h1]
      exact List.getD_append _ _ _ _ hi
    have hmux : r.2.val M (loop dims tpl p).1 jf =
        FE.ofK (M.k (lo + l + 4 * bitSum M bt sb (unflat dims jf) c)) :=
      muxBuild_spec hR hjf c (lo + l) base hb
        (by change base + r.1.length ≤ tpl.length; omega) hslice
    have hkl : (loop dims tpl p).1.tpl.getD k default =
        ⟨.lin 1 0, .K, [r.2, .abs ⟨.K, A + l, answer⟩]⟩ := by
      show tpl.getD (base + r.1.length) default = _
      rw [capTplStrided_lane lenL row A lo rlo m s answer bt sb c z sz hl (i := r.1.length) (by omega)]
      simp only [capLaneN]
      rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
      rfl
    have hkl1 : (loop dims tpl p).1.tpl.getD (k + 1) default =
        ⟨.assert0, .K, [.cur k, .abs ⟨.K, z, sz⟩]⟩ := by
      have hk1 : k + 1 = base + (r.1.length + 1) := by dsimp only [k]; omega
      show tpl.getD (k + 1) default = _
      rw [hk1, capTplStrided_lane lenL row A lo rlo m s answer bt sb c z sz hl (i := r.1.length + 1) (by omega)]
      simp only [capLaneN]
      have hle : (muxBuild bt sb c (lo + l) base).1.length ≤ r.1.length + 1 := by
        change r.1.length ≤ r.1.length + 1; omega
      rw [List.getD_append_right _ _ _ _ hle]
      have hsub : r.1.length + 1 - (muxBuild bt sb c (lo + l) base).1.length = 1 := by
        change r.1.length + 1 - r.1.length = 1; omega
      rw [hsub]
      rfl
    have e := lrel_lin hkl (hR k (by dsimp only [k]; omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, hmux, ofK_one, one_mul, ofK_zero, add_zero] at e
    rw [← ofK_add] at e
    have hEq := (char2_eq (hzero k (by dsimp only [k]; omega) hkl1 _ e)).symm
    rw [hEq]
    exact congrArg M.k (by omega)

end Lvm.Loop.Build
