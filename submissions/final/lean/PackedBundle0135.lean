import PackedBundle0127
import LvmQSigPre
import LvmXLayout
import LvmQSigSound
import PackedBundle0090
import PackedBundle0090Part1
import PackedBundle0121Part1

import PackedBundle0129Part1

section ScopeLvmQLinkSound
-- New for lvm (WP-11b-QL): Q_link's soundness, from its gadgets' specifications.

-- (GOLF2: 11 declarations that `certified` does not use moved verbatim to `LvmE2QNodeFOff`, outside its import closure.)

-- ===== merged from `LvmQLinkPlan` (GOLF module merge: `LvmQLinkPlan.lean` is now a stub importing `LvmQLinkSound`) =====
section
-- New for lvm (WP-11b-QL): the openings of the plan, and the lanes of their entries.

/-!
# The openings of the plan

`opens p` lists the schedule's openings (`OpenInfo`: first entry, level, positions entry, cap
entry and offset), by the same walk as the plan. `open_of_entry`: every leaf or node entry of the
plan lies in an opening, as the corresponding entry of its `openPlan`; `openPlan_getD` reads that
entry; `eLane_open`: inside an opening the lanes are affine in the position and the level.
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay

end Lvm.QLink
end
-- ===== end of `LvmQLinkPlan` =====

-- ===== merged from `LvmQLinkGadgets` (GOLF module merge: `LvmQLinkGadgets.lean` is now a stub importing `LvmQLinkSound`) =====
section
-- New for lvm (WP-11b-QL): Q_link's LoopIR gadgets, written with LvmQBuild.

/-!
# Q_link's gadgets

* **`checkLoop dims gate chks`**: one loop block; per iteration and per check `⟨A, B, k, k'⟩` (affine
  `K` operands) a `lin` row `A + k·B + k'` and an `assert0` of it under `gate`. `checkLoop_spec`: when
  the gate is `1`, `A = k·B + k'` at every iteration (characteristic 2). Length lanes (`A = len`:
  `k = 0`, `k' = len`), FS state copies (`A = B`: `k = 1`) and constant lanes are checks.
* **`nodeLoop`**: per iteration a node query's selection: per lane `S = L + R`, `c = β·S + L`,
  `c = P`. `nodeLoop_spec`: with `β` a bit, `P = (β = 1 ? R : L)` on each of the four lanes.
* **`capLoop`**: per iteration the cap check of a path: the address `g^(lo + 4 · Σ_z β_z 2^z)` from
  the cap bits, its three successors, four `readd` and four equality checks. `capLoop_spec`: with
  bits and `GInj`, the four answer lanes are the cap node's.
* **`split`**: a family of `n` iterations as loops of `2^a` iterations at the binary digits of `n`
  (`chunks`); `split_cover`: every `k < n` lies in one chunk.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! ## Chunks -/

/-- The binary chunks of `[s, s + rem)`: `(start, log size)`, largest first (greedy, at most
`fuel` of them). -/
def chunksG : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, s, rem => if rem = 0 then [] else
      (s, rem.log2) :: chunksG fuel (s + 2 ^ rem.log2) (rem - 2 ^ rem.log2)

/-- The chunks of `[0, n)`: one per binary digit of `n`. -/
def chunks (n : Nat) : List (Nat × Nat) := chunksG n 0 n

theorem chunksG_cover : ∀ (fuel s rem k : Nat), rem ≤ fuel → s ≤ k → k < s + rem →
    ∃ c ∈ chunksG fuel s rem, c.1 ≤ k ∧ k < c.1 + 2 ^ c.2
  | 0, _, _, _, h, h1, h2 => by omega
  | fuel + 1, s, rem, k, h, h1, h2 => by
    have hr : rem ≠ 0 := by (clear * - h1 h2; omega)
    have hle := Nat.log2_self_le hr
    simp only [chunksG, hr, ite_false]
    by_cases hk : k < s + 2 ^ rem.log2
    · exact ⟨(s, rem.log2), by simp, h1, hk⟩
    · have hpos := Nat.two_pow_pos rem.log2
      obtain ⟨c, hc, hc1, hc2⟩ := chunksG_cover fuel (s + 2 ^ rem.log2) (rem - 2 ^ rem.log2) k (by (clear * - h hle hpos; omega))
        (by (clear * - hk; omega)) (by (clear * - h2 hle; omega))
      exact ⟨c, by simp [hc], hc1, hc2⟩

/-- **Every `k < n` lies in a chunk.** -/
theorem chunks_cover {n k : Nat} (hk : k < n) : ∃ c ∈ chunks n, c.1 ≤ k ∧ k < c.1 + 2 ^ c.2 :=
  chunksG_cover n 0 n k le_rfl (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega))) (by (clear * - k n hk; omega))

/-! ## The table-driven lane checks (QLT) -/

/-- The template of the QLT loop: per iteration `k`, from the table cells `qt + 3k + {0, 1, 2}`
(`α = g^e₁`, `β = g^e₂`, `v`): the addresses `g^l·α` (`l = 1…4`) and `g^l·β` (`l = 1…3`), nine
`readd`s (region `[lo, lo + 2^m)`), and the checks `mem[e₁] = v`, `mem[e₁ + 1 + l] = mem[e₂ + l]`. -/
def qltTpl (qt lo m : Nat) (gate : Cell) : List LRow :=
  let α : Opd := .abs ⟨.K, qt, [3]⟩
  let β : Opd := .abs ⟨.K, qt + 1, [3]⟩
  let v : Opd := .abs ⟨.K, qt + 2, [3]⟩
  [⟨.lin (gpow 1 + 1) 0, .K, [α, α]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [α, α]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [α, α]⟩, ⟨.lin (gpow 4 + 1) 0, .K, [α, α]⟩,
   ⟨.lin (gpow 1 + 1) 0, .K, [β, β]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [β, β]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [β, β]⟩,
   ⟨.readd lo m, .K, [α]⟩, ⟨.readd lo m, .K, [.cur 0]⟩, ⟨.readd lo m, .K, [.cur 1]⟩,
   ⟨.readd lo m, .K, [.cur 2]⟩, ⟨.readd lo m, .K, [.cur 3]⟩,
   ⟨.readd lo m, .K, [β]⟩, ⟨.readd lo m, .K, [.cur 4]⟩, ⟨.readd lo m, .K, [.cur 5]⟩,
   ⟨.readd lo m, .K, [.cur 6]⟩,
   ⟨.lin 1 0, .K, [.cur 7, v]⟩, ⟨.assert0, .K, [.cur 16, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 8, .cur 12]⟩, ⟨.assert0, .K, [.cur 18, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 9, .cur 13]⟩, ⟨.assert0, .K, [.cur 20, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 10, .cur 14]⟩, ⟨.assert0, .K, [.cur 22, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 11, .cur 15]⟩, ⟨.assert0, .K, [.cur 24, gate.opd]⟩]

/-- **The QLT loop** over `2^a` table entries. -/
def qltLoop (a qt lo m : Nat) (gate : Cell) : BM Unit := do
  let _ ← loop [a] (qltTpl qt lo m gate)
  pure ()

theorem unflat_one' {a jf : Nat} (h : jf < 2 ^ [a].sum) : unflat [a] jf = [jf] := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h
  simp [unflat, Nat.mod_eq_of_lt h]

theorem gpow_scale (l x : Nat) : gpow x + (gpow l + 1) * gpow x + 0 = gpow (x + l) := by
  rw [gpow_add, add_zero]
  have : gpow x + (gpow l + 1) * gpow x = gpow l * gpow x + (gpow x + gpow x) := by ring
  rw [this, FK.add_self, add_zero, mul_comm]

/-- A loop `readd` whose address operand holds `g^e` reads cell `e`. -/
theorem lreadd_spec {c : Ctx} {M : Mem} {o : LoopOut} {jf t lo m : Nat} {args : List Opd}
    (hr : o.tpl.getD t default = ⟨.readd lo m, .K, args⟩) (h : LRel c M o jf t) {N e : Nat}
    (hinj : GInj N) (hN : c.cells .K ≤ N) (he : e < N)
    (hα : ((args.getD 0 default).val M o jf).c₀ = gpow e) : (o.cell t jf).val M = FE.ofK (M.k e) := by
  obtain ⟨e', he', hx, hres⟩ := lrel_readd hr h
  rw [hα] at hx
  have := hinj e' e (by (clear * - hN he'; omega)) he hx
  subst this
  exact hres

/-- **The QLT loop's checks**: at every iteration whose table entry holds `α = g^e₁`, `β = g^e₂`
(addresses below `N`, `g`-powers injective below `N`), when the gate is `1`:
`mem[e₁] = v` and `mem[e₁ + 1 + l] = mem[e₂ + l]` for `l < 4`. -/
theorem qltLoop_spec {c : Ctx} {M : Mem} {p : Ptr} {a qt lo m : Nat} {g : Nat}
    (h : SegsHold c M p (qltLoop a qt lo m (kc g) p).2) (hA : SegsAssert M p (qltLoop a qt lo m (kc g) p).2)
    (hg1 : M.k g = 1) {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N)
    {jf e₁ e₂ : Nat} (hjf : jf < 2 ^ a) (he₁ : e₁ + 5 ≤ N) (he₂ : e₂ + 4 ≤ N)
    (hα : M.k (qt + 3 * jf) = gpow e₁) (hβ : M.k (qt + 1 + 3 * jf) = gpow e₂) :
    M.k e₁ = M.k (qt + 2 + 3 * jf) ∧ ∀ l < 4, M.k (e₁ + 1 + l) = M.k (e₂ + l) := by
  simp only [qltLoop, hold_bind, assert_bind] at h hA
  have hj : jf < 2 ^ [a].sum := by simpa using hjf
  set o := (loop [a] (qltTpl qt lo m (kc g)) p).1 with ho
  have hR := fun t (ht : t < 26) => loop_rel h.1 hj (t := t) (by simp [qltTpl]; (clear * - ht; omega))
  have hS := fun t (ht : t < 26) => loop_assert hA.1 hj (t := t) (by simp [qltTpl]; (clear * - ht; omega))
  have hu : unflat o.dims jf = [jf] := unflat_one' hj
  -- the operand values
  have vα : (Opd.abs ⟨.K, qt, [3]⟩).val M o jf = FE.ofK (gpow e₁) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]; rw [hα]
  have vβ : (Opd.abs ⟨.K, qt + 1, [3]⟩).val M o jf = FE.ofK (gpow e₂) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]; rw [hβ]
  have vv : (Opd.abs ⟨.K, qt + 2, [3]⟩).val M o jf = FE.ofK (M.k (qt + 2 + 3 * jf)) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]
  -- the addresses g^l·α, g^l·β
  have hadr : ∀ (t l e : Nat) (x : Opd), o.tpl.getD t default = ⟨.lin (gpow l + 1) 0, .K, [x, x]⟩ →
      x.val M o jf = FE.ofK (gpow e) → t < 26 → (o.cell t jf).val M = FE.ofK (gpow (e + l)) := by
    intro t l e x hr hx ht
    rw [lrel_lin hr (hR t ht)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, hx, ofK_zero, add_zero]
    rw [← ofK_mul, ← ofK_add, ← gpow_scale l e, add_zero]
  have a1 := hadr 0 1 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a2 := hadr 1 2 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a3 := hadr 2 3 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a4 := hadr 3 4 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b1 := hadr 4 1 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b2 := hadr 5 2 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b3 := hadr 6 3 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  -- the reads
  have hrd : ∀ (t : Nat) (x : Opd) (e : Nat), o.tpl.getD t default = ⟨.readd lo m, .K, [x]⟩ →
      x.val M o jf = FE.ofK (gpow e) → e < N → t < 26 → (o.cell t jf).val M = FE.ofK (M.k e) := by
    intro t x e hr hx he ht
    exact lreadd_spec hr (hR t ht) hinj hN he (by simp [hx]; rfl)
  have r0 := hrd 7 _ e₁ rfl vα (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r1 := hrd 8 (.cur 0) (e₁ + 1) rfl (by rw [Opd.val_cur _ _ hj]; exact a1) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r2 := hrd 9 (.cur 1) (e₁ + 2) rfl (by rw [Opd.val_cur _ _ hj]; exact a2) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r3 := hrd 10 (.cur 2) (e₁ + 3) rfl (by rw [Opd.val_cur _ _ hj]; exact a3) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r4 := hrd 11 (.cur 3) (e₁ + 4) rfl (by rw [Opd.val_cur _ _ hj]; exact a4) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s0 := hrd 12 _ e₂ rfl vβ (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s1 := hrd 13 (.cur 4) (e₂ + 1) rfl (by rw [Opd.val_cur _ _ hj]; exact b1) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s2 := hrd 14 (.cur 5) (e₂ + 2) rfl (by rw [Opd.val_cur _ _ hj]; exact b2) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s3 := hrd 15 (.cur 6) (e₂ + 3) rfl (by rw [Opd.val_cur _ _ hj]; exact b3) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  -- the checks
  have hchk : ∀ (t : Nat) (x y : Opd) (X Y : FK), o.tpl.getD t default = ⟨.lin 1 0, .K, [x, y]⟩ →
      o.tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, (kc g).opd]⟩ →
      x.val M o jf = FE.ofK X → y.val M o jf = FE.ofK Y → t + 1 < 26 → X = Y := by
    intro t x y X Y hr hr2 hx hy ht
    have hl := lrel_lin hr (hR t (by (clear * - ht; omega)))
    have ha := lassert_of hr2 (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hl ha
    rw [Cell.val_opd, Opd.val_cur _ _ hj, hl, hx, hy, Cell.val_K, hg1, ofK_one, one_mul,
      ofK_zero, add_zero, one_mul, ← ofK_add] at ha
    have := ofK_inj (ha.trans ofK_zero.symm)
    have e := congrArg (· + Y) this
    simpa [add_assoc, FK.add_self] using e
  refine ⟨hchk 16 (.cur 7) _ _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r0) vv (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), fun l hl => ?_⟩
  interval_cases l
  · exact hchk 18 (.cur 8) (.cur 12) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r1)
      (by rw [Opd.val_cur _ _ hj]; exact s0) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 20 (.cur 9) (.cur 13) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r2)
      (by rw [Opd.val_cur _ _ hj]; exact s1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 22 (.cur 10) (.cur 14) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r3)
      (by rw [Opd.val_cur _ _ hj]; exact s2) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 24 (.cur 11) (.cur 15) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r4)
      (by rw [Opd.val_cur _ _ hj]; exact s3) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))

/-! ## Node queries -/

/-- A `K` word with the bits of `n` (not the field's `n`!). -/
def kOf (n : Nat) : FK := ⟨n.toUInt64⟩

/-- The rows of one lane `l` of a node check (rows `2 + 4l …`): `S = L + R`, `c = β·S + L`,
`d = c + P`, `z·d = 0`. -/
def nodeLane (L R P : Nat) (s : List Nat) (β g : Opd) (l : Nat) : List LRow :=
  [⟨.lin 1 0, .K, [.abs ⟨.K, L + l, s⟩, .abs ⟨.K, R + l, s⟩]⟩,
   ⟨.muladd, .K, [β, .cur (2 + 4 * l), .abs ⟨.K, L + l, s⟩]⟩,
   ⟨.lin 1 0, .K, [.cur (3 + 4 * l), .abs ⟨.K, P + l, s⟩]⟩,
   ⟨.assert0, .K, [.cur (4 + 4 * l), g]⟩]

/-- **The node template**: the length lane `len` is 64, and on each of the four lanes the previous
answer `P` is the half (`L` or `R`) the bit `β` selects; `z` gates every assertion. Lane operands move
with strides `s`, the bit with `sb`, the gate with `sz`. -/
def nodeTpl (len L R P : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (z : Nat) (sz : List Nat) : List LRow :=
  let β : Opd := .abs ⟨.K, bt, sb⟩
  let g : Opd := .abs ⟨.K, z, sz⟩
  [⟨.lin 0 (kOf 64), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩] ++
    nodeLane L R P s β g 0 ++ nodeLane L R P s β g 1 ++ nodeLane L R P s β g 2 ++ nodeLane L R P s β g 3

def nodeLoop (dims : List Nat) (len L R P : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (nodeTpl len L R P s bt sb z sz)
  pure ()

theorem char2_eq {a b : FK} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h; simpa [add_assoc, FK.add_self] using this

/-- The value of an `assert0` row's gated check: `z·d = 0`, `z = 1` gives `d = 0`. -/
theorem gate_one {z d : FK} (h : FE.ofK z * FE.ofK d = 0) (hz : z = 1) : d = 0 := by
  rw [hz, ofK_one, one_mul, ← ofK_zero] at h; exact ofK_inj h

/-! ## Cap checks -/

/-- The address chain's rows for bits `1 … c − 1`: per bit `z` (rows `2z + 1`, `2z + 2`)
`u = (G + 1)·acc`, `acc' = β_z·u + acc` with `G = g^(4 · 2^z)`. -/
def capChain (bt : Nat) (sb : List Nat) (c : Nat) : List LRow :=
  (List.range (c - 1)).flatMap fun y =>
    [⟨.lin (gpow (4 * 2 ^ (y + 1))) 0, .K, [.cur (2 * (y + 1)), .cur (2 * (y + 1))]⟩,
     ⟨.muladd, .K, [.abs ⟨.K, bt + (y + 1), sb⟩, .cur (2 * (y + 1) + 1), .cur (2 * (y + 1))]⟩]

/-- **The cap template** (per position): the leaf's length lane is the row length; the address
`α = g^(lo + 4 · Σ_z β_z 2^z)` from the `c` cap bits (row `2c`), `g^l·α`, four `readd`s, and the four
answer lanes `A + l` equal to them. Lane operands move with `s`, bits with `sb`, the gate with `sz`. -/
def capTpl (lenL row A lo rlo m : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat) (sz : List Nat) :
    List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let e := 2 * c
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.lin (gpow lo * (gpow 4 + 1) + 1) (gpow lo), .K, [.abs ⟨.K, bt, sb⟩, .abs ⟨.K, bt, sb⟩]⟩] ++
  capChain bt sb c ++
  [⟨.lin (gpow 1 + 1) 0, .K, [.cur e, .cur e]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [.cur e, .cur e]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [.cur e, .cur e]⟩,
   ⟨.readd rlo m, .K, [.cur e]⟩, ⟨.readd rlo m, .K, [.cur (e + 1)]⟩, ⟨.readd rlo m, .K, [.cur (e + 2)]⟩,
   ⟨.readd rlo m, .K, [.cur (e + 3)]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 4), .abs ⟨.K, A, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 8), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 5), .abs ⟨.K, A + 1, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 10), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 6), .abs ⟨.K, A + 2, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 12), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 7), .abs ⟨.K, A + 3, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 14), g]⟩]

def capLoop (dims : List Nat) (lenL row A lo rlo m : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (capTpl lenL row A lo rlo m s bt sb c z sz)
  pure ()

/-- The number whose bit `y < n` is `1` iff cell `bt + y` (moved by `st` at `J`) holds `1`. -/
def bitSum (M : Mem) (bt : Nat) (st J : List Nat) (n : Nat) : Nat :=
  ((List.range n).map fun y => if M.k (bt + y + dot st J) = 1 then 2 ^ y else 0).sum

theorem bitSum_succ (M : Mem) (bt : Nat) (st J : List Nat) (n : Nat) :
    bitSum M bt st J (n + 1) = bitSum M bt st J n + (if M.k (bt + n + dot st J) = 1 then 2 ^ n else 0) := by
  simp [bitSum, List.range_succ]

end Lvm.Loop.Build
end
-- ===== end of `LvmQLinkGadgets` =====

-- ===== merged from `LvmQLink` (GOLF module merge: `LvmQLink.lean` is now a stub importing `LvmQLinkSound`) =====
section
-- New for lvm (WP-11b-QL): the Q_link program (BLUEPRINT §4.6), written with LvmQBuild.

/-!
# Q_link: the stream is a trace of the schedule

Inputs (`Layout`): the stream lane `j` is the `K` cell `sb + j`; the node flag `fg`; the static
lane-check table **QLT** (`qt`, three cells per entry: `g^e₁`, `g^e₂`, `v`); the position bits
(`bb`, per opening a region of `H` cells per position, positions padded to their chunks); the
positions' BITS fields (`fl`: per position its low and its high field, A20).

Program (`qlink`), few loop blocks (A20: piece count binds):
0. the **position cells** (`posLoop`, A20): position `g` (all openings' positions in order) is the sum
   of its two BITS fields, `x_g = lo_g + hi_g` (`hi_g = 0` unless the position crosses a lane), the
   `K` cells `pt.k + g` that `Q_arith` reads (`eOfNat q`);
1. a **step array** (`stepArr`): `2^K` copies of the flag, then `2^K` zeros; a chunk of `r` real
   positions out of `2^a` is gated by `Z[2^K − r + j]`;
2. **the QLT loop** (`qltLoop`) over the table (`qltData`): lanes 0 and 1 (the constants), every
   FS entry (its length lane, and its first four lanes against its state entry's answer), and the
   last sponge block's padding lanes (WP-8's `PadOk`);
3. per opening, per position chunk: **cap loops** (the leaf's length lane; the last answer of the
   path against the cap node read at the address the cap bits give) and, per level chunk, **node
   loops** (the node's length lane; the previous answer in the half the position bit selects).

The soundness theorem is `LvmQLinkSound.qlink_sound`.
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build

/-! ## The sponge padding (WP-8's `PadOk`, `padAt`, `nBlk`, verbatim, `rate = 136`) -/

/-- The number of Keccak-256 blocks of an `L`-byte message. -/
def nBlk (L : Nat) : Nat := L / 136 + 1

/-- The padding byte at offset `p` of a padded `L`-byte message (WP-8's `padAt`). -/
def padAt (L p : Nat) : UInt8 :=
  if p = L then (if L % 136 = 136 - 1 then 0x81 else 0x01)
  else if p % 136 = 136 - 1 then 0x80 else 0

/-- **The padding bytes of the stream are pinned** (WP-8's `PadOk` on the stream's bytes). -/
def PadOkB (B : List UInt8) (L : Nat) : Prop := ∀ q, L ≤ q → q < 136 * nBlk L → B.getD q 0 = padAt L q

/-- Lane `q` of the padding, as a number. -/
def padLane (L q : Nat) : Nat := ofLE ((List.range 8).map fun b => padAt L (8 * q + b))

/-! ## Layout and static data -/

/-- Where Q_link's inputs are. -/
structure Layout where
  /-- Stream lane `j` is the `K` cell `sb + j`. -/
  sb : Nat
  /-- The node flag cell. -/
  fg : Nat
  /-- The QLT table: entry `k` at cells `qt + 3k + {0, 1, 2}`. -/
  qt : Nat
  /-- The position bits: per opening, `H` cells per (padded) position. -/
  bb : Nat
  /-- `readd` region: the stream cells `[sb, sb + 2^m)`. -/
  m : Nat
  /-- The step array has `2^K` flags then `2^K` zeros. -/
  K : Nat
  /-- The QLT loop has `2^aQ` iterations. -/
  aQ : Nat
  /-- The positions' BITS fields: position `g`'s low field at `fl + g`, its high field at
  `fl + 2^pa + g`. -/
  fl : Nat
  /-- The positions loop has `2^pa` iterations. -/
  pa : Nat
  deriving Repr, Inhabited

/-- The positions chunks: the largest power of two, then the rest padded to a power of two. -/
def pchunks (t : Nat) : List (Nat × Nat) :=
  if t = 2 ^ t.log2 then [(0, t.log2)] else [(0, t.log2), (2 ^ t.log2, (t - 2 ^ t.log2 - 1).log2 + 1)]

/-- The positions an opening's bit region holds (its chunks, padded). -/
def padT (t : Nat) : Nat := ((pchunks t).map fun c => 2 ^ c.2).sum

/-- The table cells of entries: per entry `g^e₁, g^e₂, v`. -/
def tblOf : List (Nat × Nat × Nat) → List FK
  | [] => []
  | e :: l => Build.gpow e.1 :: Build.gpow e.2.1 :: kOf e.2.2 :: tblOf l

/-! ## The program -/

/-- The step array: `2^K` copies of the gate cell, then `2^K` zeros; returns its first cell. -/
def stepArr (K : Nat) (g : Cell) : BM Nat := do
  let pt ← getPtr
  let _ ← loop [K] [⟨.lin 0 0, .K, [g.opd, g.opd]⟩]
  let _ ← loop [K] [⟨.lin 1 0, .K, [g.opd, g.opd]⟩]
  pure pt.k

/-- The real positions of chunk `(s, a)` of an opening of `t` positions. -/
def realCount (t s a : Nat) : Nat := min (2 ^ a) (t - s)

end Lvm.QLink
end
-- ===== end of `LvmQLink` =====

/-!
# Q_link is sound: its rows and assertions give `LaneLink` and the padding

`qlink_sound`: in any memory where Q_link's rows hold and its assertions hold (the committed memory
by `loopir_sound`, or the interpreter's), with the inputs where `Layout` says (`QIn`: the stream lanes,
the QLT table, the position bits from BITS, the flag `1`), the plan's static checks (`QOk`) and
`g`-powers injective below the cell counts, the stream meets every lane condition of the schedule
(`LaneLink`) and its last sponge block is padded (`PadOkB`, WP-8's `PadOk`).
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build

/-! ## Lanes as cells -/

/-- Stream lane `j` as a `K` value. -/
def laneK (ws : List Word) (j : Nat) : FK := ⟨UInt64.ofBitVec (ws.getD j 0)⟩

theorem laneK_val (ws : List Word) (j : Nat) : (laneK ws j).val.toNat = lw ws j := rfl

theorem lw_of_laneK {ws : List Word} {j j' : Nat} (h : laneK ws j = laneK ws j') : lw ws j = lw ws j' := by
  rw [← laneK_val, h, laneK_val]

theorem kOf_toNat {v : Nat} (hv : v < 2 ^ 64) : (kOf v).val.toNat = v := by
  have : v < 18446744073709551616 := lt_of_lt_of_eq hv (by norm_num)
  simp [kOf, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]

theorem lw_of_kOf {ws : List Word} {j v : Nat} (hv : v < 2 ^ 64) (h : laneK ws j = kOf v) : lw ws j = v := by
  rw [← laneK_val, h, kOf_toNat hv]

/-! ## Extracting a gadget's rows from a program -/

theorem seqAll_both {c : Ctx} {M : Mem} {α : Type} :
    ∀ (ms : List (BM α)) (p : Ptr), SegsHold c M p (seqAll ms p).2 → SegsAssert M p (seqAll ms p).2 →
      ∀ m ∈ ms, ∃ q, SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2
  | [], _, _, _, _, h => by simp at h
  | m :: ms, p, h, hA, m', hm => by
    simp only [seqAll] at h hA
    rw [hold_bind] at h; rw [assert_bind] at hA
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨p, h.1, hA.1⟩
    · rw [hold_bind] at h; rw [assert_bind] at hA
      exact seqAll_both ms _ h.2.1 hA.2.1 m' hm

/-! ## Inputs and static conditions -/

theorem tblOf_length : ∀ l : List (Nat × Nat × Nat), (tblOf l).length = 3 * l.length
  | [] => rfl
  | _ :: l => by simp [tblOf, tblOf_length l]; ring

theorem tblOf_getD : ∀ (l : List (Nat × Nat × Nat)) {k : Nat}, k < l.length →
      (tblOf l).getD (3 * k) 0 = Build.gpow (l.getD k (0, 0, 0)).1 ∧
      (tblOf l).getD (3 * k + 1) 0 = Build.gpow (l.getD k (0, 0, 0)).2.1 ∧
      (tblOf l).getD (3 * k + 2) 0 = kOf (l.getD k (0, 0, 0)).2.2
  | [], _, hk => by simp at hk
  | e :: l, 0, _ => by simp [tblOf]
  | e :: l, k + 1, hk => by
    have := tblOf_getD l (k := k) (by simpa using hk)
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, show 3 * k + 1 + 1 + 1 + 1 = 3 * k + 1 + 1 + 1 + 1 from rfl,
      show 3 * k + 1 + 1 + 1 + 2 = 3 * k + 2 + 1 + 1 + 1 by ring]
    simp only [tblOf, List.getD_cons_succ, Nat.add_assoc] at this ⊢
    exact this

section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}

end

section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}

end

/-! ## The theorem -/

theorem byte_of_lane (ws : List Word) (q b : Nat) (hb : b < 8) :
    (wordsBytes ws).getD (8 * q + b) 0 = ((lw ws q) / 256 ^ b % 256).toUInt8 := by
  rw [← wordByte_eq_getD, wordByte, show (8 * q + b) / 8 = q by (clear * - q b hb; omega), show (8 * q + b) % 8 = b by (clear * - q b hb; omega),
    ← toUInt8_mod]
  rfl

theorem padLane_byte (L q b : Nat) (hb : b < 8) : (padLane L q / 256 ^ b % 256).toUInt8 = padAt L (8 * q + b) := by
  rw [padLane, ofLE_div_mod]
  simp [List.getD_eq_getElem?_getD, hb]

section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}

-- B1-IX: the typed schedule's concrete prefix (`LvmSchedule.phases`) makes the unifier unfold `opens p` to its
-- items; nothing here needs it unfolded

end

end Lvm.QLink

end ScopeLvmQLinkSound

section ScopeLvm6QStmt
-- New for lvm6 (WP CA). The frozen interface of the child-verification phases CA owns (stage doc
-- `docs/lvm6/stages/CA-circuit.md`): the stream as a trace, what `Q_link` and `Q_sig` conclude.

/-!
# CA's frozen statements

The node circuit reads the child's signed trace from the committed `STREAM` block (FORMAT6 §T,
slots 33–34) as stream words `ws`: the bytes `Σ = 0x54 ‖ traceBytes tr'` packed 8 to a word
(season 1's stream; with `|q₀| = 7` every query after `q₀` starts on a word, FORMAT6 §3).

* **`decode6 P ws`**: the trace the stream holds, entry lengths from the plan.
* **`QLinkConcl P c ws`** (CA-2, what `qlink6_sound` concludes): the decoded trace meets its plan
  for the child's statement `c` (`LinkOk6`: the hash chain, the seed, every Merkle path and
  cap) and the trace sponge's last block is padded (`PadOkB`, the hypothesis of CB's trace digest).
* **`ChildHdr6 vk c tr`** (CA-3, from `qsig6_sound`): the child's `HDR` (the seed's bytes from 32: the
  seed is `a₀ ‖ HDR`, FORMAT6 v2.5) passes `V_S`'s header and statement checks (FORMAT6 §2) for `vk`
  and statement `c`.
* **`StreamMap6`**: CA's proposal for the three `STREAM` base offsets CD fixes (FORMAT6 §T).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink

/-! ## The stream as a trace -/

/-- **The trace the stream words hold**: entries `enc64 |q| ‖ q ‖ a` from byte 1 (after the tag). -/
def decode6 (P : List PE6) (ws : List Word) : Trace := readEntries (wordsBytes ws) 1 (P.map PE6.len)

/-- The hashed length of the stream: the tag, then every entry's `8 + |q| + 32` bytes. -/
def hashedLen6 (P : List PE6) : ℕ := 1 + (P.map fun e => 40 + e.len).sum

/-! ## The child's header (FORMAT6 §2) -/

/-- The little-endian number of the 8 bytes of `l` at `o`. -/
def le8 (l : List UInt8) (o : ℕ) : ℕ := ((List.range 8).map fun t => (l.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum

/-- The 32 bytes of `l` at `o` as a digest. -/
def dig32 (l : List UInt8) (o : ℕ) : Digest := Vector.ofFn fun x : Fin 32 => l.getD (o + x.val) 0

/-- The child's `HDR`: the seed's bytes from 32 (FORMAT6 v2.5: the seed is `a₀ ‖ HDR`). -/
def hdrOf6 (tr : Trace) : List UInt8 := (bl (qOf tr 1)).drop 32

/-! ## The `STREAM` map (CA's proposal; CD fixes the constants) -/

/-- The stream word of the seed query's first byte (entry 1 starts at byte `1 + 8 + 7 + 32 = 48`,
its query at byte 56). -/
def seedW : ℕ := 7

/-- The stream word of `HDR` word `k` (FORMAT6 v2.5: the seed is `a₀ ‖ HDR`, 4 words before `HDR`). -/
def hdrW (k : ℕ) : ℕ := seedW + 4 + k

end Lvm6.Q

end ScopeLvm6QStmt
