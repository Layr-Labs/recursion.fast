-- New for M-f4 (fold F4): the node circuit's gadget for an H(0) layer of the child's data tree (M-ha's `layerHSh`):
-- six cubic `z` rounds, three quadratic slot rounds, the pivot (`m₀ m₁`, `β`) and the lane-dense next weights.
import Lvm6QKLay
import Lvm6KHLayer

/-!
# The H(0) layer gadget (F4)

The claim's weights stay structured (`WRep`): an H(0) layer hands on `.ot rz B`, the weights
`linearTransposeF (eq(rz, z)·B(ℓ))` with `rz` the six `z` challenges and `B` the 25 pivot coefficients
(`Lvm6.KH.pivotW`). Nothing of size 1600 is written.

* **`ltLanesG z one B taLo taHi rz`**: the 25 lane weights `laneW W rz` of transposed product weights
  `W = Lᵀ(eq(a,·) ⊗ B)` (the first part of today's `ltDotG`, without the lane table and the final dot).
* **`pivCoefG`**, **`pivotG`**: the pivot's lane coefficients `pivotCoef` and value `pivotValue` from the cells of
  `m₀ m₁ β`, the slot challenges `ρ` and the lane weights.
* **`layBodyH`**: the layer on a claim whose iota weights are `fs` and whose lane weights at a `z` point are
  `lnG`; **`layBodyH_har`** re-executes `Lvm6.KH.layerHSh Shape.tape κ step` and represents the next claim.
* **`layerHG`** dispatches on the incoming weights (`lt` after a K layer, `ot` after an H layer);
  **`layerHG_har`** is the agreement statement in the shape of `layer6G_har'`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.Q1 (eqAtG prodWG rotSumG laneFormF lowTabG highTabG shiftLHG iotaPos shift_LHG lane_dotG)
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-! ## The carried weights of an H(0) layer -/

/-- An `ot` claim with six `z` cells and 25 lane coefficients. -/
abbrev OtS (w : WRep) : Prop := ∃ a B, w = .ot a B ∧ a.length = 6 ∧ B.length = 25

theorem wOf_ot (a B : List C2) :
    wOf M (.ot a B) = linearTransposeF (prodWG (eqAtG (a.map (ev2 M))) (B.map (ev2 M))) := rfl

/-! ## Lane weights at a `z` point -/

/-- **The 25 lane weights** `Σ_z eq(rz, z)·W(z + 64ℓ)` of `W = Lᵀ(eq(a,·) ⊗ B)` (`ltDotG`'s lane forms). -/
def ltLanesG (z one : C2) (B taLo taHi rz : List C2) : BM (List C2) :=
  g2EqTab z [one] (rz.take 3) >>= fun tbLo ↦ g2EqTab z [one] (rz.drop 3) >>= fun tbHi ↦
  mapB (lowG z taLo tbLo 0) (List.range 8) >>= fun L0 ↦ mapB (lowG z taLo tbLo 1) (List.range 8) >>= fun L1 ↦
  mapB (highG z taHi tbHi) (List.range 8) >>= fun H ↦
  mapB (shiftG z L0 L1 H) (List.range 64) >>= fun sh ↦
  mapB (laneFormG z B fun s ↦ sh.getD (s % 64) z) (List.range 25)

theorem hs_ltLanesG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (B : List C2) (Bv : List E2)
    (hB : B.map (ev2 M) = Bv) {av : List E2} (hav : av.length = 6) (taLo taHi : List C2)
    (htaLo : taLo.map (ev2 M) = eqKernelF (av.take 3)) (htaHi : taHi.map (ev2 M) = eqKernelF (av.drop 3))
    (rz : List C2) (hrz : rz.length = 6) :
    Hs c M (ltLanesG z one B taLo taHi rz) (fun lf ↦ lf.map (ev2 M) = (List.range 25).map fun l ↦
      laneFormF Bv (rotSumG (eqAtG (rz.map (ev2 M))) (eqAtG av)) l) := by
  have hz' := ev2_zero hz
  have hbv : (rz.map (ev2 M)).length = 6 := by simp [hrz]
  refine hs_bind (hs_tab hz hone _) fun tbLo htbLo ↦ hs_bind (hs_tab hz hone _) fun tbHi htbHi ↦ ?_
  rw [List.map_take] at htbLo
  rw [List.map_drop] at htbHi
  have hlow : ∀ cc, ∀ rl ∈ List.range 8, Hs c M (lowG z taLo tbLo cc rl)
      (fun r ↦ ev2 M r = lowTabG av (rz.map (ev2 M)) cc rl) := fun cc rl _ ↦
    hs_mono (hs2_dot z _) fun r hr ↦ by
      rw [hr, hz', zero_add, lowTabG, sumF_eq_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
      simp only [Function.comp_apply, apply_ite (ev2 M), ev2_getDz htbLo hz', ev2_getDz htaLo hz', hz',
        mul_ite, mul_zero, eqAtG]
  refine hs_bind (hs2_mapB _ _ _ (hlow 0)) fun L0 hL0 ↦ hs_bind (hs2_mapB _ _ _ (hlow 1)) fun L1 hL1 ↦
    hs_bind (hs2_mapB _ (fun k ↦ highTabG av (rz.map (ev2 M)) k) _ fun k _ ↦
      hs_mono (hs2_dot z _) fun r hr ↦ by
        rw [hr, hz', zero_add, highTabG, sumF_eq_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
        simp only [Function.comp_apply, ev2_getDz htbHi hz', ev2_getDz htaHi hz', eqAtG]) fun H hH ↦ ?_
  have hL0' : ∀ rl < 8, ev2 M (L0.getD rl z) = lowTabG av (rz.map (ev2 M)) 0 rl :=
    fun rl h ↦ by rw [ev2_getDz hL0 hz', getD_map_range _ h]
  have hL1' : ∀ rl < 8, ev2 M (L1.getD rl z) = lowTabG av (rz.map (ev2 M)) 1 rl :=
    fun rl h ↦ by rw [ev2_getDz hL1 hz', getD_map_range _ h]
  have hH' : ∀ k < 8, ev2 M (H.getD k z) = highTabG av (rz.map (ev2 M)) k :=
    fun k h ↦ by rw [ev2_getDz hH hz', getD_map_range _ h]
  refine hs_bind (hs2_mapB _ (fun r ↦ shiftLHG av (rz.map (ev2 M)) r) _
    fun r hr ↦ hs_bind (hs2_mul _ _ _) fun t ht ↦ hs_mono (hs2_mul _ _ _) fun u hu ↦ by
      have hr64 : r < 64 := List.mem_range.mp hr
      rw [hu, ht, hz', add_zero, hL0' _ (Nat.mod_lt _ (by norm_num)), hL1' _ (Nat.mod_lt _ (by norm_num)),
        hH' (r / 8) (by omega), hH' _ (Nat.mod_lt _ (by norm_num)), shiftLHG]) fun sh hsh ↦ ?_
  have hsh' : ∀ s, ev2 M (sh.getD (s % 64) z) =
      rotSumG (eqAtG (rz.map (ev2 M))) (eqAtG av) s := fun s ↦ by
    rw [ev2_getDz hsh hz', getD_map_range _ (Nat.mod_lt s (by norm_num : (64 : ℕ) > 0)),
      ← shift_LHG hav hbv (Nat.mod_lt _ (by norm_num)), rotSum_mod]
  exact hs2_mapB _ (fun l ↦ laneFormF Bv (rotSumG (eqAtG (rz.map (ev2 M))) (eqAtG av)) l) _
    fun l _ ↦ hs_mono (hs_laneFormG hz B Bv hB _ l) fun r hr ↦ by
      rw [hr]
      exact congrArg (fun R ↦ laneFormF Bv R l) (funext hsh')

/-- **The lane weights of transposed product weights** are the lane forms of the rotated sum. -/
theorem laneW_lt (a B rz : List E2) (hrz : rz.length = 6) {l : ℕ} (hl : l < 25) :
    Lvm6.KH.laneW (linearTransposeF (prodWG (eqAtG a) B)) rz l = laneFormF B (rotSumG (eqAtG rz) (eqAtG a)) l := by
  rw [← lane_dotG (eqAtG a) (eqAtG rz) B hl, Lvm6.KH.laneW, sumF_map_range]
  refine Finset.sum_congr rfl fun zz hzz ↦ ?_
  have hz : zz < 2 ^ rz.length := by rw [hrz]; have := Finset.mem_range.mp hzz; omega
  rw [eqAtG, Lvm.E2V.eqKernelF_getD, if_pos hz, add_comm zz]

/-- The two 3-variable `eq` tables of a 6-point (its low and high halves). -/
def halvesG (z one : C2) (a : List C2) : BM (List C2 × List C2) :=
  g2EqTab z [one] (a.take 3) >>= fun lo ↦ g2EqTab z [one] (a.drop 3) >>= fun hi ↦ pure (lo, hi)

theorem hs_halvesG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (a : List C2) :
    Hs c M (halvesG z one a) fun t ↦ t.1.map (ev2 M) = eqKernelF ((a.map (ev2 M)).take 3) ∧
      t.2.map (ev2 M) = eqKernelF ((a.map (ev2 M)).drop 3) :=
  hs_bind (hs_tab hz hone _) fun lo hlo ↦ hs_bind (hs_tab hz hone _) fun hi hhi ↦
    hs_pure ⟨by rw [hlo, List.map_take], by rw [hhi, List.map_drop]⟩

/-- **`eq(a, ·)` (64 entries) from the halves**: `eq(a, z) = eq(a₀₋₂, z mod 8)·eq(a₃₋₅, z / 8)`. -/
def eqHalvesG (z : C2) (lo hi : List C2) : BM (List C2) :=
  mapB (fun j ↦ g2Mul (lo.getD (j % 8) z) (hi.getD (j / 8) z) z) (List.range 64)

theorem hs_eqHalvesG {z : C2} (hz : z.val M = 0) {av : List E2} (hav : av.length = 6) (lo hi : List C2)
    (hlo : lo.map (ev2 M) = eqKernelF (av.take 3)) (hhi : hi.map (ev2 M) = eqKernelF (av.drop 3)) :
    Hs c M (eqHalvesG z lo hi) fun A ↦ A.map (ev2 M) = eqKernelF av := by
  have hz' := ev2_zero hz
  refine hs_mono (hs2_mapB _ (eqAtG av) _ fun j hj ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
    fun A hA ↦ ?_
  · rw [hr, hz', add_zero, ev2_getDz hlo hz', ev2_getDz hhi hz', Lvm.Q1.eqAtG_split hav (List.mem_range.mp hj)]
    all_goals rfl
  · rw [hA]
    have hlen : (eqKernelF av).length = 64 := by simp [Lvm.E2V.eqKernelF_length, hav]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen]) fun n h1 h2 ↦ ?_
    rw [List.getElem_map, List.getElem_range, eqAtG, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-! ## The pivot -/

/-- `a·b + d`, the row skipped when the product is statically zero (`zk`). -/
def mulZ : Bool → C2 → C2 → C2 → BM C2
  | true, _, _, d => pure d
  | false, a, b, d => g2Mul a b d

theorem hs_mulZ (zk : Bool) (a b d : C2) (h : zk = true → ev2 M a * ev2 M b = 0) :
    Hs c M (mulZ zk a b d) fun r ↦ ev2 M r = ev2 M a * ev2 M b + ev2 M d := by
  cases zk
  · exact hs2_mul a b d
  · exact hs_pure (by rw [h rfl, zero_add])

/-- A row's `B` coefficient by column (`rowBc`), from the lane weights `W` and the slot weights `T`; a product whose
slot weight is a static zero (`zt`) writes no row. -/
def rowBG (z : C2) (W T : List C2) (zt : ℕ → Bool) (l : ℕ) : BM C2 :=
  if l % 5 = 1 then
    mulZ (zt (0 + 3 * (l / 5))) (T.getD (0 + 3 * (l / 5)) z) (W.getD (4 + 5 * (l / 5)) z) z >>= fun t ↦
      mulZ (zt (1 + 3 * (l / 5))) (T.getD (1 + 3 * (l / 5)) z) (W.getD (0 + 5 * (l / 5)) z) t
  else if l % 5 = 3 then
    mulZ (zt (1 + 3 * (l / 5))) (T.getD (1 + 3 * (l / 5)) z) (W.getD (1 + 5 * (l / 5)) z) z >>= fun t ↦
      mulZ (zt (2 + 3 * (l / 5))) (T.getD (2 + 3 * (l / 5)) z) (W.getD (2 + 5 * (l / 5)) z) t
  else if l % 5 = 4 then mulZ (zt (0 + 3 * (l / 5))) (T.getD (0 + 3 * (l / 5)) z) (W.getD (3 + 5 * (l / 5)) z) z
  else pure z

/-- A row's `A` coefficient by column (`rowAc`): a slot weight's cell or zero. -/
def rowAG (z : C2) (T : List C2) (l : ℕ) : C2 :=
  if l % 5 = 0 then T.getD (0 + 3 * (l / 5)) z else if l % 5 = 2 then T.getD (1 + 3 * (l / 5)) z
  else if l % 5 = 4 then T.getD (2 + 3 * (l / 5)) z else z

/-- `rowAG` is a static zero. -/
def rowAZ (zt : ℕ → Bool) (l : ℕ) : Bool :=
  if l % 5 = 0 then zt (0 + 3 * (l / 5)) else if l % 5 = 2 then zt (1 + 3 * (l / 5))
  else if l % 5 = 4 then zt (2 + 3 * (l / 5)) else true

theorem hs_rowBG {z : C2} (hz : ev2 M z = 0) (W T : List C2) (zt : ℕ → Bool)
    (hzt : ∀ k, zt k = true → ev2 M (T.getD k z) = 0) (l : ℕ) :
    Hs c M (rowBG z W T zt l) fun r ↦ ev2 M r = Lvm6.KH.rowBc (fun x ↦ ev2 M (W.getD (x + 5 * (l / 5)) z))
      (fun i ↦ ev2 M (T.getD (i + 3 * (l / 5)) z)) (l % 5) := by
  have hm : ∀ k (w d : C2), Hs c M (mulZ (zt k) (T.getD k z) w d) fun r ↦
      ev2 M r = ev2 M (T.getD k z) * ev2 M w + ev2 M d :=
    fun k w d ↦ hs_mulZ _ _ _ _ fun h ↦ by rw [hzt k h, zero_mul]
  unfold rowBG Lvm6.KH.rowBc
  split_ifs with h1 h3 h4
  · exact hs_bind (hm _ _ _) fun t ht ↦ hs_mono (hm _ _ _) fun r hr ↦ by
      simp only [hr, ht, hz]; ring
  · exact hs_bind (hm _ _ _) fun t ht ↦ hs_mono (hm _ _ _) fun r hr ↦ by
      simp only [hr, ht, hz]; ring
  · exact hs_mono (hm _ _ _) fun r hr ↦ by simp only [hr, hz]; ring
  · exact hs_pure hz

theorem ev2_rowAG {z : C2} (hz : ev2 M z = 0) (T : List C2) (l : ℕ) :
    ev2 M (rowAG z T l) = Lvm6.KH.rowAc (fun i ↦ ev2 M (T.getD (i + 3 * (l / 5)) z)) (l % 5) := by
  unfold rowAG Lvm6.KH.rowAc
  split_ifs <;> simp_all

theorem rowAZ_zero {z : C2} (hz : ev2 M z = 0) (T : List C2) (zt : ℕ → Bool)
    (hzt : ∀ k, zt k = true → ev2 M (T.getD k z) = 0) (l : ℕ) (h : rowAZ zt l = true) :
    ev2 M (rowAG z T l) = 0 := by
  unfold rowAZ at h
  unfold rowAG
  split_ifs at h ⊢ <;> first | exact hzt _ h | exact hz

/-- `rowBG`'s value is a static zero (every product in it has a static zero slot weight). -/
def rowBZ (zt : ℕ → Bool) (l : ℕ) : Bool :=
  if l % 5 = 1 then zt (0 + 3 * (l / 5)) && zt (1 + 3 * (l / 5))
  else if l % 5 = 3 then zt (1 + 3 * (l / 5)) && zt (2 + 3 * (l / 5))
  else if l % 5 = 4 then zt (0 + 3 * (l / 5)) else true

theorem rowBZ_zero {z : C2} (T : List C2) (zt : ℕ → Bool)
    (hzt : ∀ k, zt k = true → ev2 M (T.getD k z) = 0) (w : ℕ → E2) (l : ℕ) (h : rowBZ zt l = true) :
    Lvm6.KH.rowBc w (fun i ↦ ev2 M (T.getD (i + 3 * (l / 5)) z)) (l % 5) = 0 := by
  unfold rowBZ at h
  unfold Lvm6.KH.rowBc
  split_ifs at h ⊢ <;> first
    | rfl
    | (simp only [Bool.and_eq_true] at h; simp only [hzt _ h.1, hzt _ h.2, zero_mul, add_zero])
    | simp only [hzt _ h, zero_mul]

/-- **Lane `l`'s pivot coefficient** `m₀·B̂₀ + m₁·B̂₁ + β·Â₀ + β²·Â₁` (`B̂₀` without its slot-15 term, which is 0;
products with a static zero slot weight write no row, and `m₀·B̂₀` none where `B̂₀` is a static zero). -/
def pivCoefG (z ek m0 m1 β β2 : C2) (W T0 T1 : List C2) (l : ℕ) : BM C2 :=
  rowBG z W T0 (fun k ↦ decide (8 ≤ k)) l >>= fun b0 ↦ rowBG z W T1 (fun k ↦ decide (k < 8)) l >>= fun b1 ↦
  g2Add (W.getD l z) (W.getD (Lvm6.KH.laneAlong l 3) z) >>= fun ws ↦ g2Mul ek ws b1 >>= fun b1' ↦
  mulZ (rowAZ (fun k ↦ decide (k < 8)) l) β2 (rowAG z T1 l) z >>= fun a1 ↦
  mulZ (rowAZ (fun k ↦ decide (8 ≤ k)) l) β (rowAG z T0 l) a1 >>= fun a ↦
  g2Mul m1 b1' a >>= fun u ↦ mulZ (rowBZ (fun k ↦ decide (8 ≤ k)) l) m0 b0 u

/-- The pivot's slot tables `eq(ρ‖b, ·)`, `b = 0, 1`: one table `eq(ρ, ·)` of 8 and static zero cells. -/
def slotTabsG (z one : C2) (ρ : List C2) : BM (List C2 × List C2) :=
  g2EqTab z [one] ρ >>= fun T ↦
  pure ((List.range 16).map (fun s ↦ if s < 8 then T.getD s z else z),
    (List.range 16).map (fun s ↦ if s < 8 then z else T.getD (s - 8) z))

/-- **The pivot**: the 25 lane coefficients and the next value `v + β (m₀ + β (m₁ + eq(ρ‖1, 15)))`. -/
def pivotG (z one κ m0 m1 β v : C2) (W ρ : List C2) : BM (List C2 × C2) :=
  slotTabsG z one ρ >>= fun T ↦ g2Mul β β z >>= fun β2 ↦ g2Mul (T.2.getD 15 z) κ z >>= fun ek ↦
  mapB (pivCoefG z ek m0 m1 β β2 W T.1 T.2) (List.range 25) >>= fun B ↦
  g2Add m1 (T.2.getD 15 z) >>= fun s1 ↦ g2Mul β s1 m0 >>= fun s2 ↦ g2Mul β s2 v >>= fun v' ↦
  pure (B, v')

theorem laneAlong3_lt {l : ℕ} (hl : l < 25) : Lvm6.KH.laneAlong l 3 < 25 := by
  unfold Lvm6.KH.laneAlong; omega

theorem getD_rangeC (f : ℕ → C2) (n k : ℕ) (z : C2) :
    ((List.range n).map f).getD k z = if k < n then f k else z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- `eq(ρ‖b, s)` for three coordinates `ρ`: the top bit `s / 8` against `b`. -/
theorem eqAtF_snoc3 (ρ : List E2) (hρ : ρ.length = 3) (b : E2) {s : ℕ} (hs : s < 16) :
    Lvm.E2V.eqAtF (ρ ++ [b]) s = Lvm.E2V.eqAtF ρ (s % 8) * (if s < 8 then 1 + b else b) := by
  rcases ρ with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, ρ⟩⟩⟩⟩ <;> simp at hρ
  have e1 : s % 8 % 2 = s % 2 := by omega
  have e2 : s % 8 / 2 % 2 = s / 2 % 2 := by omega
  have e3 : s % 8 / 2 / 2 % 2 = s / 2 / 2 % 2 := by omega
  have e4 : (if s / 2 / 2 / 2 % 2 = 1 then b else 1 + b) = (if s < 8 then 1 + b else b) := by
    by_cases h : s < 8
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  simp only [List.cons_append, List.nil_append, Lvm.E2V.eqAtF, e1, e2, e3, e4]
  ring

theorem hs_pivotG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (κ m0 m1 β v : C2) (W ρ : List C2)
    (Wf : ℕ → E2) (hW : ∀ l < 25, ev2 M (W.getD l z) = Wf l) (hρ : ρ.length = 3) :
    Hs c M (pivotG z one κ m0 m1 β v W ρ) fun o ↦
      o.1.map (ev2 M) = (List.range 25).map (Lvm6.KH.pivotCoef (ev2 M κ) Wf (ρ.map (ev2 M)) (ev2 M m0)
        (ev2 M m1) (ev2 M β)) ∧
      ev2 M o.2 = Lvm6.KH.pivotValue (ρ.map (ev2 M)) (ev2 M v) (ev2 M m0) (ev2 M m1) (ev2 M β) := by
  have hz' := ev2_zero hz
  have hρv : (ρ.map (ev2 M)).length = 3 := by simp [hρ]
  unfold pivotG slotTabsG
  refine hs_bind (hs_bind (hs_tab hz hone ρ) fun T hT ↦
    hs_pure (P := fun TT : List C2 × List C2 ↦
      (∀ s < 16, ev2 M (TT.1.getD s z) = Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [0]) s) ∧
      (∀ s < 16, ev2 M (TT.2.getD s z) = Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [1]) s) ∧
      (∀ k, decide (8 ≤ k) = true → ev2 M (TT.1.getD k z) = 0) ∧
      (∀ k, decide (k < 8) = true → ev2 M (TT.2.getD k z) = 0)) ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun k hk ↦ ?_,
        fun k hk ↦ ?_⟩) fun T ⟨hT0, hT1, hZ0, hZ1⟩ ↦ ?_
  rotate_left 4
  refine hs_bind (hs2_mul β β z) fun β2 hβ2 ↦ hs_bind (hs2_mul _ κ z) fun ek hek ↦ ?_
  refine hs_bind (hs2_mapB _ (Lvm6.KH.pivotCoef (ev2 M κ) Wf (ρ.map (ev2 M)) (ev2 M m0) (ev2 M m1) (ev2 M β)) _
    fun l hl ↦ ?_) fun B hB ↦ ?_
  · have hl25 : l < 25 := List.mem_range.mp hl
    have hy : l / 5 < 5 := by omega
    unfold pivCoefG
    refine hs_bind (hs_rowBG hz' W T.1 _ hZ0 l) fun b0 hb0 ↦ hs_bind (hs_rowBG hz' W T.2 _ hZ1 l) fun b1 hb1 ↦
      hs_bind (hs2_add _ _) fun ws hws ↦ hs_bind (hs2_mul _ _ _) fun b1' hb1' ↦
      hs_bind (hs_mulZ _ _ _ _ fun h ↦ by rw [rowAZ_zero hz' T.2 _ hZ1 l h, mul_zero]) fun a1 ha1 ↦
      hs_bind (hs_mulZ _ _ _ _ fun h ↦ by rw [rowAZ_zero hz' T.1 _ hZ0 l h, mul_zero]) fun a ha ↦
      hs_bind (hs2_mul _ _ _) fun u hu ↦
      hs_mono (hs_mulZ _ _ _ _ fun h ↦ by rw [hb0, rowBZ_zero T.1 _ hZ0 _ l h, mul_zero]) fun r hr ↦ ?_
    have hWr : ∀ x < 5, ev2 M (W.getD (x + 5 * (l / 5)) z) = Wf (x + 5 * (l / 5)) := fun x hx ↦ hW _ (by omega)
    have hT0r : ∀ i < 3, ev2 M (T.1.getD (i + 3 * (l / 5)) z) = Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [0]) (i + 3 * (l / 5)) :=
      fun i hi ↦ hT0 _ (by omega)
    have hT1r : ∀ i < 3, ev2 M (T.2.getD (i + 3 * (l / 5)) z) = Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [1]) (i + 3 * (l / 5)) :=
      fun i hi ↦ hT1 _ (by omega)
    have e15 : Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [0]) 15 = 0 := Lvm6.KH.eqAtF_slot15_zero hρv
    have hBc : ∀ (Tl : List C2) (e : ℕ → E2), (∀ i < 3, ev2 M (Tl.getD (i + 3 * (l / 5)) z) = e (i + 3 * (l / 5))) →
        Lvm6.KH.rowBc (fun x ↦ ev2 M (W.getD (x + 5 * (l / 5)) z)) (fun i ↦ ev2 M (Tl.getD (i + 3 * (l / 5)) z))
          (l % 5) = Lvm6.KH.rowBc (fun x ↦ Wf (x + 5 * (l / 5))) (fun i ↦ e (i + 3 * (l / 5))) (l % 5) := by
      intro Tl e he
      unfold Lvm6.KH.rowBc
      split_ifs <;> simp only [hWr _ (by norm_num : (0 : ℕ) < 5), hWr _ (by norm_num : (1 : ℕ) < 5),
        hWr _ (by norm_num : (2 : ℕ) < 5), hWr _ (by norm_num : (3 : ℕ) < 5), hWr _ (by norm_num : (4 : ℕ) < 5),
        he _ (by norm_num : (0 : ℕ) < 3), he _ (by norm_num : (1 : ℕ) < 3), he _ (by norm_num : (2 : ℕ) < 3)]
    have hAc : ∀ (Tl : List C2) (e : ℕ → E2), (∀ i < 3, ev2 M (Tl.getD (i + 3 * (l / 5)) z) = e (i + 3 * (l / 5))) →
        ev2 M (rowAG z Tl l) = Lvm6.KH.aCoef e l := by
      intro Tl e he
      rw [ev2_rowAG hz', Lvm6.KH.aCoef]
      unfold Lvm6.KH.rowAc
      split_ifs <;> simp only [he _ (by norm_num : (0 : ℕ) < 3), he _ (by norm_num : (1 : ℕ) < 3),
        he _ (by norm_num : (2 : ℕ) < 3)]
    rw [hr, hu, ha, ha1, hβ2, hb1', hek, hws, hb1, hb0, hBc T.1 (Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [0])) hT0r,
      hBc T.2 (Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [1])) hT1r, hAc T.1 (Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [0])) hT0r,
      hAc T.2 (Lvm.E2V.eqAtF (ρ.map (ev2 M) ++ [1])) hT1r,
      hT1 15 (by norm_num), hW l hl25, hW _ (laneAlong3_lt hl25), hz', Lvm6.KH.pivotCoef, Lvm6.KH.bCoef,
      Lvm6.KH.bCoef, e15]
    ring
  · refine hs_bind (hs2_add _ _) fun s1 hs1 ↦ hs_bind (hs2_mul _ _ _) fun s2 hs2 ↦
      hs_bind (hs2_mul _ _ _) fun v' hv' ↦ hs_pure ⟨hB, ?_⟩
    rw [hv', hs2, hs1, hT1 15 (by norm_num), Lvm6.KH.pivotValue]
    ring
  all_goals
    try dsimp only
    have hTv : ∀ k < 8, ev2 M (T.getD k z) = Lvm.E2V.eqAtF (ρ.map (ev2 M)) k := fun k hk ↦ by
      rw [ev2_getDz hT hz', Lvm.E2V.eqKernelF_getD, if_pos (by rw [List.length_map, hρ]; exact hk)]
  · rw [getD_rangeC, if_pos hs]
    split_ifs with h8
    · rw [hTv s h8, eqAtF_snoc3 _ hρv _ hs, if_pos h8, Nat.mod_eq_of_lt h8]; ring
    · rw [hz', eqAtF_snoc3 _ hρv _ hs, if_neg h8]; ring
  · rw [getD_rangeC, if_pos hs]
    split_ifs with h8
    · rw [hz', eqAtF_snoc3 _ hρv _ hs, if_pos h8, CharTwo.add_self_eq_zero, mul_zero]
    · rw [hTv (s - 8) (by omega), eqAtF_snoc3 _ hρv _ hs, if_neg h8, show s % 8 = s - 8 by omega, mul_one]
  · have h8 := of_decide_eq_true hk
    rw [getD_rangeC]
    split_ifs <;> first | exact hz' | (exfalso; omega)
  · have h8 := of_decide_eq_true hk
    rw [getD_rangeC]
    split_ifs <;> first | exact hz' | (exfalso; omega)

/-! ## The layer -/

/-- **The items of an H(0) layer** (M-ha's counts: `E 47, G 6, (κ−4)×R(2,2), 6×R(3,2), 3×R(2,2), E 2, G 2`). -/
def tapeH (κ : ℕ) : List Item :=
  [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 6 (rnd 3 2) ++ (rep 3 (rnd 2 2) ++ ([.E 2] ++ [.G 2])))))

/-- The first slot round. -/
abbrev lSH (κ q : ℕ) : ℕ := layEnd (rep 6 (rnd 3 2)) (lC κ q)
/-- `m₀` (then `m₁` two lanes on). -/
abbrev lPH (κ q : ℕ) : ℕ := layEnd (rep 3 (rnd 2 2)) (lSH κ q)
/-- The nonce lane of `β`. -/
abbrev lBH (κ q : ℕ) : ℕ := layEnd [.E 2] (lPH κ q)

/-- **`layerHSh` on the stream**, from the head check and the three sumchecks. -/
theorem runs_layerH (M : Mem) (κ step q : ℕ) (cl : KClaim E2)
    (hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1 = v1 ∧ res.2 = pt'))
    (rz : List E2) (v2 : E2)
    (hzr : Runs M (layItems (rep 6 (rnd 3 2)) (lC κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 6 none))
      (fun res ↦ res.1 = rz ∧ res.2 = v2))
    (ρ : List E2) (v : E2)
    (hsr : Runs M (layItems (rep 3 (rnd 2 2)) (lSH κ q)) (sumcheckE2 gC3 v2 3 (List.replicate 3 none))
      (fun res ↦ res.1 = ρ ∧ res.2 = v)) :
    Runs M (layItems (tapeH κ) q) (Lvm6.KH.layerHSh Shape.tape κ step cl) (fun cl' ↦ cl' =
      Lvm6.KH.pivotClaim cl.weights (ev2 M (ld2 (lA q + 1))) pt' rz ρ v (ev2 M (ld2 (lPH κ q)))
        (ev2 M (ld2 (lPH κ q + 2))) (ev2 M (ld2 (lBH κ q + 1)))) := by
  unfold tapeH
  simp only [layItems_append]
  unfold Lvm6.KH.layerHSh
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod ↦ ?_
  subst hprod
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1, hvp.2]
  refine runs_bind hzr fun lz hlz ↦ ?_
  rw [hlz.2]
  refine runs_bind hsr fun ls hls ↦ ?_
  rw [hlz.1, hls.1, hls.2]
  unfold Lvm6.KH.pivotH
  refine runs_bind (runs_e2Reads' M 2 _) fun m hm ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _) fun β hβ ↦
    runs_pure ?_
  subst hm hβ
  rfl

/-- **The H(0) layer on a claim** whose iota weights are `fs` and whose lane weights at a `z` point are `lnG`. -/
def layBodyH (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (lnG : List C2 → BM (List C2)) : BM ClaimC :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let m0 := ld2 (lPH κ q)
  let m1 := ld2 (lPH κ q + 2)
  let β := ld2 (lBH κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 6 (lC κ q) vp.1 >>= fun lz ↦
  sc2 3 (lSH κ q) lz.2 >>= fun ls ↦
  lnG lz.1 >>= fun W ↦
  pivotG z one kap m0 m1 β ls.2 W ls.1 >>= fun pv ↦
  pure ⟨pv.2, mu', vp.2, .ot lz.1 pv.1⟩

theorem hs_sc2_len (R q : ℕ) (claim : C2) : Hs c M (sc2 R q claim) fun o ↦ o.1.length = R :=
  hs_mono (hs_sc2 R q claim) fun o h ↦ by rw [h.1]; simp [sc2Ans]

/-- **The body re-executes `layerHSh`** (head check asserted; the pivot's next claim represented by `ot`). -/
theorem layBodyH_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (lnG : List C2 → BM (List C2))
    (hln : ∀ rz : List C2, rz.length = 6 → Hs c M (lnG rz) fun W ↦
      W.map (ev2 M) = (List.range 25).map (Lvm6.KH.laneW cl.weights (rz.map (ev2 M)))) :
    HsA c M (layBodyH κ step q claim gate z one fs lnG) fun o ↦
      Runs M (layItems (tapeH κ) q) (Lvm6.KH.layerHSh Shape.tape κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ OtS o.w) := by
  obtain ⟨hv, hmu, hpt', -⟩ := hrep
  have hz' := ev2_zero hz
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBodyH
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c := c) gC3 (by norm_num) 6 (lC κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lz ⟨hlz, hlzl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) gC3 (by norm_num) 3 (lSH κ q) lz.2)
    (hs_sc2_len _ _ _))) fun ls ⟨hls, hlsl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hln lz.1 hlzl)) fun W hW ↦ ?_
  have hWf : ∀ l < 25, ev2 M (W.getD l z) = Lvm6.KH.laneW cl.weights (lz.1.map (ev2 M)) l := fun l hl ↦ by
    rw [ev2_getDz hW hz', getD_map_range _ hl]
  refine hsA_bind (hsA_of_hs (hs_pivotG hz hone kap _ _ _ ls.2 W ls.1 _ hWf hlsl)) fun pv ⟨hB, hv'⟩ ↦
    hsA_pure ?_
  rw [hpt, hpt', hv0, hprod] at hvp
  refine runs_mono (runs_layerH M κ step q cl hA _ _ hvp _ _ hlz _ _ hls) fun cl' hcl' ↦ ?_
  subst hcl'
  have hkv : ev2 M kap = sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) := by
    rw [hkap, hz', zero_add, ← hmu', sumF_eq_sum]
  refine ⟨⟨?_, hmu', rfl, ?_⟩, by show vp.2.length = κ - 4; rw [hvpl, hpt], lz.1, pv.1, rfl, hlzl, ?_⟩
  · show ev2 M pv.2 = _
    rw [hv']
    rfl
  · show wOf M (.ot lz.1 pv.1) = _
    dsimp only [Lvm6.KH.pivotClaim]
    rw [wOf_ot, hB, hkv]
    unfold Lvm6.KH.pivotW prodWG
    refine congrArg linearTransposeF (List.map_congr_left fun j hj ↦ ?_)
    have hj' : j < 1600 := List.mem_range.mp hj
    have hz64 : j % 64 < 2 ^ (lz.1.map (ev2 M)).length := by
      rw [List.length_map, hlzl]; exact Nat.mod_lt _ (by norm_num)
    rw [eqAtG, Lvm.E2V.eqKernelF_getD, if_pos hz64, getD_map_range _ (by omega)]
  · have := congrArg List.length hB
    simpa using this

/-! ## The layer gadget -/

/-- The H(0) layer on the kinds of carried weights (`lt` after a K layer, `ot` after an H(0) layer). -/
def layWH (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first _ => failG claim one gate
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      halvesG z one (pos.take 6) >>= fun t ↦ eqHalvesG z t.1 t.2 >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyH κ step q claim gate z one fs (ltLanesG z one B t.1 t.2)
    else failG claim one gate
  | .ot a B =>
    if a.length = 6 then
      halvesG z one a >>= fun t ↦ eqHalvesG z t.1 t.2 >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyH κ step q claim gate z one fs (ltLanesG z one B t.1 t.2)
    else failG claim one gate

/-- **The H(0) layer gadget.** -/
def layerHG (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWH κ step q claim gate z one claim.w

/-- The lane weights of transposed product weights, from the cells. -/
theorem hs_ltLanesG_W {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (B : List C2) (Bv : List E2)
    (hB : B.map (ev2 M) = Bv) {av : List E2} (hav : av.length = 6) (taLo taHi : List C2)
    (htaLo : taLo.map (ev2 M) = eqKernelF (av.take 3)) (htaHi : taHi.map (ev2 M) = eqKernelF (av.drop 3))
    (W : List E2) (hW : W = linearTransposeF (prodWG (eqAtG av) Bv)) (rz : List C2) (hrz : rz.length = 6) :
    Hs c M (ltLanesG z one B taLo taHi rz) fun lf ↦
      lf.map (ev2 M) = (List.range 25).map (Lvm6.KH.laneW W (rz.map (ev2 M))) :=
  hs_mono (hs_ltLanesG hz hone B Bv hB hav taLo taHi htaLo htaHi rz hrz) fun lf h ↦ by
    rw [h]
    refine List.map_congr_left fun l hl ↦ ?_
    rw [hW, laneW_lt _ _ _ (by simp [hrz]) (List.mem_range.mp hl)]

/-- **Agreement of the H(0) layer gadget with `layerHSh`** (`layer6G_har'`'s shape): on a claim carried as `lt`
(after a K layer) or `ot` (after an H(0) layer), the gadget re-executes M-ha's H(0) layer program on the stream and
represents the next claim, carried as `ot`. -/
theorem layerHG_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hlo : LtS claim.w ∨ OtS claim.w) :
    HsA c M (layerHG κ step q claim gate) fun o ↦
      Runs M (layItems (tapeH κ) q) (Lvm6.KH.layerHSh Shape.tape κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ OtS o.w) := by
  unfold layerHG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    exfalso
    rcases hlo with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ <;> rw [hcw] at hl <;> exact WRep.noConfusion hl
  | lt pos β =>
    simp only [hcw, wOf] at hw
    simp only [layWH]
    split_ifs with hl
    · have hav : ((pos.take 6).map (ev2 M)).length = 6 := by simp [hl]
      have hW : cl.weights = linearTransposeF (prodWG (eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_halvesG hz hone _)) fun t ht ↦
        hsA_bind (hsA_of_hs (hs_eqHalvesG hz hav t.1 t.2 ht.1 ht.2)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBodyH_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun rz hrz ↦
        hs_ltLanesG_W hz hone B _ hB hav t.1 t.2 ht.1 ht.2 _ (by rw [hW, List.map_take]) rz hrz
      rw [hfs, hW, List.map_take]
    · exact hsA_failG hone hg
  | ot a B =>
    simp only [hcw] at hw
    simp only [layWH]
    split_ifs with hl
    · have hav : (a.map (ev2 M)).length = 6 := by simp [hl]
      refine hsA_bind (hsA_of_hs (hs_halvesG hz hone _)) fun t ht ↦
        hsA_bind (hsA_of_hs (hs_eqHalvesG hz hav t.1 t.2 ht.1 ht.2)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ rfl A _ hA)) fun fs hfs ↦ ?_
      refine layBodyH_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun rz hrz ↦
        hs_ltLanesG_W hz hone B _ rfl hav t.1 t.2 ht.1 ht.2 _ (by rw [← hw, wOf_ot]) rz hrz
      rw [hfs, ← hw, wOf_ot]
    · exact hsA_failG hone hg

end Lvm6.QK
