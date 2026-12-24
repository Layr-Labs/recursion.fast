import PackedBundle0216
import PackedBundle0205
import PackedBundle0134Part2

section ScopeLvm6QKEnd
-- New for lvm6 (WP CB-E). The two Keccak input ends in the node circuit (FORMAT6 §6.2 row 10,
-- §6.3): gadgets on a represented claim with `lt` weights, and their HARs `treeEnd_har :
-- TreeEndHarStmt treeEndG`, `spEnd_har : SpEndHarStmt spEndG` (statements frozen in `Lvm6QKClaim`).


/-!
# The input ends (generators and HARs, CB-E)

The claim reaching an end has weights `Lᵀ(batchWF pos β)` (`WRep.lt`), kept as the cells of `pos`
and `β`. Its gadget never writes the 1,600 weights:

* `wDataG`: `eq(pos₀…₅, ·)` (64 cells) and the 25 lane weights `laneWB pos β`, so the weights are
  `Lᵀ(prodWG A B)` (`batchW_eq`); `laneFormG`: one lane form (11 products).
* tree only: `cwG` (`C^P`, `C^L`: four weight entries each, `lt_posF`) and `vG` (`value'`,
  `treeV'`), then 11 plain rounds (`sc2 11`);
* sponge: 10 plain rounds from the claim's value;
* `mleG`: `μ̃(ϱ_low)` (`multilinearEvalF`, one product a pair);
* `rotTabsG`: the rotated sums of the slices against `A` for `uHi`, `uLo` (4,096 products) and
  `uS` (64 additions, `rot_s`);
* `treeTotG` / `spTotG`: the check sum (`treeSum` / `spSum`): the slot point's `eq` table, the
  lane forms, three (two) inner products and the coefficients;
* the check `μ̃·Σ + final = 0` asserted under the gate; the end hands on the opening's
  challenges, the slice point and the 64 slice cells.

Products: tree ≈ 5.1 k, sponge ≈ 4.8 k (4,096 of them the rotated sums).
-/

set_option autoImplicit false

namespace Lvm6.QK.En

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

/-! ## The kit in `E2` values -/

theorem ev2_of_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by simp [ev2, hz]

theorem ev2_getDz {z : C2} (hz : ev2 M z = 0) (l : List C2) (i : ℕ) :
    ev2 M (l.getD i z) = (l.map (ev2 M)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hz]

theorem ev2_headDz {z : C2} (hz : ev2 M z = 0) (l : List C2) :
    ev2 M (l.headD z) = (l.map (ev2 M)).headD 0 := by
  cases l <;> simp [hz]

theorem getD_range_map {β : Type} (f : ℕ → β) (d : β) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ev2_dot_range (n : ℕ) (f g : ℕ → C2) :
    (((List.range n).map fun i ↦ (f i, g i)).map fun e ↦ ev2 M e.1 * ev2 M e.2).sum =
      ∑ i ∈ range n, ev2 M (f i) * ev2 M (g i) := by
  rw [List.map_map]
  exact lsum_range' _ n

theorem hsE_mul (a b d : C2) : Hs c M (g2Mul a b d) fun r ↦ ev2 M r = ev2 M a * ev2 M b + ev2 M d :=
  hs_mono (hs_g2Mul a b d) fun _ h ↦ ev2_mul h

theorem hsE_add (a b : C2) : Hs c M (g2Add a b) fun r ↦ ev2 M r = ev2 M a + ev2 M b :=
  hs_mono (hs_g2Add a b) fun _ h ↦ ev2_add h

theorem hsE_one (a : C2) : Hs c M (g2One a) fun r ↦ ev2 M r = 1 + ev2 M a :=
  hs_mono (hs_g2One a) fun _ h ↦ by simp [ev2, h, FE2.toE2_add, FE2.toE2_one]

theorem hsE_sum (s : C2) (cs : List C2) :
    Hs c M (g2Sum s cs) fun r ↦ ev2 M r = ev2 M s + (cs.map (ev2 M)).sum :=
  hs_mono (hs_g2Sum s cs) fun r h ↦ by
    rw [ev2, h, FE2.toE2_add, ev2_sum, List.map_map]
    rfl

theorem hsE_dot (acc : C2) (l : List (C2 × C2)) :
    Hs c M (g2Dot acc l) fun r ↦ ev2 M r = ev2 M acc + (l.map fun e ↦ ev2 M e.1 * ev2 M e.2).sum :=
  hs_mono (hs_g2Dot acc l) fun r h ↦ by
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    rw [ev2, h, FE2.toE2_add, ev2_sum, List.map_map, hm]
    rfl

theorem hsE_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ (l : List α),
    (∀ a ∈ l, Hs c M (f a) fun r ↦ ev2 M r = g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
      hs_bind (hsE_mapB f g l fun b hb ↦ hf b (by simp [hb])) fun rs hrs ↦
        hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

theorem hsE_eqTab {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (pt : List C2) :
    Hs c M (g2EqTab z [one] pt) fun t ↦ t.map (ev2 M) = eqKernelF (pt.map (ev2 M)) :=
  hs_mono (hs_g2EqTab hz0 [one] pt) fun _ h ↦ eqTab_ev2 hone pt h

/-- The check of an end from its asserted cell `e = m·t + f`. -/
theorem chk_of_assert {m t f e : C2} (he : e.val M = m.val M * t.val M + f.val M)
    (hE : e.val M = 0) : ev2 M m * ev2 M t = ev2 M f := by
  have h0 : m.val M * t.val M = f.val M := by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R := FE2)
  simp only [ev2, ← FE2.fe2_mul_eq, h0]

/-- The check of an unpacked end from its asserted cell `e = t + f`. -/
theorem chk_of_add_assert {t f e : C2} (he : e.val M = t.val M + f.val M)
    (hE : e.val M = 0) : ev2 M t = ev2 M f := by
  have h0 : t.val M = f.val M := by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R := FE2)
  simp only [ev2, h0]

theorem layEnd_repR' (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 2 g)) a = a + 14 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repR' g n]
    simp only [rnd, layEnd]; ring

/-! ## Gadgets -/

/-- **One lane form** from the lane weight cells `Bc` and a shift table `Rf` (11 products). -/
def laneFormG (z : C2) (Bc : List C2) (Rf : ℕ → C2) (l : ℕ) : BM C2 :=
  g2Dot z ((lanePairs l).map fun p ↦ (Bc.getD p.1 z, Rf p.2))

/-- One lane weight of the batch (2 products). -/
def laneWG (β : C2) (tb : List C2) (z : C2) (l : ℕ) : BM C2 :=
  g2Mul β (tb.getD (Lvm.keccakAlong (64 * l) 3 / 64) z) (tb.getD (Lvm.keccakAlong (64 * l) 4 / 64) z) >>=
    fun t ↦ g2Mul β t (tb.getD l z)

/-- `eq(pos₀…₅, ·)` and the 25 lane weights. -/
def wDataG (z one : C2) (pos : List C2) (β : C2) : BM (List C2 × List C2) :=
  g2EqTab z [one] (pos.take 6) >>= fun ta ↦ g2EqTab z [one] (pos.drop 6) >>= fun tb ↦
    mapB (laneWG β tb z) (List.range 25) >>= fun bc ↦ pure (ta, bc)

/-- Weight entry `j` (`lt_posF`). -/
def entG (z : C2) (ta bc : List C2) (j : ℕ) : BM C2 :=
  laneFormG z bc (fun k ↦ ta.getD ((j % 64 + k) % 64) z) (j / 64)

/-- `C^t = Σ_{j ∈ bits} W_j`. -/
def cwG (z : C2) (ta bc : List C2) (bits : List ℕ) : BM C2 :=
  mapB (entG z ta bc) bits >>= fun es ↦ g2Sum z es

/-- `value' = value + sum(mu)·((1 + r_top)·C^P + r_top·C^L)` (`treeV'`, `16:1` RMFE zero-midstate). -/
def vG (κ : ℕ) (z : C2) (claim : ClaimC) (cwp cwl : C2) : BM C2 :=
  g2Add cwp cwl >>= fun d ↦
  g2Mul (claim.point.getD (κ - 5) z) d cwp >>= fun inner ↦
  g2Sum z claim.mu >>= fun sm ↦
  g2Mul sm inner claim.value

/-- One fold of `multilinearEvalF`: adjacent pairs `(a, b)` to `a + (a + b)·r`. -/
def foldPairsG (r : C2) : List C2 → BM (List C2)
  | a :: b :: rest => g2Add b a >>= fun d ↦ g2Mul d r a >>= fun x ↦
    foldPairsG r rest >>= fun xs ↦ pure (x :: xs)
  | _ => pure []

/-- `multilinearEvalF`'s folds (the value is the head). -/
def mleG : List C2 → List C2 → BM (List C2)
  | cur, [] => pure cur
  | cur, r :: rs => foldPairsG r cur >>= fun nx ↦ mleG nx rs

/-- **The three rotated sums of the slices** (`uHi`, `uLo`, `uS`) against the table `ta`. -/
def rotTabsG (z : C2) (sl ta : List C2) : BM (List C2 × List C2 × List C2) :=
  mapB (fun t ↦ g2Dot z ((List.range 56).map fun i ↦ (sl.getD i z, ta.getD ((i + 8 + t) % 64) z)))
    (List.range 64) >>= fun rh ↦
  mapB (fun t ↦ g2Dot z ((List.range 8).map fun i ↦ (sl.getD (56 + i) z, ta.getD ((i + t) % 64) z)))
    (List.range 64) >>= fun rl ↦
  mapB (fun t ↦ g2Add (rh.getD ((t + 56) % 64) z) (rl.getD ((t + 56) % 64) z)) (List.range 64) >>=
    fun rs ↦ pure (rh, rl, rs)

/-- **The zero-midstate tree end's check sum** (`treeSum`: `ϱ` has top bit + 3 slot bits, slots `0..7`). -/
def treeTotG (z one : C2) (ta bc sl : List C2) (rtop : C2) (ϱ : List C2) : BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] (ϱ.drop 1) >>= fun te ↦
  mapB (fun o ↦ laneFormG z bc (fun k ↦ R.1.getD (k % 64) z) o >>= fun a ↦
    laneFormG z bc (fun k ↦ R.2.1.getD (k % 64) z) (o + 1) >>= fun b ↦ g2Add a b)
    (List.range 8) >>= fun X ↦
  g2Dot z ((List.range 8).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T1 ↦
  g2Dot z ((List.range 4).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T2 ↦
  g2One rtop >>= fun rtop1 ↦ g2One (ϱ.getD 0 z) >>= fun ϱtop1 ↦
  g2Mul rtop1 ϱtop1 z >>= fun cP ↦
  g2Mul rtop (ϱ.getD 0 z) z >>= fun cL ↦
  g2Mul cP T1 z >>= fun a1 ↦ g2Mul cL T2 a1

/-- **The multi-segment (`D = 3, S = 8`, zero-RMFE) sponge end's check sum** (`spSumMulti`). -/
def spTotMultiG (z one : C2) (ta bc sl rseg ϱ : List C2) : BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] ϱ >>= fun te ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (laneFormG z bc fun k ↦ R.2.2.getD (k % 64) z) (List.range 25) >>= fun LS ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (te.getD (25 * m + l) z, LS.getD l z))) (List.range 8) >>= fun Sm ↦
  g2Dot z ((List.range 8).map fun m ↦ (segs.getD m z, Sm.getD m z))

/-- The 64 slice cells after `R` rounds from lane `q`. -/
def slC (R q : ℕ) : List C2 := (List.range 64).map fun i ↦ ld2 (q + 14 * R + 2 * i)

/-! ## Their values -/

theorem hs_laneFormG {z : C2} (hz : ev2 M z = 0) (Bc : List C2) (Rf : ℕ → C2) (R : ℕ → E2)
    (hR : ∀ k, ev2 M (Rf k) = R k) (l : ℕ) :
    Hs c M (laneFormG z Bc Rf l) fun r ↦ ev2 M r = laneFormF (Bc.map (ev2 M)) R l :=
  hs_mono (hsE_dot _ _) fun r h ↦ by
    rw [h, hz, zero_add, laneForm_pairs, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
      simp only [Function.comp_apply, ev2_getDz hz, hR])

theorem hs_wDataG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (pos : List C2) (β : C2) :
    Hs c M (wDataG z one pos β) fun o ↦ o.1.map (ev2 M) = eqKernelF ((pos.map (ev2 M)).take 6) ∧
      o.2.map (ev2 M) = laneWB (pos.map (ev2 M)) (ev2 M β) := by
  have hz := ev2_of_zero hz0
  unfold wDataG
  refine hs_bind (hsE_eqTab hz0 hone _) fun ta hta ↦ hs_bind (hsE_eqTab hz0 hone _) fun tb htb ↦
    hs_bind (hsE_mapB (laneWG β tb z) (fun l ↦ (eqKernelF ((pos.map (ev2 M)).drop 6)).getD l 0 +
      ev2 M β * ((eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 4 / 64) 0 +
        ev2 M β * (eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 3 / 64) 0))
      (List.range 25) fun l _ ↦ ?_) fun bc hbc ↦ hs_pure ⟨by rw [hta, List.map_take], hbc⟩
  rw [List.map_drop] at htb
  unfold laneWG
  refine hs_bind (hsE_mul _ _ _) fun t ht ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr, ht, ev2_getDz hz, htb]
  ring

theorem hs_cwG {z : C2} (hz : ev2 M z = 0) (ta bc : List C2) (a B : List E2)
    (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B) (bits : List ℕ)
    (hb : ∀ j ∈ bits, j < 1600) :
    Hs c M (cwG z ta bc bits) fun r ↦ ev2 M r = cW (linearTransposeF (prodWG (eqAtG a) B)) bits := by
  unfold cwG
  refine hs_bind (hsE_mapB _ (fun j ↦ (linearTransposeF (prodWG (eqAtG a) B)).getD j 0) bits
      fun j hj ↦ hs_mono (hs_laneFormG hz bc _ (fun k ↦ eqAtG a ((j % 64 + k) % 64))
        (fun k ↦ by rw [ev2_getDz hz, hta]; rfl) (j / 64))
        fun r hr ↦ by rw [hr, hbc, lt_posF _ _ (hb j hj)])
    fun es hes ↦ hs_mono (hsE_sum z es) fun r hr ↦ ?_
  rw [hr, hz, zero_add, hes, cW]

theorem hs_vG (κ : ℕ) {z : C2} (hz : ev2 M z = 0) (claim : ClaimC) (cl : KClaim E2)
    (hv : ev2 M claim.value = cl.value) (hmu : claim.mu.map (ev2 M) = cl.mu)
    (hpoint : claim.point.map (ev2 M) = cl.point) (cwp cwl : C2)
    (hp : ev2 M cwp = cW cl.weights cPbits) (hl : ev2 M cwl = cW cl.weights cLbits) :
    Hs c M (vG κ z claim cwp cwl) fun r ↦ ev2 M r = treeV' κ cl := by
  unfold vG
  refine hs_bind (hsE_add _ _) fun d hd ↦
    hs_bind (hsE_mul _ _ _) fun inner hinner ↦
    hs_bind (hsE_sum _ _) fun sm hsm ↦
    hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr, hsm, hinner, hd, hp, hl, hv, ev2_getDz hz, hpoint, hmu, hz, zero_add,
    ← sumF_eq_sum, treeV']
  ring

theorem hs_foldPairsG (r : C2) : ∀ l : List C2,
    Hs c M (foldPairsG r l) fun o ↦ o.map (ev2 M) = foldPairsF (ev2 M r) (l.map (ev2 M))
  | [] => hs_pure rfl
  | [_] => hs_pure rfl
  | a :: b :: rest => hs_bind (hsE_add b a) fun d hd ↦ hs_bind (hsE_mul d r a) fun x hx ↦
      hs_bind (hs_foldPairsG r rest) fun xs hxs ↦ hs_pure (by
        rw [List.map_cons, hxs, hx, hd]
        exact congrArg₂ List.cons (by ring) rfl)

theorem hs_mleG : ∀ (cur pt : List C2), Hs c M (mleG cur pt) fun o ↦
    o.map (ev2 M) = (pt.map (ev2 M)).foldl (fun cur r ↦ foldPairsF r cur) (cur.map (ev2 M))
  | cur, [] => hs_pure rfl
  | cur, r :: rs => hs_bind (hs_foldPairsG r cur) fun nx hnx ↦ hs_mono (hs_mleG nx rs) fun o ho ↦ by
      rw [ho, hnx, List.map_cons, List.foldl_cons]

theorem hs_mle {z : C2} (hz : ev2 M z = 0) (mu pt : List C2) :
    Hs c M (mleG mu pt) fun o ↦
      ev2 M (o.headD z) = multilinearEvalF (mu.map (ev2 M)) (pt.map (ev2 M)) :=
  hs_mono (hs_mleG mu pt) fun o ho ↦ by rw [ev2_headDz hz, ho, multilinearEvalF]

theorem hs_rotTabsG {z : C2} (hz : ev2 M z = 0) (sl ta : List C2) (A : ℕ → E2)
    (hA : ∀ k, ev2 M (ta.getD k z) = A k) :
    Hs c M (rotTabsG z sl ta) fun R ↦
      R.1.map (ev2 M) = (List.range 64).map (rotSumG (uHi (sl.map (ev2 M))) A) ∧
      R.2.1.map (ev2 M) = (List.range 64).map (rotSumG (uLo (sl.map (ev2 M))) A) ∧
      R.2.2.map (ev2 M) = (List.range 64).map (rotSumG (uS (sl.map (ev2 M))) A) := by
  unfold rotTabsG
  refine hs_bind (hsE_mapB _ (rotSumG (uHi (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_hi]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rh hrh ↦
    hs_bind (hsE_mapB _ (rotSumG (uLo (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_lo]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rl hrl ↦
    hs_bind (hsE_mapB _ (rotSumG (uS (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_add _ _) fun r hr ↦ by
        rw [hr, rot_s, ev2_getDz hz, ev2_getDz hz, hrh, hrl,
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num : (64 : ℕ) > 0)),
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num : (64 : ℕ) > 0))]) fun rs hrs ↦
    hs_pure ⟨hrh, hrl, hrs⟩

theorem hs_treeTotG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (ta bc sl : List C2)
    (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rtop : C2) (ϱ : List C2) (hϱ : ϱ.length = 4) :
    Hs c M (treeTotG z one ta bc sl rtop ϱ) fun r ↦ ev2 M r =
      ∑ x ∈ range 64, treeWt (ev2 M rtop) ((ϱ.map (ev2 M)).getD 0 0)
        (linearTransposeF (prodWG (eqAtG a) B)) ((ϱ.map (ev2 M)).drop 1) x *
          (sl.map (ev2 M)).getD x 0 := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hRf : ∀ (Rc : List C2) (u : ℕ → E2),
      Rc.map (ev2 M) = (List.range 64).map (rotSumG u (eqAtG a)) →
        ∀ k, ev2 M (Rc.getD (k % 64) z) = rotSumG u (eqAtG a) k := fun Rc u h k ↦ by
    rw [ev2_getDz hz, h, getD_range_map _ _ (Nat.mod_lt k (by norm_num : (64 : ℕ) > 0)), rotSum_mod']
  have hϱs : ((ϱ.map (ev2 M)).drop 1).length = 3 := by simp [hϱ]
  unfold treeTotG
  refine hs_bind (hs_rotTabsG hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨h1, h2, -⟩ := hR
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  rw [List.map_drop] at hte
  refine hs_bind (hsE_mapB _ (XF (eqAtG a) B (sl.map (ev2 M))) _ fun o _ ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h1) o) fun x hx ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h2) (o + 1)) fun y hy ↦
      hs_mono (hsE_add x y) fun r hr ↦ by rw [hr, hx, hy, hbc, XF]) fun X hX ↦ ?_
  refine hs_bind (hsE_dot _ _) fun T1 hT1 ↦ hs_bind (hsE_dot _ _) fun T2 hT2 ↦
    hs_bind (hsE_one _) fun rtop1 hrtop1 ↦ hs_bind (hsE_one _) fun ϱtop1 hϱtop1 ↦
    hs_bind (hsE_mul _ _ _) fun cP hcP ↦ hs_bind (hsE_mul _ _ _) fun cL hcL ↦
    hs_bind (hsE_mul _ _ _) fun a1 ha1 ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  have hT1' : ev2 M T1 = ∑ o ∈ range 8, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT1, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX, getD_range_map _ _ (Finset.mem_range.mp ho)]
  have hT2' : ev2 M T2 = ∑ o ∈ range 4, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT2, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX,
        getD_range_map _ _ (show o < 8 by have := Finset.mem_range.mp ho; omega)]
  rw [treeSum _ _ _ _ _ _ hϱs]
  simp only [hr, ha1, hT1', hT2', hcL, hcP, hrtop1, hϱtop1, hz, ev2_getDz hz]
  ring

theorem slC_ev2 (R q : ℕ) : (slC R q).map (ev2 M) = scal M (q + 14 * R) 64 := by
  rw [slC, scal, List.map_map]
  rfl

/-! ## The tree's input end -/

/-- **The zero-midstate `16:1` RMFE tree end gadget** on a claim with `lt` weights (`8` plain rounds + `[z]` top bit). -/
def treeEndCore (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  cwG z wd.1 wd.2 cPbits >>= fun cwp ↦ cwG z wd.1 wd.2 cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 8 q v' >>= fun lv ↦
  mleG claim.mu (lv.1.take 4) >>= fun ml ↦
  treeTotG z one wd.1 wd.2 (slC 8 q) (claim.point.getD (κ - 5) z) (lv.1.drop 4) >>= fun tot ↦
  g2Mul (ml.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [z], slC 8 q)

/-- **The tree end generator** (`TreeEndHarStmt`'s `G`). -/
def treeEndG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore κ q claim pos β gate
  | .first _ => pure ([], [], [])

theorem treeEndCore_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell)
    (hg : gate.val M = 1) (hw : claim.w = .lt pos β) (hpl : pos.length = 11) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndCore κ q claim pos β gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  unfold treeEndCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cPbits (by simp [cPbits])))
    fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cLbits (by simp [cLbits])))
    fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv hlv ↦ ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone wd.1 wd.2 (slC 8 q) _ _ hta hbc _ (lv.1.drop 4) hlen4))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hml, List.map_take, hmu, htot, List.map_drop, List.drop_drop, ev2_getDz hz, hpoint, hwts, slC_ev2] at hchk
  have hgd4 : ((lv.1.map (ev2 M)).drop 4).getD 0 0 = (lv.1.map (ev2 M)).getD 4 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hgd4] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint, hlvv.1, hz]
  · exact (slC_ev2 8 q).trans hs.symm

/-- **The tree's input end re-executes `treeEnd6`** (FORMAT6 §6.2 row 10), its check included. -/
theorem treeEnd_har : TreeEndHarStmt treeEndG := by
  intro κ _ q claim gate c M hg _ hex cl hrep
  obtain ⟨pos, β, hw, hpl⟩ := hex
  have e : treeEndG κ q claim gate = treeEndCore κ q claim pos β gate := by
    simp only [treeEndG, hw]
  rw [e]
  exact treeEndCore_har q claim pos β gate hg hw hpl cl hrep

/-! ## Multi-segment (`D = 3, S = 8`, zero-RMFE) sponge input end -/

theorem hs_spTotMultiG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (ta bc sl : List C2)
    (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rseg ϱ : List C2) (hr : rseg.length = 3) (hϱ : ϱ.length = 8) :
    Hs c M (spTotMultiG z one ta bc sl rseg ϱ) fun r ↦ ev2 M r =
      ∑ x ∈ range 64, Lvm6.KB.spWtB (rseg.map (ev2 M)) (linearTransposeF (prodWG (eqAtG a) B))
        (ϱ.map (ev2 M)) x * (sl.map (ev2 M)).getD x 0 := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hr' : (rseg.map (ev2 M)).length = 3 := by simp [hr]
  have hϱs : (ϱ.map (ev2 M)).length = 8 := by simp [hϱ]
  unfold spTotMultiG
  refine hs_bind (hs_rotTabsG hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨-, -, h3⟩ := hR
  have hRs : ∀ k, ev2 M (R.2.2.getD (k % 64) z) = rotSumG (uS (sl.map (ev2 M))) (eqAtG a) k :=
    fun k ↦ by
      rw [ev2_getDz hz, h3, getD_range_map _ _ (Nat.mod_lt k (by norm_num : (64 : ℕ) > 0)),
        rotSum_mod']
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  refine hs_bind (hsE_eqTab hz0 hone _) fun segs hsegs ↦ ?_
  refine hs_bind (hsE_mapB _ (laneFormF B (rotSumG (uS (sl.map (ev2 M))) (eqAtG a))) _ fun l _ ↦
      hs_mono (hs_laneFormG hz bc _ _ hRs l) fun r hr ↦ by rw [hr, hbc]) fun LS hLS ↦ ?_
  refine hs_bind (hsE_mapB _ (fun m ↦ ∑ l ∈ range 25,
      (eqKernelF (ϱ.map (ev2 M))).getD (25 * m + l) 0 *
        laneFormF B (rotSumG (uS (sl.map (ev2 M))) (eqAtG a)) l) _ fun m _ ↦
      hs_mono (hsE_dot _ _) fun r hr' ↦ by
        rw [hr', hz, zero_add, ev2_dot_range]
        exact Finset.sum_congr rfl fun l hl ↦ by
          rw [ev2_getDz hz, ev2_getDz hz, hte, hLS, getD_range_map _ _ (Finset.mem_range.mp hl)])
    fun Sm hSm ↦ hs_mono (hsE_dot _ _) fun r hr'' ↦ ?_
  rw [hr'', hz, zero_add, ev2_dot_range, spSumMulti _ _ _ _ _ hr' hϱs]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [ev2_getDz hz, ev2_getDz hz, hsegs, hSm, getD_range_map _ _ (Finset.mem_range.mp hm)]

/-- **The multi-segment sponge end gadget** on a claim with `lt` weights (zero-RMFE: `8` plain rounds). -/
def spEndMultiCore (h q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  sc2 8 q claim.value >>= fun lv ↦
  spTotMultiG z one wd.1 wd.2 (slC 8 q) (claim.point.drop h) lv.1 >>= fun tot ↦
  g2Add tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, claim.point.take h ++ lv.1, slC 8 q)

/-- **The multi-segment sponge end generator** (`SpEndMultiHarStmt`'s `G`). -/
def spEndMultiG (h q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => spEndMultiCore h q claim pos β gate
  | .first _ => pure ([], [], [])

theorem spEndMultiCore_har {h : ℕ} (_hh : 5 ≤ h) (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = h + 3)
    (hw : claim.w = .lt pos β) (hpl : pos.length = 11) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (spEndMultiCore h q claim pos β gate) fun o ↦
      Runs M (layItems spEndItemsMulti q) (Lvm6.KB.spongeEnd6Multi h cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, -, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  have hrseg : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold spEndMultiCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q claim.value)
    (hs_sc2 8 q claim.value))) fun lv hlv ↦ ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  refine hsA_bind (hsA_of_hs (hs_spTotMultiG hz0 hone wd.1 wd.2 (slC 8 q) _ _ hta hbc _ lv.1
      hrseg hlen)) fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_add_assert he hE
  rw [htot, List.map_drop, hpoint, hwts, slC_ev2] at hchk
  intro hpw evs hev
  rw [show layItems spEndItemsMulti q = layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [spEndItemsMulti, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, hpoint, hlvv.1]
  · exact (slC_ev2 8 q).trans hs.symm

/-- **The multi-segment sponge's input end re-executes `KB.spongeEnd6Multi`**, its check included. -/
theorem spEndMulti_har : SpEndMultiHarStmt spEndMultiG := by
  intro h hh q claim gate c M hg hpt hex cl hrep
  obtain ⟨pos, β, hw, hpl⟩ := hex
  have e : spEndMultiG h q claim gate = spEndMultiCore h q claim pos β gate := by
    simp only [spEndMultiG, hw]
  rw [e]
  exact spEndMultiCore_har hh q claim pos β gate hg hpt hw hpl cl hrep

end Lvm6.QK.En

end ScopeLvm6QKEnd

section ScopeLvm6QCVals
-- New for lvm6 (WP CCV). The deployed value gadget of a mid level (CC-3b): each opened row's lanes
-- folded at the domain point `K(p)` by the level's rounds, minus the high part `Ŵ_κ·Σ hi_s X_s`
-- at `K(p)` (W1's `valsE`), with the subspace polynomials by their recurrence (LvmNovelBasis's
-- `vanishingAt_succ`), never by their product.




/-!
# The opened values at a mid level (generator and proof of `ValsEStmt`)

Exported for CC-8 (the final level's `fvE` check uses the same fold and the same tables):

* `cW i = W_i(e_i)` (a `K` constant, from the table `wRow` of `W_i(e_j)` by the recurrence
  `W_{i+1}(y) = W_i(y)·(W_i(y) + W_i(e_i))`; `cW_eq`); generation computes `≈ i²` products of `K`
  and one inversion per constant, the circuit none.
* `wConsts z n`: the class constants `W_i(e_i)`, `W_i(e_i)⁻¹` (`i < n`) as cells (`ConstsOK`).
* `vChain z cs (n − 1) 0 x`: the cells `W_0(a) … W_{n−1}(a)` from the point cell `x = a`
  (`w ↦ w·(w + W_i(e_i))`, 2 twin pairs a step; `hs_vChain`); `nStep`: `Ŵ_i(a) = W_i(a)·W_i(e_i)⁻¹`
  (1 twin pair, the inverse a constant cell: no free cell, no assertion); `novG`: `X_s(a)` as the
  product of `Ŵ_i(a)` over the bits of `s` (`hs_novG`).
* `foldG z x j rc ls`: the lanes `ls` (`2^j` cells) folded by the rounds `rc` at `x`
  (`L'(u) = L(2u+1) + (α + β·x)·L(2u)`, a zero round past the end of `rc`; `hs_foldG`), against
  `foldN` and W1's `foldRowE` (`foldRowE_nat`).
* `laneC`, `lanesC`: lane `s` of an opened row as a cell pair (level 0: `⟨word 63 − s, 0⟩`; else
  `⟨word 2s, word 2s + 1⟩`; a zero word or a short row reads the zero cell).
* **Instance class** (PHI-decision §3.2 item 4): `valsPre` (once per level: zero, one, constants),
  then `valAt` (**one call per opened row**, all constants entering as the prelude's cells, the
  row's words and the position as external cells; `hs_valAt`); **`valsGen`** = prelude + one
  instance per position; **`valsEHar : ValsEStmt valsGen`**.

Rows per position: `2n + n` twin pairs for the tables (`n = max (κ + 1) ℓ`), `≤ ℓ·(bits + 1)` for the
novel values, `ℓ + 1` for the high part, `2^ℓ − 1 + ℓ` for the fold, `1` for the difference.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

/-! ## The subspace polynomials' constants -/

/-- One step of the recurrence: `y ↦ y·(y + c)`. -/
def wMul (c y : K) : K := y * (y + c)

/-- The next table row from row `i` (`c = W_i(e_i)` computed once, not per entry). -/
def wStep (i : ℕ) (r : List K) : List K := r.map (wMul (r.getD i 0))

/-- The table row `W_i(e_j)`, `j < n`, by the recurrence (level `0`: `e_j`). LAY4: one recursive call per level
(`wStep`); the earlier text re-evaluated `wRow n i` inside the map's function, `n^i` calls. -/
def wRow (n : ℕ) : ℕ → List K
  | 0 => (List.range n).map basisVec
  | i + 1 => wStep i (wRow n i)

theorem length_wRow (n : ℕ) : ∀ i, (wRow n i).length = n
  | 0 => by simp [wRow]
  | i + 1 => by simp [wRow, wStep, length_wRow n i]

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (e : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j e = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem vanishingAt_zero_idx (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]

theorem wRow_getD (n : ℕ) : ∀ i, i ≤ n → ∀ j < n, (wRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [wRow, getD_map_lt _ _ 0 _ (by simpa using hj), vanishingAt_zero_idx]
    simp [List.getD_eq_getElem?_getD, hj]
  | i + 1, hi, j, hj => by
    rw [wRow, wStep, getD_map_lt _ _ 0 _ (by rw [length_wRow]; exact hj), wMul, wRow_getD n i (by omega) j hj,
      wRow_getD n i (by omega) i (by omega), vanishingAt_succ]
    ring

/-- **`W_i(e_i)`**, from the table (no product over the subspace). -/
def cW (i : ℕ) : K := (wRow (i + 1) i).getD i 0

theorem cW_eq (i : ℕ) : cW i = vanishingAt i (basisVec i) := wRow_getD (i + 1) i (by omega) i (by omega)

/-! ## Values in `E2` -/

variable {c : Ctx} {M : Mem}

theorem hs2_prod {z : C2} (hz : ev2 M z = 0) : ∀ (acc : C2) (xs : List C2),
    Hs c M (g2Prod z acc xs) (fun r ↦ ev2 M r = ev2 M acc * (xs.map (ev2 M)).prod)
  | acc, [] => hs_pure (by simp)
  | acc, x :: xs => hs_bind (hs2_mul acc x z) fun s hs ↦ hs_mono (hs2_prod hz s xs) fun r hr ↦ by
    rw [hr, hs, hz, add_zero, List.map_cons, List.prod_cons, mul_assoc]

/-- A cell pair's value is its two words. -/
theorem ev2_mk (a b : Cell) : ev2 M ⟨a, b⟩ = (⟨kv M a, kv M b⟩ : E2) := rfl

theorem algebraMap_E2 (w : K) : algebraMap K E2 w = (⟨w, 0⟩ : E2) := rfl

theorem kv_re_zero {z : C2} (hz : ev2 M z = 0) : kv M z.re = 0 := congrArg QuadraticAlgebra.re hz

theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ## The tables `W_i(a)`, `Ŵ_i(a)`, `X_s(a)` -/

/-- A `K` constant as a cell pair (from a zero `z`). -/
def kConst (w : K) (z : C2) : BM C2 := g2Const (FE2.ofK (FK.ofBF64 w)) z

theorem hs_kConst (w : K) (z : C2) : Hs c M (kConst w z) fun r ↦ ev2 M r = algebraMap K E2 w :=
  hs_mono (hs_g2Const _ z) fun _ hr ↦ by
    rw [ev2, hr, FE2.toE2_ofK, FK.toBF64_ofBF64]
    rfl

/-- **The class constants** `W_i(e_i)` and `W_i(e_i)⁻¹`, `i < n`, as cells (from a zero `z`). -/
def wConsts (z : C2) (n : ℕ) : BM (List C2 × List C2) :=
  mapB (fun i ↦ kConst (cW i) z) (List.range n) >>= fun cs ↦
    mapB (fun i ↦ kConst (cW i)⁻¹ z) (List.range n) >>= fun ci ↦ pure (cs, ci)

/-- The constants' cells hold `W_i(e_i)` and its inverse. -/
def ConstsOK (M : Mem) (z : C2) (n : ℕ) (k : List C2 × List C2) : Prop :=
  ∀ i < n, ev2 M (k.1.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i)) ∧
    ev2 M (k.2.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹

theorem hs_wConsts {z : C2} (hz : ev2 M z = 0) (n : ℕ) : Hs c M (wConsts z n) (ConstsOK M z n) :=
  hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)) _ fun i _ ↦ hs_kConst _ z) fun cs hcs ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)⁻¹) _ fun i _ ↦ hs_kConst _ z) fun ci hci ↦
      hs_pure fun i hi ↦ ⟨by rw [ev2_getDz hcs hz, getD_range_map _ _ hi, cW_eq],
        by rw [ev2_getDz hci hz, getD_range_map _ _ hi, cW_eq]⟩

/-- One step `w ↦ w·(w + W_i(e_i))` (`W_{i+1}(a)` from `W_i(a)`; `cc` the constant's cell). -/
def vStep (z cc w : C2) : BM C2 := g2Add w cc >>= fun s ↦ g2Mul w s z

/-- `W_i(a), …, W_{i+m}(a)` from the cell `w` of `W_i(a)` (`cs` the constants' cells). -/
def vChain (z : C2) (cs : List C2) : ℕ → ℕ → C2 → BM (List C2)
  | 0, _, w => pure [w]
  | m + 1, i, w => vStep z (cs.getD i z) w >>= fun w' ↦ vChain z cs m (i + 1) w' >>= fun ws ↦
      pure (w :: ws)

theorem hs_vStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (cc w : C2)
    (hc : ev2 M cc = algebraMap K E2 (vanishingAt i (basisVec i)))
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (vStep z cc w) fun r ↦ ev2 M r = algebraMap K E2 (vanishingAt (i + 1) a) :=
  hs_bind (hs2_add w cc) fun s hs ↦ hs_mono (hs2_mul w s z) fun r hr ↦ by
    rw [hr, hs, hz, hw, hc, vanishingAt_succ]
    simp only [map_add, map_mul, map_pow]
    ring

theorem hs_vChain {z : C2} (hz : ev2 M z = 0) (cs : List C2) (N : ℕ)
    (hcs : ∀ i < N, ev2 M (cs.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))) (a : K) :
    ∀ (m i : ℕ) (w : C2), i + m ≤ N → ev2 M w = algebraMap K E2 (vanishingAt i a) →
    Hs c M (vChain z cs m i w) fun ws ↦
      ∀ j ≤ m, ev2 M (ws.getD j z) = algebraMap K E2 (vanishingAt (i + j) a)
  | 0, _, _, _, hw => hs_pure fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa using hw
  | m + 1, i, w, hm, hw => hs_bind (hs_vStep hz i a _ w (hcs i (by omega)) hw) fun w' hw' ↦
    hs_bind (hs_vChain hz cs N hcs a m (i + 1) w' (by omega) hw') fun ws hws ↦ hs_pure fun j hj ↦ by
      rcases j with _ | j
      · simpa using hw
      · rw [List.getD_cons_succ, hws j (by omega), show i + 1 + j = i + (j + 1) by omega]

/-- `Ŵ_i(a) = W_i(a)·W_i(e_i)⁻¹` (`ci` the inverse's cell). -/
def nStep (z ci w : C2) : BM C2 := g2Mul w ci z

theorem hs_nStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (ci w : C2)
    (hc : ev2 M ci = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹)
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (nStep z ci w) fun r ↦ ev2 M r = algebraMap K E2 (normVanishingAt i a) :=
  hs_mono (hs2_mul w ci z) fun r hr ↦ by
    rw [hr, hz, hw, hc, normVanishingAt, map_mul, add_zero]

/-- `X_s(a)`: the product of `Ŵ_i(a)` over the bits `i < 64` of `s` (`one` a one). -/
def novG (z one : C2) (nws : List C2) (s : ℕ) : BM C2 :=
  g2Prod z one (((List.range 64).filter fun i ↦ s.testBit i).map fun i ↦ nws.getD i z)

theorem prod_range_list {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ n,
    ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, prod_range_list f n]
    simp

theorem sum_range_list {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∀ n,
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_list f n]
    simp

theorem prod_map_ite_filter {R : Type} [CommMonoid R] (b : ℕ → Bool) (g : ℕ → R) : ∀ l : List ℕ,
    (l.map fun i ↦ if b i then g i else 1).prod = ((l.filter b).map g).prod
  | [] => rfl
  | x :: l => by
    by_cases h : b x <;> simp [h, prod_map_ite_filter b g l]

theorem hs_novG {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      exact hn i (lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.ge_two_pow_of_testBit hb) hs.le))
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]

/-! ## The fold -/

/-- **The fold on `ℕ`-indexed lanes**: `j` rounds, the low bit first. -/
def foldN (x : E2) : ℕ → List (Whir.Rnd E2) → (ℕ → E2) → ℕ → E2
  | 0, _, F => F
  | j + 1, rs, F => foldN x j rs.tail fun u ↦
      F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u)

theorem bitsToNat_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.cons b u : Fin (n + 1) → Bool) = 2 * bitsToNat u + b.toNat := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **W1's `foldRowE` on lanes read by index** is `foldN`. -/
theorem foldRowE_nat (x : E2) {m : ℕ} : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (u : Fin m → Bool),
    Whir.foldRowE x j rs (fun v : Fin (m + j) → Bool ↦ F (bitsToNat v)) u = foldN x j rs F (bitsToNat u)
  | 0, _, _, _ => rfl
  | j + 1, rs, F, u => by
    refine Eq.trans ?_ (foldRowE_nat x j rs.tail (fun n ↦
      F (2 * n + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * n)) u)
    show Whir.foldRowE x j rs.tail _ u = _
    congr 1
    funext v
    simp only [bitsToNat_cons, Bool.toNat_true, Bool.toNat_false, add_zero]

/-- A zero round. -/
def zR (z : C2) : RndC := ⟨z, z, z, z, z, z⟩

/-- **The lanes `ls` (`2^j` cells) folded by `j` rounds** of `rc` at `x` (a zero round past its end). -/
def foldG (z x : C2) : ℕ → List RndC → List C2 → BM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α >>= fun cc ↦
      mapB (fun u ↦ g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z)) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldG z x j rc.tail ls'

theorem rnds_head {z : C2} (hz : ev2 M z = 0) {rc : List RndC} {rs : List (Whir.Rnd E2)}
    (h : RndsRep M rc rs) :
    ev2 M (rc.headD (zR z)).α = (rs.headD default).α ∧ ev2 M (rc.headD (zR z)).β = (rs.headD default).β ∧
      RndsRep M rc.tail rs.tail := by
  unfold RndsRep at h
  cases h with
  | nil => exact ⟨hz, hz, List.Forall₂.nil⟩
  | cons h₁ h₂ =>
    obtain ⟨-, -, -, -, h5, h6⟩ := h₁
    exact ⟨h5, h6, h₂⟩

theorem hs_foldG {z : C2} (hz : ev2 M z = 0) (x : C2) : ∀ (j : ℕ) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs → ∀ (ls : List C2) (F : ℕ → E2),
    (∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n) →
    Hs c M (foldG z x j rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) j rs F 0
  | 0, _, _, _, ls, F, hF => hs_pure (hF 0 (by norm_num))
  | j + 1, rc, rs, hrep, ls, F, hF => by
    obtain ⟨ha, hb, ht⟩ := rnds_head hz hrep
    refine hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_bind (hs2_mapB _
      (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) _ fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
      fun ls' hls' ↦ hs_mono (hs_foldG hz x j rc.tail rs.tail ht ls'
        (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) fun n hn ↦ ?_) fun r hr ↦ ?_
    · have hu' := List.mem_range.mp hu
      rw [hr, hF (2 * u) (by rw [pow_succ]; omega), hF (2 * u + 1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hls' hz, getD_range_map _ _ hn]
    · rw [hr]
      exact congrArg (fun G ↦ foldN (ev2 M x) j rs.tail G 0) (funext fun u ↦ by rw [hcc, ha, hb]; ring)

/-! ## Lanes of an opened row -/

/-- A row entry's cell: the lane's word, or the zero cell. -/
def entC (zk : Cell) : Option ℕ → Cell
  | none => zk
  | some a => kc a

/-- **Lane `s` of an opened row** (level 0: `⟨word 31 − s, 0⟩`; else `⟨word 2s, word 2s + 1⟩`). -/
def laneC (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (31 - s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩

/-- The `2^ℓ` lanes of an opened row. -/
def lanesC (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC zz zk r)

theorem kv_entC {zk : Cell} (hzk : kv M zk = 0) : ∀ o, kv M (entC zk o) = lw M o
  | none => hzk
  | some _ => rfl

theorem getD_rowsOf (r : List (Option ℕ)) (j : ℕ) : (r.map (lw M)).getD j 0 = lw M (r.getD j none) := by
  rw [show (0 : K) = lw M none from rfl, List.getD_map]

theorem ev2_laneC {zk : Cell} (hzk : kv M zk = 0) (zz : Bool) (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneC zz zk r s) = Whir.laneVal zz (r.map (lw M)) s := by
  cases zz
  · simp only [laneC, Whir.laneVal, Bool.false_eq_true, ite_false, ev2_mk, kv_entC hzk, getD_rowsOf]
  · simp only [laneC, Whir.laneVal, ite_true, ev2_mk, kv_entC hzk, getD_rowsOf, hzk, algebraMap_E2]

/-! ## One position (the instance), every position (the class) -/

/-- **The value at one position**, one instance of the class: `pc` a `K` cell holding `a = K(p)`, `r`
its opened row; `z`, `one`, the constants' cells `cs`, `ci` and the cells `rc`, `hi` are the class's
inputs (no constant inside). The row's lanes folded at `a` by `rc`, plus (characteristic 2) the high
part `Ŵ_κ(a)·Σ_{s<ℓ} hi_s X_s(a)`. -/
def valAt (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC) (hi : List C2)
    (pc : Cell) (r : List (Option ℕ)) : BM C2 :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv

/-- **The class prelude**: a zero and a one (from the gate's cell), the constants `W_i(e_i)^{±1}`,
`i < max (κ + 1) ℓ`. -/
def valsPre (κ ℓ : ℕ) (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z, one, k)

/-- **The deployed value gadget**: the prelude, then one `valAt` instance per position cell `ps[k]`
with the row `rows[k]` (`[]` past the end). No assertions, no free cells. -/
def valsGen (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAt e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)

/-- The value `valAt` computes. -/
noncomputable def valOf (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K)
    (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (Whir.laneVal zz row) 0 +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum

theorem hs_valsPre (κ ℓ : ℕ) (gate : Cell) :
    Hs c M (valsPre κ ℓ gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 (max (κ + 1) ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

/-- **One instance computes `valOf`.** -/
theorem hs_valAt {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAt z one k zz ℓ κ rc hi pc r) fun o ↦
      ev2 M o = valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (Whir.laneVal zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_mono (hs2_add fv hv) fun o ho ↦ ?_
  · rw [lanesC, getD_range_map _ _ hs, ev2_laneC hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

/-! ## The verifier's values -/

theorem ofBits_kToNat (a : K) : K.ofBits (kToNat a) = a := by
  apply BF64.toBitVec_injective
  apply BitVec.eq_of_toNat_eq
  exact kToNat_ofBits a.toBitVec.isLt

theorem domE_apply (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) :
    Whir.domE h hh p = algebraMap K E2 (K.ofBits p) := rfl

theorem bitsToNat_lane0 : bitsToNat Whir.lane0 = 0 := by simp [bitsToNat]

theorem eval_highF (κ ℓ : ℕ) (hi : List E2) (a : K) :
    (Whir.highF κ ℓ hi).eval (algebraMap K E2 a) = algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum := by
  rw [Whir.highF, Whir.vanNF, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_normVanishing, Polynomial.eval_finsetSum, sum_range_list]
  congr 1
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_novel]

/-- **W1's `valsE` at one position** is `valOf` at its point. -/
theorem valsE_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    Whir.valsE zz h ℓ κ hh rs hi ps rows k =
      valOf rs zz ℓ κ hi (K.ofBits (ps k)) (Whir.rowAt rows k) := by
  rw [Whir.valsE, valOf, CharTwo.sub_eq_add, domE_apply,
    foldRowE_nat _ ℓ rs (Whir.laneVal zz (Whir.rowAt rows k)), bitsToNat_lane0, eval_highF]

/-- **CC-3b proved**: the gadget computes W1's deployed mid-level values. -/
theorem valsEHar : ValsEStmt valsGen := by
  intro zz h ℓ κ hh t c M rc rs hrep hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
    ((rows.getD k []).map (lw M))) _ fun k _ ↦ hs_valAt hz hone e.2.2 zz ℓ κ hk hrep hi _ _)
    fun cs hcs p hp ↦ ?_
  have hlen : ps.length = t := by simpa [posOf] using congrArg List.length hp
  rw [hcs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [valsE_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
  congr 1
  show _ = (rows.map (·.map (lw M))).getD k []
  rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]

end Lvm6.QC

end ScopeLvm6QCVals
