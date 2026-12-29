-- New for RF8 (hunt 30): the concrete accumulator rider of shape B (a sumcheck of `Φ' = Φ_Q ∘ unpermAcc` against the
-- two committed accumulator points, its equality factors rescaled round by round) and the leaf claim of its product
-- tree as a stack claim on the 172 committed cells.
import Lvm6Ride
import Lvm6TySpecP
import Lvm6PhBProg
import Lvm6MultiaffSponge
import Lvm6TyStmt

/-!
# The accumulator rider of shape B

* Generic algebra (any `Φ : List E2 → E2` that is affine in each coordinate): the leaf coefficients `accU`, `accV`
  of a bound coordinate (equality host of weight `τ`: `u = (1 + c)(1 + τ)⁻¹`, `v = u + c·τ⁻¹`; plain host:
  `u = 1 + c`, `v = 1`), the prefix product `accPre`, one copy's claim `accS Φ ms acc x = accPre ms acc x ·
  Σ_u eq(x_{≥k}, u)·Φ(acc ++ u)` with its degree (`accS_deg`), its two splits (`accS_splitEq`, `accS_splitPl`), its
  start (`accS_nil`) and its end (`accS_full`).
* `accRiderB Ti pt lam`: the rider for the points `pt q` (in `Φ_Q`'s coordinate order) and the joining scalar `lam`;
  `accRiderB_start`.
* `leafClaimB ao`: the linear claim on the committed cells that the product tree's leaf value stands for;
  `leafClaimB_holds`, `isMA_leafClaimB`, `leafClaimB_multiaffine`.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.E2V Lvm.E2T LeanVM.Parameters
open Lvm6.Ty (TInst6 PhiQE phiQE_eq_sum entsE phiVarsE boolPt_eq_bitsF)
open Lvm6.Ride (AccOut MixRider AccRider)
open Polynomial Finset

/-! ## Facts about the permutation and the committed points (on `Lvm6PhBProg`'s definitions) -/

theorem accPerm_getD_lt (k : ℕ) : accPerm.getD k 0 < 43 := by
  rcases lt_or_ge k accPerm.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact accPerm_lt.1 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

theorem accPermInv_getD_lt (j : ℕ) : accPermInv.getD j 0 < 43 := by
  rcases lt_or_ge j accPermInv.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact accPerm_lt.2.1 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

/-- `a ∘ σ`: a point in `Φ_Q`'s coordinate order, read in the rider's order (`(permAcc a)[k] = a[accPerm[k]]`). -/
def permAcc (a : List E2) : List E2 := accPerm.map fun j ↦ a.getD j 0

theorem permAcc_length (a : List E2) : (permAcc a).length = 43 := by
  rw [permAcc, List.length_map]; rfl

theorem permAcc_getD (a : List E2) {k : ℕ} (hk : k < 43) :
    (permAcc a).getD k 0 = a.getD (accPerm.getD k 0) 0 := by
  have hk' : k < accPerm.length := hk
  rw [List.getD_eq_getElem _ _ (by rw [permAcc_length]; exact hk), List.getD_eq_getElem _ _ hk']
  simp only [permAcc, List.getElem_map]

/-- Reading a point in the rider's order and back is the identity. -/
theorem unpermAcc_permAcc {a : List E2} (ha : a.length = 43) : unpermAcc (permAcc a) = a := by
  have hl : (unpermAcc (permAcc a)).length = a.length := (unpermAcc_length _).trans ha.symm
  refine List.ext_getElem hl fun j h1 h2 ↦ ?_
  have hj : j < phiVarsE := by rw [ha] at h2; exact h2
  have e := unpermAcc_getD_inv (permAcc a) hj
  rw [List.getD_eq_getElem _ _ h1] at e
  rw [e, permAcc_getD a (accPermInv_getD_lt j), accPerm_permInv j hj, List.getD_eq_getElem _ _ h2]

theorem accCell_lt (t : ℕ) {l : ℕ} (hl : l < 13696) : accCell t l < 2 ^ 22 := by
  unfold accCell NodeB.stB SPB.streamSlotB
  split_ifs <;> omega

/-! ## Affine functions in characteristic two -/

/-- A polynomial function of degree at most one is its line through `0` and `1`. -/
theorem polyLEF_one_line {f : E2 → E2} (h : PolyLEF 1 f) (t : E2) : f t = (1 + t) * f 0 + t * f 1 := by
  obtain ⟨P, hP, hf⟩ := h
  have hPe := Polynomial.eq_X_add_C_of_natDegree_le_one hP
  have ev : ∀ x, f x = P.coeff 1 * x + P.coeff 0 := fun x ↦ by
    have h1 : P.eval x = (C (P.coeff 1) * X + C (P.coeff 0)).eval x := congrArg (Polynomial.eval x) hPe
    rw [hf x, h1]
    simp
  rw [ev t, ev 0, ev 1]
  linear_combination (-(t * P.coeff 0)) * two_eq_zero_E2

theorem char2_move (a u w : E2) : a = u + w ↔ w = a + u := by
  constructor <;> intro h <;> linear_combination (-1 : E2) * h - u * two_eq_zero_E2

/-- A list sum of polynomial functions. -/
theorem polyLEF_listSum {α : Type} {d : ℕ} (G : α → E2 → E2) :
    ∀ l : List α, (∀ e ∈ l, PolyLEF d (G e)) → PolyLEF d fun t ↦ (l.map fun e ↦ G e t).sum
  | [], _ => (PolyLEF.const d 0).congr fun t ↦ by simp
  | e :: l, h => ((h e (List.mem_cons_self ..)).add
      (polyLEF_listSum G l fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))).congr fun t ↦ by
        rw [List.map_cons, List.sum_cons]

/-! ## The leaf coefficients and the prefix product -/

/-- The constant coefficient `u` of a bound coordinate's leaf: mode `some τ` (equality host of weight `τ`):
`(1 + c)(1 + τ)⁻¹`; mode `none` (plain host): `1 + c`; `c` the value the coordinate was bound to. -/
noncomputable def accU : Option E2 → E2 → E2
  | some τ, c => (1 + c) * (1 + τ)⁻¹
  | none, c => 1 + c

/-- The linear coefficient `v` of a bound coordinate's leaf: `some τ`: `(1 + c)(1 + τ)⁻¹ + c·τ⁻¹`; `none`: `1`. -/
noncomputable def accV : Option E2 → E2 → E2
  | some τ, c => (1 + c) * (1 + τ)⁻¹ + c * τ⁻¹
  | none, _ => 1

/-- The factor a bound coordinate leaves: `u + v·a`, `a` the point's coordinate. -/
noncomputable def accFac (m : Option E2) (c a : E2) : E2 := accU m c + accV m c * a

theorem accFac_polyLE (m : Option E2) (a : E2) : PolyLEF 1 fun c ↦ accFac m c a := by
  cases m with
  | none => exact (PolyLEF.affine (1 + a) 1).congr fun c ↦ by simp only [accFac, accU, accV]; ring
  | some τ =>
    exact (PolyLEF.affine ((1 + τ)⁻¹ * (1 + a)) ((1 + τ)⁻¹ * (1 + a) + τ⁻¹ * a)).congr fun c ↦ by
      simp only [accFac, accU, accV]; ring

theorem accFac_some_zero (τ a : E2) : accFac (some τ) 0 a = (1 + a) * (1 + τ)⁻¹ := by
  simp only [accFac, accU, accV]; ring

theorem accFac_some_one (τ a : E2) : accFac (some τ) 1 a = a * τ⁻¹ := by
  simp only [accFac, accU, accV]
  linear_combination ((1 + τ)⁻¹ * (1 + a)) * two_eq_zero_E2

theorem accFac_none_zero (a : E2) : accFac none 0 a = 1 + a := by
  simp only [accFac, accU, accV]; ring

theorem accFac_none_one (a : E2) : accFac none 1 a = a := by
  simp only [accFac, accU, accV]
  linear_combination two_eq_zero_E2

/-- The product of the factors of the coordinates bound so far. -/
noncomputable def accPre (ms : List (Option E2)) (acc x : List E2) : E2 :=
  ∏ i ∈ range acc.length, accFac (ms.getD i none) (acc.getD i 0) (x.getD i 0)

theorem accPre_nil (ms : List (Option E2)) (x : List E2) : accPre ms [] x = 1 := by
  simp [accPre]

theorem accPre_snoc {ms : List (Option E2)} {acc : List E2} (h : ms.length = acc.length) (m : Option E2)
    (c : E2) (x : List E2) :
    accPre (ms ++ [m]) (acc ++ [c]) x = accPre ms acc x * accFac m c (x.getD acc.length 0) := by
  unfold accPre
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hi']
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl, h, Nat.sub_self]
    rfl

/-! ## One copy's claim -/

/-- **One copy's claim** after binding `acc` under the modes `ms`: the prefix product times the equality cube sum
of `Φ` over the coordinates left, at the point `x` (43 coordinates, rider order). -/
noncomputable def accS (Φ : List E2 → E2) (ms : List (Option E2)) (acc x : List E2) : E2 :=
  accPre ms acc x * eqCubeSumF x 43 Φ acc

section Generic

variable {Φ : List E2 → E2} (hΦ : ∀ pre post, PolyLEF 1 fun t ↦ Φ (pre ++ t :: post))
variable {x : List E2} (hx : x.length = 43)

include hΦ hx

theorem accCube_split {acc : List E2} (hacc : acc.length < 43) :
    PolyLEF 1 (fun t ↦ eqCubeSumF x 43 Φ (acc ++ [t])) ∧
      eqCubeSumF x 43 Φ acc = (1 + x.getD acc.length 0) * eqCubeSumF x 43 Φ (acc ++ [0]) +
        x.getD acc.length 0 * eqCubeSumF x 43 Φ (acc ++ [1]) := by
  have h := eqCubeSumF_eqFamily (β := Unit) x 43 1 hx (fun _ ↦ Φ) (fun _ ↦ hΦ) () acc (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h

theorem accS_deg {ms : List (Option E2)} {acc : List E2} (hms : ms.length = acc.length)
    (hacc : acc.length < 43) (m : Option E2) :
    PolyLEF 2 fun t ↦ accS Φ (ms ++ [m]) (acc ++ [t]) x := by
  have h := (PolyLEF.const_mul (accFac_polyLE m (x.getD acc.length 0)) (accPre ms acc x)).mul
    (accCube_split hΦ hx hacc).1
  exact h.congr fun t ↦ by rw [accS, accPre_snoc hms]

theorem accS_splitEq {ms : List (Option E2)} {acc : List E2} (hms : ms.length = acc.length)
    (hacc : acc.length < 43) {τ : E2} (h0 : τ ≠ 0) (h1 : τ ≠ 1) :
    accS Φ ms acc x = (1 + τ) * accS Φ (ms ++ [some τ]) (acc ++ [0]) x +
      τ * accS Φ (ms ++ [some τ]) (acc ++ [1]) x := by
  have h1' : (1 + τ) ≠ 0 := fun h ↦ h1 (by linear_combination h - two_eq_zero_E2)
  have e1 : (1 + τ) * (1 + τ)⁻¹ = 1 := mul_inv_cancel₀ h1'
  have e0 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ h0
  unfold accS
  rw [accPre_snoc hms, accPre_snoc hms, accFac_some_zero, accFac_some_one, (accCube_split hΦ hx hacc).2]
  linear_combination (-(accPre ms acc x * (1 + x.getD acc.length 0) * eqCubeSumF x 43 Φ (acc ++ [0]))) * e1 +
    (-(accPre ms acc x * x.getD acc.length 0 * eqCubeSumF x 43 Φ (acc ++ [1]))) * e0

theorem accS_splitPl {ms : List (Option E2)} {acc : List E2} (hms : ms.length = acc.length)
    (hacc : acc.length < 43) :
    accS Φ ms acc x = accS Φ (ms ++ [none]) (acc ++ [0]) x + accS Φ (ms ++ [none]) (acc ++ [1]) x := by
  unfold accS
  rw [accPre_snoc hms, accPre_snoc hms, accFac_none_zero, accFac_none_one, (accCube_split hΦ hx hacc).2]
  ring

theorem accCube_take : ∀ k ≤ 43, eqCubeSumF x 43 Φ [] = eqCubeSumF x 43 Φ (x.take k)
  | 0, _ => by simp
  | k + 1, hk => by
    have hl : (x.take k).length = k := by rw [List.length_take]; omega
    have hs := accCube_split hΦ hx (acc := x.take k) (by omega)
    rw [hl] at hs
    have hk' : k < x.length := by omega
    have e : x.take (k + 1) = x.take k ++ [x.getD k 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', List.getD_eq_getElem _ _ hk']
      rfl
    rw [accCube_take k (by omega), hs.2, ← polyLEF_one_line hs.1 (x.getD k 0), e]

/-- **The start**: the equality cube sum of a multilinear `Φ` at `x` is `Φ x`. -/
theorem accS_nil : accS Φ [] [] x = Φ x := by
  have ht : x.take 43 = x := List.take_of_length_le (by omega)
  rw [accS, accPre_nil, one_mul, accCube_take hΦ hx 43 le_rfl, ht, eqCubeSumF_full x 43 Φ hx hx]

omit hΦ in
/-- **The end**: with all 43 coordinates bound, the prefix product times `Φ` at the challenges. -/
theorem accS_full (ms : List (Option E2)) {acc : List E2} (hacc : acc.length = 43) :
    accS Φ ms acc x = accPre ms acc x * Φ acc := by
  rw [accS, eqCubeSumF_full x 43 Φ hacc hx]

end Generic

/-! ## The leaves -/

/-- **Leaf `L = 2k + c`** of the product tree: `u_k + v_k·x_{c,k}` for `k < 43`, `1` for `43 ≤ k`. -/
noncomputable def accLeaf (ms : List (Option E2)) (acc xA xB : List E2) (L : ℕ) : E2 :=
  if L / 2 < 43 then
    accFac (ms.getD (L / 2) none) (acc.getD (L / 2) 0) ((if L % 2 = 0 then xA else xB).getD (L / 2) 0)
  else 1

theorem prod_accLeaf_even (ms : List (Option E2)) {acc : List E2} (xA xB : List E2) (hacc : acc.length = 43) :
    ∏ k ∈ range 64, accLeaf ms acc xA xB (2 * k) = accPre ms acc xA := by
  have e1 : ∀ k : ℕ, 2 * k / 2 = k := fun k ↦ by omega
  have e2 : ∀ k : ℕ, 2 * k % 2 = 0 := fun k ↦ by omega
  unfold accPre
  rw [hacc]
  refine (Finset.prod_subset (Finset.range_mono (by norm_num : 43 ≤ 64)) fun k _ hk ↦ ?_).symm.trans
    (Finset.prod_congr rfl fun k hk ↦ ?_)
  · simp only [accLeaf, e1]
    exact if_neg fun h ↦ hk (Finset.mem_range.mpr h)
  · rw [accLeaf, e1, e2, if_pos (Finset.mem_range.mp hk), if_pos rfl]

theorem prod_accLeaf_odd (ms : List (Option E2)) {acc : List E2} (xA xB : List E2) (hacc : acc.length = 43) :
    ∏ k ∈ range 64, accLeaf ms acc xA xB (2 * k + 1) = accPre ms acc xB := by
  have e1 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
  have e2 : ∀ k : ℕ, (2 * k + 1) % 2 = 1 := fun k ↦ by omega
  unfold accPre
  rw [hacc]
  refine (Finset.prod_subset (Finset.range_mono (by norm_num : 43 ≤ 64)) fun k _ hk ↦ ?_).symm.trans
    (Finset.prod_congr rfl fun k hk ↦ ?_)
  · simp only [accLeaf, e1]
    exact if_neg fun h ↦ hk (Finset.mem_range.mpr h)
  · rw [accLeaf, e1, e2, if_pos (Finset.mem_range.mp hk), if_neg one_ne_zero]

/-! ## `Φ' = Φ_Q ∘ unpermAcc` is affine in each coordinate -/

theorem getD_ins_ne (pre post : List E2) (t : E2) {i : ℕ} (h : i ≠ pre.length) :
    (pre ++ t :: post).getD i 0 = (pre ++ 0 :: post).getD i 0 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h.le, List.getD_append_right _ _ _ _ h.le]
    obtain ⟨j, hj⟩ : ∃ j, i - pre.length = j + 1 := ⟨i - pre.length - 1, by omega⟩
    rw [hj]
    rfl

theorem getD_ins_eq (pre post : List E2) (t : E2) : (pre ++ t :: post).getD pre.length 0 = t := by
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- An equality weight of a re-indexed point (`is` without repetition) is affine in each coordinate of the
point. -/
theorem polyLEF_eqAtF_reindex (is : List ℕ) (hnd : is.Nodup) (pre post : List E2) (w : ℕ) :
    PolyLEF 1 fun t ↦ eqAtF (is.map fun i ↦ (pre ++ t :: post).getD i 0) w := by
  by_cases hk : pre.length ∈ is
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hk
    have h3 := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
    have hn1 : pre.length ∉ l1 := fun h ↦ h3 (List.mem_append_left _ h)
    have hn2 : pre.length ∉ l2 := fun h ↦ h3 (List.mem_append_right _ h)
    refine (polyLEF_eqAtF (l1.map fun i ↦ (pre ++ 0 :: post).getD i 0)
      (l2.map fun i ↦ (pre ++ 0 :: post).getD i 0) w).congr fun t ↦ ?_
    rw [List.map_append, List.map_cons, getD_ins_eq,
      List.map_congr_left (l := l1) fun i hi ↦ getD_ins_ne pre post t fun h ↦ hn1 (h ▸ hi),
      List.map_congr_left (l := l2) fun i hi ↦ getD_ins_ne pre post t fun h ↦ hn2 (h ▸ hi)]
  · refine (PolyLEF.const 1 (eqAtF (is.map fun i ↦ (pre ++ 0 :: post).getD i 0) w)).congr fun t ↦ ?_
    rw [List.map_congr_left (l := is) fun i hi ↦ getD_ins_ne pre post t fun h ↦ hk (h ▸ hi)]

/-- **`Φ' = Φ_Q ∘ unpermAcc` is affine in each coordinate** (all the rider needs from `Φ_Q`). -/
theorem phiAcc_polyLE (Ti : TInst6) (pre post : List E2) : PolyLEF 1 fun t ↦ phiAcc Ti (pre ++ t :: post) := by
  refine (polyLEF_listSum (fun e t ↦ FE2.toE2 e.c * eqAtF (unpermAcc (pre ++ t :: post)) (Lvm6.Ty.EntT.idxE e))
    (entsE Ti.Q Ti.lay) fun e _ ↦ ?_).congr fun t ↦ ?_
  · exact PolyLEF.const_mul (polyLEF_eqAtF_reindex accPermInv accPerm_lt.2.2.2 pre post _) _
  · rw [phiAcc, phiQE_eq_sum]

theorem phiAcc_permAcc (Ti : TInst6) {a : List E2} (ha : a.length = 43) :
    phiAcc Ti (permAcc a) = PhiQE Ti.Q Ti.lay a := by
  rw [phiAcc, unpermAcc_permAcc ha]

/-! ## The rider -/

/-- **The accumulator rider of shape B** for the joining scalar `lam`: candidate `q` carries the two points
`pt q` (copy A's, copy B's; `Φ_Q`'s coordinate order). `P q ms acc = S_A + lam·S_B`, `S_c` copy `c`'s claim
(`accS`) at the point read in the rider's order (`permAcc`); leaf `2k + c` is `u_k + v_k·(pt q).c[accPerm[k]]`. -/
noncomputable def accRiderB (Ti : TInst6) {β : Type} (pt : β → List E2 × List E2) (lam : E2) : AccRider β where
  P q ms acc := accS (phiAcc Ti) ms acc (permAcc (pt q).1) + lam * accS (phiAcc Ti) ms acc (permAcc (pt q).2)
  deg q ms acc m hms hacc :=
    (accS_deg (phiAcc_polyLE Ti) (permAcc_length _) hms hacc m).add
      (PolyLEF.const_mul (accS_deg (phiAcc_polyLE Ti) (permAcc_length _) hms hacc m) lam)
  splitEq q ms acc τ hms hacc h0 h1 := by
    rw [accS_splitEq (phiAcc_polyLE Ti) (permAcc_length (pt q).1) hms hacc h0 h1,
      accS_splitEq (phiAcc_polyLE Ti) (permAcc_length (pt q).2) hms hacc h0 h1]
    ring
  splitPl q ms acc hms hacc := by
    rw [accS_splitPl (phiAcc_polyLE Ti) (permAcc_length (pt q).1) hms hacc,
      accS_splitPl (phiAcc_polyLE Ti) (permAcc_length (pt q).2) hms hacc]
    ring
  lam := lam
  phi := phiAcc Ti
  leaf q ms acc L := accLeaf ms acc (permAcc (pt q).1) (permAcc (pt q).2) L
  fin q ms acc _ hacc := by
    rw [prod_accLeaf_even ms _ _ hacc, prod_accLeaf_odd ms _ _ hacc, accS_full (permAcc_length _) ms hacc,
      accS_full (permAcc_length _) ms hacc]
    ring

@[simp] theorem accRiderB_lam (Ti : TInst6) {β : Type} (pt : β → List E2 × List E2) (lam : E2) :
    (accRiderB Ti pt lam).lam = lam := rfl

@[simp] theorem accRiderB_phi (Ti : TInst6) {β : Type} (pt : β → List E2 × List E2) (lam : E2) :
    (accRiderB Ti pt lam).phi = phiAcc Ti := rfl

/-- **The rider starts at the two accumulator values** `Φ_Q(a) + lam·Φ_Q(b)`. -/
theorem accRiderB_start (Ti : TInst6) {β : Type} (pt : β → List E2 × List E2) (lam : E2) (q : β)
    (hA : (pt q).1.length = 43) (hB : (pt q).2.length = 43) :
    (accRiderB Ti pt lam).P q [] [] = PhiQE Ti.Q Ti.lay (pt q).1 + lam * PhiQE Ti.Q Ti.lay (pt q).2 := by
  show accS (phiAcc Ti) [] [] (permAcc (pt q).1) + lam * accS (phiAcc Ti) [] [] (permAcc (pt q).2) = _
  rw [accS_nil (phiAcc_polyLE Ti) (permAcc_length _), accS_nil (phiAcc_polyLE Ti) (permAcc_length _),
    phiAcc_permAcc Ti hA, phiAcc_permAcc Ti hB]

/-! ## The leaf claim -/

/-- `Y`: the element of `E2` with limbs `(0, 1)` (an element is `c0 + Y·c1`). -/
def e2Y : E2 := ⟨0, 1⟩

/-- **The weight of the leaf claim**: with `L = 2k + c` (`c` the copy, `k < 43` the rider coordinate,
`v_k = accV` of round `k`'s mode and challenge),
`X ↦ Σ_{L<86} eq(z*, L)·v_k·(eq(X, cell(c, 15 + 2σ(k))) + Y·eq(X, cell(c, 16 + 2σ(k))))`. -/
noncomputable def leafWtB (ao : AccOut) : List E2 → E2 := fun X ↦
  ∑ L ∈ range 86, eqAtF ao.zs L *
    accV ((ao.hosts.map some ++ [none, none]).getD (L / 2) none) (ao.pt.getD (L / 2) 0) *
    (eqAtF X (accCell (L % 2) (15 + 2 * accPerm.getD (L / 2) 0)) +
      e2Y * eqAtF X (accCell (L % 2) (16 + 2 * accPerm.getD (L / 2) 0)))

/-- **The value of the leaf claim**: `ℓ + Σ_{L<128} eq(z*, L)·u'_L` (`u'_L = u_k = accU` of round `k = L / 2` for
`k < 43`, `1` for the 42 padding leaves). -/
noncomputable def leafValB (ao : AccOut) : E2 :=
  ao.leafV + ∑ L ∈ range 128, eqAtF ao.zs L *
    (if L / 2 < 43 then accU ((ao.hosts.map some ++ [none, none]).getD (L / 2) none) (ao.pt.getD (L / 2) 0)
      else 1)

/-- **The leaf claim of the accumulator's product tree** as a stack claim on the 172 committed cells. -/
noncomputable def leafClaimB (ao : AccOut) : StackClaim6 := (leafWtB ao, leafValB ao)

/-- A sum over the cube of the stack, weighted by the equality weight of the cell `i`, reads the cell. -/
theorem sum_bits_eqAtF {i : ℕ} (hi : i < 2 ^ 22) (G : ℕ → E2) :
    ∑ x ∈ range (2 ^ 22), eqAtF (bitsF x 22 : List E2) i * G x = G i := by
  rw [Finset.sum_eq_single i]
  · rw [eqAtF_bitsF_lt hi hi, if_pos rfl, one_mul]
  · intro x hx hne
    rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, if_neg (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- An element of `E2` from its two limbs. -/
theorem e2_limbs (a b : K) : (⟨a, b⟩ : E2) = algebraMap K E2 a + e2Y * algebraMap K E2 b := by
  change (⟨a, b⟩ : E2) = QuadraticAlgebra.C a + (⟨0, 1⟩ : E2) * QuadraticAlgebra.C b
  ext <;> simp

/-- The weight of one coordinate (two cells: the limbs) against the stack reads the coordinate. -/
theorem sum_cellPair (q : Stack) (c : E2) {i j : ℕ} (hi : i < 2 ^ 22) (hj : j < 2 ^ 22) :
    ∑ x ∈ range (2 ^ 22), c * (eqAtF (bitsF x 22 : List E2) i + e2Y * eqAtF (bitsF x 22 : List E2) j) *
        algebraMap K E2 (q x) = c * (⟨q i, q j⟩ : E2) := by
  have h1 := sum_bits_eqAtF hi fun x ↦ algebraMap K E2 (q x)
  have h2 := sum_bits_eqAtF hj fun x ↦ algebraMap K E2 (q x)
  calc _ = c * (∑ x ∈ range (2 ^ 22), eqAtF (bitsF x 22 : List E2) i * algebraMap K E2 (q x) +
        e2Y * ∑ x ∈ range (2 ^ 22), eqAtF (bitsF x 22 : List E2) j * algebraMap K E2 (q x)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by rw [h1, h2, e2_limbs]

/-- **The leaf claim's weight against a stack**: the `v`-weighted sum of the 86 committed coordinates. -/
theorem leafWtB_sum (ao : AccOut) (q : Stack) :
    ∑ x : Fin (2 ^ 22), leafWtB ao (boolPt 22 x) * algebraMap K E2 (q x) =
      ∑ L ∈ range 86, eqAtF ao.zs L *
        accV ((ao.hosts.map some ++ [none, none]).getD (L / 2) none) (ao.pt.getD (L / 2) 0) *
        (if L % 2 = 0 then permAcc (accPtOf 0 q) else permAcc (accPtOf 1 q)).getD (L / 2) 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ leafWtB ao (boolPt 22 x) * algebraMap K E2 (q x)) (2 ^ 22)]
  unfold leafWtB
  simp only [boolPt_eq_bitsF, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL' := Finset.mem_range.mp hL
  have hk : L / 2 < 43 := by omega
  have hp := accPerm_getD_lt (L / 2)
  have hX : (if L % 2 = 0 then permAcc (accPtOf 0 q) else permAcc (accPtOf 1 q)).getD (L / 2) 0 =
      (accPtOf (L % 2) q).getD (accPerm.getD (L / 2) 0) 0 := by
    rcases Nat.mod_two_eq_zero_or_one L with h | h
    · rw [h, if_pos rfl, permAcc_getD _ hk]
    · rw [h, if_neg one_ne_zero, permAcc_getD _ hk]
  rw [hX, accPtOf_getD _ _ hp]
  exact sum_cellPair q _ (accCell_lt _ (by omega)) (accCell_lt _ (by omega))

/-- The leaf sum splits into its constant part (all 128 leaves) and its linear part (the 86 real leaves). -/
theorem leafSum_split (ms : List (Option E2)) (pt zs xA xB : List E2) :
    ∑ L ∈ range 128, eqAtF zs L * accLeaf ms pt xA xB L =
      ∑ L ∈ range 128, eqAtF zs L * (if L / 2 < 43 then accU (ms.getD (L / 2) none) (pt.getD (L / 2) 0) else 1) +
        ∑ L ∈ range 86, eqAtF zs L * accV (ms.getD (L / 2) none) (pt.getD (L / 2) 0) *
          (if L % 2 = 0 then xA else xB).getD (L / 2) 0 := by
  have h86 : ∑ L ∈ range 86, eqAtF zs L * accV (ms.getD (L / 2) none) (pt.getD (L / 2) 0) *
        (if L % 2 = 0 then xA else xB).getD (L / 2) 0 =
      ∑ L ∈ range 128, if L / 2 < 43 then eqAtF zs L * accV (ms.getD (L / 2) none) (pt.getD (L / 2) 0) *
        (if L % 2 = 0 then xA else xB).getD (L / 2) 0 else 0 :=
    (Finset.sum_congr rfl fun L hL ↦ (if_pos (by have := Finset.mem_range.mp hL; omega)).symm).trans
      (Finset.sum_subset (Finset.range_mono (by norm_num : 86 ≤ 128)) fun L _ hL ↦
        if_neg (by have : ¬ L < 86 := fun h ↦ hL (Finset.mem_range.mpr h); omega))
  rw [h86, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  unfold accLeaf accFac
  by_cases h : L / 2 < 43
  · rw [if_pos h, if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

/-- **The leaf value is the tree's leaf sum iff the leaf claim holds on the stack** (the committed points are read
from the stack by `accPtOf`). -/
theorem leafClaimB_holds (Ti : TInst6) {β : Type} (stk : β → Stack) (ao : AccOut) (q : β) :
    ao.leafV = ∑ L ∈ range 128, eqAtF ao.zs L *
        (accRiderB Ti (fun q ↦ (accPtOf 0 (stk q), accPtOf 1 (stk q))) ao.lam).leaf q
          (ao.hosts.map some ++ [none, none]) ao.pt L ↔
      (leafClaimB ao).Holds 22 (stk q) := by
  show ao.leafV = ∑ L ∈ range 128, eqAtF ao.zs L * accLeaf (ao.hosts.map some ++ [none, none]) ao.pt
    (permAcc (accPtOf 0 (stk q))) (permAcc (accPtOf 1 (stk q))) L ↔ _
  unfold StackClaim6.Holds leafClaimB
  dsimp only
  rw [leafWtB_sum, leafSum_split]
  exact char2_move _ _ _

/-- The leaf claim's weight is multiaffine. -/
theorem isMA_leafClaimB (ao : AccOut) (ν : ℕ) : IsMA ν (leafClaimB ao).1 := by
  unfold leafClaimB leafWtB
  dsimp only
  refine isMA_finsetSum (range 86) _ fun L _ ↦ ?_
  exact IsMA.smul _ (IsMA.add (isMA_eqAtF ν _) (IsMA.smul e2Y (isMA_eqAtF ν _)))

theorem leafClaimB_multiaffine (ao : AccOut) : (leafClaimB ao).Multiaffine 22 :=
  (isMA_leafClaimB ao 22).multiaffine

end Lvm6.PhB
