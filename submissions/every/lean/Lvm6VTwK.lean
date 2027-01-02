-- New for lvm6 (Strike 2B): fast twin of the zero-midstate tree input end (`treeEnd6`, 4 rounds, slots `0..7`)
-- in the word field, plus `KClaimF` / `EndOutF` shared with `Lvm6KMultiTw`.
import Lvm6VTw
import Lvm6KProg

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm6.K
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## The tree end sum in exchanged order -/

section Gen

variable {F : Type} [Field F]

/-- The byte-shift pull-back on a weight function (`shW`). -/
def shG (w : ℕ → F) (o z : ℕ) : F := if z < 56 then w (64 * o + z + 8) else w (64 * (o + 1) + z - 56)

/-- **The zero-midstate tree end's sum, slot by slot** (`slots 0..7`):
`Σ_{o<8} e(o)·(A + B·[o < 4])·Σ_z shG(w, o, z)·s_z`. -/
def treeFast (A B : F) (e w s : ℕ → F) : F :=
  ∑ o ∈ range 8, e o * ((A + if o < 4 then B else 0) * ∑ z ∈ range 64, shG w o z * s z)

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_treeFast (A B : F) (e w s : ℕ → F) :
    φ (treeFast A B e w s) = treeFast (φ A) (φ B) (φ ∘ e) (φ ∘ w) (φ ∘ s) := by
  simp only [treeFast, shG, map_sum, map_mul, map_add, apply_ite (⇑φ), map_zero, Function.comp]

end Gen

theorem sum_range_trunc {F : Type} [AddCommMonoid F] (f : ℕ → F) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → f i = 0) : ∑ i ∈ range n, f i = ∑ i ∈ range m, f i :=
  (sum_subset (range_mono hmn) fun i hi hni =>
    h i (by simpa using hni) (by simpa using hi)).symm

/-- **K1's zero-midstate tree-end sum is `treeFast`.** -/
theorem treeSum_eq (rtop ϱtop : E2) (w ϱs s : List E2) :
    ∑ z ∈ range 64, treeWt rtop ϱtop w ϱs z * s.getD z 0 =
      treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
        (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold treeWt treeFast
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o ho => ?_
  have ho : o < 8 := mem_range.1 ho
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [pwP, pwL, shW, shG, if_pos ho]
  split_ifs <;> ring

/-! ## Claims and end outputs in the word field -/

/-- A Keccak claim in the word field (weights in an array). -/
structure KClaimF where
  value : FE2
  mu : List FE2
  point : List FE2
  weights : Array FE2

/-- Its value in `E2`. -/
def KClaimF.dec (c : KClaimF) : KClaim E2 :=
  ⟨FE2.toE2 c.value, c.mu.map FE2.toE2, c.point.map FE2.toE2, c.weights.toList.map FE2.toE2⟩

/-- An end's output in the word field. -/
structure EndOutF where
  ϱ : List FE2
  pt : List FE2
  s : List FE2

/-- Its value in `E2`. -/
def EndOutF.dec (o : EndOutF) : EndOut := ⟨o.ϱ.map FE2.toE2, o.pt.map FE2.toE2, o.s.map FE2.toE2⟩

theorem arr_getD (w : Array FE2) (j : ℕ) : w.getD j 0 = w.toList.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem toE2_arr_getD (w : Array FE2) (j : ℕ) : FE2.toE2 (w.getD j 0) = (w.toList.map FE2.toE2).getD j 0 := by
  rw [arr_getD, toE2_getD]

theorem toE2_optGetD (o : Option FE2) : FE2.toE2 (o.getD 0) = (o.map FE2.toE2).getD 0 := by
  cases o
  · exact toE2_zero'
  · rfl

/-- `C^t` on the array of weights. -/
def cWF (w : Array FE2) (bits : List ℕ) : FE2 := (bits.map fun j => w.getD j 0).sum

theorem toE2_cWF (w : Array FE2) (bits : List ℕ) : FE2.toE2 (cWF w bits) = cW (w.toList.map FE2.toE2) bits := by
  unfold cWF cW
  rw [← coe_tE, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact toE2_arr_getD w j

/-! ## The zero-midstate `16:1` RMFE tree end (8 rounds) -/

/-- `treeV'` in the word field (zero-midstate `16:1` RMFE). -/
def treeV'F (κ : ℕ) (c : KClaimF) : FE2 :=
  c.value + sumF c.mu *
    ((1 + c.point.getD (κ - 5) 0) * cWF c.weights cPbits +
      c.point.getD (κ - 5) 0 * cWF c.weights cLbits)

theorem toE2_treeV'F (κ : ℕ) (c : KClaimF) : FE2.toE2 (treeV'F κ c) = treeV' κ c.dec := by
  simp only [treeV'F, treeV', KClaimF.dec, toE2_add', toE2_mul', toE2_one', toE2_getD, toE2_cWF, toE2_sumF]

/-- The tree end's final sum in the word field (`ϱ` = the 8 round challenges: 4 low row bits + top bit + 3 slot bits). -/
def treeSumF (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let rtop := c.point.getD (κ - 5) 0
  let ϱtop := ϱ.getD 4 0
  let sA := s.toArray
  treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
    (eqAtF (ϱ.drop 5)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_treeSumF (κ : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (treeSumF κ c ϱ s) = ∑ z ∈ range 64, treeWt (c.dec.point.getD (κ - 5) 0)
      ((ϱ.map FE2.toE2).getD 4 0) c.dec.weights ((ϱ.map FE2.toE2).drop 5) z * (s.map FE2.toE2).getD z 0 := by
  rw [treeSum_eq]
  simp only [treeSumF]
  rw [← coe_tE, map_treeFast]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [toE2_add', toE2_mul', toE2_one', toE2_getD, toE2_optGetD, KClaimF.dec]

/-- **Fast `treeEnd6 κ` (zero-midstate `16:1` RMFE, 8 rounds + `[0]` top bit).** -/
def fTreeEnd6 (κ : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 (treeV'F κ c) 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (κ - 5) ++ lv.1.drop 4 ++ [0], s⟩)

theorem tw_treeEnd6 (κ : ℕ) (c : KClaimF) : TwinF EndOutF.dec (treeEnd6 κ c.dec) (fTreeEnd6 κ c) := by
  rw [treeEnd6, ← toE2_treeV'F]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 _) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h : multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z ∈ range 64, treeWt (c.dec.point.getD (κ - 5) 0)
        ((scD lv).1.getD 4 0) c.dec.weights ((scD lv).1.drop 5) z * (s.map FE2.toE2).getD z 0 =
        FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s) := by
      rw [toE2_mul', toE2_treeSumF, toE2_multilinearEvalF, List.map_take]
      all_goals rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop, List.map_cons,
      List.map_nil, toE2_zero']

end Lvm6.V
