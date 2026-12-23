-- `noslot`, verifier side in the word field: the sponge's slot claim (`SlotClaimF`), its bundle's weights
-- (`slotWFn`) and the claim the Frobenius switch leaves (`frobClaimSF`), proved equal to the halved bundle's claim.
import Lvm6VTwBFrob
import SixCheckpointBundle

/-!
# The slot bundle in the word field

* `SlotClaimF` (instance point, segment point, the 1,600 weights as an array, value) and its decoding.
* `omF`, `slotUpsF` (`υ_k(o)` through `upsF`), `slotWFn` (`x ↦ Σ_k cf_k·C_k(x)` for the slot bundle).
* **`frobClaimSF_dec`**: the claim the switch leaves is the slot bundle pushed onto the committed stack, merged with
  the planes' bundle by `μ` and halved six times. This is the reference the terminal kernel
  (`Subfield32TwinVTwBFast.slotDot8`) is proved against.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.FrobK
open Finset

/-- A slot claim (`Lvm6.SlotClaim`) in the word field. -/
structure SlotClaimF where
  a : List FE2
  rs : List FE2
  w : Array FE2
  v : FE2

/-- Its value in `E2`. -/
def SlotClaimF.dec (c : SlotClaimF) : SlotClaim :=
  ⟨c.a.map FE2.toE2, c.rs.map FE2.toE2, c.w.toList.map FE2.toE2, FE2.toE2 c.v⟩

/-- `padA` in the word field. -/
def padAF (a : List FE2) : List FE2 := (a ++ List.replicate 13 0).take 13

theorem padAF_dec (a : List FE2) : (padAF a).map FE2.toE2 = padA (a.map FE2.toE2) := by
  simp only [padAF, padA, List.map_take, List.map_append, List.map_replicate, toE2_zero']

/-- Physical segments four and five also carry indices six and seven. -/
def segmentWeightF (p : List FE2) (m : ℕ) : FE2 :=
  if m < 4 then eqAtF p m else if m < 6 then eqAtF p m + eqAtF p (m + 2) else 0

theorem segmentWeightF_dec (p : List FE2) (m : ℕ) :
    FE2.toE2 (segmentWeightF p m) = KBB.Six.segmentWeight (p.map FE2.toE2) m := by
  unfold segmentWeightF KBB.Six.segmentWeight
  split_ifs <;> simp only [toE2_add', toE2_eqAtF, toE2_zero']

/-- The sub-slot bit weight. -/
def omF (c : SlotClaimF) (o z : ℕ) : FE2 :=
  if o < 150 ∧ z < 64 then segmentWeightF c.rs (o / 25) * c.w.getD (64 * (o % 25) + z) 0 else 0

theorem toE2_omF (c : SlotClaimF) (o z : ℕ) : FE2.toE2 (omF c o z) = c.dec.om o z := by
  unfold omF SlotClaim.om SlotClaimF.dec
  split_ifs
  · rw [toE2_mul', segmentWeightF_dec, toE2_arr_getD]
  · exact toE2_zero'

/-- `υ_k(o)` in the word field. -/
def slotUpsF (c : SlotClaimF) (o k : ℕ) : FE2 := (upsF ((List.range 64).map (omF c o))).getD k 0

theorem toE2_slotUpsF (c : SlotClaimF) (o : ℕ) {k : ℕ} (hk : k < 64) :
    FE2.toE2 (slotUpsF c o k) = slotUps c.dec o k := by
  rw [slotUpsF, toE2_upsF_getD _ k hk, slotUps]
  unfold ups upsT
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz', Option.map_some,
    Option.getD_some, toE2_omF]

/-- The slot bundle's weight under coefficients `cf`: `x ↦ Σ_k cf_k·Σ_o υ_k(o)·eq(φ^k(a) ‖ bits(o), x)`. -/
def slotWFn (c : SlotClaimF) (cf : List FE2) (x : List FE2) : FE2 :=
  ∑ k ∈ range 64, cf.getD k 0 *
    ∑ o ∈ range 150, slotUpsF c o k * eqPtF ((padAF c.a).map (frobFE2 k) ++ bitsF o 9) x

theorem toE2_slotWFn (c : SlotClaimF) (cf : List FE2) (x : List E2) :
    FE2.toE2 (slotWFn c cf (x.map FE2.ofE2)) = ∑ k ∈ range 64, FE2.toE2 (cf.getD k 0) * slotFac c.dec k x := by
  unfold slotWFn slotFac
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [map_mul, map_sum]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun o _ ↦ ?_)
  rw [map_mul, coe_tE, toE2_slotUpsF c o hk', toE2_eqPtF, List.map_append, List.map_map, map_toE2_ofE2,
    decBits]
  have hm : (padAF c.a).map (FE2.toE2 ∘ frobFE2 k) = (padA c.dec.a).map (frobE2 k) := by
    rw [show (FE2.toE2 ∘ frobFE2 k) = frobE2 k ∘ FE2.toE2 from funext fun v ↦ toE2_frobFE2 k v,
      ← List.map_map, padAF_dec]
    rfl
  rw [hm]

/-- The planes' coefficients `cf_k·μ^(2^k)·ϑ_k`. -/
def planeCoefsF (omW : List FE2) (μ : FE2) (cf : List FE2) : List FE2 :=
  List.zipWith (· * ·) (List.zipWith (· * ·) cf (frobPowsF 64 μ)) (upsF omW)

/-- **The claim the Frobenius switch leaves** (`noslot`), from the sponge's slot claim (on the logical stack), the
planes' bit claim `(ptW, omW, vW)`, the merge challenge `μ` and the six `(R_i, λ_i)`: the slot bundle's weight under
`cf_k`, pushed, plus the planes' ring weight under `cf_k·μ^(2^k)·ϑ_k`. -/
def frobClaimSF (sp : SlotClaimF) (w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) : FClaim :=
  let cf := cfListF (rl.map Prod.snd)
  ⟨fun x => pushRF (slotWFn sp cf) x + ringWFn w.pt (planeCoefsF w.om μ cf) x,
    valFoldF 64 rl (sp.v + μ * w.v)⟩

set_option maxRecDepth 8000 in
/-- **`frobClaimSF` is the claim of the halved bundle**: the slot bundle pushed onto the committed stack, merged with
the planes' bundle by `μ`, halved by the six `(R_i, λ_i)`. -/
theorem frobClaimSF_dec (sp : SlotClaimF) (w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) (hrl : rl.length = 6) :
    (frobClaimSF sp w μ rl).dec =
      ((FrobB.merge (FE2.toE2 μ) (slotB sp.dec).push
          (sliceB (w.pt.map FE2.toE2) (fun z ↦ FE2.toE2 (w.om.getD z 0)) (FE2.toE2 w.v))).halves
        (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2))).claim := by
  have hls : ((rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).map Prod.snd) = (rl.map Prod.snd).map FE2.toE2 := by
    simp only [List.map_map, Function.comp_def]
  have hl6 : (rl.map Prod.snd).length = 6 := by rw [List.length_map, hrl]
  have hcf : (cfListF (rl.map Prod.snd)).length = 64 := by rw [cfListF_length, hl6]; rfl
  have hups : ∀ ws : List FE2, (upsF ws).length = 64 := fun ws => upsGoF_length tau64L 64 ws
  have hpw : (frobPowsF 64 μ).length = 64 := frobPowsF_length 64 μ
  have hn : (FrobB.merge (FE2.toE2 μ) (slotB sp.dec).push
      (sliceB (w.pt.map FE2.toE2) (fun z ↦ FE2.toE2 (w.om.getD z 0)) (FE2.toE2 w.v))).n =
      2 ^ (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).length := by
    rw [List.length_map, hrl]
    rfl
  rw [FrobB.halves_claim _ _ hn, hls]
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec, frobClaimSF, FrobB.merge, FrobB.push, slotB, sliceB]
    have hS : (fun y : List E2 => FE2.toE2 (slotWFn sp (cfListF (rl.map Prod.snd)) (y.map FE2.ofE2))) =
        fun y => ∑ k ∈ range 64, cfL ((rl.map Prod.snd).map FE2.toE2) k * slotFac sp.dec k y := by
      funext y
      rw [toE2_slotWFn]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [toE2_cfListF_getD _ k (by rw [hl6]; exact Finset.mem_range.1 hk)]
    rw [toE2_add', pushRF_dec, hS, pushR_sum, toE2_ringWFn, planeCoefsF, List.length_zipWith,
      List.length_zipWith, hcf, hpw, hups, Nat.min_self, Nat.min_self, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [getD_zipWith_mul _ _ k (by rw [List.length_zipWith, hcf, hpw]; exact hk') (by rw [hups]; exact hk'),
      getD_zipWith_mul _ _ k (by rw [hcf]; exact hk') (by rw [hpw]; exact hk'), toE2_mul', toE2_mul',
      toE2_cfListF_getD _ k (by rw [hl6]; exact hk'), toE2_upsF_getD _ k hk', toE2_frobPowsF_getD _ _ k hk']
    ring
  · simp only [FClaim.dec, frobClaimSF, FrobB.merge, FrobB.push, slotB, sliceB]
    rw [toE2_valFoldF, toE2_add', toE2_mul']
    rfl

end Lvm6.V
