import LvmQKeccakSpec
import LvmQSumcheck
import LvmQKeccakConst
import LvmQEqKeccakRead

-- LvmQEqKeccakAlg3.lean
section
section
/-!
# QA1: `F`'s materialised Keccak weights = the circuit's structured forms (`Lvm.FE` algebra)
Pure algebra on `Lvm.FE` (no reader, no builder). `F` = `LvmDecideKeccak` (leanVM's verifier on the
fast field types); the structured forms are `LvmQKeccakSpec`'s.
* `lt_getD`: `keccakLinearTranspose` in closed form, `θᵀ` of the weights moved back through `ρπ`
  (adapted from WP-2's `LvmKeccakLinear`, which proves it over `LeanVM.Parameters.E` for the
  ported verifier; here for `F`'s copy over `Lvm.FE`).
* **`lane_dot`**: `Σ_z u(z)·Lᵀ(prodW A B)(64ℓ + z) = laneForm B (rotSum u A) ℓ`; **`weighted_kForm`**:
  `F`'s final-check weight on `Lᵀ(prodW A B)` is `kForm`.
* `eqAt_prod` (product formula of `eqKernel`), `eqAt_split`, **`shift_LH`**: the rotated `eq` sum
  through the guest's two 8-entry tables.
* **`iota_flips`**: `F`'s iota sum on `Lᵀ(prodW A B)` for every round constant is
  `Σ_{i<7} rcBit·flipForm` (round constants use bits `2^i − 1` only).
* First claim (`w1 = lanes ⊗ x^z`): **`weighted_first`** (`(Σ f·lanes)·indexMle b`), **`iota_first`**.
* `keccakOpen`'s fold: `slotWeights_getD`, `foldAll_eq` (adapted from WP-2's
  `LvmKeccakSlotWeights`), **`open_committed`**, **`open_input`**.
-/
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Finset
/-! ## Sums and lists (adapted from rf-lvm-QA1 LvmKeccakLinear.lean, WP-2) -/
theorem listSum_range (f:ℕ→FE) (n:ℕ) :
    ((List.range n).map f).sum = ∑ y∈range n,f y:=by
  induction n with
  | zero => simp only [List.range_zero,List.map_nil,List.sum_nil,range_zero,sum_empty]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
theorem sumE_range (f:ℕ→FE) (n:ℕ):sumE ((List.range n).map f) = ∑ y∈range n,f y:=by
  rw [sumE_eq_sum,listSum_range]
theorem sum_range_mul' (a b:ℕ) (F:ℕ→FE) :
    ∑ p∈range (a * b),F p = ∑ i∈range a,∑ k∈range b,F (b * i + k):=by
  induction a with
  | zero => simp only [zero_mul,range_zero,sum_empty]
  | succ a ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.mul_comm a b]
theorem array_getD_toArray' (l:List FE) (i:ℕ):l.toArray.getD i 0=l.getD i 0:=by
  simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getD_eq_getElem?_getD]
theorem setIfInBounds_getD' (a:Array FE) (i p:ℕ) (x:FE) :
    (a.setIfInBounds i x).getD p 0=if i=p∧i < a.size then x else a.getD p 0:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all only [Option.getD_some,and_self,not_true_eq_false,not_lt,
      Option.getD_none,true_and,getElem?_neg,false_and,not_false_eq_true]
  omega
theorem flatMap_getD' (F:ℕ→ℕ→FE) (m:ℕ) :
    ∀ (n x z:ℕ),x < n→z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).getD (m * x + z) 0=F x z
  | 0,_,_,hx,_ => absurd hx (Nat.not_lt_zero _)
  | n + 1,x,z,hx,hz => by
    have hlen:((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length=n * m:=by
      simp only [List.length_flatMap,List.length_map,List.length_range,List.map_const',
          List.sum_replicate,smul_eq_mul]
    rw [List.range_succ,List.flatMap_append]
    by_cases hxn:x < n
    · rw [List.getD_append _ _ _ _ (by
        rw [hlen]
        refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) ?_
        rw [← Nat.mul_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_right m hxn)]
      exact flatMap_getD' F m n x z hxn hz
    · have:x=n:=Nat.le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.not_lt.mp hxn)
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen,Nat.mul_comm]; exact Nat.le_add_right _ _),
        hlen]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.mul_comm,
          add_tsub_cancel_left,List.getD_eq_getElem?_getD,List.length_map,List.length_range,hz,
          getElem?_pos,List.getElem_map,List.getElem_range,Option.getD_some]
theorem flatMap_length' (F:ℕ→ℕ→FE) (m n:ℕ) :
    ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length=n * m:=by
  simp only [List.length_flatMap,List.length_map,List.length_range,List.map_const',
      List.sum_replicate,smul_eq_mul]
/-! ## `keccakLinearTranspose` in closed form (adapted from WP-2's `LvmKeccakLinear`) -/
def colLE (v:ℕ→FE) (x z:ℕ):FE := ∑ y∈range 5,v (64 * (x + 5 * y) + z)
def thetaTE (g:ℕ→FE) (p:ℕ):FE :=
  g p + colLE g ((p / 64 % 5 + 1) % 5) (p % 64) + colLE g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64)
def rhoPiDstE (p:ℕ):ℕ:=64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64
def gOfE (w:List FE) (p:ℕ):FE:=w.getD (rhoPiDstE p) 0
theorem inner_loopE (W:ℕ→FE) (lane:ℕ) (g:Array FE) :
    ∀ Z,((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p,((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane≤p∧p < 64 * lane + Z∧p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl,fun p ↦ by simp only [List.range_zero,List.foldl_nil,Array.getD_eq_getD_getElem?,
      add_zero,right_eq_ite_iff,and_imp]; omega⟩
  | Z + 1 => by
    obtain ⟨hs,hg⟩:=inner_loopE W lane g Z
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨by simp only [Array.size_setIfInBounds,hs],fun p ↦ ?_⟩
    rw [setIfInBounds_getD',hg p,hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; (clear hg hs; omega))
theorem outer_loopE (w:List FE) :
    ∀ L,L≤25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size=1600 ∧
      ∀ p,((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0=if p < 64 * L then gOfE w p else 0
  | 0,_ => ⟨by simp only [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,
      List.getElem?_toArray,keccakBits,List.range_zero,List.foldl_nil,
      Array.size_replicate],fun p ↦ by
      simp only [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
          keccakBits,List.range_zero,List.foldl_nil,Array.getElem?_replicate,mul_zero,
          not_lt_zero,↓reduceIte]
      split_ifs <;> rfl⟩
  | L + 1,hL => by
    obtain ⟨hs,hg⟩:=outer_loopE w L (by omega)
    rw [List.range_succ (n:=L),List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨hs',hg'⟩:=inner_loopE
      (fun z ↦ w.toArray.getD (64 * keccakPi L + (z + keccakRho.getD L 0) % 64) 0) L
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    refine ⟨hs'.trans hs,fun p ↦ ?_⟩
    rw [hg' p,hg p,hs]
    by_cases h1:64 * L≤p∧p < 64 * L + 64∧p < 1600
    · rw [ite_eq_left h1,ite_eq_left (by (clear * - h1; omega)),array_getD_toArray',gOfE,rhoPiDstE]
      have e1:p / 64=L:=by (clear * - h1; omega)
      have e2:p % 64=p - 64 * L:=by (clear * - h1 e1; omega)
      rw [e1,e2]
    · rw [ite_eq_right h1]
      by_cases h2:p < 64 * L
      · rw [ite_eq_left h2,ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2,ite_eq_right (by (clear * - hL h1 h2; omega))]
theorem columns_getDE (A:Array FE) {x z:ℕ} (hx:x < 5) (hz:z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0=colLE (fun p ↦ A.getD p 0) x z:=by
  rw [array_getD_toArray',flatMap_getD' (fun x z ↦
    sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumE_range]
  rfl
theorem transposeList_getDE (A:Array FE) (g:ℕ→FE) (hA : ∀ p < 1600,A.getD p 0=g p)
    {p:ℕ} (hp:p < 1600) :
    ((List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
      A.getD (64 * lane + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 1) % 5) + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumE ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0).getD p 0=thetaTE g p:=by
  have hp':p=64 * (p / 64) + p % 64:=by (clear * -; omega)
  conv_lhs => rw [hp']
  rw [flatMap_getD' _ 64 25 (p / 64) (p % 64) (by (clear * - hp; omega)) (Nat.mod_lt _ (by decide))]
  rw [columns_getDE _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)),
    columns_getDE _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)),← hp',hA p hp]
  have hcol : ∀ x z,x < 5→z < 64→colLE (fun p ↦ A.getD p 0) x z=colLE g x z:=by
    intro x z hx hz
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_range] at hy
    exact hA _ (by (clear * - hx hz hy; omega))
  rw [hcol _ _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide)),hcol _ _ (by (clear * -; omega)) (Nat.mod_lt _ (by decide))]
  rfl
theorem lt_getD (w:List FE) {p:ℕ} (hp:p < 1600) :
    (keccakLinearTranspose w).getD p 0=thetaTE (gOfE w) p:=by
  obtain ⟨-,hg⟩:=outer_loopE w 25 le_rfl
  exact transposeList_getDE _ (gOfE w) (fun q hq ↦ by rw [hg,ite_eq_left (by omega)]) hp
theorem lt_length (w:List FE):(keccakLinearTranspose w).length=1600:=by
  unfold keccakLinearTranspose
  simp only []
  rw [flatMap_length']
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Finset
theorem keccakPi_lt {i:ℕ} (hi:i < 25):keccakPi i < 25:=by
  unfold keccakPi; omega
theorem prodW_getD (A:ℕ→FE) (B:List FE) {j:ℕ} (hj:j < 1600) :
    (prodW A B).getD j 0=A (j % 64) * B.getD (j / 64) 0:=by
  simp only [prodW,List.getD_eq_getElem?_getD,keccakBits,List.length_map,List.length_range,hj,
      getElem?_pos,List.getElem_map,List.getElem_range,Option.getD_some]
theorem gOf_prodW (A:ℕ→FE) (B:List FE) {p:ℕ} (hp:p < 1600) :
    gOfE (prodW A B) p=A ((p % 64 + rho (p / 64)) % 64) * B.getD (keccakPi (p / 64)) 0:=by
  have hpi:=keccakPi_lt (i:=p / 64) (by omega)
  rw [gOfE,prodW_getD A B (by unfold rhoPiDstE; (clear * - hpi; omega)),rhoPiDstE]
  have e1:(64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) % 64 =
      (p % 64 + keccakRho.getD (p / 64) 0) % 64:=by (clear * -; omega)
  have e2:(64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) / 64 =
      keccakPi (p / 64):=by (clear * - e1; omega)
  rw [e1,e2]
  rfl
theorem col_dot (A u:ℕ→FE) (B:List FE) {x:ℕ} (hx:x < 5) (c:ℕ) :
    ∑ z∈range 64,u z * colLE (gOfE (prodW A B)) x ((z + c) % 64) =
      ∑ y∈range 5,B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z∈range 64,u z * A (((z + c) % 64 + rho (x + 5 * y)) % 64):=by
  simp only [colLE,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_range] at hy hz
  rw [gOf_prodW A B (by (clear * - hx hy; omega))]
  have e1:(64 * (x + 5 * y) + (z + c) % 64) % 64=(z + c) % 64:=by (clear * -; omega)
  have e2:(64 * (x + 5 * y) + (z + c) % 64) / 64=x + 5 * y:=by (clear * - e1; omega)
  rw [e1,e2]
  ring
theorem lane_dot (A u:ℕ→FE) (B:List FE) {l:ℕ} (hl:l < 25) :
    sumE ((List.range 64).map fun z => u z * (keccakLinearTranspose (prodW A B)).getD (64 * l + z) 0) =
      laneForm B (rotSum u A) l:=by
  rw [sumE_range]
  have hz : ∀ z∈range 64,u z * (keccakLinearTranspose (prodW A B)).getD (64 * l + z) 0 =
      u z * gOfE (prodW A B) (64 * l + z) +
        u z * colLE (gOfE (prodW A B)) ((l % 5 + 1) % 5) ((z + 0) % 64) +
        u z * colLE (gOfE (prodW A B)) ((l % 5 + 4) % 5) ((z + 1) % 64):=by
    intro z hz
    simp only [Finset.mem_range] at hz
    rw [lt_getD _ (by omega),thetaTE]
    have e1:(64 * l + z) / 64 % 5=l % 5:=by (clear * - hz; omega)
    have e2:(64 * l + z) % 64=z:=by (clear * - hz e1; omega)
    have e3:(z + 0) % 64=z:=by (clear * - e1 e2; omega)
    rw [e1,e2,e3,mul_add,mul_add]
  rw [Finset.sum_congr rfl hz,Finset.sum_add_distrib,Finset.sum_add_distrib,
    col_dot A u B (by (clear * -; omega)),col_dot A u B (by (clear * -; omega))]
  have h1 : ∑ z∈range 64,u z * gOfE (prodW A B) (64 * l + z) =
      B.getD (keccakPi l) 0 * rotSum u A (rho l):=by
    rw [rotSum,sumE_range,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hz
    rw [gOf_prodW A B (by omega)]
    have e1:(64 * l + z) % 64=z:=by (clear * - hz; omega)
    have e2:(64 * l + z) / 64=l:=by (clear * - e1; omega)
    rw [e1,e2]
    ring
  have h2 : ∀ x,∑ y∈range 5,B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z∈range 64,u z * A (((z + 0) % 64 + rho (x + 5 * y)) % 64) =
      sumE ((List.range 5).map fun y => B.getD (keccakPi (x + 5 * y)) 0 * rotSum u A (rho (x + 5 * y))):=by
    intro x
    rw [sumE_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSum,sumE_range]
    simp only [Nat.add_zero,Nat.mod_add_mod]
  have h3 : ∀ x,∑ y∈range 5,B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z∈range 64,u z * A (((z + 1) % 64 + rho (x + 5 * y)) % 64) =
      sumE ((List.range 5).map fun y =>
        B.getD (keccakPi (x + 5 * y)) 0 * rotSum u A ((rho (x + 5 * y) + 1) % 64)):=by
    intro x
    rw [sumE_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSum,sumE_range]
    rw [Finset.sum_congr rfl (fun z _ => by
      rw [show ((z + 1) % 64 + rho (x + 5 * y)) % 64=(z + (rho (x + 5 * y) + 1) % 64) % 64 by (clear * -; omega)])]
  rw [h1,h2,h3]
  rfl
theorem regroup25 (f:List FE) (G:ℕ→FE) :
    ∑ l∈range 25,f.getD l 0 * G (l % 5) = ∑ x∈range 5,(∑ y∈range 5,f.getD (x + 5 * y) 0) * G x:=by
  rw [show (25:ℕ)=5 * 5 from rfl,sum_range_mul',Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Finset.mem_range] at hx
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (5 * y + x) % 5=x by omega,Nat.add_comm (5 * y) x]
def colForm (B:List FE) (R:ℕ→FE) (x:ℕ):FE :=
  sumE ((List.range 5).map fun y => B.getD (keccakPi ((x + 1) % 5 + 5 * y)) 0 *
      R (rho ((x + 1) % 5 + 5 * y))) +
    sumE ((List.range 5).map fun y => B.getD (keccakPi ((x + 4) % 5 + 5 * y)) 0 *
      R ((rho ((x + 4) % 5 + 5 * y) + 1) % 64))
theorem laneForm_split (B:List FE) (R:ℕ→FE) (l:ℕ) :
    laneForm B R l=B.getD (keccakPi l) 0 * R (rho l) + colForm B R (l % 5):=by
  simp only [laneForm,colForm,add_assoc]
theorem weighted_kForm (A:ℕ→FE) (B f e:List FE) :
    weightedF f e (keccakLinearTranspose (prodW A B))=kForm B (rotSum (fun z => e.getD z 0) A) f:=by
  unfold weightedF
  rw [sumE_range,Finset.sum_congr rfl (fun l hl => by
    rw [lane_dot A (fun z => e.getD z 0) B (Finset.mem_range.mp hl),laneForm_split,mul_add]),
    Finset.sum_add_distrib,regroup25]
  simp only [kForm,sumE_range,colForm]
theorem eqKernel_snoc (p:List FE) (r:FE) :
    eqKernel (p ++ [r])=(eqKernel p).map (· * (1 + r)) ++ (eqKernel p).map (· * r):=by
  simp only [eqKernel,List.foldl_append,List.foldl_cons,List.foldl_nil]
theorem eqKernel_length : ∀ (p:List FE),(eqKernel p).length=2 ^ p.length:=by
  intro p
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    rw [eqKernel_snoc,List.length_append,List.length_map,List.length_map,ih,List.length_append,
      List.length_singleton,pow_succ]; ring
theorem getD_map_mul (l:List FE) (c:FE) (z:ℕ):(l.map (· * c)).getD z 0=l.getD z 0 * c:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[z]? <;> simp only [Option.map_none,Option.getD_none,zero_mul,Option.map_some,
      Option.getD_some]
def eqProd (p:List FE) (z:ℕ):FE :=
  ∏ t∈range p.length,(if z.testBit t then p.getD t 0 else 1 + p.getD t 0)
theorem eqAt_prod : ∀ (p:List FE) {z:ℕ},z < 2 ^ p.length→eqAt p z=eqProd p z:=by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro z hz; simp only [List.length_nil,pow_zero,
      Order.lt_one_iff] at hz; subst hz; simp only [eqAt,eqKernel,List.foldl_nil,
      List.getD_eq_getElem?_getD,List.length_cons,List.length_nil,zero_add,Order.lt_one_iff,
      getElem?_pos,List.getElem_cons_zero,Option.getD_some,eqProd,range_zero,Nat.zero_testBit,
      Bool.false_eq_true,↓reduceIte,not_lt_zero,not_false_eq_true,getElem?_neg,
      Option.getD_none,add_zero,prod_const_one]
  | append_singleton p r ih =>
    intro z hz
    have hl:=eqKernel_length p
    rw [List.length_append,List.length_singleton,pow_succ] at hz
    have hget : ∀ t < p.length,(p ++ [r]).getD t 0=p.getD t 0:=by
      intro t ht; simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left ht]
    have hlast:(p ++ [r]).getD p.length 0=r:=by simp only [List.getD_eq_getElem?_getD,
        List.length_append,List.length_cons,List.length_nil,zero_add,lt_add_iff_pos_right,
        Order.lt_one_iff,getElem?_pos,Std.le_refl,List.getElem_append_right,tsub_self,
        List.getElem_cons_zero,Option.getD_some]
    unfold eqProd
    rw [List.length_append,List.length_singleton,Finset.prod_range_succ,hlast]
    rw [Finset.prod_congr rfl (fun t ht => by rw [hget t (Finset.mem_range.mp ht)])]
    unfold eqAt
    rw [eqKernel_snoc]
    by_cases hz':z < 2 ^ p.length
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_map,hl,hz']),getD_map_mul]
      have:=ih hz'
      unfold eqAt eqProd at this
      rw [this,Nat.testBit_lt_two_pow hz']
      simp only [List.getD_eq_getElem?_getD,Bool.false_eq_true,↓reduceIte]
    · obtain ⟨z',rfl⟩ : ∃ z',z=2 ^ p.length + z':=⟨z - 2 ^ p.length,by (clear * - hl hz'; omega)⟩
      have hz'':z' < 2 ^ p.length:=by (clear * - hz; omega)
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map,hl,
          le_add_iff_nonneg_right,zero_le]),List.length_map,hl,
        show 2 ^ p.length + z' - 2 ^ p.length=z' by (clear * -; omega),getD_map_mul]
      have:=ih hz''
      unfold eqAt eqProd at this
      rw [this,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hz'']
      simp only [Bool.not_false,ite_true]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)]
theorem eqAt_split {a:List FE} (ha:a.length=6) {z:ℕ} (hz:z < 64) :
    eqAt a z=eqAt (a.take 3) (z % 8) * eqAt (a.drop 3) (z / 8):=by
  rw [eqAt_prod a (by rw [ha]; omega),eqAt_prod _ (by simp only [List.length_take,ha,
      Nat.reduceLeDiff,inf_of_le_left,Nat.reducePow]; (clear * -; omega)),
    eqAt_prod _ (by simp only [List.length_drop,ha,Nat.reduceSub,
        Nat.reducePow]; (clear * - hz; omega))]
  unfold eqProd
  rw [ha,show (6:ℕ)=3 + 3 from rfl,Finset.prod_range_add]
  simp only [List.length_take,List.length_drop,ha,show min 3 6=3 from rfl,
    show 6 - 3=3 from rfl]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht':=Finset.mem_range.mp ht
    have hb:(z % 8).testBit t=z.testBit t:=by
      rw [show (8:ℕ)=2 ^ 3 from rfl,Nat.testBit_mod_two_pow]; simp only [ht',decide_true,
          Bool.true_and]
    have hg:(a.take 3).getD t 0=a.getD t 0:=by
      simp only [List.getD_eq_getElem?_getD,ht',List.getElem?_take_of_lt]
    rw [hb,hg]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hb:(z / 8).testBit t=z.testBit (3 + t):=by
      rw [show (8:ℕ)=2 ^ 3 from rfl,Nat.testBit_div_two_pow,Nat.add_comm]
    have hg:(a.drop 3).getD t 0=a.getD (3 + t) 0:=by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
    rw [hb,hg]
theorem shift_LH {a b:List FE} (ha:a.length=6) (hb:b.length=6) {r:ℕ} (hr:r < 64) :
    rotSum (eqAt b) (eqAt a) r=shiftLH a b r:=by
  have hterm : ∀ zh < 8,∀ zl < 8,eqAt b (8 * zh + zl) * eqAt a ((8 * zh + zl + r) % 64) =
      (eqAt (b.take 3) zl * eqAt (a.take 3) ((zl + r % 8) % 8)) *
        (eqAt (b.drop 3) zh * eqAt (a.drop 3) ((zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8)):=by
    intro zh hzh zl hzl
    rw [eqAt_split hb (by (clear * - hzh hzl; omega)),eqAt_split ha (by (clear * -; omega))]
    have e1:(8 * zh + zl) % 8=zl:=by (clear * - hzl; omega)
    have e2:(8 * zh + zl) / 8=zh:=by (clear * - e1; omega)
    have e3:(8 * zh + zl + r) % 64 % 8=(zl + r % 8) % 8:=by (clear * - e1; omega)
    have e4:(8 * zh + zl + r) % 64 / 8=(zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8:=by (clear * - e1 e3; omega)
    rw [e1,e2,e3,e4]
    ring
  unfold rotSum
  rw [sumE_range,show (64:ℕ)=8 * 8 from rfl,sum_range_mul',
    Finset.sum_congr rfl (fun zh hzh => Finset.sum_congr rfl (fun zl hzl =>
      hterm zh (Finset.mem_range.mp hzh) zl (Finset.mem_range.mp hzl))),Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold shiftLH lowTab highTab
  simp only [sumE_range,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zl hzl => ?_
  have hzl':=Finset.mem_range.mp hzl
  rcases (show (zl + r % 8) / 8=0∨(zl + r % 8) / 8=1 by (clear * - hzl'; omega)) with hc | hc
  · rw [hc,if_pos rfl,if_neg (by decide),zero_mul,Nat.add_zero,add_zero,
      Nat.mod_eq_of_lt (show r / 8 < 8 by (clear * - hr; omega))]
  · rw [hc,if_neg (by decide),if_pos rfl,zero_mul,zero_add]
theorem rc_bits : ∀ rc∈keccakRC,∀ z < 64,rc.toNat.testBit z=true →
    z∈(List.range 7).map iotaPos:=by
  have hA : ∀ z < 64,(9223372039002292363:Nat).testBit z=true→z∈(List.range 7).map iotaPos:=by
    decide
  have hall:(keccakRC.all fun rc => rc.toNat &&& 9223372039002292363 == rc.toNat)=true:=by decide
  intro rc hrc z hz ht
  have h1:=List.all_eq_true.mp hall rc hrc
  rw [beq_iff_eq] at h1
  apply hA z hz
  rw [← h1,Nat.testBit_land] at ht
  exact ((Bool.and_eq_true _ _).mp ht).2
theorem iotaPos_lt {i:ℕ} (hi:i < 7):iotaPos i < 64:=by
  unfold iotaPos
  interval_cases i <;> decide
theorem sumE_filterMap (P:ℕ→Bool) (g:ℕ→FE) (n:ℕ) :
    sumE ((List.range n).filterMap fun z => if P z then some (g z) else none) =
      ∑ z∈range n,if P z then g z else 0:=by
  rw [sumE_eq_sum]
  induction n with
  | zero => simp only [List.range_zero,List.filterMap_nil,List.sum_nil,range_zero,sum_empty]
  | succ n ih =>
    rw [List.range_succ,List.filterMap_append,List.sum_append,ih,Finset.sum_range_succ]
    by_cases h:P n <;> simp only [h,↓reduceIte,Option.some.injEq,List.filterMap_cons_some,
        List.filterMap_nil,List.sum_cons,List.sum_nil,add_zero,Bool.false_eq_true,
        List.filterMap_cons_none]
theorem iotaF_reduce {rc:UInt64} (hrc:rc∈keccakRC) (W:List FE) :
    iotaF rc W=sumE ((List.range 7).map fun i => rcBit rc i * W.getD (iotaPos i) 0):=by
  unfold iotaF
  rw [sumE_filterMap (fun z => rc.toNat.testBit z) (fun z => W.getD z 0),sumE_range]
  have hsub:(range 7).image iotaPos ⊆ range 64:=by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (iotaPos_lt (Finset.mem_range.mp hi))
  rw [← Finset.sum_subset hsub (fun z hz hz' => by
    have hz64:=Finset.mem_range.mp hz
    by_cases hb:rc.toNat.testBit z=true
    · exfalso
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp (rc_bits rc hrc z hz64 hb)
      exact hz' (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (List.mem_range.mp hi),rfl⟩)
    · simp only [hb,Bool.false_eq_true,↓reduceIte])]
  rw [Finset.sum_image (fun i hi j hj hij => by
    have hi':=Finset.mem_range.mp hi
    have hj':=Finset.mem_range.mp hj
    unfold iotaPos at hij
    interval_cases i <;> interval_cases j <;> simp_all only [coe_range,Set.mem_Iio,Nat.ofNat_pos,
        pow_zero,tsub_self,Nat.one_lt_ofNat,pow_one,Nat.add_one_sub_one,zero_ne_one,
        Nat.reduceLT,Nat.reducePow,OfNat.zero_ne_ofNat,Nat.lt_add_one,one_ne_zero,
        OfNat.one_ne_ofNat,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,Nat.reduceEqDiff])]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rcBit
  by_cases hb:rc.toNat.testBit (iotaPos i)=true <;> simp only [hb,↓reduceIte,
      List.getD_eq_getElem?_getD,one_mul,Bool.false_eq_true,zero_mul]
theorem lt_flip (A:ℕ→FE) (B:List FE) {i:ℕ} (hi:i < 7) :
    (keccakLinearTranspose (prodW A B)).getD (iotaPos i) 0=flipForm B A i:=by
  have h:=lane_dot A (fun z => if z=iotaPos i then 1 else 0) B (l:=0) (by decide)
  rw [sumE_range] at h
  simp only [Nat.mul_zero,Nat.zero_add,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_range,iotaPos_lt hi,if_true] at h
  rw [h]
  unfold flipForm
  congr 1
  funext s
  unfold rotSum
  rw [sumE_range]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_range,iotaPos_lt hi,
      if_true]
theorem iota_flips {rc:UInt64} (hrc:rc∈keccakRC) (A:ℕ→FE) (B:List FE) :
    iotaF rc (keccakLinearTranspose (prodW A B)) =
      sumE ((List.range 7).map fun i => rcBit rc i * flipForm B A i):=by
  rw [iotaF_reduce hrc,List.map_congr_left (fun i hi => by rw [lt_flip A B (List.mem_range.mp hi)])]
end Lvm.Q1
end
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Finset
def firstW (lanes:List FE):List FE :=
  (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
theorem toUInt64_two_pow : ∀ z < 64,(2 ^ z:ℕ).toUInt64=(1:UInt64) <<< z.toUInt64:=by
  decide
theorem eOfNat_two_pow {z:ℕ} (hz:z < 64):eOfNat (2 ^ z)=FE.ofK (FK.x ^ z):=by
  unfold eOfNat
  rw [show z=((⟨z,hz⟩:Fin 64):ℕ) from rfl,FK.x_pow_word ⟨z,hz⟩,toUInt64_two_pow z hz]
theorem ofK_pow (a:FK) (n:ℕ):FE.ofK (a ^ n)=FE.ofK a ^ n:=map_pow FE.ofKRingHom a n
theorem firstW_getD (lanes:List FE) {l z:ℕ} (hl:l < 25) (hz:z < 64) :
    (firstW lanes).getD (64 * l + z) 0=lanes.getD l 0 * gen ^ z:=by
  have h:64 * l + z < 1600:=by omega
  simp only [firstW,keccakBits,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range h,Option.map_some,Option.getD_some]
  rw [show (64 * l + z) / 64=l by (clear * - hz; omega),show (64 * l + z) % 64=z by (clear * - hz; omega),eOfNat_two_pow hz,
    ofK_pow]
  rfl
theorem sum_eqProd_pow (β:ℕ→FE) (g:FE) : ∀ n:ℕ,
    ∑ z∈range (2 ^ n),(∏ t∈range n,(if z.testBit t then β t else 1 + β t)) * g ^ z =
      ∏ t∈range n,((1 + β t) + β t * g ^ (2 ^ t))
  | 0 => by simp only [pow_zero,range_one,range_zero,prod_empty,one_mul,sum_singleton]
  | n + 1 => by
    have h1 : ∑ z∈range (2 ^ n),(∏ t∈range (n + 1),(if z.testBit t then β t else 1 + β t)) * g ^ z =
        ∑ z∈range (2 ^ n),(∏ t∈range n,(if z.testBit t then β t else 1 + β t)) * g ^ z * (1 + β n):=by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz':=Finset.mem_range.mp hz
      rw [Finset.prod_range_succ,Nat.testBit_lt_two_pow hz']
      simp only [Bool.false_eq_true,ite_false]
      ring
    have h2 : ∑ z∈range (2 ^ n),
        (∏ t∈range (n + 1),(if (2 ^ n + z).testBit t then β t else 1 + β t)) * g ^ (2 ^ n + z) =
        ∑ z∈range (2 ^ n),(∏ t∈range n,(if z.testBit t then β t else 1 + β t)) * g ^ z *
          (β n * g ^ (2 ^ n)):=by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz':=Finset.mem_range.mp hz
      rw [Finset.prod_range_succ,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hz',pow_add]
      simp only [Bool.not_false,ite_true]
      rw [Finset.prod_congr rfl (fun t ht => by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)])]
      ring
    rw [pow_succ,show 2 ^ n * 2=2 ^ n + 2 ^ n by ring,Finset.sum_range_add,h1,h2,
      Finset.prod_range_succ,← sum_eqProd_pow β g n,← Finset.sum_mul,← Finset.sum_mul,← mul_add]
theorem indexMleFrom_eq : ∀ (rs:List FE) (gp acc:FE),
    indexMleFrom gp rs acc=acc * ∏ i∈range rs.length,(1 + rs.getD i 0 * (1 + gp ^ (2 ^ i)))
  | [],gp,acc => by simp only [indexMleFrom,List.length_nil,range_zero,
      List.getD_eq_getElem?_getD,not_lt_zero,not_false_eq_true,getElem?_neg,Option.getD_none,
      zero_mul,add_zero,prod_const_one,mul_one]
  | r :: rs,gp,acc => by
    rw [indexMleFrom,indexMleFrom_eq rs,List.length_cons,Finset.prod_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,pow_one]
    rw [Finset.prod_congr rfl (fun i _ => by rw [← pow_mul,← pow_succ']),mul_assoc,
      mul_comm (∏ i∈range rs.length,_)]
theorem sum_eq_gen_pow {b:List FE} (hb:b.length=6) :
    ∑ z∈range 64,eqAt b z * gen ^ z=indexMle b:=by
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [eqAt_prod b (by rw [hb]; exact Finset.mem_range.mp hz)])]
  unfold eqProd indexMle
  rw [hb,show (64:ℕ)=2 ^ 6 from rfl,sum_eqProd_pow (fun t => b.getD t 0) gen 6,indexMleFrom_eq,hb,
    one_mul]
  refine Finset.prod_congr rfl fun t _ => by ring
theorem weighted_first (f lanes b:List FE) (hb:b.length=6) :
    weightedF f (eqKernel b) (firstW lanes) =
      sumE ((List.range 25).map fun l => f.getD l 0 * lanes.getD l 0) * indexMle b:=by
  unfold weightedF
  rw [sumE_range,sumE_range,Finset.sum_mul,← sum_eq_gen_pow hb]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [sumE_range,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [firstW_getD lanes (Finset.mem_range.mp hl) (Finset.mem_range.mp hz)]
  unfold eqAt
  ring
theorem iota_first {rc:UInt64} (hrc:rc∈keccakRC) (lanes:List FE) :
    iotaF rc (firstW lanes) =
      sumE ((List.range 7).map fun i => rcBit rc i * (lanes.getD 0 0 * FE.ofK (FK.x ^ iotaPos i))):=by
  rw [iotaF_reduce hrc]
  refine congrArg sumE (List.map_congr_left (fun i hi => ?_))
  have h:=firstW_getD lanes (l:=0) (by decide) (iotaPos_lt (List.mem_range.mp hi))
  rw [Nat.mul_zero,Nat.zero_add] at h
  rw [h,show gen=FE.ofK FK.x from rfl,← ofK_pow]
end Lvm.Q1
end

-- LvmQKeccakLayer.lean
section
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build
def TB (α:Type):Type:=Nat→α × List Ins
instance:Monad TB where
  pure a:=fun _ => (a,[])
  bind m f:=fun n =>
    let r:=m n
    let r':=f r.1 (n + r.2.length)
    (r'.1,r.2 ++ r'.2)
def emit (i:Ins):TB Src:=fun n => (.loc n,[i])
def emitA (i:Ins):TB Unit:=fun _ => ((),[i])
theorem tb_bind {α β:Type} (m:TB α) (f:α→TB β) (n:Nat) :
    (m >>= f) n=((f (m n).1 (n + (m n).2.length)).1,(m n).2 ++ (f (m n).1 (n + (m n).2.length)).2):=rfl
theorem tb_pure {α:Type} (a:α) (n:Nat):(pure a:TB α) n=(a,[]):=rfl
def Src.valF (xv:Src→FE) (V:Nat→FE):Src→FE
  | .loc k => V k
  | s => xv s
def Ins.evalF (xv:Src→FE) (V:Nat→FE) (i:Ins):FE :=
  let a (o:Nat):FE:=Src.valF xv V (i.args.getD o default)
  match i.op with
  | .muladd => a 0 * a 1 + a 2
  | .lin k k' => a 0 + FE.ofK k * a 1 + FE.ofK k'
  | .loadE => a 0 + FE.y * a 1 + FE.y * FE.y * a 2
  | _ => 0
def Ins.arith (i:Ins):Prop:=i.op = .muladd∨(∃ k k',i.op = .lin k k')∨i.op = .loadE
def THold (xv:Src→FE) (V:Nat→FE) (n:Nat) (δ:List Ins):Prop :=
  ∀ k < δ.length,(δ.getD k default).arith→V (n + k)=(δ.getD k default).evalF xv V
def iterF (M:Mem) (o:LoopOut) (jf:Nat) (t:Nat):FE:=(o.cell t jf).val M
theorem thold_of_loop {c:Ctx} {M:Mem} {dims:List Nat} {ins:List Ins} {p:Ptr}
    (h:SegsHold c M p (loop dims (tplOf ins) p).2) {jf:Nat} (hjf:jf < 2 ^ dims.sum) :
    THold (iterXv M (loop dims (tplOf ins) p).1 jf) (iterF M (loop dims (tplOf ins) p).1 jf) 0 ins:=by
  intro t ht hw
  rw [Nat.zero_add]
  have hrel:=loop_rel h hjf (t:=t) (by simpa [tplOf] using ht)
  have harg : ∀ k,LoopOut.arg M (loop dims (tplOf ins) p).1 jf t k =
      ((ins.getD t default).args.getD k default).valF (iterXv M (loop dims (tplOf ins) p).1 jf)
        (iterF M (loop dims (tplOf ins) p).1 jf):=by
    intro k
    simp only [LoopOut.arg]
    show (((tplOf ins).getD t default).args.getD k default).val M _ jf=_
    rw [tplOf_getD ins ht,Ins.toLRow,getD_map_default Src.toOpd rfl]
    cases ((ins.getD t default).args.getD k default) with
    | loc k' => rw [Src.toOpd,Opd.val_cur M _ hjf]; rfl
    | prev k' => rfl
    | ext a => rfl
  unfold LRel at hrel
  simp only [harg] at hrel
  have hop:((loop dims (tplOf ins) p).1.tpl.getD t default).op=(ins.getD t default).op:=by
    show ((tplOf ins).getD t default).op=_
    rw [tplOf_getD ins ht]; rfl
  rw [hop] at hrel
  unfold Ins.evalF
  rcases hw with h1 | ⟨a,b,h1⟩ | h1 <;> simp only [h1] at hrel ⊢ <;> exact hrel
theorem thold_of_loopP {c:Ctx} {M:Mem} {dims:List Nat} {ins:List Ins} {init:Nat→Cell} {p:Ptr}
    (h:SegsHold c M p (loopP dims (tplOf ins) init p).2) {jf:Nat} (hjf:jf < 2 ^ dims.sum) :
    THold (iterXv M (loopP dims (tplOf ins) init p).1 jf) (iterF M (loopP dims (tplOf ins) init p).1 jf) 0 ins:=by
  rw [loopP_fst]
  exact thold_of_loop (hold_loop_of_loopP h) hjf
theorem thold_append {xv:Src→FE} {V:Nat→FE} {n:Nat} {δ₁ δ₂:List Ins} :
    THold xv V n (δ₁ ++ δ₂)↔THold xv V n δ₁∧THold xv V (n + δ₁.length) δ₂:=by
  constructor
  · intro h
    refine ⟨fun k hk hw => ?_,fun k hk hw => ?_⟩
    · have e:(δ₁ ++ δ₂).getD k default=δ₁.getD k default:=by
        exact List.getD_append _ _ _ _ hk
      rw [← e] at hw ⊢
      exact h k (by simp; (clear * - hk; omega)) hw
    · have e:(δ₁ ++ δ₂).getD (δ₁.length + k) default=δ₂.getD k default:=by
        rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [← e] at hw ⊢
      rw [Nat.add_assoc]
      exact h _ (by simp; omega) hw
  · rintro ⟨h₁,h₂⟩ k hk hw
    by_cases hk1:k < δ₁.length
    · have e:(δ₁ ++ δ₂).getD k default=δ₁.getD k default:=by
        exact List.getD_append _ _ _ _ hk1
      rw [e] at hw ⊢
      exact h₁ k hk1 hw
    · obtain ⟨k',rfl⟩ : ∃ k',k=δ₁.length + k':=⟨k - δ₁.length,by (clear * - hk1; omega)⟩
      have e:(δ₁ ++ δ₂).getD (δ₁.length + k') default=δ₂.getD k' default:=by
        rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [e] at hw ⊢
      rw [← Nat.add_assoc]
      exact h₂ k' (by simp at hk; omega) hw
theorem thold_bind {α β:Type} {xv:Src→FE} {V:Nat→FE} {n:Nat} (m:TB α) (f:α→TB β) :
    THold xv V n ((m >>= f) n).2 ↔
      THold xv V n (m n).2∧THold xv V (n + (m n).2.length) (f (m n).1 (n + (m n).2.length)).2:=by
  rw [tb_bind]; exact thold_append
theorem emit_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {i:Ins} (hw:i.arith)
    (h:THold xv V n (emit i n).2):(emit i n).1.valF xv V=i.evalF xv V:=by
  have:=h 0 (by simp [emit]) (by simpa [emit] using hw)
  simpa [emit,Src.valF] using this
def gMul (a b d:Src):TB Src:=emit (mulI a b d)
def gAdd (a b:Src):TB Src:=emit (addI a b)
def gLin (k k':FK) (a b:Src):TB Src:=emit (linI k k' a b)
def gOne (a:Src):TB Src:=gLin 0 1 a a
def gZero (a:Src):TB Src:=gLin 1 0 a a
def gScale (k:FK) (a:Src):TB Src:=gLin (k + 1) 0 a a
def gLoad (q:Nat) (str:List Nat):TB Src:=emit (loadI q str)
theorem gMul_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {a b d:Src} (h:THold xv V n (gMul a b d n).2) :
    (gMul a b d n).1.valF xv V=a.valF xv V * b.valF xv V + d.valF xv V:=by
  rw [gMul,emit_spec (Or.inl rfl) h]; rfl
theorem gAdd_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {a b:Src} (h:THold xv V n (gAdd a b n).2) :
    (gAdd a b n).1.valF xv V=a.valF xv V + b.valF xv V:=by
  rw [gAdd,emit_spec (Or.inr (Or.inl ⟨1,0,rfl⟩)) h]
  show _ + FE.ofK 1 * _ + FE.ofK 0=_
  rw [show FE.ofK 1=1 from rfl,show FE.ofK 0=0 from rfl,one_mul,add_zero]; rfl
theorem gLin_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {k k':FK} {a b:Src}
    (h:THold xv V n (gLin k k' a b n).2) :
    (gLin k k' a b n).1.valF xv V=a.valF xv V + FE.ofK k * b.valF xv V + FE.ofK k':=by
  rw [gLin,emit_spec (Or.inr (Or.inl ⟨k,k',rfl⟩)) h]; rfl
theorem FE_add_self (x:FE):x + x=0:=CharTwo.add_self_eq_zero x
theorem gOne_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {a:Src} (h:THold xv V n (gOne a n).2) :
    (gOne a n).1.valF xv V=1 + a.valF xv V:=by
  rw [gOne,gLin_spec h,show FE.ofK 0=0 from rfl,show FE.ofK 1=1 from rfl]; ring
theorem gZero_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {a:Src} (h:THold xv V n (gZero a n).2) :
    (gZero a n).1.valF xv V=0:=by
  rw [gZero,gLin_spec h,show FE.ofK 0=0 from rfl,show FE.ofK 1=1 from rfl,one_mul,add_zero,
    FE_add_self]
theorem gScale_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {k:FK} {a:Src}
    (h:THold xv V n (gScale k a n).2):(gScale k a n).1.valF xv V=FE.ofK k * a.valF xv V:=by
  rw [gScale,gLin_spec h,show FE.ofK 0=0 from rfl,add_zero,
    show FE.ofK (k + 1)=FE.ofK k + 1 from map_add FE.ofKRingHom k 1]
  have:=FE_add_self (a.valF xv V)
  calc a.valF xv V + (FE.ofK k + 1) * a.valF xv V=FE.ofK k * a.valF xv V + (a.valF xv V + a.valF xv V):=by ring
    _=_:=by rw [this,add_zero]
theorem gLoad_spec {xv:Src→FE} {V:Nat→FE} {n q:Nat} {str:List Nat} (h:THold xv V n (gLoad q str n).2) :
    (gLoad q str n).1.valF xv V=xv (.ext ⟨.K,q,str⟩) + FE.y * xv (.ext ⟨.K,q + 1,str⟩) +
      FE.y * FE.y * xv (.ext ⟨.K,q + 2,str⟩):=by
  rw [gLoad,emit_spec (Or.inr (Or.inr rfl)) h]; rfl
def mapTB {α:Type} (f:α→TB Src):List α→TB (List Src)
  | [] => pure []
  | a :: as => f a >>= fun x => mapTB f as >>= fun xs => pure (x :: xs)
theorem mapTB_length {α:Type} (f:α→TB Src) : ∀ (as:List α) (n:Nat),(mapTB f as n).1.length=as.length
  | [],_ => rfl
  | a :: as,n => by
    simp only [mapTB,tb_bind,tb_pure,List.length_cons]
    rw [mapTB_length f as]
theorem mapTB_spec {α:Type} {xv:Src→FE} {V:Nat→FE} {f:α→TB Src} {P:α→FE→Prop}
    (hf : ∀ a n,THold xv V n (f a n).2→P a ((f a n).1.valF xv V)) :
    ∀ (as:List α) (n:Nat),THold xv V n (mapTB f as n).2 →
      List.Forall₂ (fun a s => P a (s.valF xv V)) as (mapTB f as n).1
  | [],_,_ => List.Forall₂.nil
  | a :: as,n,h => by
    simp only [mapTB,tb_bind,tb_pure,List.append_nil] at h ⊢
    rw [thold_append] at h
    exact List.Forall₂.cons (hf a n h.1) (mapTB_spec hf as _ h.2)
theorem forall₂_map_eq {α:Type} {g:α→FE} {h:Src→FE} :
    ∀ {as:List α} {bs:List Src},List.Forall₂ (fun a s => h s=g a) as bs→bs.map h=as.map g
  | [],[],_ => rfl
  | _ :: _,_ :: _,List.Forall₂.cons h1 h2 => by simp [h1,forall₂_map_eq h2]
def gSum:Src→List Src→TB Src
  | s,[] => pure s
  | s,c :: cs => gAdd s c >>= fun s' => gSum s' cs
theorem gSum_spec {xv:Src→FE} {V:Nat→FE} : ∀ (s:Src) (cs:List Src) (n:Nat),
    THold xv V n (gSum s cs n).2→(gSum s cs n).1.valF xv V=s.valF xv V + (cs.map (Src.valF xv V)).sum
  | s,[],n,_ => by simp [gSum,tb_pure]
  | s,c :: cs,n,h => by
    simp only [gSum] at h ⊢
    rw [thold_bind] at h
    rw [tb_bind,gSum_spec _ cs _ h.2,gAdd_spec h.1]
    simp [add_assoc]
def gDot:Src→List (Src × Src)→TB Src
  | acc,[] => pure acc
  | acc,cd :: rest => gMul cd.1 cd.2 acc >>= fun a => gDot a rest
theorem gDot_spec {xv:Src→FE} {V:Nat→FE} : ∀ (acc:Src) (cds:List (Src × Src)) (n:Nat),
    THold xv V n (gDot acc cds n).2 →
      (gDot acc cds n).1.valF xv V=acc.valF xv V + (cds.map fun cd => cd.1.valF xv V * cd.2.valF xv V).sum
  | acc,[],n,_ => by simp [gDot,tb_pure]
  | acc,cd :: rest,n,h => by
    simp only [gDot] at h ⊢
    rw [thold_bind] at h
    rw [tb_bind,gDot_spec _ rest _ h.2,gMul_spec h.1]
    simp only [List.map_cons,List.sum_cons]
    ring
def gHorner (x:Src):Src→List Src→TB Src
  | h,[] => pure h
  | h,c :: cs => gMul h x c >>= fun h' => gHorner x h' cs
theorem gHorner_spec {xv:Src→FE} {V:Nat→FE} (x:Src) : ∀ (h:Src) (cs:List Src) (n:Nat),
    THold xv V n (gHorner x h cs n).2 →
      (gHorner x h cs n).1.valF xv V=hornerVal (x.valF xv V) (h.valF xv V) (cs.map (Src.valF xv V))
  | h,[],n,_ => by simp [gHorner,tb_pure,hornerVal]
  | h,c :: cs,n,hh => by
    simp only [gHorner] at hh ⊢
    rw [thold_bind] at hh
    rw [tb_bind,gHorner_spec x _ cs _ hh.2,gMul_spec hh.1]
    rfl
def gEqStep (z:Src) (tab:List Src) (r:Src):TB (List Src) :=
  gOne r >>= fun r1 => mapTB (fun e => gMul e r1 z) tab >>= fun lo =>
    mapTB (fun e => gMul e r z) tab >>= fun hi => pure (lo ++ hi)
def gEqTab (z:Src):List Src→List Src→TB (List Src)
  | tab,[] => pure tab
  | tab,r :: rs => gEqStep z tab r >>= fun t => gEqTab z t rs
theorem gOne_fst (r:Src) (n:Nat):(gOne r n).1 = .loc n:=rfl
theorem gEqStep_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) (tab:List Src) (r:Src)
    (n:Nat) (h:THold xv V n (gEqStep z tab r n).2) :
    (gEqStep z tab r n).1.map (Src.valF xv V) =
      (tab.map (Src.valF xv V)).map (· * (1 + r.valF xv V)) ++ (tab.map (Src.valF xv V)).map (· * r.valF xv V):=by
  obtain ⟨h1,h'⟩:=(thold_bind _ _).mp h
  obtain ⟨h2,h''⟩:=(thold_bind _ _).mp h'
  obtain ⟨h3,-⟩:=(thold_bind _ _).mp h''
  have e1:V n=1 + r.valF xv V:=gOne_spec h1
  rw [gOne_fst] at h2 h3
  have k2:=mapTB_spec (P:=fun e v => v=e.valF xv V * (1 + r.valF xv V))
    (fun a m hm => by rw [gMul_spec hm,show (Src.loc n).valF xv V=V n from rfl,e1,hz,add_zero]) tab _ h2
  have k3:=mapTB_spec (P:=fun e v => v=e.valF xv V * r.valF xv V)
    (fun a m hm => by rw [gMul_spec hm,hz,add_zero]) tab _ h3
  simp only [gEqStep,tb_bind,tb_pure,gOne_fst] at k2 k3 ⊢
  rw [List.map_append,forall₂_map_eq k2,forall₂_map_eq k3,List.map_map,List.map_map]
  rfl
theorem gEqTab_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) :
    ∀ (pt tab:List Src) (n:Nat),THold xv V n (gEqTab z tab pt n).2 →
      (gEqTab z tab pt n).1.map (Src.valF xv V) =
        (pt.map (Src.valF xv V)).foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) (tab.map (Src.valF xv V))
  | [],tab,n,_ => by simp [gEqTab,tb_pure]
  | r :: rs,tab,n,h => by
    simp only [gEqTab] at h ⊢
    rw [thold_bind] at h
    rw [tb_bind,gEqTab_spec hz rs _ _ h.2,gEqStep_spec hz tab r n h.1]
    rfl
def TAssert (xv:Src→FE) (V:Nat→FE) (δ:List Ins):Prop :=
  ∀ k < δ.length,(δ.getD k default).op = .assert0 →
    ((δ.getD k default).args.getD 1 default).valF xv V * ((δ.getD k default).args.getD 0 default).valF xv V=0
theorem tassert_append {xv:Src→FE} {V:Nat→FE} {δ₁ δ₂:List Ins} :
    TAssert xv V (δ₁ ++ δ₂)↔TAssert xv V δ₁∧TAssert xv V δ₂:=by
  constructor
  · intro h
    refine ⟨fun k hk ha => ?_,fun k hk ha => ?_⟩
    · have e:(δ₁ ++ δ₂).getD k default=δ₁.getD k default:=by
        exact List.getD_append _ _ _ _ hk
      rw [← e] at ha ⊢; exact h k (by simp; (clear * - hk; omega)) ha
    · have e:(δ₁ ++ δ₂).getD (δ₁.length + k) default=δ₂.getD k default:=by
        rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [← e] at ha ⊢; exact h _ (by simp; omega) ha
  · rintro ⟨h₁,h₂⟩ k hk ha
    by_cases hk1:k < δ₁.length
    · have e:(δ₁ ++ δ₂).getD k default=δ₁.getD k default:=by
        exact List.getD_append _ _ _ _ hk1
      rw [e] at ha ⊢; exact h₁ k hk1 ha
    · obtain ⟨k',rfl⟩ : ∃ k',k=δ₁.length + k':=⟨k - δ₁.length,by (clear * - hk1; omega)⟩
      have e:(δ₁ ++ δ₂).getD (δ₁.length + k') default=δ₂.getD k' default:=by
        rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [e] at ha ⊢; exact h₂ k' (by simp at hk; omega) ha
theorem tassert_bind {α β:Type} {xv:Src→FE} {V:Nat→FE} {n:Nat} (m:TB α) (f:α→TB β) :
    TAssert xv V ((m >>= f) n).2 ↔
      TAssert xv V (m n).2∧TAssert xv V (f (m n).1 (n + (m n).2.length)).2:=by
  rw [tb_bind]; exact tassert_append
theorem tassert_of_loop {M:Mem} {dims:List Nat} {ins:List Ins} {p:Ptr}
    (h:SegsAssert M p (loop dims (tplOf ins) p).2) {jf:Nat} (hjf:jf < 2 ^ dims.sum) :
    TAssert (iterXv M (loop dims (tplOf ins) p).1 jf) (iterF M (loop dims (tplOf ins) p).1 jf) ins:=by
  intro t ht ha
  have hA:=loop_assert h hjf (t:=t) (by simpa [tplOf] using ht)
  unfold LAssert at hA
  have hop:((loop dims (tplOf ins) p).1.tpl.getD t default).op = .assert0:=by
    show ((tplOf ins).getD t default).op=_
    rw [tplOf_getD ins ht]; exact ha
  rw [hop] at hA
  have harg : ∀ k,LoopOut.arg M (loop dims (tplOf ins) p).1 jf t k =
      ((ins.getD t default).args.getD k default).valF (iterXv M (loop dims (tplOf ins) p).1 jf)
        (iterF M (loop dims (tplOf ins) p).1 jf):=by
    intro k
    simp only [LoopOut.arg]
    show (((tplOf ins).getD t default).args.getD k default).val M _ jf=_
    rw [tplOf_getD ins ht,Ins.toLRow,getD_map_default Src.toOpd rfl]
    cases ((ins.getD t default).args.getD k default) with
    | loc k' => rw [Src.toOpd,Opd.val_cur M _ hjf]; rfl
    | prev k' => rfl
    | ext a => rfl
  simp only [harg] at hA
  exact hA
def gAssert (a gate:Src):TB Unit:=emitA ⟨.assert0,.K,[a,gate]⟩
theorem gAssert_spec {xv:Src→FE} {V:Nat→FE} {n:Nat} {a gate:Src}
    (h:TAssert xv V (gAssert a gate n).2):gate.valF xv V * a.valF xv V=0 :=
  h 0 (by simp [gAssert,emitA]) rfl
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
def lv (xv:Src→FE) (str:List Nat) (q:Nat):FE :=
  xv (.ext ⟨.K,q,str⟩) + FE.y * xv (.ext ⟨.K,q + 1,str⟩) + FE.y * FE.y * xv (.ext ⟨.K,q + 2,str⟩)
theorem gLoad_lv {xv:Src→FE} {V:Nat→FE} {n q:Nat} {str:List Nat} (h:THold xv V n (gLoad q str n).2) :
    (gLoad q str n).1.valF xv V=lv xv str q:=gLoad_spec h
def gPackRound (z:Src) (q:Nat) (str:List Nat) (r value scale:Src):TB (Src × Src × Src) :=
  gLoad q str >>= fun c1 => gLoad (q + 3) str >>= fun c2 => gLoad (q + 6) str >>= fun ch =>
  gAdd c1 c2 >>= fun s => gMul r s value >>= fun c0 => gMul c2 ch c1 >>= fun h =>
  gMul h ch c0 >>= fun pe => gLin 1 1 r ch >>= fun g => gMul g pe z >>= fun v' =>
  gMul scale g z >>= fun s' => pure (v',s',ch)
def gPackRounds (z:Src) (str:List Nat):Nat→List Src→Src→Src→TB (Src × Src × List Src)
  | _,[],value,scale => pure (value,scale,[])
  | q,r :: rs,value,scale =>
    gPackRound z q str r value scale >>= fun a =>
      gPackRounds z str (q + 15) rs a.1 a.2.1 >>= fun b => pure (b.1,b.2.1,a.2.2 :: b.2.2)
theorem one_add_one_mul (x:FE):FE.ofK 1 * x=x:=by rw [show FE.ofK 1=1 from rfl,one_mul]
theorem gPackRound_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {v:Nat→FE}
    {off q N:Nat} {str:List Nat} (hv : ∀ m < N,lv xv str m=v (8 * m + off)) (hN:q + 6 < N) {p:Nat}
    (hp:p + 40=8 * q + off)
    (r value scale:Src) (n:Nat) (h:THold xv V n (gPackRound z q str r value scale n).2) :
    (gPackRound z q str r value scale n).1.1.valF xv V =
        (1 + r.valF xv V + v (p + 88)) *
          polyEval (roundPoly v p 3 (value.valF xv V) (some (r.valF xv V))) (v (p + 88)) ∧
    (gPackRound z q str r value scale n).1.2.1.valF xv V=scale.valF xv V * (1 + r.valF xv V + v (p + 88)) ∧
    (gPackRound z q str r value scale n).1.2.2.valF xv V=v (p + 88):=by
  unfold gPackRound at h ⊢
  obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h2,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h3,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h4,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h5,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h6,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h7,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h8,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h9,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h10,-⟩:=(thold_bind _ _).mp h
  have e1:=gLoad_lv h1
  have e2:=gLoad_lv h2
  have e3:=gLoad_lv h3
  have e4:=gAdd_spec h4
  have e5:=gMul_spec h5
  have e6:=gMul_spec h6
  have e7:=gMul_spec h7
  have e8:=gLin_spec h8
  have e9:=gMul_spec h9
  have e10:=gMul_spec h10
  simp only [tb_bind,tb_pure]
  rw [hv _ (by (clear * - hN; omega))] at e1; rw [hv _ (by (clear * - hN; omega))] at e2; rw [hv _ (by omega)] at e3
  have q1:8 * q + off=p + 40:=by (clear * - hp; omega)
  have q2:8 * (q + 3) + off=p + 64:=by (clear * - hp; omega)
  have q3:8 * (q + 6) + off=p + 88:=by (clear * - hp; omega)
  rw [q1] at e1; rw [q2] at e2; rw [q3] at e3
  simp only [roundPoly,scalarsAt,show (3 - 1:Nat)=2 from rfl,List.range_succ,List.range_zero,
    List.map_append,List.map_nil,List.nil_append,List.map_cons,sumE,polyEval,List.cons_append,
    List.singleton_append,List.foldl_cons,List.foldl_nil,List.foldr_cons,List.foldr_nil]
  refine ⟨?_,?_,?_⟩
  · rw [e9,e8,e7,e6,e5,e4,e1,e2,e3,hz,one_add_one_mul]
    simp only [show (FE.ofK 1)=1 from rfl,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    ring
  · rw [e10,e8,e3,hz,one_add_one_mul]
    simp only [show (FE.ofK 1)=1 from rfl]
    ring
  · exact e3
theorem gPackRounds_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {v:Nat→FE}
    {off N:Nat} {str:List Nat} (hv : ∀ m < N,lv xv str m=v (8 * m + off)) :
    ∀ (rs:List Src) (q p:Nat),q + 15 * rs.length≤N→p + 40=8 * q + off → ∀ (value scale:Src) (n:Nat),
      THold xv V n (gPackRounds z str q rs value scale n).2 →
      (gPackRounds z str q rs value scale n).1.1.valF xv V =
          (packSpec v (rs.map (Src.valF xv V)) (value.valF xv V) (scale.valF xv V) p).1 ∧
      (gPackRounds z str q rs value scale n).1.2.1.valF xv V =
          (packSpec v (rs.map (Src.valF xv V)) (value.valF xv V) (scale.valF xv V) p).2.1 ∧
      (gPackRounds z str q rs value scale n).1.2.2.map (Src.valF xv V) =
          (packSpec v (rs.map (Src.valF xv V)) (value.valF xv V) (scale.valF xv V) p).2.2.1
  | [],q,p,_,_,value,scale,n,_ => by simp [gPackRounds,tb_pure,packSpec]
  | r :: rs,q,p,hN,hp,value,scale,n,h => by
    simp only [gPackRounds] at h ⊢
    obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
    obtain ⟨h2,-⟩:=(thold_bind _ _).mp h
    obtain ⟨e1,e2,e3⟩:=gPackRound_spec hz hv (by simp at hN; (clear * - hN; omega)) hp r value scale n h1
    have ih:=gPackRounds_spec hz hv rs (q + 15) (p + 120) (by simp at hN; (clear * - hN; omega)) (by (clear * - hp; omega)) _ _ _ h2
    simp only [tb_bind,tb_pure,List.map_cons,packSpec]
    rw [e1,e2] at ih
    exact ⟨ih.1,ih.2.1,congrArg₂ List.cons e3 ih.2.2⟩
def gLocalRound (q:Nat) (str:List Nat) (value:Src):TB (Src × Src) :=
  gLoad q str >>= fun c0 => gLoad (q + 3) str >>= fun c2 => gLoad (q + 6) str >>= fun c3 =>
  gLoad (q + 9) str >>= fun ch => gAdd value c2 >>= fun s => gAdd s c3 >>= fun c1 =>
  gMul c3 ch c2 >>= fun h1 => gMul h1 ch c1 >>= fun h2 => gMul h2 ch c0 >>= fun h3 => pure (h3,ch)
def gLocalRounds (str:List Nat):Nat→Nat→Src→TB (Src × List Src)
  | 0,_,value => pure (value,[])
  | k + 1,q,value =>
    gLocalRound q str value >>= fun a => gLocalRounds str k (q + 18) a.1 >>= fun b => pure (b.1,a.2 :: b.2)
theorem gLocalRound_spec {xv:Src→FE} {V:Nat→FE} {v:Nat→FE}
    {off q N:Nat} {str:List Nat} (hv : ∀ m < N,lv xv str m=v (8 * m + off)) (hN:q + 9 < N) {p:Nat}
    (hp:p + 40=8 * q + off)
    (value:Src) (n:Nat) (h:THold xv V n (gLocalRound q str value n).2) :
    (gLocalRound q str value n).1.1.valF xv V =
        polyEval (roundPoly v p 4 (value.valF xv V) none) (v (p + 40 + 24 * (4 - 1))) ∧
    (gLocalRound q str value n).1.2.valF xv V=v (p + 40 + 24 * (4 - 1)):=by
  unfold gLocalRound at h ⊢
  obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h2,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h3,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h4,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h5,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h6,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h7,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h8,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h9,-⟩:=(thold_bind _ _).mp h
  have e1:=gLoad_lv h1
  have e2:=gLoad_lv h2
  have e3:=gLoad_lv h3
  have e4:=gLoad_lv h4
  have e5:=gAdd_spec h5
  have e6:=gAdd_spec h6
  have e7:=gMul_spec h7
  have e8:=gMul_spec h8
  have e9:=gMul_spec h9
  simp only [tb_bind,tb_pure]
  rw [hv _ (by (clear * - hN; omega))] at e1; rw [hv _ (by (clear * - hN; omega))] at e2; rw [hv _ (by (clear * - hN; omega))] at e3
  rw [hv _ (by omega)] at e4
  rw [show 8 * q + off=p + 40 by (clear * - hp; omega)] at e1
  rw [show 8 * (q + 3) + off=p + 64 by (clear * - hp; omega)] at e2
  rw [show 8 * (q + 6) + off=p + 88 by (clear * - hp; omega)] at e3
  rw [show 8 * (q + 9) + off=p + 40 + 24 * (4 - 1) by (clear * - hp; omega)] at e4
  refine ⟨?_,e4⟩
  simp only [roundPoly,scalarsAt,show (4 - 2:Nat)=2 from rfl,List.range_succ,List.range_zero,
    List.map_append,List.map_nil,List.nil_append,List.map_cons,sumE,polyEval,List.cons_append,
    List.singleton_append,List.foldl_cons,List.foldl_nil,List.foldr_cons,List.foldr_nil]
  rw [e9,e8,e7,e6,e5,e1,e2,e3,e4]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show p + 64 + 24=p + 88 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  ring
theorem gLocalRounds_spec {xv:Src→FE} {V:Nat→FE} {v:Nat→FE}
    {off N:Nat} {str:List Nat} (hv : ∀ m < N,lv xv str m=v (8 * m + off)) :
    ∀ (k q p:Nat),q + 18 * k≤N→p + 40=8 * q + off → ∀ (value:Src) (n:Nat),
      THold xv V n (gLocalRounds str k q value n).2 →
      (gLocalRounds str k q value n).1.1.valF xv V=(scSpec v 4 p (value.valF xv V) (List.replicate k none)).2 ∧
      (gLocalRounds str k q value n).1.2.map (Src.valF xv V)=(scSpec v 4 p (value.valF xv V) (List.replicate k none)).1
  | 0,q,p,_,_,value,n,_ => by simp [gLocalRounds,tb_pure,scSpec]
  | k + 1,q,p,hN,hp,value,n,h => by
    simp only [gLocalRounds] at h ⊢
    obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
    obtain ⟨h2,-⟩:=(thold_bind _ _).mp h
    obtain ⟨e1,e2⟩:=gLocalRound_spec hv (by (clear * - hN; omega)) hp value n h1
    have ih:=gLocalRounds_spec hv k (q + 18) (p + roundLen 4) (by (clear * - hN; omega)) (by simp [roundLen]; (clear * - hp; omega)) _ _ h2
    simp only [tb_bind,tb_pure,List.map_cons,List.replicate_succ,scSpec]
    rw [e1] at ih
    exact ⟨ih.1,congrArg₂ List.cons e2 ih.2⟩
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
def gSumMap (z:Src) (k:Nat) (f:Nat→TB Src):TB Src :=
  mapTB f (List.range k) >>= fun ts => gSum z ts
theorem gSumMap_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {k:Nat}
    {f:Nat→TB Src} {F:Nat→FE} (hf : ∀ c n,THold xv V n (f c n).2→(f c n).1.valF xv V=F c)
    (n:Nat) (h:THold xv V n (gSumMap z k f n).2) :
    (gSumMap z k f n).1.valF xv V=((List.range k).map F).sum:=by
  obtain ⟨h1,h2⟩:=(thold_bind _ _).mp h
  have k1:=mapTB_spec (P:=fun c v => v=F c) (fun c m hm => hf c m hm) _ _ h1
  rw [gSumMap,tb_bind,gSum_spec _ _ _ h2,hz,zero_add,forall₂_map_eq k1]
theorem mapTB_spec_mem {α:Type} {xv:Src→FE} {V:Nat→FE} {f:α→TB Src} {P:α→FE→Prop} :
    ∀ (as:List α),(∀ a∈as,∀ n,THold xv V n (f a n).2→P a ((f a n).1.valF xv V)) →
      ∀ (n:Nat),THold xv V n (mapTB f as n).2→List.Forall₂ (fun a s => P a (s.valF xv V)) as (mapTB f as n).1
  | [],_,_,_ => List.Forall₂.nil
  | a :: as,hf,n,h => by
    simp only [mapTB,tb_bind,tb_pure,List.append_nil] at h ⊢
    rw [thold_append] at h
    exact List.Forall₂.cons (hf a (by simp) n h.1)
      (mapTB_spec_mem as (fun b hb => hf b (by simp [hb])) _ h.2)
theorem gSumMap_spec' {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {k:Nat}
    {f:Nat→TB Src} {F:Nat→FE} (hf : ∀ c < k,∀ n,THold xv V n (f c n).2→(f c n).1.valF xv V=F c)
    (n:Nat) (h:THold xv V n (gSumMap z k f n).2) :
    (gSumMap z k f n).1.valF xv V=((List.range k).map F).sum:=by
  obtain ⟨h1,h2⟩:=(thold_bind _ _).mp h
  have k1:=mapTB_spec_mem (P:=fun c v => v=F c) _ (fun c hc m hm => hf c (List.mem_range.mp hc) m hm) _ h1
  rw [gSumMap,tb_bind,gSum_spec _ _ _ h2,hz,zero_add,forall₂_map_eq k1]
theorem getD_valF {xv:Src→FE} {V:Nat→FE} (l:List Src) {i:Nat} (hi:i < l.length) :
    (l.getD i default).valF xv V=(l.map (Src.valF xv V)).getD i 0:=by
  simp [List.getD_eq_getElem _ _ hi,hi]
def projSrcs (masks:List Nat) (mu:List Src) (c:Nat):List Src :=
  (mu.zip masks).filterMap fun p => if p.2.testBit c then some p.1 else none
theorem projSrcs_map {xv:Src→FE} {V:Nat→FE} (masks:List Nat) (c:Nat) (mu:List Src) :
    (projSrcs masks mu c).map (Src.valF xv V) =
      ((mu.map (Src.valF xv V)).zip masks).filterMap fun p => if p.2.testBit c then some p.1 else none:=by
  rw [projSrcs,List.map_filterMap,List.zip_map_left,List.filterMap_map]
  apply List.filterMap_congr
  intro p _
  simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq]
  split <;> rfl
def gProj (z:Src) (masks:List Nat) (mu prod:List Src):TB Src :=
  gSumMap z prod.length fun c => gSum z (projSrcs masks mu c) >>= fun P => gMul P (prod.getD c default) z
theorem gProj_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) (masks:List Nat)
    (mu prod:List Src) (n:Nat) (h:THold xv V n (gProj z masks mu prod n).2) :
    (gProj z masks mu prod n).1.valF xv V=sumE ((List.range prod.length).map fun c =>
      sumE (((mu.map (Src.valF xv V)).zip masks).filterMap fun p => if p.2.testBit c then some p.1 else none) *
        (prod.getD c default).valF xv V):=by
  rw [sumE_eq_sum]
  refine gSumMap_spec hz (fun c m hm => ?_) n h
  obtain ⟨h1,h2⟩:=(thold_bind _ _).mp hm
  rw [tb_bind,gMul_spec h2,gSum_spec _ _ _ h1,hz,zero_add,add_zero,projSrcs_map,sumE_eq_sum]
def gPowers (z s:Src):Src→Nat→TB (List Src)
  | _,0 => pure []
  | acc,k + 1 => gMul acc s z >>= fun nx => gPowers z s nx k >>= fun rest => pure (acc :: rest)
theorem gPowers_spec {xv:Src→FE} {V:Nat→FE} {z s:Src} (hz:z.valF xv V=0) :
    ∀ (k:Nat) (acc:Src) (n:Nat),THold xv V n (gPowers z s acc k n).2 →
      (gPowers z s acc k n).1.map (Src.valF xv V)=powersFrom (acc.valF xv V) (s.valF xv V) k
  | 0,_,_,_ => rfl
  | k + 1,acc,n,h => by
    simp only [gPowers] at h ⊢
    obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
    obtain ⟨h2,-⟩:=(thold_bind _ _).mp h
    simp only [tb_bind,tb_pure,List.map_cons,powersFrom]
    rw [gPowers_spec hz k _ _ h2,gMul_spec h1,hz,add_zero]
theorem powersFrom_length (acc base:FE) : ∀ k:Nat,(powersFrom acc base k).length=k
  | 0 => rfl
  | k + 1 => by simp [powersFrom,powersFrom_length _ _ k]
theorem gPowers_length (z s:Src) : ∀ (k:Nat) (acc:Src) (n:Nat),(gPowers z s acc k n).1.length=k
  | 0,_,_ => rfl
  | k + 1,acc,n => by simp [gPowers,tb_bind,tb_pure,gPowers_length z s k]
def embSrcs (pw:List Src) (e:Nat):List Src :=
  (List.range embedBits).filterMap fun b => if e.testBit b then some (pw.getD b default) else none
def gInst (z one s:Src) (embs:List Nat):TB (List Src × Src) :=
  gPowers z s one embedBits >>= fun pw => mapTB (fun e => gSum z (embSrcs pw e)) embs >>= fun mu =>
    gSum z mu >>= fun kappa => pure (mu,kappa)
theorem gInst_spec {xv:Src→FE} {V:Nat→FE} {z one s:Src} (hz:z.valF xv V=0)
    (hone:one.valF xv V=1) (embs:List Nat) (n:Nat) (h:THold xv V n (gInst z one s embs n).2) :
    (gInst z one s embs n).1.1.map (Src.valF xv V) =
        embs.map (fun e => sumE ((List.range embedBits).filterMap fun b =>
          if e.testBit b then some ((powers (s.valF xv V) embedBits).getD b 0) else none)) ∧
    (gInst z one s embs n).1.2.valF xv V=((gInst z one s embs n).1.1.map (Src.valF xv V)).sum:=by
  obtain ⟨h1,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h2,h⟩:=(thold_bind _ _).mp h
  obtain ⟨h3,-⟩:=(thold_bind _ _).mp h
  have epw:=gPowers_spec hz embedBits one n h1
  rw [hone] at epw
  have hlen:=gPowers_length z s embedBits one n
  have k2:=mapTB_spec (P:=fun e v => v=sumE ((List.range embedBits).filterMap fun b =>
      if e.testBit b then some ((powers (s.valF xv V) embedBits).getD b 0) else none))
    (fun e m hm => by
      rw [gSum_spec _ _ _ hm,hz,zero_add,sumE_eq_sum]
      congr 1
      simp only [embSrcs,List.map_filterMap]
      apply List.filterMap_congr
      intro b hb
      split
      · simp only [Option.map_some,Option.some.injEq]
        rw [getD_valF _ (by rw [hlen]; simpa using hb),epw]; rfl
      · rfl) embs _ h2
  refine ⟨?_,?_⟩
  · simp only [gInst,tb_bind,tb_pure]
    exact forall₂_map_eq k2
  · simp only [gInst,tb_bind,tb_pure]
    rw [gSum_spec _ _ _ h3,hz,zero_add]
end Lvm.Q1
end
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
abbrev vals (xv:Src→FE) (V:Nat→FE) (l:List Src):List FE:=l.map (Src.valF xv V)
theorem getD_vals {xv:Src→FE} {V:Nat→FE} (l:List Src) {i:Nat} (hi:i < l.length) :
    (l.getD i default).valF xv V=(vals xv V l).getD i 0:=getD_valF l hi
def gLowTab (z:Src) (ta tb:List Src) (c rl:Nat):TB Src :=
  gSumMap z 8 fun zz => if (zz + rl) / 8=c then gMul (tb.getD zz default) (ta.getD ((zz + rl) % 8) default) z
    else pure z
def gHighTab (z:Src) (ta tb:List Src) (k:Nat):TB Src :=
  gSumMap z 8 fun zz => gMul (tb.getD zz default) (ta.getD ((zz + k) % 8) default) z
theorem eqKernel_len (pt:List FE):(eqKernel pt).length=2 ^ pt.length:=by
  unfold eqKernel
  suffices h : ∀ (l:List FE) (acc:List FE),(l.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) acc).length =
      acc.length * 2 ^ l.length by simpa using h pt [1]
  intro l
  induction l with
  | nil => simp
  | cons r rs ih => intro acc; rw [List.foldl_cons,ih]; simp [pow_succ]; ring
theorem gLowTab_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {ta tb:List Src}
    {a b:List FE} (hta:vals xv V ta=eqKernel (a.take 3)) (htb:vals xv V tb=eqKernel (b.take 3))
    (ha:3≤a.length) (hb:3≤b.length) (c rl:Nat) (n:Nat) (h:THold xv V n (gLowTab z ta tb c rl n).2) :
    (gLowTab z ta tb c rl n).1.valF xv V=lowTab a b c rl:=by
  have la:ta.length=8:=by
    have:=congrArg List.length hta; rw [List.length_map,eqKernel_len] at this; simp [this,ha]
  have lb:tb.length=8:=by
    have:=congrArg List.length htb; rw [List.length_map,eqKernel_len] at this; simp [this,hb]
  rw [lowTab,sumE_eq_sum]
  refine gSumMap_spec' hz (fun zz hzz m hm => ?_) n h
  by_cases hc:(zz + rl) / 8=c
  · simp only [hc,if_true] at hm ⊢
    rw [gMul_spec hm,hz,add_zero,getD_vals _ (by (clear * - lb hzz; omega)),getD_vals _ (by rw [la]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))),
      hta,htb]
    rfl
  · simp only [hc,if_false] at hm ⊢
    exact hz
theorem gHighTab_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {ta tb:List Src}
    {a b:List FE} (hta:vals xv V ta=eqKernel (a.drop 3)) (htb:vals xv V tb=eqKernel (b.drop 3))
    (ha:a.length=6) (hb:b.length=6) (k:Nat) (n:Nat) (h:THold xv V n (gHighTab z ta tb k n).2) :
    (gHighTab z ta tb k n).1.valF xv V=highTab a b k:=by
  have la:ta.length=8:=by
    have:=congrArg List.length hta; rw [List.length_map,eqKernel_len] at this; simp [this,ha]
  have lb:tb.length=8:=by
    have:=congrArg List.length htb; rw [List.length_map,eqKernel_len] at this; simp [this,hb]
  rw [highTab,sumE_eq_sum]
  refine gSumMap_spec' hz (fun zz hzz m hm => ?_) n h
  rw [gMul_spec hm,hz,add_zero,getD_vals _ (by (clear * - lb hzz; omega)),getD_vals _ (by rw [la]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))),
    hta,htb]
  rfl
def gShift (z:Src) (L0 L1 H:List Src) (r:Nat):TB Src :=
  gMul (L1.getD (r % 8) default) (H.getD ((r / 8 + 1) % 8) default) z >>= fun t =>
    gMul (L0.getD (r % 8) default) (H.getD (r / 8) default) t
theorem gShift_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {L0 L1 H:List Src}
    {a b:List FE} (h0:vals xv V L0=(List.range 8).map (lowTab a b 0))
    (h1:vals xv V L1=(List.range 8).map (lowTab a b 1)) (hH:vals xv V H=(List.range 8).map (highTab a b))
    {r:Nat} (hr:r < 64) (n:Nat) (h:THold xv V n (gShift z L0 L1 H r n).2) :
    (gShift z L0 L1 H r n).1.valF xv V=shiftLH a b r:=by
  have l0:L0.length=8:=by simpa using congrArg List.length h0
  have l1:L1.length=8:=by simpa using congrArg List.length h1
  have lH:H.length=8:=by simpa using congrArg List.length hH
  obtain ⟨g1,g2⟩:=(thold_bind _ _).mp h
  rw [gShift,tb_bind,gMul_spec g2,gMul_spec g1,hz,add_zero,
    getD_vals _ (by rw [l0]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))),getD_vals _ (by rw [lH]; (clear * - hr; omega)),
    getD_vals _ (by rw [l1]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))),getD_vals _ (by rw [lH]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))),
    h0,h1,hH]
  simp [List.getD_eq_getElem?_getD,Nat.mod_lt _ (show 0 < 8 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),show r / 8 < 8 by (clear * - hr; omega),
    Nat.mod_lt _ (show 0 < 8 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),shiftLH]
theorem kPi_lt : ∀ l < 25,keccakPi l < 25:=by decide
def gLaneForm (z:Src) (B:List Src) (R:Nat→Src) (l:Nat):TB Src :=
  gMul (B.getD (keccakPi l) default) (R (rho l)) z >>= fun t1 =>
  gDot t1 ((List.range 5).map fun y =>
    (B.getD (keccakPi ((l % 5 + 1) % 5 + 5 * y)) default,R (rho ((l % 5 + 1) % 5 + 5 * y)))) >>= fun t2 =>
  gDot t2 ((List.range 5).map fun y =>
    (B.getD (keccakPi ((l % 5 + 4) % 5 + 5 * y)) default,R ((rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64)))
theorem gLaneForm_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {B:List Src}
    (hB:25≤B.length) (R:Nat→Src) {l:Nat} (hl:l < 25) (n:Nat)
    (h:THold xv V n (gLaneForm z B R l n).2) :
    (gLaneForm z B R l n).1.valF xv V=laneForm (vals xv V B) (fun s => (R s).valF xv V) l:=by
  obtain ⟨g1,h'⟩:=(thold_bind _ _).mp h
  obtain ⟨g2,g3⟩:=(thold_bind _ _).mp h'
  have hp : ∀ x y,x < 5→y < 5→keccakPi (x + 5 * y) < B.length:=fun x y hx hy =>
    lt_of_lt_of_le (kPi_lt _ (by (clear * - hx hy; omega))) hB
  rw [gLaneForm,tb_bind,tb_bind,gDot_spec _ _ _ g3,gDot_spec _ _ _ g2,gMul_spec g1,hz,add_zero,
    laneForm,sumE_eq_sum,sumE_eq_sum,getD_vals _ (lt_of_lt_of_le (kPi_lt _ hl) hB)]
  simp only [List.map_map,Function.comp_def]
  congr 2
  · congr 1
    apply List.map_congr_left
    intro y hy
    rw [getD_vals _ (hp _ _ (Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))) (List.mem_range.mp hy))]
  · apply List.map_congr_left
    intro y hy
    rw [getD_vals _ (hp _ _ (Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))) (List.mem_range.mp hy))]
def gFlip (z:Src) (B A:List Src) (i:Nat):TB Src :=
  gLaneForm z B (fun s => A.getD ((iotaPos i + s) % 64) default) 0
theorem gFlip_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) {B A:List Src}
    (hB:25≤B.length) (hA:A.length=64) (i n:Nat) (h:THold xv V n (gFlip z B A i n).2) :
    (gFlip z B A i n).1.valF xv V=flipForm (vals xv V B) (fun s => (vals xv V A).getD s 0) i:=by
  rw [gFlip,gLaneForm_spec hz hB _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)) n h,flipForm]
  congr 1
  funext s
  rw [getD_vals _ (by rw [hA]; exact Nat.mod_lt _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)))]
def gLaneW (eL:List Src) (beta:Src):TB (List Src) :=
  mapTB (fun l => gMul beta (eL.getD (keccakAlong (64 * l) 3 / 64) default)
    (eL.getD (keccakAlong (64 * l) 4 / 64) default) >>= fun u => gMul beta u (eL.getD l default)) (List.range 25)
theorem along_lt : ∀ l < 25,keccakAlong (64 * l) 3 / 64 < 25∧keccakAlong (64 * l) 4 / 64 < 25:=by decide
theorem gLaneW_spec {xv:Src→FE} {V:Nat→FE} {eL:List Src} (hL:25≤eL.length) (beta:Src) (n:Nat)
    (h:THold xv V n (gLaneW eL beta n).2) :
    vals xv V (gLaneW eL beta n).1=(List.range 25).map fun l => (vals xv V eL).getD l 0 + beta.valF xv V *
      ((vals xv V eL).getD (keccakAlong (64 * l) 4 / 64) 0 + beta.valF xv V *
        (vals xv V eL).getD (keccakAlong (64 * l) 3 / 64) 0):=by
  refine forall₂_map_eq (mapTB_spec_mem (P:=fun l v => v=_) _ (fun l hl m hm => ?_) n h)
  have hl':=List.mem_range.mp hl
  obtain ⟨g1,g2⟩:=(thold_bind _ _).mp hm
  rw [tb_bind,gMul_spec g2,gMul_spec g1,getD_vals (i:=l) eL (by (clear * - hL hl'; omega)),
    getD_vals (i:=keccakAlong (64 * l) 3 / 64) eL (lt_of_lt_of_le (along_lt l hl').1 hL),
    getD_vals (i:=keccakAlong (64 * l) 4 / 64) eL (lt_of_lt_of_le (along_lt l hl').2 hL)]
  ring
def gIndexStep (z:Src) (k:Nat) (acc r:Src):TB Src :=
  gScale (1 + FK.x ^ (2 ^ k)) r >>= fun u => gOne u >>= fun w => gMul acc w z
theorem gIndexStep_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) (k:Nat) (acc r:Src)
    (n:Nat) (h:THold xv V n (gIndexStep z k acc r n).2) :
    (gIndexStep z k acc r n).1.valF xv V=acc.valF xv V * (1 + r.valF xv V * (1 + gen ^ (2 ^ k))):=by
  obtain ⟨g1,h⟩:=(thold_bind _ _).mp h
  obtain ⟨g2,g3⟩:=(thold_bind _ _).mp h
  rw [gIndexStep,tb_bind,tb_bind,gMul_spec g3,gOne_spec g2,gScale_spec g1,hz,add_zero,
    show FE.ofK (1 + FK.x ^ 2 ^ k)=1 + gen ^ 2 ^ k by
      show FE.ofKRingHom (1 + FK.x ^ 2 ^ k)=_
      rw [map_add,map_pow,map_one]; rfl]
  ring
def gIndex (z:Src):Nat→Src→List Src→TB Src
  | _,acc,[] => pure acc
  | k,acc,r :: rs => gIndexStep z k acc r >>= fun acc' => gIndex z (k + 1) acc' rs
theorem gIndex_spec {xv:Src→FE} {V:Nat→FE} {z:Src} (hz:z.valF xv V=0) :
    ∀ (rs:List Src) (k:Nat) (acc:Src) (n:Nat),THold xv V n (gIndex z k acc rs n).2 →
      (gIndex z k acc rs n).1.valF xv V=indexMleFrom (gen ^ (2 ^ k)) (vals xv V rs) (acc.valF xv V)
  | [],k,acc,n,_ => rfl
  | r :: rs,k,acc,n,h => by
    obtain ⟨g1,g2⟩:=(thold_bind _ _).mp h
    have e1:=gIndexStep_spec hz k acc r n g1
    have e2:=gIndex_spec hz rs (k + 1) _ _ g2
    rw [e1] at e2
    have hp:(gen ^ (2 ^ k)) ^ 2=gen ^ (2 ^ (k + 1)):=by rw [← pow_mul,pow_succ]
    show (gIndex z (k + 1) (gIndexStep z k acc r n).1 rs (n + (gIndexStep z k acc r n).2.length)).1.valF xv V=_
    rw [e2]
    simp only [vals,List.map_cons,indexMleFrom,hp]
end Lvm.Q1
end
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop
structure LCfg where
  P:Nat
  q:Nat
  cst:Nat
  cb:Nat
def LCfg.str (c:LCfg):Nat:=366 + 15 * (c.P + 1)
def LCfg.C (c:LCfg):Nat:=57 + c.P
def LCfg.pv (c:LCfg) (j:Nat):Src := .prev (c.cb + j)
def LCfg.k (c:LCfg) (j:Nat):Src := .ext ⟨.K,c.cst + j,[16]⟩
def gCopy (a:Src):TB Src:=gLin 0 0 a a
def layerTB (c:LCfg):TB Unit :=
  let str:=[c.str]
  let value:=c.pv 0
  let mu:=(List.range 16).map fun i => c.pv (1 + i)
  let kappa:=c.pv 17
  let point:=(List.range (c.P + 1)).map fun i => c.pv (18 + i)
  let B:=(List.range 25).map fun l => c.pv (19 + c.P + l)
  let a:=(List.range 6).map fun i => c.pv (44 + c.P + i)
  let flips:=(List.range 7).map fun i => c.pv (50 + c.P + i)
  let q:=c.q
  gZero (.ext ⟨.K,q,str⟩) >>= fun z => gOne z >>= fun one =>
  mapTB (fun k => gLoad (q + 3 * k) str) (List.range productBits) >>= fun prod =>
  gLoad (q + 141) str >>= fun s =>
  gProj z rmfeProject mu prod >>= fun proj =>
  gOne (point.getD c.P default) >>= fun seg0 =>
  gDot z ((List.range 7).map fun i => (c.k i,flips.getD i default)) >>= fun in0 =>
  gDot z ((List.range 7).map fun i => (c.k (7 + i),flips.getD i default)) >>= fun in1 =>
  gDot z [(seg0,in0),(point.getD c.P default,in1)] >>= fun iota =>
  gMul iota kappa proj >>= fun e1 => gAdd e1 value >>= fun e1' => gAssert e1' (c.k 15) >>= fun _ =>
  gInst z one s rmfeEmbed >>= fun mk =>
  gHorner s (prod.getD 46 default) ((List.range 46).reverse.map fun k => prod.getD k default) >>= fun v0 =>
  gPackRounds z str (q + 150) point v0 one >>= fun pk =>
  gLocalRounds str 11 (q + 150 + 15 * (c.P + 1)) pk.1 >>= fun lc =>
  let q3:=q + 348 + 15 * (c.P + 1)
  mapTB (fun k => gLoad (q3 + 3 * k) str) (List.range 3) >>= fun t =>
  gLoad (q3 + 9) str >>= fun beta =>
  gEqTab z [one] (lc.2.take 3) >>= fun tbLo => gEqTab z [one] ((lc.2.drop 3).take 3) >>= fun tbHi =>
  gEqTab z [one] (a.take 3) >>= fun taLo => gEqTab z [one] (a.drop 3) >>= fun taHi =>
  gEqTab z [one] (lc.2.drop 6) >>= fun eL =>
  mapTB (gLowTab z taLo tbLo 0) (List.range 8) >>= fun L0 =>
  mapTB (gLowTab z taLo tbLo 1) (List.range 8) >>= fun L1 =>
  mapTB (gHighTab z taHi tbHi) (List.range 8) >>= fun H =>
  mapTB (gShift z L0 L1 H) (List.range 64) >>= fun sh =>
  gSumMap z 25 (fun l => gLaneForm z B (fun r => sh.getD r default) l >>= fun lf =>
    gMul (eL.getD l default) lf z) >>= fun Wk =>
  gSumMap z 25 (fun l => gMul (eL.getD l default) (B.getD l default) z) >>= fun dfB =>
  gIndex z 0 one (lc.2.take 6) >>= fun idx => gMul dfB idx z >>= fun Wf =>
  gAdd Wf Wk >>= fun d => gMul (c.k 14) d Wk >>= fun W =>
  gMul mk.2 (t.getD 0 default) z >>= fun kt0 => gAdd mk.2 (t.getD 1 default) >>= fun k1 =>
  gMul k1 (t.getD 2 default) kt0 >>= fun m => gMul pk.2.1 W z >>= fun sw => gMul sw m lc.1 >>= fun e2 =>
  gAssert e2 (c.k 15) >>= fun _ =>
  gMul beta (t.getD 2 default) (t.getD 1 default) >>= fun tt => gMul beta tt (t.getD 0 default) >>= fun v' =>
  gLaneW eL beta >>= fun B' =>
  gEqTab z [one] (lc.2.take 6) >>= fun A' =>
  mapTB (gFlip z B' A') (List.range 7) >>= fun fl =>
  mapTB gCopy ([v'] ++ mk.1 ++ [mk.2] ++ pk.2.2 ++ B' ++ lc.2.take 6 ++ fl) >>= fun _ => pure ()
end Lvm.Q1
end

-- LvmQKeccakGkr.lean
section
set_option autoImplicit false
namespace Lvm.Q1
open Lvm Lvm.Loop Lvm.Loop.Build
def gkS (c:Cell):Src := .ext c.addr
def Src.gkOut (o:LoopOut):Src→Src
  | .loc n => .ext (o.cell n 0).addr
  | s => s
def Src.gkCell (o:LoopOut):Src→Cell
  | .loc n => o.cell n 0
  | .ext a => ⟨a.ty,a.base⟩
  | .prev _ => default
def relocS (q cst:Nat):Src→Src
  | .ext ⟨τ,b,[s]⟩ => if s=16 then .ext ⟨τ,cst + b,[s]⟩ else .ext ⟨τ,q + b,[s]⟩
  | x => x
def relocI (q cst:Nat) (i:Ins):Ins:=⟨i.op,i.ty,i.args.map (relocS q cst)⟩
def cbOf (P:Nat):Nat:=(layerTB ⟨P,0,0,0⟩ 0).2.length - (57 + P)
def lay0 (P:Nat):LCfg:=⟨P,0,0,cbOf P⟩
def layIns (P:Nat):List Ins:=(layerTB (lay0 P) 0).2
def layTpl (P q cst:Nat):List LRow:=tplOf ((layIns P).map (relocI q cst))
def layOk (P:Nat):Bool :=
  (layIns P).length == cbOf P + (57 + P) &&
  (layIns P).all (fun i => i.op != .assert0 || i.args.getD 1 default == (lay0 P).k 15) &&
  ((layIns P).drop (cbOf P)).all fun i => i.ty == .E && i.op != .assert0
def rcK (rc:UInt64) (i:Nat):FK:=if rc.toNat.testBit (iotaPos i) then 1 else 0
def cstK (jf j:Nat):FK :=
  if 12≤jf then 0
  else if j < 7 then rcK (keccakRC.getD (gkrDepth * 1 - jf - 1) 0) j
  else if j < 14 then rcK (keccakRC.getD (gkrDepth * 2 - jf - 1) 0) (j - 7)
  else if jf=0 then 1 else 0
def cstI (b:Src) (t:Nat):Ins :=
  if t % 16=15 then ⟨.lin (if t / 16 < 12 then 0 else 1) 0,.K,[b,b]⟩
  else ⟨.lin 1 (cstK (t / 16) (t % 16)),.K,[b,b]⟩
def cstIns (b:Src):List Ins:=(List.range 256).map (cstI b)
structure PreOut where
  com:Src
  seg:Src
  lanes:List Src
  carried:List Src
def preTB (P qs:Nat) (inst out:Nat→Src) (b:Src):TB PreOut :=
  gZero b >>= fun z => gOne z >>= fun one =>
  gLoad qs [] >>= fun seg =>
  mapTB (fun k => gLoad (qs + 9 * (k + 1)) []) (List.range 5) >>= fun lp =>
  gLoad (qs + 54) [] >>= fun com =>
  gEqTab z [one] lp >>= fun lanes =>
  gDot z ((List.range 25).map fun l => (lanes.getD l default,out l)) >>= fun dt =>
  gMul seg dt com >>= fun v0 =>
  gEqTab z [one] ((List.range 4).map inst) >>= fun mu =>
  mapTB (fun i => gScale (FK.x ^ iotaPos i) (lanes.getD 0 default)) (List.range 7) >>= fun fl =>
  pure ⟨com,seg,lanes,[v0] ++ mu ++ [one] ++ (List.range P).map (fun i => inst (4 + i)) ++ [seg] ++
    lanes.take 25 ++ List.replicate 6 z ++ fl⟩
def cpIns (l:List Src):List Ins:=l.map fun a => linI 0 0 a a
structure Fin1Out where
  z:Src
  one:Src
  word:Src
  sl:List Src
  e3:List Src
  ea:List Src
def fin1TB (qO:Nat) (b:Src) (slot1 slot3 aF:List Src) (seg val1:Src) (lanes:List Src):TB Fin1Out :=
  mapTB (fun k => gLoad (qO + 243 + 3 * (k % 64)) []) (List.range 128) >>= fun sl =>
  gZero b >>= fun z => gOne z >>= fun one =>
  gLoad (qO + 90) [] >>= fun word =>
  gEqTab z [one] slot1 >>= fun e1 =>
  gDot z ((List.range 25).map fun l => (e1.getD (25 + l) default,lanes.getD l default)) >>= fun wc =>
  gOne seg >>= fun f =>
  gMul wc f z >>= fun w =>
  gMul w word val1 >>= fun t =>
  gAssert t b >>= fun _ =>
  gEqTab z [one] slot3 >>= fun e3 =>
  gEqTab z [one] aF >>= fun ea =>
  pure ⟨z,one,word,sl,e3,ea⟩
def rotIns (ea:List Src) (sb:Nat) (z:Src):List Ins :=
  (List.range 64).map fun w =>
    mulI (ea.getD w default) (.ext ⟨.E,sb + w,[1]⟩) (if w=0 then z else .loc (w - 1))
def gFoldPairs (z r1 r:Src):List Src→TB (List Src)
  | a :: b :: rest => gMul b r z >>= fun t => gMul a r1 t >>= fun x =>
      gFoldPairs z r1 r rest >>= fun xs => pure (x :: xs)
  | _ => pure []
def gMle (z:Src):List Src→List Src→TB Src
  | cur,[] => pure (cur.headD z)
  | cur,r :: rs => gOne r >>= fun r1 => gFoldPairs z r1 r cur >>= fun nxt => gMle z nxt rs
def fin2TB (b z:Src) (B:List Src) (R:Nat→Src) (e3:List Src) (x:Src) (mu low:List Src)
    (val3:Src):TB Unit :=
  gOne x >>= fun x1 =>
  gSumMap z 25 (fun l => gLaneForm z B R l >>= fun lf => gMul (e3.getD l default) x1 z >>= fun u =>
    gMul (e3.getD (25 + l) default) x u >>= fun u' => gMul u' lf z) >>= fun tot =>
  gMle z mu low >>= fun mle =>
  gMul mle tot val3 >>= fun t => gAssert t b
structure GkrOut where
  wordPoint:List Cell
  word:Cell
  slicePoint:List Cell
  slices:List Cell
def GkrOut.vals (o:GkrOut) (M:Mem):KeccakOut :=
  ⟨o.wordPoint.map (Cell.val M),o.word.val M,o.slicePoint.map (Cell.val M),o.slices.map (Cell.val M)⟩
def gkrQO (P qs:Nat):Nat:=qs + 57 + 12 * (lay0 P).str
def gkrEnd (P qs:Nat):Nat:=gkrQO P qs + 435
def gkrGadget (P qs:Nat) (inst out:Nat→Cell) (b:Cell):BM GkrOut :=
  getPtr >>= fun p =>
  loop [] (tplOf (cstIns (gkS b))) >>= fun _ =>
  loop [] (tplOf (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F:=(preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loop [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loop [4] (layTpl P (qs + 57) p.k) >>= fun lay =>
  let cb:=cbOf P
  let qO:=gkrQO P qs
  scGadget 3 2 qO .plain (F.com.gkCell pre) >>= fun sc1 =>
  scGadget 2 2 (qO + 93) .plain (lay.cell cb 11) >>= fun sc2 =>
  scGadget 3 2 (qO + 153) .plain (sc2.cell 5 3) >>= fun sc3 =>
  let G:=fin1TB qO (gkS b) ((List.range 6).map fun i => gkS (sc1.cell 2 i))
    ((List.range 6).map fun i => gkS (sc3.cell 2 i)) ((List.range 6).map fun i => gkS (lay.cell (cb + 44 + P + i) 11))
    (F.seg.gkOut pre) (gkS (sc1.cell 5 5)) (F.lanes.map (Src.gkOut pre))
  loop [] (tplOf (G 0).2) >>= fun f1 =>
  loop [6] (tplOf (rotIns ((G 0).1.ea.map (Src.gkOut f1)) f1.p.e ((G 0).1.z.gkOut f1))) >>= fun rot =>
  loop [] (tplOf (fin2TB (gkS b) ((G 0).1.z.gkOut f1)
    ((List.range 25).map fun l => gkS (lay.cell (cb + 19 + P + l) 11))
    (fun s => gkS (rot.cell 63 ((64 - s) % 64))) ((G 0).1.e3.map (Src.gkOut f1))
    (gkS (lay.cell (cb + 18 + P) 11)) ((List.range 16).map fun i => gkS (lay.cell (cb + 1 + i) 11))
    ((List.range 4).map fun i => gkS (sc2.cell 2 i)) (gkS (sc3.cell 5 5)) 0).2) >>= fun _ =>
  pure ⟨(List.range (P + 4)).map inst ++ (List.range 6).map (fun i => sc1.cell 2 i),
    (G 0).1.word.gkCell f1,
    (List.range 4).map (fun i => sc2.cell 2 i) ++ (List.range P).map (fun i => lay.cell (cb + 18 + i) 11) ++
      (List.range 6).map (fun i => sc3.cell 2 i),
    (List.range 64).map fun k => ((G 0).1.sl.getD k default).gkCell f1⟩
def cstKT (jf j:Nat):FK :=
  if tapeDepth≤jf then 0
  else if j < 7 then rcK (keccakRC.getD (tapeDepth - jf - 1) 0) j
  else if j < 14 then rcK (keccakRC.getD (tapeDepth - jf - 1) 0) (j - 7)
  else if jf=0 then 1 else 0
def cstIT (b:Src) (t:Nat):Ins :=
  if t % 16=15 then ⟨.lin 0 0,.K,[b,b]⟩
  else ⟨.lin 1 (cstKT (t / 16) (t % 16)),.K,[b,b]⟩
def cstInsT (b:Src):List Ins:=(List.range (16 * tapeDepth)).map (cstIT b)
def preTBT (P qs:Nat) (inst out:Nat→Src) (b:Src):TB PreOut :=
  gZero b >>= fun z => gOne z >>= fun one =>
  mapTB (fun k => gLoad (qs + 9 * k) []) (List.range 5) >>= fun lp =>
  gEqTab z [one] lp >>= fun lanes =>
  gDot z ((List.range 25).map fun l => (lanes.getD l default,out l)) >>= fun v0 =>
  gEqTab z [one] ((List.range 4).map inst) >>= fun mu =>
  mapTB (fun i => gScale (FK.x ^ iotaPos i) (lanes.getD 0 default)) (List.range 7) >>= fun fl =>
  pure ⟨z,z,lanes,[v0] ++ mu ++ [one] ++ (List.range (P + 1)).map (fun i => inst (4 + i)) ++
    lanes.take 25 ++ List.replicate 6 z ++ fl⟩
def tapeQ (qs:Nat):Nat:=qs + 45
structure TapeOut where
  cv:Nat→Cell
def tapeGadget (P qs:Nat) (inst out:Nat→Cell) (b:Cell):BM TapeOut :=
  getPtr >>= fun p =>
  loop [] (tplOf (cstInsT (gkS b))) >>= fun _ =>
  loop [] (tplOf (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F:=(preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loop [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loop [4] (layTpl P (tapeQ qs) p.k) >>= fun _ =>
  loop [3] (layTpl P (tapeQ qs + 16 * (lay0 P).str) (p.k + 16 * 16)) >>= fun lay =>
  pure ⟨fun j => lay.cell (cbOf P + j) 7⟩
def layerTBT (pr em:List Nat) (c:LCfg):TB Unit :=
  let str:=[c.str]
  let value:=c.pv 0
  let mu:=(List.range 16).map fun i => c.pv (1 + i)
  let kappa:=c.pv 17
  let point:=(List.range (c.P + 1)).map fun i => c.pv (18 + i)
  let B:=(List.range 25).map fun l => c.pv (19 + c.P + l)
  let a:=(List.range 6).map fun i => c.pv (44 + c.P + i)
  let flips:=(List.range 7).map fun i => c.pv (50 + c.P + i)
  let q:=c.q
  gZero (.ext ⟨.K,q,str⟩) >>= fun z => gOne z >>= fun one =>
  mapTB (fun k => gLoad (q + 3 * k) str) (List.range productBits) >>= fun prod =>
  gLoad (q + 141) str >>= fun s =>
  gProj z pr mu prod >>= fun proj =>
  gOne (point.getD c.P default) >>= fun seg0 =>
  gDot z ((List.range 7).map fun i => (c.k i,flips.getD i default)) >>= fun in0 =>
  gDot z ((List.range 7).map fun i => (c.k (7 + i),flips.getD i default)) >>= fun in1 =>
  gDot z [(seg0,in0),(point.getD c.P default,in1)] >>= fun iota =>
  gMul iota kappa proj >>= fun e1 => gAdd e1 value >>= fun e1' => gAssert e1' (c.k 15) >>= fun _ =>
  gInst z one s em >>= fun mk =>
  gHorner s (prod.getD 46 default) ((List.range 46).reverse.map fun k => prod.getD k default) >>= fun v0 =>
  gPackRounds z str (q + 150) point v0 one >>= fun pk =>
  gLocalRounds str 11 (q + 150 + 15 * (c.P + 1)) pk.1 >>= fun lc =>
  let q3:=q + 348 + 15 * (c.P + 1)
  mapTB (fun k => gLoad (q3 + 3 * k) str) (List.range 3) >>= fun t =>
  gLoad (q3 + 9) str >>= fun beta =>
  gEqTab z [one] (lc.2.take 3) >>= fun tbLo => gEqTab z [one] ((lc.2.drop 3).take 3) >>= fun tbHi =>
  gEqTab z [one] (a.take 3) >>= fun taLo => gEqTab z [one] (a.drop 3) >>= fun taHi =>
  gEqTab z [one] (lc.2.drop 6) >>= fun eL =>
  mapTB (gLowTab z taLo tbLo 0) (List.range 8) >>= fun L0 =>
  mapTB (gLowTab z taLo tbLo 1) (List.range 8) >>= fun L1 =>
  mapTB (gHighTab z taHi tbHi) (List.range 8) >>= fun H =>
  mapTB (gShift z L0 L1 H) (List.range 64) >>= fun sh =>
  gSumMap z 25 (fun l => gLaneForm z B (fun r => sh.getD r default) l >>= fun lf =>
    gMul (eL.getD l default) lf z) >>= fun Wk =>
  gSumMap z 25 (fun l => gMul (eL.getD l default) (B.getD l default) z) >>= fun dfB =>
  gIndex z 0 one (lc.2.take 6) >>= fun idx => gMul dfB idx z >>= fun Wf =>
  gAdd Wf Wk >>= fun d => gMul (c.k 14) d Wk >>= fun W =>
  gMul mk.2 (t.getD 0 default) z >>= fun kt0 => gAdd mk.2 (t.getD 1 default) >>= fun k1 =>
  gMul k1 (t.getD 2 default) kt0 >>= fun m => gMul pk.2.1 W z >>= fun sw => gMul sw m lc.1 >>= fun e2 =>
  gAssert e2 (c.k 15) >>= fun _ =>
  gMul beta (t.getD 2 default) (t.getD 1 default) >>= fun tt => gMul beta tt (t.getD 0 default) >>= fun v' =>
  gLaneW eL beta >>= fun B' =>
  gEqTab z [one] (lc.2.take 6) >>= fun A' =>
  mapTB (gFlip z B' A') (List.range 7) >>= fun fl =>
  mapTB gCopy ([v'] ++ mk.1 ++ [mk.2] ++ pk.2.2 ++ B' ++ lc.2.take 6 ++ fl) >>= fun _ => pure ()
theorem layerTB_eq_tbl:layerTB=layerTBT rmfeProject rmfeEmbed:=rfl
def cbOfT (T:LCfg→TB Unit) (P:Nat):Nat:=(T ⟨P,0,0,0⟩ 0).2.length - (57 + P)
def lay0T (T:LCfg→TB Unit) (P:Nat):LCfg:=⟨P,0,0,cbOfT T P⟩
def layInsT (T:LCfg→TB Unit) (P:Nat):List Ins:=(T (lay0T T P) 0).2
def layOkT (T:LCfg→TB Unit) (P:Nat):Bool :=
  (layInsT T P).length == cbOfT T P + (57 + P) &&
  (layInsT T P).all (fun i => i.op != .assert0 || i.args.getD 1 default == (lay0T T P).k 15) &&
  ((layInsT T P).drop (cbOfT T P)).all fun i => i.ty == .E && i.op != .assert0
theorem layOk_eq_T (P:Nat):layOk P=layOkT layerTB P:=rfl
theorem layOk_eq_lit (P:Nat):layOk P=layOkT (layerTBT projLit embedLit) P:=by
  rw [layOk_eq_T,layerTB_eq_tbl,rmfeProject_eq,rmfeEmbed_eq]
def mapTBF {α:Type} (f:α→TB Src):List α→TB (List Src)
  | [] => fun _ => ([],[])
  | a :: as => fun n =>
    let r:=f a n
    let r':=mapTBF f as (n + r.2.length)
    (r.1 :: r'.1,r.2 ++ r'.2)
theorem mapTB_eq_F {α:Type} : @mapTB α = @mapTBF α:=by
  funext f l n
  induction l generalizing n with
  | nil => rfl
  | cons a as ih => simp only [mapTB,mapTBF,tb_bind,tb_pure,ih,List.append_nil]
def gPowersF (z s:Src):Src→Nat→TB (List Src)
  | _,0 => fun _ => ([],[])
  | acc,k + 1 => fun n =>
    let r:=gMul acc s z n
    let r':=gPowersF z s r.1 k (n + r.2.length)
    (acc :: r'.1,r.2 ++ r'.2)
theorem gPowers_eq_F (z s:Src) : ∀ (acc:Src) (k:Nat),gPowers z s acc k=gPowersF z s acc k
  | _,0 => rfl
  | acc,k + 1 => by
    funext n
    simp only [gPowers,gPowersF,tb_bind,tb_pure,gPowers_eq_F z s _ k,List.append_nil]
def gSumMapF (z:Src) (k:Nat) (f:Nat→TB Src):TB Src :=
  mapTBF f (List.range k) >>= fun ts => gSum z ts
theorem gSumMap_eq_F:gSumMap=gSumMapF:=by
  funext z k f; simp only [gSumMap,gSumMapF,mapTB_eq_F]
def gProjF (z:Src) (masks:List Nat) (mu prod:List Src):TB Src :=
  gSumMapF z prod.length fun c => gSum z (projSrcs masks mu c) >>= fun P => gMul P (prod.getD c default) z
theorem gProj_eq_F:gProj=gProjF:=by
  funext z masks mu prod; simp only [gProj,gProjF,gSumMap_eq_F]
def gInstF (z one s:Src) (embs:List Nat):TB (List Src × Src) :=
  gPowersF z s one embedBits >>= fun pw => mapTBF (fun e => gSum z (embSrcs pw e)) embs >>= fun mu =>
    gSum z mu >>= fun kappa => pure (mu,kappa)
theorem gInst_eq_F:gInst=gInstF:=by
  funext z one s embs; simp only [gInst,gInstF,gPowers_eq_F,mapTB_eq_F]
def gEqStepF (z:Src) (tab:List Src) (r:Src):TB (List Src) :=
  gOne r >>= fun r1 => mapTBF (fun e => gMul e r1 z) tab >>= fun lo =>
    mapTBF (fun e => gMul e r z) tab >>= fun hi => pure (lo ++ hi)
def gEqTabF (z:Src):List Src→List Src→TB (List Src)
  | tab,[] => pure tab
  | tab,r :: rs => gEqStepF z tab r >>= fun t => gEqTabF z t rs
theorem gEqTab_eq_F (z:Src) : ∀ (tab pt:List Src),gEqTab z tab pt=gEqTabF z tab pt
  | _,[] => rfl
  | tab,r :: rs => by
    have e:gEqStep z tab r=gEqStepF z tab r:=by simp only [gEqStep,gEqStepF,mapTB_eq_F]
    simp only [gEqTab,gEqTabF,e,gEqTab_eq_F z _ rs]
def gLowTabF (z:Src) (ta tb:List Src) (c rl:Nat):TB Src :=
  gSumMapF z 8 fun zz => if (zz + rl) / 8=c then gMul (tb.getD zz default) (ta.getD ((zz + rl) % 8) default) z
    else pure z
theorem gLowTab_eq_F:gLowTab=gLowTabF:=by
  funext z ta tb c rl; simp only [gLowTab,gLowTabF,gSumMap_eq_F]
def gHighTabF (z:Src) (ta tb:List Src) (k:Nat):TB Src :=
  gSumMapF z 8 fun zz => gMul (tb.getD zz default) (ta.getD ((zz + k) % 8) default) z
theorem gHighTab_eq_F:gHighTab=gHighTabF:=by
  funext z ta tb k; simp only [gHighTab,gHighTabF,gSumMap_eq_F]
def gLaneWF (eL:List Src) (beta:Src):TB (List Src) :=
  mapTBF (fun l => gMul beta (eL.getD (keccakAlong (64 * l) 3 / 64) default)
    (eL.getD (keccakAlong (64 * l) 4 / 64) default) >>= fun u => gMul beta u (eL.getD l default)) (List.range 25)
theorem gLaneW_eq_F:gLaneW=gLaneWF:=by
  funext eL beta; simp only [gLaneW,gLaneWF,mapTB_eq_F]
def layerTBF (pr em:List Nat) (c:LCfg):TB Unit :=
  let str:=[c.str]
  let value:=c.pv 0
  let mu:=(List.range 16).map fun i => c.pv (1 + i)
  let kappa:=c.pv 17
  let point:=(List.range (c.P + 1)).map fun i => c.pv (18 + i)
  let B:=(List.range 25).map fun l => c.pv (19 + c.P + l)
  let a:=(List.range 6).map fun i => c.pv (44 + c.P + i)
  let flips:=(List.range 7).map fun i => c.pv (50 + c.P + i)
  let q:=c.q
  gZero (.ext ⟨.K,q,str⟩) >>= fun z => gOne z >>= fun one =>
  mapTBF (fun k => gLoad (q + 3 * k) str) (List.range productBits) >>= fun prod =>
  gLoad (q + 141) str >>= fun s =>
  gProjF z pr mu prod >>= fun proj =>
  gOne (point.getD c.P default) >>= fun seg0 =>
  gDot z ((List.range 7).map fun i => (c.k i,flips.getD i default)) >>= fun in0 =>
  gDot z ((List.range 7).map fun i => (c.k (7 + i),flips.getD i default)) >>= fun in1 =>
  gDot z [(seg0,in0),(point.getD c.P default,in1)] >>= fun iota =>
  gMul iota kappa proj >>= fun e1 => gAdd e1 value >>= fun e1' => gAssert e1' (c.k 15) >>= fun _ =>
  gInstF z one s em >>= fun mk =>
  gHorner s (prod.getD 46 default) ((List.range 46).reverse.map fun k => prod.getD k default) >>= fun v0 =>
  gPackRounds z str (q + 150) point v0 one >>= fun pk =>
  gLocalRounds str 11 (q + 150 + 15 * (c.P + 1)) pk.1 >>= fun lc =>
  let q3:=q + 348 + 15 * (c.P + 1)
  mapTBF (fun k => gLoad (q3 + 3 * k) str) (List.range 3) >>= fun t =>
  gLoad (q3 + 9) str >>= fun beta =>
  gEqTabF z [one] (lc.2.take 3) >>= fun tbLo => gEqTabF z [one] ((lc.2.drop 3).take 3) >>= fun tbHi =>
  gEqTabF z [one] (a.take 3) >>= fun taLo => gEqTabF z [one] (a.drop 3) >>= fun taHi =>
  gEqTabF z [one] (lc.2.drop 6) >>= fun eL =>
  mapTBF (gLowTabF z taLo tbLo 0) (List.range 8) >>= fun L0 =>
  mapTBF (gLowTabF z taLo tbLo 1) (List.range 8) >>= fun L1 =>
  mapTBF (gHighTabF z taHi tbHi) (List.range 8) >>= fun H =>
  mapTBF (gShift z L0 L1 H) (List.range 64) >>= fun sh =>
  gSumMapF z 25 (fun l => gLaneForm z B (fun r => sh.getD r default) l >>= fun lf =>
    gMul (eL.getD l default) lf z) >>= fun Wk =>
  gSumMapF z 25 (fun l => gMul (eL.getD l default) (B.getD l default) z) >>= fun dfB =>
  gIndex z 0 one (lc.2.take 6) >>= fun idx => gMul dfB idx z >>= fun Wf =>
  gAdd Wf Wk >>= fun d => gMul (c.k 14) d Wk >>= fun W =>
  gMul mk.2 (t.getD 0 default) z >>= fun kt0 => gAdd mk.2 (t.getD 1 default) >>= fun k1 =>
  gMul k1 (t.getD 2 default) kt0 >>= fun m => gMul pk.2.1 W z >>= fun sw => gMul sw m lc.1 >>= fun e2 =>
  gAssert e2 (c.k 15) >>= fun _ =>
  gMul beta (t.getD 2 default) (t.getD 1 default) >>= fun tt => gMul beta tt (t.getD 0 default) >>= fun v' =>
  gLaneWF eL beta >>= fun B' =>
  gEqTabF z [one] (lc.2.take 6) >>= fun A' =>
  mapTBF (gFlip z B' A') (List.range 7) >>= fun fl =>
  mapTBF gCopy ([v'] ++ mk.1 ++ [mk.2] ++ pk.2.2 ++ B' ++ lc.2.take 6 ++ fl) >>= fun _ => pure ()
theorem layerTBT_eq_F:layerTBT=layerTBF:=by
  funext pr em c
  simp only [layerTBT,layerTBF,mapTB_eq_F,gProj_eq_F,gInst_eq_F,gEqTab_eq_F,gLowTab_eq_F,gHighTab_eq_F,
    gSumMap_eq_F,gLaneW_eq_F]
def lenR {α:Type} (l:List α):Nat:=List.rec 0 (fun _ _ n => n + 1) l
def allR {α:Type} (p:α→Bool) (l:List α):Bool:=List.rec true (fun a _ r => p a && r) l
def dropR {α:Type}:Nat→List α→List α
  | 0,l => l
  | n + 1,l => List.rec [] (fun _ t _ => dropR n t) l
theorem lenR_eq {α:Type} (l:List α):lenR l=l.length:=by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· + 1) ih
theorem allR_eq {α:Type} (p:α→Bool) (l:List α):allR p l=l.all p:=by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (p a && ·) ih).trans (List.all_cons).symm
theorem dropR_eq {α:Type} : ∀ (n:Nat) (l:List α),dropR n l=l.drop n
  | 0,_ => rfl
  | _ + 1,[] => rfl
  | n + 1,_ :: t => dropR_eq n t
def cbOfTR (T:LCfg→TB Unit) (P:Nat):Nat:=lenR (T ⟨P,0,0,0⟩ 0).2 - (57 + P)
def layOkTR (T:LCfg→TB Unit) (P:Nat):Bool :=
  lenR (T ⟨P,0,0,cbOfTR T P⟩ 0).2 == cbOfTR T P + (57 + P) &&
  allR (fun i => i.op != .assert0 || i.args.getD 1 default == (LCfg.mk P 0 0 (cbOfTR T P)).k 15)
    (T ⟨P,0,0,cbOfTR T P⟩ 0).2 &&
  allR (fun i => i.ty == .E && i.op != .assert0) (dropR (cbOfTR T P) (T ⟨P,0,0,cbOfTR T P⟩ 0).2)
theorem layOkT_eq_R (T:LCfg→TB Unit) (P:Nat):layOkT T P=layOkTR T P:=by
  simp only [layOkT,layOkTR,layInsT,lay0T,cbOfT,cbOfTR,lenR_eq,allR_eq,dropR_eq]
theorem layOk_11:layOk 11=true:=by rw [layOk_eq_lit,layerTBT_eq_F,layOkT_eq_R]; decide +kernel
theorem layOk_10:layOk 10=true:=by rw [layOk_eq_lit,layerTBT_eq_F,layOkT_eq_R]; decide +kernel
end Lvm.Q1
end
