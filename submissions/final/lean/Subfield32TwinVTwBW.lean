import Subfield32Spec
import Subfield32Domain
import Lvm6VTwO2
import Lvm6VM2W
import Lvm6VTwBProg
import Subfield32Good
import Lvm6VTwO
import Lvm6VS1Wh
import Lvm6VTwThr

section
-- Subfield32TwinVM2W
section
-- Subfield32TwinVS1Wh
section
-- Subfield32TwinFVTwin
section
-- Subfield32TwinVTwO2
section
-- Subfield32TwinVTwO
section
-- Subfield32Badge
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)

@[inline] def kOfNat (n : ℕ) : FK := ⟨(Lvm6.Subfield32.encode n).toUInt64⟩

@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)

def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]

def rootsN : List FK := rootsUpTo 20

def invRootsN : List FK := rootsN.map (·⁻¹)

def nwFH (a : FK) : List FK := List.zipWith (· * ·) (vanL rootsN a) invRootsN

def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

@[inline] def laneF64 (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (63 - s))
      else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

def valsMidFB (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF64 z π r r.os[(k : ℕ)]?)

def glueFB (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

end Lvm6.Subfield32.Fast

end

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec novelAt bitsToNat)

theorem toBF64_kOfNat (n : ℕ) : FK.toBF64 (kOfNat n) = Lvm6.Subfield32.point n := rfl

theorem vanishingAt_zero' (a : K) : vanishingAt 0 a = a := by simp [vanishingAt]

theorem vanL_spec (a : K) : ∀ (rs : List FK) (i : ℕ) (w : FK),
    (∀ j, j < rs.length → FK.toBF64 (rs.getD j 0) = vanishingAt (i + j) (basisVec (i + j))) →
    FK.toBF64 w = vanishingAt i a →
    ∀ j, j ≤ rs.length → FK.toBF64 ((vanL rs w).getD j 0) = vanishingAt (i + j) a
  | [], i, w, _, hw, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact hw
  | r :: rs, i, w, hr, hw, j, hj => by
    cases j with
    | zero => exact hw
    | succ j =>
      have h0 : FK.toBF64 r = vanishingAt i (basisVec i) := by
        simpa using hr 0 (by simp)
      have hstep : FK.toBF64 (vStep r w) = vanishingAt (i + 1) a := by
        rw [vStep, FK.toBF64_add, FK.toBF64_mul, FK.toBF64_mul, hw, h0, Lvm6.Subfield32.Whir.vanishingAt_succ]
        ring
      have hr' : ∀ j', j' < rs.length →
          FK.toBF64 (rs.getD j' 0) = vanishingAt (i + 1 + j') (basisVec (i + 1 + j')) := by
        intro j' hj'
        have := hr (j' + 1) (by simp; omega)
        rw [List.getD_cons_succ, show i + (j' + 1) = i + 1 + j' by omega] at this
        exact this
      have := vanL_spec a rs (i + 1) (vStep r w) hr' hstep j (by simp at hj; omega)
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

theorem rootsUpTo_spec : ∀ n, (rootsUpTo n).length = n ∧
    ∀ j, j < n → FK.toBF64 ((rootsUpTo n).getD j 0) = vanishingAt j (basisVec j)
  | 0 => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hl, hr⟩ := rootsUpTo_spec n
    refine ⟨by simp [rootsUpTo, hl], fun j hj => ?_⟩
    simp only [rootsUpTo, List.getD_eq_getElem?_getD, List.getElem?_append, hl]
    by_cases hjn : j < n
    · rw [if_pos hjn]
      have := hr j hjn
      rwa [List.getD_eq_getElem?_getD] at this
    · have hj' : j = n := by omega
      subst hj'
      rw [if_neg (lt_irrefl j), Nat.sub_self]
      have := vanL_spec (basisVec j) (rootsUpTo j) 0 (eF j)
        (fun j' hj' => by rw [Nat.zero_add]; exact hr j' (by omega))
        (by rw [vanishingAt_zero']; rfl) j (by omega)
      rw [Nat.zero_add] at this
      simpa using this

def nwF (a : FK) : List FK :=
  let v := vanL rootsN a
  List.ofFn fun i : Fin 20 => v.getD i 0 * invRootsN.getD i 0

theorem nwF_spec (a : FK) (i : ℕ) (hi : i < 20) :
    FK.toBF64 ((nwF a).getD i 0) = normVanishingAt i (FK.toBF64 a) := by
  obtain ⟨hl, hr⟩ := rootsUpTo_spec 20
  have hv := vanL_spec (FK.toBF64 a) rootsN 0 a (fun j hj => by
      rw [Nat.zero_add]; exact hr j (by rw [rootsN, hl] at hj; exact hj))
    (vanishingAt_zero' _).symm i (by rw [rootsN, hl]; omega)
  rw [Nat.zero_add] at hv
  have hinv : invRootsN.getD i 0 = (rootsN.getD i 0)⁻¹ := by
    have hi' : i < rootsN.length := by rw [rootsN, hl]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, invRootsN, List.getElem?_map,
      List.getElem?_eq_getElem hi']
    rfl
  have hn : (nwF a).getD i 0 = (vanL rootsN a).getD i 0 * invRootsN.getD i 0 := by
    show (List.ofFn fun i : Fin 20 => (vanL rootsN a).getD i 0 * invRootsN.getD i 0).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
    rfl
  have hr' : FK.toBF64 (rootsN.getD i 0) = vanishingAt i (basisVec i) := hr i hi
  rw [hn, hinv, FK.toBF64_mul, FK.toBF64_inv, hv, hr', normVanishingAt]

theorem novN_spec (a : FK) (j : ℕ) : ∀ k, k ≤ 20 →
    FK.toBF64 (novN (nwF a) j k) =
      ∏ i ∈ Finset.range k, (if j.testBit i then normVanishingAt i (FK.toBF64 a) else 1)
  | 0, _ => by simp [novN]
  | k + 1, hk => by
    rw [novN, FK.toBF64_mul, novN_spec a j k (by omega), Finset.prod_range_succ]
    congr 1
    by_cases hb : j.testBit k
    · rw [if_pos hb, if_pos hb]; exact nwF_spec a k (by omega)
    · rw [if_neg hb, if_neg hb, FK.toBF64_one]

theorem novN_eq (a : FK) (j k : ℕ) (hk : k ≤ 20) (hj : j < 2 ^ k) :
    FK.toBF64 (novN (nwF a) j k) = novelAt j (FK.toBF64 a) := by
  rw [novN_spec a j k hk, novelAt]
  refine Finset.prod_subset (fun x hx => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))) fun i _ hni => ?_
  have hik : k ≤ i := by simpa using hni
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hik))]
  rfl

theorem highEval_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (hi : List FE2) (a : FK) :
    (Lvm6.Subfield32.Deployed.highF κ ℓ (hi.map FE2.toE2)).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (highEvalF κ ℓ hi (nwF a)) := by
  rw [toE2_ofK', Lvm6.Subfield32.Deployed.highF, Polynomial.eval_mul, Polynomial.eval_finsetSum, highEvalF, toE2_mul',
    toE2_ofK', toE2_sumR, Lvm6.Subfield32.Deployed.vanNF, eval_mapK, Lvm6.Subfield32.Whir.eval_normVanishing, nwF_spec a κ hκ]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs8 : s < 2 ^ 3 := lt_of_lt_of_le (Finset.mem_range.mp hs) (le_trans hℓ (by norm_num))
  rw [Polynomial.eval_mul, Polynomial.eval_C, toE2_mul', toE2_ofK', ← toE2_getD, eval_mapK,
    Lvm6.Subfield32.Whir.eval_novel, novN_eq a s 3 (by norm_num) hs8]

theorem bitsToNat_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.cons b u : Fin (n + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem bitsToNat_zero (u : Fin 0 → Bool) : bitsToNat u = 0 := by simp [bitsToNat]

theorem foldRowE_eq (x : FE2) : ∀ (j : ℕ) {m : ℕ} (rs : List RndF) (L : (Fin (m + j) → Bool) → E2)
    (L' : ℕ → FE2), (∀ v, L v = FE2.toE2 (L' (bitsToNat v))) → ∀ u,
      Lvm6.Subfield32.Deployed.foldRowE (FE2.toE2 x) j (rs.map RndF.dec) L u = FE2.toE2 (foldRowF x j rs L' (bitsToNat u))
  | 0, _, _, _, _, h, u => h u
  | j + 1, m, rs, L, L', h, u => by
    have key : ∀ r : RndF, ∀ v : Fin (m + j) → Bool,
        L (Fin.cons true v) + ((RndF.dec r).α + (RndF.dec r).β * FE2.toE2 x) * L (Fin.cons false v) =
          FE2.toE2 (L' (2 * bitsToNat v + 1) + (r.α + r.β * x) * L' (2 * bitsToNat v)) := by
      intro r v
      rw [h, h, bitsToNat_cons, bitsToNat_cons, toE2_add', toE2_mul', toE2_add', toE2_mul']
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_add, Nat.add_comm 1]
      rfl
    cases rs with
    | nil =>
      exact foldRowE_eq x j []
        (fun v => L (Fin.cons true v) + ((RndF.dec default).α + (RndF.dec default).β * FE2.toE2 x) *
          L (Fin.cons false v))
        (fun n => L' (2 * n + 1) + ((default : RndF).α + (default : RndF).β * x) * L' (2 * n)) (key default) u
    | cons r rs =>
      exact foldRowE_eq x j rs
        (fun v => L (Fin.cons true v) + ((RndF.dec r).α + (RndF.dec r).β * FE2.toE2 x) * L (Fin.cons false v))
        (fun n => L' (2 * n + 1) + (r.α + r.β * x) * L' (2 * n)) (key r) u

def valAtF (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwF a)

theorem domE_eq (h : ℕ) (hh : h ≤ 64) (x : Fin (2 ^ h)) (p : ℕ) (hp : (x : ℕ) = p) :
    Lvm6.Subfield32.Deployed.domE h hh x = FE2.toE2 (FE2.ofK (kOfNat p)) := by
  rw [toE2_ofK', toBF64_kOfNat, ← hp]
  rfl

theorem valsE_eq (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (hκ : κ < 20) (hℓ : ℓ ≤ 8) {t : ℕ}
    (rs : List RndF) (hi : List FE2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t)
    (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Lvm6.Subfield32.Deployed.laneVal z (Lvm6.Subfield32.Deployed.rowAt rows k) s = FE2.toE2 (lane s)) :
    Lvm6.Subfield32.Deployed.valsE z h ℓ κ hh (rs.map RndF.dec) (hi.map FE2.toE2) ps rows k =
      FE2.toE2 (valAtF κ ℓ rs hi p lane) := by
  unfold Lvm6.Subfield32.Deployed.valsE
  simp only [valAtF]
  rw [domE_eq h hh (ps k) p hp, highEval_eq κ ℓ hκ hℓ, foldRowE_eq _ ℓ rs _ lane (fun v => hl _),
    bitsToNat_zero, toE2_sub']

theorem fvE_eq (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List RndF) (ps : Fin t → Fin (2 ^ h))
    (rows : List (List K)) (k : Fin t) (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Lvm6.Subfield32.Deployed.laneVal z (Lvm6.Subfield32.Deployed.rowAt rows k) s = FE2.toE2 (lane s)) :
    Lvm6.Subfield32.Deployed.fvE z h ℓ hh (rs.map RndF.dec) ps rows k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) ℓ rs lane 0) := by
  unfold Lvm6.Subfield32.Deployed.fvE
  rw [domE_eq h hh (ps k) p hp, foldRowE_eq _ ℓ rs _ lane (fun v => hl _), bitsToNat_zero]

theorem laneVal64_eq (z : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Lvm6.Subfield32.Deployed.laneVal z ((r.dec π).getD k []) s = FE2.toE2 (laneF64 z π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · show algebraMap K E2 (([] : List K).getD (63 - s) 0) = FE2.toE2 0
      rw [List.getD_nil, map_zero]
      rfl
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · show algebraMap K E2 _ = FE2.toE2 (FE2.ofK _)
      rw [toE2_ofK', toBF64_rowWordF]

end Lvm6.Subfield32.Fast

end

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem wFolds_eq : ∀ (j : ℕ) {m : ℕ} (rs : List (Lvm6.Whir.Rnd E2)) (w : Lvm6.Subfield32.Deployed.WtE.Wt (m + j)),
    Lvm6.Whir.MA j w.2 → (Lvm6.Whir.wFolds (m := m) Lvm6.Subfield32.Deployed.WtE j rs w).2 = fun y => w.2 (alphasE j rs ++ y)
  | 0, _, _, _, _ => rfl
  | j + 1, m, rs, w, h =>
    (wFolds_eq j (m := m) rs.tail (Lvm6.Subfield32.Deployed.WtE.wFold w (rs.headD default).α) (Lvm6.Whir.MA.fold h _)).trans
      (funext fun _ => (h.1 _ _).symm)

abbrev WR (κ m : ℕ) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + m)) (φ : List FE2 → FE2) : Prop :=
  Lvm6.Subfield32.Deployed.wokE κ m w ∧ ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)

theorem wFolds_val (j : ℕ) {m : ℕ} (rs : List RndF) (w : Lvm6.Subfield32.Deployed.WtE.Wt (m + j)) (φ : List FE2 → FE2)
    (hma : Lvm6.Whir.MA j w.2) (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (x : List FE2) :
    (Lvm6.Whir.wFolds (m := m) Lvm6.Subfield32.Deployed.WtE j (rs.map RndF.dec) w).2 (x.map FE2.toE2) =
      FE2.toE2 (φ (alphasF j rs ++ x)) := by
  rw [wFolds_eq j _ w hma]
  show w.2 (alphasE j (rs.map RndF.dec) ++ x.map FE2.toE2) = _
  rw [alphasE_map, ← List.map_append, hφ]

theorem toE2_prodLF : ∀ (n : ℕ) (a : ℕ → FE2 → FE2) (a' : ℕ → E2 → E2),
    (∀ i, i < n → ∀ X, FE2.toE2 (a i X) = a' i (FE2.toE2 X)) → ∀ y,
      FE2.toE2 (prodLF a n y) = Lvm6.Subfield32.Deployed.prodL a' n (y.map FE2.toE2)
  | 0, _, _, _, _ => toE2_one'
  | n + 1, a, a', h, y => by
    have ih := toE2_prodLF n (fun i => a (i + 1)) (fun i => a' (i + 1))
      (fun i hi X => h (i + 1) (by omega) X)
    cases y with
    | nil =>
      show FE2.toE2 (a 0 0 * prodLF _ n []) = a' 0 0 * Lvm6.Subfield32.Deployed.prodL _ n []
      rw [toE2_mul', h 0 (by omega), ih []]
      rfl
    | cons x y =>
      show FE2.toE2 (a 0 x * prodLF _ n y) = a' 0 (FE2.toE2 x) * Lvm6.Subfield32.Deployed.prodL _ n (y.map FE2.toE2)
      rw [toE2_mul', h 0 (by omega), ih y]

theorem toE2_eqLF (ν : ℕ) (z y : List FE2) :
    FE2.toE2 (eqLF ν z y) = Lvm6.Subfield32.Deployed.eqL (ν := ν) (Lvm6.Whir.gv (z.map FE2.toE2)) (y.map FE2.toE2) :=
  toE2_prodLF ν _ _ (fun i hi X => by
    rw [dif_pos hi, toE2_add', toE2_mul', toE2_mul', toE2_sub', toE2_sub', toE2_one', toE2_getD]
    rfl) y

theorem toE2_colLF (κ p : ℕ) (hκ : κ ≤ 20) (y : List FE2) :
    FE2.toE2 (colLF κ (nwF (kOfNat p)) y) = Lvm6.Subfield32.Deployed.colL κ p (y.map FE2.toE2) :=
  toE2_prodLF κ _ _ (fun i hi X => by
    rw [toE2_add', toE2_sub', toE2_one', FE2.toE2_mulK, nwF_spec _ i (by omega), toBF64_kOfNat]
    rfl) y

theorem toE2_mleLF (κ : ℕ) (s y : List FE2) :
    FE2.toE2 (mleLF κ s y) = Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf κ (s.map FE2.toE2)) (y.map FE2.toE2) := by
  simp only [mleLF, Lvm6.Subfield32.Deployed.mleL, Lvm6.Subfield32.Deployed.msgOf]
  rw [toE2_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [toE2_mul', toE2_getD, toE2_prodLF κ _
    (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) (fun i hi X => ?_) y] <;> try rfl
  rw [dif_pos hi, dif_pos hi]
  by_cases hc : c ⟨i, hi⟩ = true
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, toE2_sub', toE2_one']

def glueF (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Lvm6.Subfield32.Deployed.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Lvm6.Whir.TailOut E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Lvm6.Whir.gv (zv.map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Lvm6.Subfield32.Deployed.wGlueE κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Lvm6.Subfield32.Deployed.eqL o.z (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ, hz, hlam, ← toE2_eqLF (ko + 1) zv x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t,
    ← (toE2_psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1, glueF, toE2_add', toE2_add',
    toE2_mul']

def valsMidF (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtF κ ℓ rs hi (posNF h c qv k) (laneF64 z π r r.os[(k : ℕ)]?)

end Lvm6.Subfield32.Fast

end

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem fpolyEvalF_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Lvm6.Subfield32.Deployed.fpolyE κ ℓ (s.map FE2.toE2) Lvm6.Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalF κ ℓ s (nwF a)) := by
  show (Lvm6.Subfield32.Deployed.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Lvm6.Subfield32.Deployed.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalF, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv κ) _ _
            (fun u => by rw [Lvm6.Subfield32.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Lvm6.Subfield32.Deployed.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Lvm6.Subfield32.Deployed.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < 2 ^ κ := Finset.mem_range.mp hj
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, Lvm6.Subfield32.Whir.eval_novel,
    novN_eq a j κ hκ.le hjk]

end Lvm6.Subfield32.Fast

end

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

theorem nwFH_eq : nwFH = nwF := by
  funext a
  have hl : rootsN.length = 20 := (rootsUpTo_spec 20).1
  have hv : (vanL rootsN a).length = 21 := by rw [vanL_length, hl]
  have hi : invRootsN.length = 20 := by rw [invRootsN, List.length_map, hl]
  apply List.ext_getElem
  · simp only [nwFH, nwF, List.length_zipWith, hv, hi, List.length_ofFn]
    rfl
  · intro i h1 h2
    simp only [nwFH, List.length_zipWith, hv, hi] at h1
    simp only [nwFH, nwF, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (vanL rootsN a).length by omega),
      List.getElem?_eq_getElem (show i < invRootsN.length by omega), Option.getD_some]

def valAtFH (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFH_eq : valAtFH = valAtF := by
  funext κ ℓ rs hi p lane
  simp only [valAtFH, valAtF, nwFH_eq]

def valsMidFH (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFH κ ℓ rs hi (posNF h c qv k) (laneF64 z π r r.os[(k : ℕ)]?)

theorem valsMidFH_eq : valsMidFH = valsMidF := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFH, valsMidF, valAtFH_eq]

def glueFH (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGo (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFH_eq : glueFH = glueF := by
  funext ko t φ zv lam pk y
  simp only [glueFH, glueF, nwFH_eq, colGo_eq]

end Lvm6.Subfield32.Fast

end

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm.M3
open Lvm6.Ty (TInst6 TyInst6)

theorem valAtFB_eq : valAtFB = valAtFH := by
  funext κ ℓ rs hi p lane
  simp only [valAtFB, valAtFH, foldRowFB_eq]

theorem valsMidFB_eq : valsMidFB = valsMidFH := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFB, valsMidFH, valAtFB_eq]

theorem glueFB_eq : glueFB = glueFH := by
  funext ko t φ zv lam pk y
  simp only [glueFB, glueFH, colGoB_eq]

end Lvm6.Subfield32.Fast

end

-- Shape B (`M = 22`, `CONV-CROWN-24`, zero SpongeTranspose): the computable twin of
-- `Lvm6.Subfield32.Deployed.whirPB` (`ladPS` over `ladB`: threshold fold & query groups,
-- two OOD points per mid level at grind 0, folds `[6, 4, 4]`, next widths `[32, 32]`,
-- final level with `260` scalars + bind `.B` + 8 tail sumcheck rounds).

/-!
# Fast twin: the shape-B opening (`CONV-CROWN-24`)

* `ladB_lit`; `padFB` (`Fin 22`), `padDB_map`.
* `TailOut2F`, `ood2Split_gv`, `fTail2`, `tw_tail2`.
* `glueF2`, `wGlueE2_eq`, `gluedCF2`, `gluedC2_eq`.
* `fMidWS`, `tw_midLWS`; `finRowsOKW`, `fFinBWS`, `tw_finB`, `tw_LB1`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`ladB` with literal level parameters**. -/
theorem ladB_lit : Lvm6.Subfield32.Deployed.ladB = .mid Lvm6.Subfield32.Deployed.midB0L (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

/-- The first 22 entries of a word-field list, zero-padded (`padDB` in the word field). -/
def padFB (y : List FE2) : List FE2 := List.ofFn fun i : Fin 22 => y.getD i 0

theorem padDB_map (x : List FE2) : Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2) = (padFB x).map FE2.toE2 :=
  List.ext_getElem (by simp [Lvm6.Subfield32.Deployed.padDB, padFB]) fun i _ _ => by
    simp only [Lvm6.Subfield32.Deployed.padDB, padFB, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

theorem ladPS_claim {n ℓ : ℕ} {lad : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n ℓ} {w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s') fp) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T lad w s) fp := h ▸ H

/-! ## A level's interface with two OOD points -/

/-- A level's interface output with two OOD points in the word field (`zv`: the pair group's `2(ko + 1)` values). -/
structure TailOut2F where
  hi : List FE2
  zv : List FE2
  y : FE2
  y' : FE2
  qv : List FE2
  cSum : FE2

/-- Its value. -/
noncomputable def TailOut2F.dec {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (o : TailOut2F) :
    Lvm6.Whir.TailOut2 E2 L.ko L.t n :=
  ⟨o.hi.map FE2.toE2, Lvm6.Whir.gv (o.zv.map FE2.toE2), Lvm6.Whir.gv ((o.zv.drop (L.ko + 1)).map FE2.toE2),
    FE2.toE2 o.y, FE2.toE2 o.y', Lvm6.Whir.qPos L (o.qv.map FE2.toE2), Lvm6.Whir.qLam L (o.qv.map FE2.toE2),
    FE2.toE2 o.cSum⟩

/-- The pair group's two points are the list's first `ν` values and the next `ν`. -/
theorem ood2Split_gv {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (v : List E2) :
    Lvm6.Whir.ood2Split L (Lvm6.Whir.gv v) = (Lvm6.Whir.gv v, Lvm6.Whir.gv (v.drop (L.ko + 1))) := by
  refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
  show v.getD (L.ko + 1 + i) 0 = (v.drop (L.ko + 1)).getD i 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Query-value combination `λ Σ_{k<t} λ^(k+2) c_k` in `FE2`. -/
def cSumF2 (lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  lam * (psum lam (fun k => cs.getD k 0) t).1

theorem cSumF2_eq (t : ℕ) (lam : FE2) (cs : List FE2) :
    (∑ k : Fin t, FE2.toE2 lam ^ ((k : ℕ) + 3) * FE2.toE2 (cs.getD k 0)) = FE2.toE2 (cSumF2 lam t cs) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0)) t]
  have hs := (toE2_psum lam (fun k => cs.getD k 0) t).1
  have hsum : ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (cs.getD k 0) =
      FE2.toE2 lam * ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (cs.getD k 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [cSumF2, toE2_mul', hs, hsum]

/-- Fast `tailP2 chalE2T`: the high part, the next commitment, the bind, the pair group at `TO` and both values,
the query group at `TQ`, the openings, and the committed scalar combination `cSum` checked against `valsF`. -/
def fTail2 (nh ht wd i TO ko TQ kq t : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOut2F :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT TO ((ko + 1) + ko)) fun zv => VF.bind fReadF fun y => VF.bind fReadF fun y' =>
  VF.bind (VF.bind (fGrpT TQ (kq + 1)) fun qv =>
    VF.bind (fQuery i (psF qv)) fun r => fun π tr => some ((qv, valsF π hi qv r), tr)) fun qr =>
  VF.bind fReadF fun cSum =>
  VF.guard (decide (cSum = cSumF2 (qr.1.getD (kq + 1) 0) t qr.2))
    (VF.pure ⟨hi, zv, y, y', qr.1, cSum⟩)

theorem tw_tail2 {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (ht wd i TO TQ : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (psF : List FE2 → List ℕ)
    (hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos L (qv.map FE2.toE2) k : ℕ)) = psF qv)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2)
    (hv : ∀ π hi qv (r : RowsF) (k : Fin L.t), vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
      FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinF (TailOut2F.dec L) (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ vals)
      (fTail2 L.nh ht wd i TO L.ko TQ L.kq L.t psF valsF) := by
  unfold Lvm6.Whir.tailP2 fTail2
  refine tw_bind (tw_readFs L.nh) fun hi => tw_bind (tw_commit ht wd) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grpT TO _) fun zv => tw_bind tw_readF fun y => tw_bind tw_readF fun y' => ?_
  let relQR : ByteArray → (List FE2 × List FE2) → (List E2 × List (List K)) → Prop := fun _ b a =>
    a.1 = b.1.map FE2.toE2 ∧ ∀ k : Fin L.t,
      vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L a.1) a.2 k = FE2.toE2 (b.2.getD k 0)
  refine tw_bindR (R := relQR) ?_ fun π qr₂ qr₁ hqr => ?_
  · refine twin_bind' (R' := relQR) (fg := fun qv => VF.bind (fQuery i (psF qv)) fun r π tr => some ((qv, valsF π hi qv r), tr))
      (tw_grpT TQ (L.kq + 1)) fun π' qv₂ qv₁ hqv tr => ?_
    subst hqv
    rw [hps qv₂]
    exact twin_bind' (R' := relQR) (fg := fun r π tr => some ((qv₂, valsF π hi qv₂ r), tr))
      (twin_query i (psF qv₂)) (fun π'' r rows hr tr' => by
        subst hr; exact Option.Rel.some ⟨⟨rfl, fun k => hv π'' hi qv₂ r k⟩, rfl⟩) π' tr
  · refine (tw_bind tw_readF fun cSum => tw_guard _ _ ?_ ?_) π
    · have hsum : (∑ k : Fin L.t, (Lvm6.Whir.qLam L qr₁.1) ^ ((k : ℕ) + 3) * vals (hi.map FE2.toE2) (Lvm6.Whir.qPos L qr₁.1) qr₁.2 k) =
          FE2.toE2 (cSumF2 (qr₂.1.getD (L.kq + 1) 0) L.t qr₂.2) := by
        have hlam : Lvm6.Whir.qLam L qr₁.1 = FE2.toE2 (qr₂.1.getD (L.kq + 1) 0) := by
          unfold Lvm6.Whir.qLam; rw [hqr.1, toE2_getD]
        simp_rw [hlam, hqr.2]
        exact cSumF2_eq L.t (qr₂.1.getD (L.kq + 1) 0) qr₂.2
      rw [hsum, decide_eq_true_eq]
      exact ⟨fun h => FE2.toE2_injective h, fun h => h ▸ rfl⟩
    · intro π' tr
      refine Option.Rel.some ⟨?_, rfl⟩
      rw [ood2Split_gv]
      simp only [TailOut2F.dec, hqr.1, List.map_drop]

def glueF2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE2_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Lvm6.Subfield32.Deployed.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Lvm6.Whir.TailOut2 E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Lvm6.Whir.gv (zv.map FE2.toE2))
    (hz' : o.z' = Lvm6.Whir.gv ((zv.drop (ko + 1)).map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Lvm6.Subfield32.Deployed.wGlueE2 κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF2 ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Lvm6.Subfield32.Deployed.eqL o.z (x.map FE2.toE2) + o.lam ^ 2 * Lvm6.Subfield32.Deployed.eqL o.z' (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ, hz, hz', hlam, ← toE2_eqLF (ko + 1) zv x, ← toE2_eqLF (ko + 1) (zv.drop (ko + 1)) x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t]
  have hs := (toE2_psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1
  have hsum : ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 3) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) =
      FE2.toE2 lam * ∑ k ∈ Finset.range t, FE2.toE2 lam ^ (k + 2) *
        FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [glueF2, toE2_add', toE2_mul', hs, hsum]
  ring

/-- **The next level's claim with two OOD answers and committed query combination `cSum`**. -/
def gluedCF2 (σ y y' lam cSum : FE2) : FE2 :=
  σ + lam * y + lam * lam * y' + cSum

theorem gluedCSum_eq_F (σ y y' lam cSum : FE2) :
    Lvm6.Whir.gluedCSum (FE2.toE2 σ) (FE2.toE2 y) (FE2.toE2 y') (FE2.toE2 lam) (FE2.toE2 cSum) =
      FE2.toE2 (gluedCF2 σ y y' lam cSum) := by
  simp only [Lvm6.Whir.gluedCSum, gluedCF2, toE2_add', toE2_mul']
  ring

/-! ## A level with a next one at thresholds -/

/-- **Fast mid level at thresholds** (fold `TF`, pair OOD `TO`, query `TQ`), next commitment row width `wd'`: the
rounds, the interface, then the next level on the two-point glued weight and claim. -/
def fMidWS (TF TO TQ wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq t (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' (o.qv.getD (kq + 1) 0) o.cSum)

/-- A mid level at thresholds in `ladPS` has the fast twin `fMidWS`. -/
theorem tw_midLWS (TF TO TQ b wd' : ℕ) (pl : Lvm6.Whir.PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.mid (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w
        (FE2.toE2 σ))
      (fMidWS TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold fMidWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.qPos
      (Lvm6.Subfield32.Deployed.midEOfWS TF TO TQ b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L
        (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_roundsT TF ℓ) fun rs => tw_bind (tw_tail2 _ h' wd' i TO TQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal64_eq z π r k s)
  · refine ladPS_claim ?_ (hrest _ _ _ ⟨Lvm6.Subfield32.Deployed.hglue_E2 hκ w hw.1 _ _, fun x => ?_⟩)
    · show Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y) (FE2.toE2 o.y')
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (FE2.toE2 o.cSum) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedCSum_eq_F _ _ _ _ o.cSum
    · exact wGlueE2_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-! ## The final level at thresholds -/

/-- Final-level row check with fold `ℓ` and residual `τ`. -/
def finRowsOKW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF64 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF τ ℓ s (nwF (kOfNat (posNF h c qv k))))

/-- Cube point `j` of length `τ` in `FE2` (bit `i` at index `i`). -/
def cubePtF (τ j : ℕ) : List FE2 := List.ofFn fun i : Fin τ => if j.testBit i.1 then 1 else 0

/-- Direct terminal inner product `⟨φ, s⟩` over `{0, 1}^τ` (`tail = 0`, Rank 1). -/
def directDotF (φ : List FE2 → FE2) (s : List FE2) (τ : ℕ) : FE2 :=
  sumR (fun j => φ (cubePtF τ j) * s.getD j 0) (2 ^ τ)

private theorem sumR_eq_finset_sum (f : ℕ → FE2) : ∀ n, sumR f n = ∑ j ∈ Finset.range n, f j
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR_eq_finset_sum f n, Finset.sum_range_succ]

theorem toE2_directDotF {w : Lvm6.Subfield32.Deployed.WtE.Wt 0} {φ : List FE2 → FE2}
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (s : List FE2) (τ : ℕ) :
    FE2.toE2 (directDotF φ s τ) =
      Lvm6.Whir.cubeSum τ (fun x => w.2 ([] ++ x) *
        Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf τ (s.map FE2.toE2)) ([] ++ x)) := by
  rw [Lvm6.Subfield32.Deployed.cubeSum_eq_sum, directDotF, sumR_eq_finset_sum,
    ← Fin.sum_univ_eq_sum_range, ← coe_tE, map_sum]
  symm
  refine Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv τ) _ _ fun c => ?_
  have hpt : (cubePtF τ (Lvm6.Subfield32.Whir.bitsEquiv τ c).val).map FE2.toE2 = Lvm6.Subfield32.Deployed.bl c := by
    rw [cubePtF, List.map_ofFn, Lvm6.Subfield32.Deployed.bl]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, Lvm6.Subfield32.Whir.bitsEquiv_val, Lvm6.Subfield32.Whir.testBit_bitsToNat]
    cases c i <;> simp [FE2.toE2_zero, FE2.toE2_one]
  simp only [List.nil_append]
  rw [Lvm6.Subfield32.Deployed.mleL_bl]
  simp only [Lvm6.Subfield32.Deployed.msgOf, Lvm6.Subfield32.Whir.bitsEquiv_val, ← hpt, hφ, map_mul, coe_tE, toE2_getD]

/-- Fast final level at thresholds (fold `TF`, positions `TQ`) with fold `ℓ`, residual `τ`, a Fiat–Shamir bind
`fSep` after reading the final scalars, and direct terminal dot product (`tail = 0`, Rank 1). -/
def fFinBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKW ℓ h c t τ π rs s qv r then
      some (decide (directDotF (fun y => φ (alphasF ℓ rs ++ y)) s τ = foldsCF ℓ rs σ), tr)
    else none

/-- `finRowsOKW 4 21 6 17 8` is the final level's row check at `P17B` (`081-43L-23`). -/
theorem finRowsOKB_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKW 4 21 6 17 8 π rs s qv r = true ↔ ∀ k : Fin Lvm6.Subfield32.Deployed.finB.Fv.t,
      Lvm6.Subfield32.Deployed.finB.fv (rs.map RndF.dec) (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Lvm6.Subfield32.Deployed.finB.Fv.fpoly (s.map FE2.toE2) Lvm6.Whir.lane0).eval
          (Lvm6.Subfield32.Deployed.finB.Fv.dom (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOKW
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k
  show _ ↔ Lvm6.Subfield32.Deployed.fvE false 21 4 (by norm_num) (rs.map RndF.dec)
      (Lvm6.Whir.posE2 21 6 3 17 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Lvm6.Subfield32.Deployed.fpolyE 8 4 (s.map FE2.toE2) Lvm6.Whir.lane0).eval
      (Lvm6.Subfield32.Deployed.domE 21 (by norm_num) (Lvm6.Whir.posE2 21 6 3 17 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 21 4 (by norm_num) rs _ (r.dec π) k (posNF 21 6 qv k) hp _
    (fun s => laneVal64_eq false π r k s), domE_eq 21 (by norm_num) _ _ hp,
    fpolyEvalF_eq 8 4 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

/-- **The fast final level at `P17B`** (`43L-ZeroQ-MCHG-262523-By`) is a twin of `finB`'s `ladPS` program. -/
theorem tw_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 4 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w (FE2.toE2 σ))
      (fFinBWS 5941168598741775 19875219637532 2 4 21 6 17 2 8 φ σ) := by
  rw [Lvm6.Whir.ladPS]
  unfold Lvm6.Whir.finPS fFinBWS
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Lvm6.Whir.fPos Lvm6.Subfield32.Deployed.finB.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 21 6 17 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 21 6 3 17 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_roundsT 5941168598741775 4) fun rs => tw_bind (tw_readFs 260) fun s =>
    tw_bind tw_sep fun _ => tw_bind (tw_grpT 19875219637532 2) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 21 6 17 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOKW 4 21 6 17 8 π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKB_iffL π rs s qv r).mp hok)]
    refine Option.Rel.some ⟨?_, rfl⟩
    simp only [id]
    rw [foldsC_eq 4 rs σ, ← toE2_directDotF (wFolds_val 4 rs w φ (MA_le 4 8 w.2 hw.1.2) hw.2) s 8]
    exact decide_eq_decide.mpr ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOKB_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- The fast level 1 and final level of the slack ladder (`43L-ZeroQ-MCHG-262523-By`). -/
def fLB1 : (List FE2 → FE2) → FE2 → VF Bool :=
  fMidWS 5701365485713713 (2 ^ 64) 14071287030906 32 1 11 4 22 21 4 22 5 false
    (fFinBWS 5941168598741775 19875219637532 2 4 21 6 17 2 8)

/-- Levels 1… of the slack ladder have the fast twin. -/
theorem tw_LB1 (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 12 4 w φ) :
    TwinF id (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) w (FE2.toE2 σ)) (fLB1 φ σ) :=
  tw_midLWS 5701365485713713 (2 ^ 64) 14071287030906 3196 32 _ 1 11 4 22 8 4 21 4 22 5 (24534 - 4) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_finB w φ σ hw

/-- **The fast shape-B opening** (`M = 22`, zero transpose, `43L-ZeroQ-MCHG-262523-By`). -/
def fWhirPB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidWS 5706722233742883 (2 ^ 64) 1511680092510 32 0 15 6 23 22 5 30 5 true fLB1
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

/-- **`fWhirPB` is a fast twin of `whirPB`** for a claim whose level-0 table `w₀B` is affine in its 22 variables. -/
theorem tw_whirPBw (f : List FE2 → FE2) (v : FE2) (hma : Lvm6.Whir.MA 22 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2) :
    TwinF id (Lvm6.Subfield32.Deployed.whirPB (clDec f v)) (fWhirPB f v) := by
  have hval : ∀ x : List FE2, (Lvm6.Subfield32.Deployed.w₀B (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) x) := fun x => by
    change (clDec f v).1 ((Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).drop 6 ++
      (Lvm6.Subfield32.Deployed.padDB (x.map FE2.toE2)).take 6) = _
    rw [padDB_map, ← List.map_drop, ← List.map_take, ← List.map_append]
    simp only [clDec, List.map_map, Function.comp_def, FE2.ofE2_toE2, List.map_id']
  unfold Lvm6.Subfield32.Deployed.whirPB
  rw [ladB_lit]
  exact tw_midLWS 5706722233742883 (2 ^ 64) 1511680092510 3193 32 _ 0 15 6 23 12 4 22 5 30 5 (133114 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ _ tw_LB1 (Lvm6.Subfield32.Deployed.w₀B (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhirPB` is a fast twin of `whirPB`** for a fast claim whose decoding is multiaffine on 22 variables. -/
theorem tw_whirPB (c : FClaim) (hcl : c.dec.Multiaffine 22) : TwinF id (Lvm6.Subfield32.Deployed.whirPB c.dec) (fWhirPB c.f c.v) :=
  tw_whirPBw c.f c.v (Lvm6.Subfield32.Deployed.MA_w₀B c.dec hcl)

end Lvm6.Subfield32.Fast
