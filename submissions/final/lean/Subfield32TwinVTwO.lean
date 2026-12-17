import Subfield32Spec
import Subfield32Badge
import Subfield32Good
import Lvm6VTwO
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
        rw [vStep_eq, FK.toBF64_add, FK.toBF64_mul, FK.toBF64_mul, hw, h0, Lvm6.Subfield32.Whir.vanishingAt_succ]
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
  List.ofFn fun i : Fin 20 => fkMulB (v.getD i 0) (invRootsN.getD i 0)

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
    show (List.ofFn fun i : Fin 20 => fkMulB ((vanL rootsN a).getD i 0) (invRootsN.getD i 0)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
    exact fkMulB_eq _ _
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

/-! ## Fast `4 × 256` byte-LUT for `Subfield32.encode` on `u32` level-0 lanes (`laneF32`) -/

def encByte32 (k b : ℕ) : UInt64 :=
  (List.range 8).foldl (fun acc i =>
    if b.testBit i then acc ^^^ UInt64.ofNat (Lvm6.Subfield32.coordinates[8 * k + i]!) else acc) 0

def encTab32_0 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 0 b.1
def encTab32_1 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 1 b.1
def encTab32_2 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 2 b.1
def encTab32_3 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 3 b.1

@[inline] def enc32Fast (v : UInt64) : FK :=
  ⟨encTab32_0.getD (v &&& 0xFF).toNat 0 ^^^
   encTab32_1.getD ((v >>> 8) &&& 0xFF).toNat 0 ^^^
   encTab32_2.getD ((v >>> 16) &&& 0xFF).toNat 0 ^^^
   encTab32_3.getD ((v >>> 24) &&& 0xFF).toNat 0⟩

private theorem encode_zero32 : Lvm6.Subfield32.encode 0 = 0 := by decide

private theorem encode_xor32 (a b : ℕ) :
    Lvm6.Subfield32.encode (a ^^^ b) = Lvm6.Subfield32.encode a ^^^ Lvm6.Subfield32.encode b :=
  Lvm6.Subfield32.change_xor Lvm6.Subfield32.gates a b

private theorem u64_ofNat_toNat_eq (n : ℕ) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
  change (BitVec.ofNat 64 n).toNat = n % 2 ^ 64
  rw [BitVec.toNat_ofNat]

private theorem encByte32_go (k b : ℕ) (hk : k < 4) : ∀ n ≤ 8,
    ((List.range n).foldl (fun (acc : UInt64) i =>
      if b.testBit i then acc ^^^ UInt64.ofNat (Lvm6.Subfield32.coordinates[8 * k + i]!) else acc) 0).toNat =
    Lvm6.Subfield32.encode ((b % 2 ^ n) <<< (8 * k))
  | 0, _ => by simp [Nat.mod_one, encode_zero32]
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := encByte32_go k b hk n (by omega)
    have hlt : 8 * k + n < 64 := by omega
    have hc : Lvm6.Subfield32.coordinates[8 * k + n]! = Lvm6.Subfield32.encode (2 ^ (8 * k + n)) :=
      (Lvm6.Subfield32.coordinates_exact ⟨8 * k + n, hlt⟩).symm
    have hcb : Lvm6.Subfield32.coordinates[8 * k + n]! < 2 ^ 64 := by
      rw [hc]; exact Lvm6.Subfield32.encode_bounded (Nat.pow_lt_pow_right (by norm_num) hlt)
    have hsplit : (b % 2 ^ (n + 1)) <<< (8 * k) =
        ((b % 2 ^ n) <<< (8 * k)) ^^^ (if b.testBit n then 2 ^ (8 * k + n) else 0) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases h1 : 8 * k ≤ i
      · simp only [h1, decide_true, Bool.true_and]
        by_cases h2 : i - 8 * k < n
        · have hne : 8 * k + n ≠ i := by omega
          have hlt1 : i - 8 * k < n + 1 := by omega
          cases b.testBit n <;> simp [h2, hlt1, hne, Nat.testBit_two_pow]
        · by_cases h3 : i - 8 * k = n
          · have heq : i = 8 * k + n := by omega
            subst heq
            simp only [h3, lt_irrefl, decide_false, Bool.false_and, Bool.false_xor]
            cases b.testBit n <;> simp [Nat.testBit_two_pow]
          · have hge1 : ¬ i - 8 * k < n + 1 := by omega
            have hne : 8 * k + n ≠ i := by omega
            cases b.testBit n <;> simp [h2, hge1, hne, Nat.testBit_two_pow]
      · have hne : 8 * k + n ≠ i := by omega
        cases b.testBit n <;> simp [h1, hne, Nat.testBit_two_pow]
    rw [hsplit, encode_xor32]
    cases hb : b.testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte, encode_zero32, Nat.xor_zero]; exact ih
    · simp only [↓reduceIte, UInt64.toNat_xor, ih]
      rw [u64_ofNat_toNat_eq, Nat.mod_eq_of_lt hcb, hc]

private theorem encTab32_get (k b : ℕ) (hb : b < 256) :
    (Array.ofFn (n := 256) fun i => encByte32 k i.1).getD b 0 = encByte32 k b := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hb]), Array.getElem_ofFn]; rfl

private theorem u64_byte_toNat (v : UInt64) (s : ℕ) (hs : s < 64) :
    ((v >>> UInt64.ofNat s) &&& 0xFF).toNat = (v.toNat >>> s) % 256 := by
  have h1 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  have h2 : (UInt64.ofNat s).toNat % 64 = s := by
    rw [u64_ofNat_toNat_eq, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs]
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, h2, Nat.and_two_pow_sub_one_eq_mod]

private theorem split_u32_bytes (m : ℕ) :
    m % 2 ^ 32 =
      (((m % 256) <<< 0 ^^^ ((m >>> 8) % 256) <<< 8) ^^^ ((m >>> 16) % 256) <<< 16) ^^^ ((m >>> 24) % 256) <<< 24 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show (256 : ℕ) = 2 ^ 8 from rfl]
  by_cases h0 : i < 8
  · simp [h0, show i < 32 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show i < 32 by omega, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show i < 32 by omega, show 8 ≤ i by omega, show ¬ i - 8 < 8 by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬ 24 ≤ i by omega, show 16 + (i - 16) = i by omega]
      · by_cases h3 : i < 32
        · simp [h0, h3, show 8 ≤ i by omega, show ¬ i - 8 < 8 by omega,
            show 16 ≤ i by omega, show ¬ i - 16 < 8 by omega, show 24 ≤ i by omega,
            show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
        · simp [h0, h3, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega]

theorem enc32Fast_eq (v : UInt64) : enc32Fast v = kOfNat (v.toNat % 2 ^ 32) := by
  unfold enc32Fast kOfNat
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (encTab32_0.getD (v &&& 0xFF).toNat 0 ^^^
      encTab32_1.getD ((v >>> 8) &&& 0xFF).toNat 0 ^^^
      encTab32_2.getD ((v >>> 16) &&& 0xFF).toNat 0 ^^^
      encTab32_3.getD ((v >>> 24) &&& 0xFF).toNat 0).toNat =
    (Nat.toUInt64 (Lvm6.Subfield32.encode (v.toNat % 2 ^ 32))).toNat
  have hb0 : (v &&& 0xFF).toNat = v.toNat % 256 := by
    have := u64_byte_toNat v 0 (by norm_num); simpa using this
  have hb1 : ((v >>> 8) &&& 0xFF).toNat = (v.toNat >>> 8) % 256 := u64_byte_toNat v 8 (by norm_num)
  have hb2 : ((v >>> 16) &&& 0xFF).toNat = (v.toNat >>> 16) % 256 := u64_byte_toNat v 16 (by norm_num)
  have hb3 : ((v >>> 24) &&& 0xFF).toNat = (v.toNat >>> 24) % 256 := u64_byte_toNat v 24 (by norm_num)
  have hlt0 : v.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hlt1 : (v.toNat >>> 8) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hlt2 : (v.toNat >>> 16) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hlt3 : (v.toNat >>> 24) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [hb0, hb1, hb2, hb3, encTab32_0, encTab32_1, encTab32_2, encTab32_3,
    encTab32_get 0 _ hlt0, encTab32_get 1 _ hlt1, encTab32_get 2 _ hlt2, encTab32_get 3 _ hlt3]
  simp only [UInt64.toNat_xor, encByte32]
  rw [encByte32_go 0 _ (by norm_num) 8 le_rfl, encByte32_go 1 _ (by norm_num) 8 le_rfl,
    encByte32_go 2 _ (by norm_num) 8 le_rfl, encByte32_go 3 _ (by norm_num) 8 le_rfl]
  simp only [show (2 ^ 8 : ℕ) = 256 from rfl, Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1,
    Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
  rw [← encode_xor32, ← encode_xor32, ← encode_xor32, ← split_u32_bytes v.toNat]
  have hbd : Lvm6.Subfield32.encode (v.toNat % 2 ^ 32) < 2 ^ 64 :=
    Lvm6.Subfield32.encode_bounded (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
  rw [Nat.toUInt64, u64_ofNat_toNat_eq, Nat.mod_eq_of_lt hbd]

/-- Fast lane reader for `Subfield32.Deployed.laneVal`: level 0 (`z = true`) unpacks packed `u32` lane
`63 - s` from `32` `u64` words (`256 B` L0) via `enc32Fast`; levels `≥ 1` read `E2` pairs. -/
def laneF32 (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    if z then
      let k := 63 - s
      let w := (rowWordF π r o (k / 2)).val
      let v := if k % 2 == 0 then w &&& 0xFFFFFFFF else w >>> 32
      FE2.ofK (enc32Fast v)
    else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

theorem laneVal32_eq (z : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Lvm6.Subfield32.Deployed.laneVal z ((r.dec π).getD k []) s = FE2.toE2 (laneF32 z π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · simp only [Lvm6.Subfield32.Deployed.laneVal, Lvm6.Subfield32.Deployed.lane32Bits, List.getD_nil,
        ↓reduceIte, laneF32]
      have h0 : (0 : K).toBitVec.toNat = 0 := rfl
      simp only [h0, Nat.zero_mod, Nat.zero_div, ite_self, Lvm6.Subfield32.point_zero, map_zero]
      rfl
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · simp only [Lvm6.Subfield32.Deployed.laneVal, Lvm6.Subfield32.Deployed.lane32Bits, ↓reduceIte, laneF32]
      rw [toE2_ofK', enc32Fast_eq, toBF64_kOfNat]
      congr 1
      have hw : ((padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb)).getD ((63 - s) / 2) 0).toBitVec.toNat =
          (rowWordF π r o ((63 - s) / 2)).val.toNat := by
        rw [← toBF64_rowWordF π r o ((63 - s) / 2)]
        exact congrArg BitVec.toNat (BF64.toBitVec_ofBitVec _)
      rw [hw]
      set w := (rowWordF π r o ((63 - s) / 2)).val
      by_cases hev : (63 - s) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        have hmask : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
        rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      · simp only [hev, beq_iff_eq, ↓reduceIte]
        have hs32 : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
          rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
        rw [hs32]

end Lvm6.Subfield32.Fast
