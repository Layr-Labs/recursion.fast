-- New for lvm6 (MUL2): the claims the opening evaluates (ring, mini-bus) and the opening's own products (the fold of
-- the rows, the glue's column factors) on MUL's `m2B`. Each twin is its original with the hot products as `m2B`.
import Lvm6VM2K
import Lvm6VS1Wh
import Lvm6VWhirTerminal
import Lvm6VS1Mb

/-!
# MUL2: the opening and its claims on `m2B`

The opening (`fWhirH`) evaluates the batched claim `φ` at each point of its last sumcheck, through the glue of every
level: each claim's closure runs several times a check. The ring claims' closure also rebuilt the ring coefficients
(`ringCoefficients f g`, independent of the point) on every call; `ringOfFB` builds them once per claim.

* ring: `frobenius8B`, `ringPsiB`, `ringTargetB`, `ringCoefficientsB`, `ringWeightB`, `ringOfFB`,
  `claimOf6FB`, **`fRingPhase6B`** (`= fRingPhase6`);
* mini-bus: `eqEvalFB`, `eqAboveFB`, `mbClaimFB`, `sidesFB`, `bucketFB`, `busFinalFB`, `mbClaimsFB`, `fMiniBus6B`,
  `fTypedProgEXB` (unfolded in `fTypedPhase6XB_eq`, as `fTypedProgEXH`), **`fTypedPhase6XB`** (`= fTypedPhase6XH`);
* opening: `m2Bc` (`m2B` as a call, inside closures), `foldRowFB`, `valAtFB`, `valsMidFB`, `colGoB`, `glueFB`, `fMidB`,
  **`fWhirB`** (`= fWhirH`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open LeanVM.Protocol.Whir (bitsToNat)

/-! ## The ring claims -/

private theorem sq_mul (v : FE2) : FE2.sq v = v * v :=
  FE2.toE2_injective (by rw [FE2.toE2_sq, FE2.fe2_mul_eq])

/-- `frobenius8` on `m2B`. -/
def frobenius8B (value : FE2) (p : ℕ) : FE2 :=
  (List.range (ringMapWidth * p)).foldl (fun v _ ↦ FE2.sq v) value

theorem frobenius8B_eq : frobenius8B = frobenius8 := by
  funext value p
  simp only [frobenius8B, frobenius8, sq_mul]

/-- `ringPsi` on `m2B`. -/
def ringPsiB (value : FE2) (g : List FE2) : FE2 :=
  (g.foldl (fun (acc : FE2 × FE2) gb ↦ (acc.1 + m2B gb acc.2, FE2.sq acc.2)) (0, value)).1

theorem ringPsiB_eq : ringPsiB = ringPsi := by
  funext value g
  simp only [ringPsiB, ringPsi, m2B_mul, sq_mul]

/-- `ringTarget` on the twins. -/
def ringTargetB (x : FE2) (s f g : List FE2) : FE2 :=
  let images := s.map (ringPsiB · g)
  ((List.range ringMapWidth).reverse.foldl (fun (acc : FE2 × FE2) p ↦
    let z := frobenius8B acc.2 1
    (acc.1 + m2B (f.getD p 0) (frobenius8B (polyEvalFB images z) p), z)) (0, x)).1

theorem ringTargetB_eq : ringTargetB = ringTarget := by
  funext x s f g
  simp only [ringTargetB, ringTarget, ringPsiB_eq, frobenius8B_eq, polyEvalFB_eq, m2B_mul]

/-- `ringCoefficients` on the twins. -/
def ringCoefficientsB (f g : List FE2) : List FE2 :=
  (f.foldl (fun (acc : List FE2 × List FE2) fp ↦
    (acc.1 ++ acc.2.map (m2B fp ·), acc.2.map (frobenius8B · 1))) ([], g)).1

theorem ringCoefficientsB_eq : ringCoefficientsB = Lvm6.Ring.ringCoefficients := by
  funext f g
  simp only [ringCoefficientsB, Lvm6.Ring.ringCoefficients, frobenius8B_eq, m2B_mul]

/-- `ringWeight` on `m2B`. -/
def ringWeightB (r rPrime coefficients : List FE2) : FE2 :=
  (coefficients.foldl (fun (acc : FE2 × List FE2) c ↦
    let product := (List.zip acc.2 rPrime).foldl
      (fun product (p : FE2 × FE2) ↦ m2B product (1 + p.1 + p.2)) c
    (acc.1 + product, acc.2.map fun value ↦ FE2.sq value)) (0, r)).1

theorem ringWeightB_eq : ringWeightB = Lvm6.Ring.ringWeight := by
  funext r rPrime coefficients
  simp only [ringWeightB, Lvm6.Ring.ringWeight, m2B_mul, sq_mul]

/-- `ringOfF` on the twins, the ring coefficients built once per claim (they do not depend on the point). -/
def ringOfFB (c : SliceF) (f g : List FE2) : FClaim :=
  let cf := ringCoefficientsB f g
  ⟨fun x => m2B (eqEvalF [] (x.drop c.pt.length)) (ringWeightB c.pt (x.take c.pt.length) cf),
    ringTargetB (FE2.ofK FK.x) (List.ofFn fun z : Fin 64 => c.s.getD z 0) f g⟩

theorem ringOfFB_eq : ringOfFB = ringOfF := by
  funext c f g
  simp only [ringOfFB, ringOfF, ringCoefficientsB_eq, ringWeightB_eq, ringTargetB_eq, m2B_mul]

/-- `claimOf6F` over `ringOfFB`. -/
def claimOf6FB (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (placeRingF (ringOfFB (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfFB (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)

theorem claimOf6FB_eq : claimOf6FB = claimOf6F := by
  funext sl st o
  simp only [claimOf6FB, claimOf6F, ringOfFB_eq]

/-- **`fRingPhase6` over `claimOf6FB`.** -/
def fRingPhase6B (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOf6FB sl st (ringOut6F as)))

theorem fRingPhase6B_eq : fRingPhase6B = fRingPhase6 := by
  funext sh sl st
  simp only [fRingPhase6B, fRingPhase6, claimOf6FB_eq]

/-! ## The typed phase -/

section MB

open Lvm6.Ty (TyInst6)

/-- **`fTypedPhase6XH` pass-through** (no mini-bus). -/
def fTypedPhase6XB (sh : Lvm6.Shape) (i : TyInst6) (tab : List FE2 → FE2) : VF (List FClaim) :=
  fTypedPhase6XH sh i tab

theorem fTypedPhase6XB_eq : fTypedPhase6XB = fTypedPhase6XH := rfl

end MB

/-! ## The opening -/

/-- `m2B` as an out-of-line call, for closures: an inlined `m2B c ·` under a returned closure makes the compiler
hoist `c`'s masks and reversals out of it and capture them as twenty boxed words. `m2Bc` stays a call because its
body is the inlined `m2B` (too large for the compiler to inline back). Closures that are applied in place (the maps
and folds of `eqKernelAFB`, `laneWAB`, `bucketFB`, …) keep the inlined `m2B`: there the hoisting is a gain. -/
def m2Bc (a b : FE2) : FE2 := m2B a b

theorem m2Bc_mul (a b : FE2) : m2Bc a b = a * b := m2B_mul a b

/-- `foldRowF` on `m2B` (`m2Bc` inside the closures). -/
def foldRowFB (x : FE2) : ℕ → List RndF → (ℕ → FE2) → (ℕ → FE2)
  | 0, _, L => L
  | j + 1, rs, L =>
    let r := rs.headD default
    let c := r.α + m2B r.β x
    foldRowFB x j rs.tail fun u => L (2 * u + 1) + m2Bc c (L (2 * u))

theorem foldRowFB_eq (x : FE2) : ∀ (j : ℕ) (rs : List RndF) (L : ℕ → FE2), foldRowFB x j rs L = foldRowF x j rs L
  | 0, _, _ => rfl
  | j + 1, rs, L => by
    rw [foldRowFB, foldRowF, foldRowFB_eq x j]
    simp only [m2B_mul, m2Bc_mul]

/-- `valAtFH` over `foldRowFB`. -/
def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFB_eq : valAtFB = valAtFH := by
  funext κ ℓ rs hi p lane
  simp only [valAtFB, valAtFH, foldRowFB_eq]

/-- `valsMidFH` over `valAtFB`. -/
def valsMidFB (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

theorem valsMidFB_eq : valsMidFB = valsMidFH := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFB, valsMidFH, valAtFB_eq]

/-- `colGo` on `m2B`. -/
def colGoB : ℕ → List FK → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, W, y => m2B ((1 - y.headD 0) + FE2.mulK (y.headD 0) (W.headD 0)) (colGoB n W.tail y.tail)

theorem colGoB_eq : ∀ (n : ℕ) (W : List FK) (y : List FE2), colGoB n W y = colGo n W y
  | 0, _, _ => rfl
  | n + 1, W, y => by rw [colGoB, colGo, colGoB_eq n W.tail y.tail, m2B_mul]

/-- `glueFH` over `colGoB`. -/
def glueFB (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFB_eq : glueFB = glueFH := by
  funext ko t φ zv lam pk y
  simp only [glueFB, glueFH, colGoB_eq]

/-- `fMidH` over `valsMidFB`, `glueFB`. -/
def fMidB (i ko ℓ h h' ℓ' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs =>
  VF.bind (fTail ℓ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) ko gQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidB_eq : fMidB = fMidH := by
  funext i ko ℓ h h' ℓ' kq t c gQ z frest φ σ
  simp only [fMidB, fMidH, valsMidFB_eq, glueFB_eq]

/-- `novelFoldF` on `Array FK` with bit-shift `half` (zero list lookups, zero `2 ^ bits`, 12-mul `KT.mK`). -/
def novelFoldFB (w : Array FK) (s : Array FE2) : ℕ → ℕ → ℕ → FE2
  | 0, _, base => s.getD base 0
  | bits + 1, half, base =>
    novelFoldFB w s bits (half >>> 1) base +
      Lvm.Typed.KT.mK (novelFoldFB w s bits (half >>> 1) (base + half)) (w.getD bits 0)

theorem novelFoldFB_eq (W : List FK) (s : Array FE2) :
    ∀ (bits half base : ℕ), (bits > 0 → half = 2 ^ (bits - 1)) →
      novelFoldFB W.toArray s bits half base = novelFoldF W s bits base
  | 0, _, _, _ => rfl
  | bits + 1, half, base, hh => by
    have hhalf : half = 2 ^ bits := hh (Nat.succ_pos _)
    have hnext : bits > 0 → half >>> 1 = 2 ^ (bits - 1) := by
      intro hb
      rw [hhalf, Nat.shiftRight_eq_div_pow, pow_one]
      cases bits with
      | zero => omega
      | succ k => simp [pow_succ]
    have hw : W.toArray.getD bits 0 = W.getD bits 0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [novelFoldFB, novelFoldF, hhalf, hw,
      novelFoldFB_eq W s bits (2 ^ bits >>> 1) base (by simpa [hhalf] using hnext),
      novelFoldFB_eq W s bits (2 ^ bits >>> 1) (base + 2 ^ bits) (by simpa [hhalf] using hnext)]

/-- `terminalValueF` over `novelFoldFB` (`P17H`: 8 low bits, 5 high bits). -/
def terminalValueFB (s : Array FE2) (hi : List FE2) (W : List FK) : FE2 :=
  novelFoldFB W.toArray s 8 128 0 + highEvalF 8 5 hi W

theorem terminalValueFB_eq (s : Array FE2) (hi : List FE2) (W : List FK) :
    terminalValueFB s hi W = terminalValueF s hi W := by
  simp only [terminalValueFB, terminalValueF, novelFoldFB_eq W s 8 128 0 (fun _ => by decide)]

private theorem fe2_one_sub (r : FE2) : (1 : FE2) - r = 1 + r := rfl

private theorem sum_range_two_mul (n : ℕ) (g : ℕ → FE2) :
    ∑ j ∈ Finset.range (2 * n), g j =
      (∑ m ∈ Finset.range n, g (2 * m)) + ∑ m ∈ Finset.range n, g (2 * m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem prodLF_bool_eq_eqAtF :
    ∀ (κ : ℕ) (y : List FE2) (_hy : y.length = κ) (c : Fin κ → Bool),
      prodLF (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y =
        E2V.eqAtF y (bitsToNat c)
  | 0, [], _, _ => rfl
  | κ + 1, r :: rs, hy, c => by
    have hrs : rs.length = κ := by simpa using hy
    have hcons : c = Fin.cons (c 0) (fun i : Fin κ => c i.succ) := by
      funext j
      refine Fin.cases rfl (fun i => rfl) j
    conv_rhs => rw [hcons, bitsToNat_cons]
    simp only [prodLF, E2V.eqAtF, List.headD_cons, List.tail_cons, Nat.succ_pos, ↓reduceDIte]
    congr 1
    · change (if c 0 = true then r else 1 - r) = _
      cases c 0 <;> simp [Bool.toNat, fe2_one_sub]
    · have hd : ((c 0).toNat + 2 * bitsToNat fun i : Fin κ => c i.succ) / 2 =
          bitsToNat (fun i : Fin κ => c i.succ) := by
        cases c 0 <;> simp [Bool.toNat] <;> omega
      rw [hd, ← prodLF_bool_eq_eqAtF κ rs hrs (fun i => c i.succ)]
      congr 1
      funext i X
      by_cases hi : i < κ
      · have hi' : i + 1 < κ + 1 := Nat.succ_lt_succ hi
        simp only [hi, hi', ↓reduceDIte]
        rfl
      · have hi' : ¬ i + 1 < κ + 1 := fun h => hi (Nat.lt_of_succ_lt_succ h)
        simp only [hi, hi', ↓reduceDIte]

private theorem mleLF_eq_sum_range :
    ∀ (κ : ℕ) (y : List FE2) (_hy : y.length = κ) (f : ℕ → FE2),
      (∑ c : Fin κ → Bool, f (bitsToNat c) *
        prodLF (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y) =
        ∑ j ∈ Finset.range (2 ^ κ), f j * E2V.eqAtF y j
  | 0, [], _, f => by
    have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [h1, Finset.sum_singleton, bitsToNat_zero, prodLF, mul_one, pow_zero, Finset.sum_range_one, E2V.eqAtF, mul_one]
  | κ + 1, r :: rs, hy, f => by
    have hrs : rs.length = κ := by simpa using hy
    have hstep : (∑ c : Fin (κ + 1) → Bool, f (bitsToNat c) *
        prodLF (fun i X => if h : i < κ + 1 then (if c ⟨i, h⟩ then X else 1 - X) else 1) (κ + 1) (r :: rs)) =
        ∑ c : Fin (κ + 1) → Bool, f (bitsToNat c) * E2V.eqAtF (r :: rs) (bitsToNat c) :=
      Finset.sum_congr rfl fun c _ => by rw [prodLF_bool_eq_eqAtF (κ + 1) (r :: rs) hy c]
    rw [hstep]
    let e : Bool × (Fin κ → Bool) ≃ (Fin (κ + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun c => (c 0, fun i => c i.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun c => by funext j; refine Fin.cases rfl (fun i => rfl) j }
    rw [← Fintype.sum_equiv e (fun p => f (bitsToNat (e p)) * E2V.eqAtF (r :: rs) (bitsToNat (e p))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : (∑ u : Fin κ → Bool, f (bitsToNat (e (true, u))) * E2V.eqAtF (r :: rs) (bitsToNat (e (true, u)))) =
        ∑ m ∈ Finset.range (2 ^ κ), f (2 * m + 1) * E2V.eqAtF (r :: rs) (2 * m + 1) := by
      have ih := mleLF_eq_sum_range κ rs hrs (fun m => f (2 * m + 1) * r)
      have hL : (∑ u : Fin κ → Bool, f (bitsToNat (e (true, u))) * E2V.eqAtF (r :: rs) (bitsToNat (e (true, u)))) =
          ∑ u : Fin κ → Bool, (f (2 * bitsToNat u + 1) * r) *
            prodLF (fun i X => if h : i < κ then (if u ⟨i, h⟩ then X else 1 - X) else 1) κ rs := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hb : bitsToNat (e (true, u)) = 2 * bitsToNat u + 1 := by
          change bitsToNat (Fin.cons true u) = _; rw [bitsToNat_cons]; simp [Bool.toNat]; ring
        rw [hb, E2V.eqAtF, prodLF_bool_eq_eqAtF κ rs hrs u]
        have hm : (2 * bitsToNat u + 1) % 2 = 1 := by omega
        have hd : (2 * bitsToNat u + 1) / 2 = bitsToNat u := by omega
        rw [if_pos hm, hd]; ring
      rw [hL, ih]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [E2V.eqAtF]
      have hm : (2 * m + 1) % 2 = 1 := by omega
      have hd : (2 * m + 1) / 2 = m := by omega
      rw [if_pos hm, hd]; ring
    have hfalse : (∑ u : Fin κ → Bool, f (bitsToNat (e (false, u))) * E2V.eqAtF (r :: rs) (bitsToNat (e (false, u)))) =
        ∑ m ∈ Finset.range (2 ^ κ), f (2 * m) * E2V.eqAtF (r :: rs) (2 * m) := by
      have ih := mleLF_eq_sum_range κ rs hrs (fun m => f (2 * m) * (1 + r))
      have hL : (∑ u : Fin κ → Bool, f (bitsToNat (e (false, u))) * E2V.eqAtF (r :: rs) (bitsToNat (e (false, u)))) =
          ∑ u : Fin κ → Bool, (f (2 * bitsToNat u) * (1 + r)) *
            prodLF (fun i X => if h : i < κ then (if u ⟨i, h⟩ then X else 1 - X) else 1) κ rs := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hb : bitsToNat (e (false, u)) = 2 * bitsToNat u := by
          change bitsToNat (Fin.cons false u) = _; rw [bitsToNat_cons]; simp [Bool.toNat]
        rw [hb, E2V.eqAtF, prodLF_bool_eq_eqAtF κ rs hrs u]
        have hm : (2 * bitsToNat u) % 2 = 0 := by omega
        have hd : (2 * bitsToNat u) / 2 = bitsToNat u := by omega
        rw [if_neg (by omega : ¬ (2 * bitsToNat u) % 2 = 1), hd]; ring
      rw [hL, ih]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [E2V.eqAtF]
      have hm : ¬ (2 * m) % 2 = 1 := by omega
      have hd : (2 * m) / 2 = m := by omega
      rw [if_neg hm, hd]; ring
    rw [htrue, hfalse, pow_succ', sum_range_two_mul, add_comm]

/-- **`mleLF` via `eqKernelAFB` + `Array` + `m2B`** (eliminates `Fin κ → Bool` Fintype enumeration and O(n) list hops). -/
def mleLFB (κ : ℕ) (s y : List FE2) : FE2 :=
  if y.length = κ then
    let k := eqKernelAFB y
    let a := s.toArray
    sumRangeFE2 (2 ^ κ) fun j => m2B (a.getD j 0) (k.getD j 0)
  else mleLF κ s y

theorem mleLFB_eq (κ : ℕ) (s y : List FE2) : mleLFB κ s y = mleLF κ s y := by
  unfold mleLFB
  split
  · rename_i hy
    rw [sumRangeFE2_eq, mleLF, mleLF_eq_sum_range κ y hy (fun j => s.getD j 0)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 2 ^ y.length := by rw [hy]; exact Finset.mem_range.mp hj
    rw [m2B_mul, eqKernelAFB_eq, eqKernelAF_getD, if_pos hj']
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · rfl

/-- `finRowsArrayOK` over `foldRowFB` and `terminalValueFB` (`P17H`: 15 queries, `posNF 23 5`, 5 folds). -/
def finRowsArrayOKB (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  let coeffs := s.toArray
  let hi := s.drop 256
  decide (∀ k : Fin 15,
    let position := kOfNat (posNF 23 5 qv k)
    foldRowFB (FE2.ofK position) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
      terminalValueFB coeffs hi (nwFH position))

theorem finRowsArrayOKB_eq : finRowsArrayOKB = finRowsArrayOK := by
  funext π rs s qv r
  unfold finRowsArrayOKB finRowsArrayOK
  apply decide_eq_decide.mpr
  simp only [foldRowFB_eq, terminalValueFB_eq]

/-- `fFinArray` over `finRowsArrayOKB` and `mleLFB` (`P17H`). -/
def fFinArrayB (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 12 5) fun rs => VF.bind (fE2Reads 261) fun s => VF.bind fSep fun _ => VF.bind (fGrp 20 2) fun qv =>
  VF.bind (fQuery 2 (posListF 23 5 15 qv)) fun r => fun π tr =>
    if finRowsArrayOKB π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLFB 8 s) 8 [] (foldsCF 5 rs σ) π tr
    else none

theorem fFinArrayB_eq : fFinArrayB = fFinArray := by
  funext φ σ
  have hm : ∀ s, mleLFB 8 s = mleLF 8 s := fun s => funext fun y => mleLFB_eq 8 s y
  simp only [fFinArrayB, fFinArray, finRowsArrayOKB_eq, hm]

/-- **`fWhirH` over `fMidB` and `fFinArrayB`.** -/
def fWhirB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidB 0 16 5 25 24 4 5 27 5 22 true
    (fMidB 1 12 4 24 23 5 3 20 5 21 false fFinArrayB)
    (fun y => f ((padF y).drop 5 ++ (padF y).take 5)) v

theorem fWhirB_eq : fWhirB = fWhirH := by
  funext f v
  simp only [fWhirB, fWhirH, fMidB_eq, fFinArrayB_eq, fFinArray_eq]

end Lvm6.V
