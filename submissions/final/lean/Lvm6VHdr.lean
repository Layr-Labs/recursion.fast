import Lvm6VTw
import Lvm6WhirProg
import Lvm6VMulB
import LvmLog
import PackedBundle0144Part1
import PackedBundle0187Part1
import LvmFrontMech
import PackedBundle0124
import RecursionFast.Library.PaperTheorem
import PackedBundle0049
import PackedBundle0090Part2
import LvmXComputes
import Lvm6StmtPhase
import Lvm6VReplay
import PackedBundle0134Part1

section BroadPackedBundle0183Part1
section ScopeLvm6VTwO
-- New for lvm6 (WP TWO): the fast twin of W1's deployed opening `whirP`, part 1: the twins of the opening's
-- primitive steps at `E2` (the commitment, the openings, the groups `grp6`, the reads, the bind), the positions, and
-- the word-field forms of the `K` evaluations the opening makes (the subspace polynomials by their recurrence, the
-- novel basis, the high part, the final polynomial, the lanes of an opened row and their fold).

/-!
# The opening's steps and evaluations in the word field (TWO, part 1)

* `fSep`, `fGrp g k`, `tw_readF`, `tw_readFs`: the bind, a group (`grp6`: nonce, ground draw with its proof of
  work, `k` draws), the reads, at `chalE2`. `fCommit`, `tw_commit`; `RowsF` (the driver's opening record),
  `RowsF.dec`, `fQuery`, `twin_query`.
* `posNF`, `posListF`, `posE2_val`: the positions of a level from the group's values.
* `vanL` (the recurrence `W_{i+1} = W_i² + W_i(e_i)·W_i`), `rootsUpTo`, `nwF a = [Ŵ_0(a), …, Ŵ_19(a)]`
  (`nwF_spec`), `novN` (`novN_eq`: the novel basis), `highEvalF` (`highEval_eq`), `fpolyEvalF` (`fpolyEval_eq`).
* `leafWordF`, `rowWordF`, `laneF` (`laneVal_eq`), `foldRowF` (`foldRowE_eq`), `valAtF` (`valsE_eq`, `fvE_eq`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir (vanishingAt normVanishingAt basisVec novelAt bitsToNat)

/-! ## The bind, groups, reads -/

/-- Fast `e2Sep`. -/
def fSep : VF Unit := VF.bind fSample fun _ => VF.pure ()

theorem tw_sep : TwinF id Whir.chalE2.sep fSep :=
  tw_sample (f := fun _ => pure ()) fun _ => tw_pure rfl

/-- One further draw (`D(1)`), lanes 0–1. -/
def fDraw1 : VF FE2 := VF.bind fSample fun a => VF.pure (fe2OfAns a)

theorem tw_draw1 :
    TwinF FE2.toE2 (VerifierProgram.sampleChallenge >>= fun c => pure (e2OfE c)) fDraw1 :=
  tw_sample fun a => tw_pure (e2OfE_chal a).symm

/-- Fast `drawsE2 n`. -/
def fDraws : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fDraw1 fun x => VF.bind (fDraws n) fun xs => VF.pure (x :: xs)

theorem tw_draws : ∀ n, TwinF (List.map FE2.toE2) (drawsE2 n) (fDraws n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => drawsE2 n >>= fun xs => pure (x :: xs)) tw_draw1 fun _ =>
      tw_bind (tw_draws n) fun _ => tw_pure rfl

/-- Fast `grp6 g k`: the nonce, the ground draw and its proof of work, `k` draws. -/
def fGrp (g k : ℕ) : VF (List FE2) :=
  VF.bind (fE2Sample g) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)

theorem tw_grp (g k : ℕ) : TwinF (List.map FE2.toE2) (Whir.chalE2.grp g k) (fGrp g k) := by
  show TwinF _ (grp6 g k) _
  rw [grp6_eq]
  exact tw_bind (f := fun c => drawsE2 k >>= fun cs => pure (c :: cs)) (tw_e2Sample g) fun _ =>
    tw_bind (tw_draws k) fun _ => tw_pure rfl

theorem tw_readF : TwinF FE2.toE2 (Whir.readF Whir.chalE2) fReadF := tw_e2Read

theorem tw_readFs : ∀ n, TwinF (List.map FE2.toE2) (Whir.readFs Whir.chalE2 n) (fE2Reads n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Whir.readFs Whir.chalE2 n >>= fun xs => pure (x :: xs)) tw_readF
      fun _ => tw_bind (tw_readFs n) fun _ => tw_pure rfl

/-! ## The commitment and the openings -/

/-- Fast `readCommitment ht w`: the driver's cap of that shape. -/
def fCommit (ht w : ℕ) : VF Unit := fun _ tr =>
  match tr with
  | .cap ht' w' :: tr' => if ht = ht' ∧ w = w' then some ((), tr') else none
  | _ => none

theorem tw_commit (ht w : ℕ) : TwinF id (VerifierProgram.readCommitment ht w) (fCommit ht w) := by
  intro π tr
  rcases tr with _ | ⟨v, tr⟩
  · exact Option.Rel.none
  · cases v with
    | cap ht' w' =>
      show Option.Rel _ (if ht = ht' ∧ w = w' then some ((), tr) else none)
        (if ht = ht' ∧ w = w' then replayP (VerifierProgram.ret ()) (tr.map (NV.val π)) else none)
      by_cases hc : ht = ht' ∧ w = w'
      · rw [if_pos hc, if_pos hc]; exact Option.Rel.some ⟨rfl, rfl⟩
      · rw [if_neg hc, if_neg hc]; exact Option.Rel.none
    | rd _ _ => exact Option.Rel.none
    | draw _ => exact Option.Rel.none
    | rows _ _ _ _ _ _ => exact Option.Rel.none

/-- The driver's record of an opening: row width, occupied words, leaf bytes, leaf offsets. -/
structure RowsF where
  wd : ℕ
  oc : ℕ
  lb : ℕ
  os : List ℕ

/-- The opened rows the record stands for (`NV.val`). -/
def RowsF.dec (π : ByteArray) (r : RowsF) : List (List K) :=
  r.os.map fun o => padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb)

/-- Fast `queryOpenings i ps`: the driver's record at these positions. -/
def fQuery (i : ℕ) (ps : List ℕ) : VF RowsF := fun _ tr =>
  match tr with
  | .rows i' ps' wd oc lb os :: tr' => if i = i' ∧ ps = ps' then some (⟨wd, oc, lb, os⟩, tr') else none
  | _ => none

theorem twin_query (i : ℕ) (ps : List ℕ) :
    Twin (fun π (b : RowsF) a => b.dec π = a) (VerifierProgram.queryOpenings i ps) (fQuery i ps) := by
  intro π tr
  rcases tr with _ | ⟨v, tr⟩
  · exact Option.Rel.none
  · cases v with
    | rows i' ps' wd oc lb os =>
      show Option.Rel _ (if i = i' ∧ ps = ps' then some ((⟨wd, oc, lb, os⟩ : RowsF), tr) else none)
        (if i = i' ∧ ps = ps' then replayP (VerifierProgram.ret
          (os.map fun o => padRowOf kOfBytes wd oc (((bl π).drop o).take lb))) (tr.map (NV.val π)) else none)
      by_cases hc : i = i' ∧ ps = ps'
      · rw [if_pos hc, if_pos hc]; exact Option.Rel.some ⟨rfl, rfl⟩
      · rw [if_neg hc, if_neg hc]; exact Option.Rel.none
    | rd _ _ => exact Option.Rel.none
    | draw _ => exact Option.Rel.none
    | cap _ _ => exact Option.Rel.none

/-! ## Positions -/

/-- A value's lanes 0–1 as a number. -/
@[inline] def e2NatF (a : FE2) : ℕ := a.re.val.toNat + 2 ^ 64 * a.im.val.toNat

theorem e2Nat_toE2 (a : FE2) : Whir.e2Nat (FE2.toE2 a) = e2NatF a := rfl

/-- Position `k` of a level: digit `k mod c` (base `2^h`) of the number of draw `k / c`. -/
@[inline] def posNF (h c : ℕ) (qv : List FE2) (k : ℕ) : ℕ :=
  e2NatF (qv.getD (k / c) 0) / (2 ^ h) ^ (k % c) % 2 ^ h

/-- The `t` positions of a level. -/
def posListF (h c t : ℕ) (qv : List FE2) : List ℕ := List.ofFn fun k : Fin t => posNF h c qv k

theorem posE2_val (h c d t : ℕ) (hc : 0 < c) (ht : t ≤ d * c) (qv : List FE2) (k : Fin t) :
    ((Whir.posE2 h c d t hc ht (fun i => (qv.map FE2.toE2).getD i 0) k : Fin (2 ^ h)) : ℕ) =
      posNF h c qv k := by
  show Whir.e2Nat ((qv.map FE2.toE2).getD ((k : ℕ) / c) 0) / (2 ^ h) ^ ((k : ℕ) % c) % 2 ^ h = _
  rw [← toE2_getD, e2Nat_toE2]
  rfl

/-! ## Subspace polynomials, the novel basis -/

/-- The `K` word of a number. -/
@[inline] def kOfNat (n : ℕ) : FK := ⟨n.toUInt64⟩

theorem toBF64_kOfNat (n : ℕ) : FK.toBF64 (kOfNat n) = K.ofBits n := rfl

/-- Word-field `FK` product via `bmul64` + `rev64` (replaces 64-iteration `FK.mul`). -/
@[inline] def fkMulB (a b : FK) : FK :=
  ⟨FK.reduce (bmul64 a.val b.val) (rev64 (bmul64 (rev64 a.val) (rev64 b.val)) >>> 1)⟩

theorem fkMulB_eq (a b : FK) : fkMulB a b = a * b := by
  change FK.mk (FK.reduce (bmul64 a.val b.val) (rev64 (bmul64 (rev64 a.val) (rev64 b.val)) >>> 1)) =
    FK.mk (FK.reduce (FK.clmul64 a.val b.val).lo (FK.clmul64 a.val b.val).hi)
  rw [bmul64_eq_lo, clmul64_hi_eq]

@[inline] def fe2MulKB (a : FE2) (k : FK) : FE2 := ⟨fkMulB a.re k, fkMulB a.im k⟩

/-- `W_{i+1}(a) = W_i(a)² + W_i(e_i)·W_i(a) = (W_i(a) + W_i(e_i))·W_i(a)`. -/
@[inline] def vStep (r w : FK) : FK := fkMulB (w + r) w

theorem vStep_eq (r w : FK) : vStep r w = w * w + r * w := by
  rw [vStep, fkMulB_eq, add_mul]

/-- `[W_i(a), …, W_{i+n}(a)]` from `W_i(a)` and the roots `W_{i+j}(e_{i+j})`, `j < n`. -/
def vanL : List FK → FK → List FK
  | [], w => [w]
  | r :: rs, w => w :: vanL rs (vStep r w)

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
        rw [vStep_eq, FK.toBF64_add, FK.toBF64_mul, FK.toBF64_mul, hw, h0, LeanVM.Protocol.Whir.vanishingAt_succ]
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

/-- `e_n = K(2^n)`. -/
@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)

/-- The roots `W_i(e_i)`, `i < n`. -/
def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]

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

/-- The roots `W_i(e_i)`, `i < 20`, and their inverses. -/
def rootsN : List FK := rootsUpTo 20

def invRootsN : List FK := rootsN.map (·⁻¹)

/-- `[Ŵ_0(a), …, Ŵ_19(a)]`, `Ŵ_i = W_i / W_i(e_i)`. -/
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

/-- `∏_{i<k, bit i of j} W_i` from the table `W`. -/
def novN (W : List FK) (j : ℕ) : ℕ → FK
  | 0 => 1
  | k + 1 => novN W j k * (if j.testBit k then W.getD k 0 else 1)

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

/-- **The novel basis at `a`** from the table `nwF a`, for `j < 2^k`, `k ≤ 20`. -/
theorem novN_eq (a : FK) (j k : ℕ) (hk : k ≤ 20) (hj : j < 2 ^ k) :
    FK.toBF64 (novN (nwF a) j k) = novelAt j (FK.toBF64 a) := by
  rw [novN_spec a j k hk, novelAt]
  refine Finset.prod_subset (fun x hx => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))) fun i _ hni => ?_
  have hik : k ≤ i := by simpa using hni
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hik))]
  rfl

/-! ## Evaluations at a position -/

theorem toE2_ofK' (k : FK) : FE2.toE2 (FE2.ofK k) = algebraMap K E2 (FK.toBF64 k) := by
  apply QuadraticAlgebra.ext <;> rfl

theorem toE2_sub' (a b : FE2) : FE2.toE2 (a - b) = FE2.toE2 a - FE2.toE2 b := map_sub tE a b

theorem eval_mapK (p : Polynomial K) (a : K) :
    (p.map (algebraMap K E2)).eval (algebraMap K E2 a) = algebraMap K E2 (p.eval a) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- `Σ_{s<n} f(s)`. -/
def sumR (f : ℕ → FE2) : ℕ → FE2
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem toE2_sumR (f : ℕ → FE2) : ∀ n, FE2.toE2 (sumR f n) = ∑ s ∈ Finset.range n, FE2.toE2 (f s)
  | 0 => rfl
  | n + 1 => by rw [sumR, toE2_add', toE2_sumR f n, Finset.sum_range_succ]

/-- `(Ŵ_κ · Σ_{s<ℓ} hi_s X_s)(a)` from the table `W = nwF a`. -/
def highEvalF (κ ℓ : ℕ) (hi : List FE2) (W : List FK) : FE2 :=
  FE2.ofK (W.getD κ 0) * sumR (fun s => hi.getD s 0 * FE2.ofK (novN W s 3)) ℓ

theorem highEval_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (hi : List FE2) (a : FK) :
    (Whir.highF κ ℓ (hi.map FE2.toE2)).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (highEvalF κ ℓ hi (nwF a)) := by
  rw [toE2_ofK', Whir.highF, Polynomial.eval_mul, Polynomial.eval_finsetSum, highEvalF, toE2_mul',
    toE2_ofK', toE2_sumR, Whir.vanNF, eval_mapK, LeanVM.Protocol.Whir.eval_normVanishing, nwF_spec a κ hκ]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs8 : s < 2 ^ 3 := lt_of_lt_of_le (Finset.mem_range.mp hs) (le_trans hℓ (by norm_num))
  rw [Polynomial.eval_mul, Polynomial.eval_C, toE2_mul', toE2_ofK', ← toE2_getD, eval_mapK,
    LeanVM.Protocol.Whir.eval_novel, novN_eq a s 3 (by norm_num) hs8]

/-- The final polynomial `P_{s[0..2^κ)} + Ŵ_κ·Σ_{j<ℓ} s_{2^κ+j} X_j` at `a`, from the table `W = nwF a`. -/
def fpolyEvalF (κ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  sumR (fun j => s.getD j 0 * FE2.ofK (novN W j κ)) (2 ^ κ) + highEvalF κ ℓ (s.drop (2 ^ κ)) W

theorem fpolyEval_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Whir.fpolyE κ ℓ (s.map FE2.toE2) Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalF κ ℓ s (nwF a)) := by
  show (Whir.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Whir.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalF, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (LeanVM.Protocol.Whir.bitsEquiv κ) _ _
            (fun u => by rw [LeanVM.Protocol.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Whir.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Whir.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, LeanVM.Protocol.Whir.eval_novel,
    novN_eq a j κ hκ.le (Finset.mem_range.mp hj)]

/-! ## Lanes of an opened row -/

/-- Word `i` of a leaf of `lb` bytes at `o`. -/
@[inline] def leafWordF (π : ByteArray) (o lb i : ℕ) : FK :=
  if 8 * i + 8 ≤ lb then kAt π (o + 8 * i)
  else FK.ofBF64 (kOfBytes (((((bl π).drop o).take lb).drop (8 * i)).take 8))

theorem toBF64_leafWordF (π : ByteArray) (o lb i : ℕ) :
    FK.toBF64 (leafWordF π o lb i) = kOfBytes (((((bl π).drop o).take lb).drop (8 * i)).take 8) := by
  unfold leafWordF
  split
  · refine Lvm.VEq.toBF64_kAt_of π (o + 8 * i) _ fun j hj => ?_
    rw [get!_bl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
      List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop, Nat.add_assoc]
  · rfl

/-- Word `j` of the padded row (`padRowOf`) of the leaf at `o`. -/
@[inline] def rowWordF (π : ByteArray) (r : RowsF) (o j : ℕ) : FK :=
  if j < r.wd - min r.oc r.wd then 0
  else if j - (r.wd - min r.oc r.wd) < min r.oc r.wd then leafWordF π o r.lb (j - (r.wd - min r.oc r.wd))
  else 0

theorem toBF64_rowWordF (π : ByteArray) (r : RowsF) (o j : ℕ) :
    FK.toBF64 (rowWordF π r o j) = (padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb)).getD j 0 := by
  simp only [rowWordF, padRowOf, rowOf, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_replicate, List.getElem?_replicate, List.getElem?_map]
  by_cases h1 : j < r.wd - min r.oc r.wd
  · simp [h1]
  · by_cases h2 : j - (r.wd - min r.oc r.wd) < min r.oc r.wd
    · simp [h1, h2, List.getElem?_range h2, toBF64_leafWordF]
    · have h3 : (List.range (min r.oc r.wd))[j - (r.wd - min r.oc r.wd)]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [h1, h2, h3]

/-- Lane `s` of the opened row at `oo` (`none`: the empty row): level 0 reads word `31 − s`, later levels
the `E2` value of words `2s, 2s + 1`. -/
@[inline] def laneF (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (31 - s))
      else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

theorem laneVal_eq (z : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Whir.laneVal z ((r.dec π).getD k []) s = FE2.toE2 (laneF z π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · show algebraMap K E2 (([] : List K).getD (31 - s) 0) = FE2.toE2 0
      rw [List.getD_nil, map_zero]
      rfl
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · show algebraMap K E2 _ = FE2.toE2 (FE2.ofK _)
      rw [toE2_ofK', toBF64_rowWordF]

/-! ## The fold of a row -/

/-- A fold round in the word field. -/
structure RndF where
  u₀ : FE2
  w : FE2
  c₀ : FE2
  c₁ : FE2
  α : FE2
  β : FE2

instance : Inhabited RndF := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Its value in `E2`. -/
def RndF.dec (r : RndF) : Whir.Rnd E2 :=
  ⟨FE2.toE2 r.u₀, FE2.toE2 r.w, FE2.toE2 r.c₀, FE2.toE2 r.c₁, FE2.toE2 r.α, FE2.toE2 r.β⟩

theorem bitsToNat_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.cons b u : Fin (n + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem bitsToNat_zero (u : Fin 0 → Bool) : bitsToNat u = 0 := by simp [bitsToNat]

/-- The lanes `L` (by lane index) folded by `j` rounds at the point `x`. -/
def foldRowF (x : FE2) : ℕ → List RndF → (ℕ → FE2) → (ℕ → FE2)
  | 0, _, L => L
  | j + 1, rs, L =>
    let r := rs.headD default
    let c := r.α + r.β * x
    foldRowF x j rs.tail fun u => L (2 * u + 1) + c * L (2 * u)

theorem foldRowE_eq (x : FE2) : ∀ (j : ℕ) {m : ℕ} (rs : List RndF) (L : (Fin (m + j) → Bool) → E2)
    (L' : ℕ → FE2), (∀ v, L v = FE2.toE2 (L' (bitsToNat v))) → ∀ u,
      Whir.foldRowE (FE2.toE2 x) j (rs.map RndF.dec) L u = FE2.toE2 (foldRowF x j rs L' (bitsToNat u))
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

/-- **A mid level's value at position `p`**: the row's lanes folded at `K(p)`, minus the high part there. -/
def valAtF (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwF a)

theorem domE_eq (h : ℕ) (hh : h ≤ 64) (x : Fin (2 ^ h)) (p : ℕ) (hp : (x : ℕ) = p) :
    Whir.domE h hh x = FE2.toE2 (FE2.ofK (kOfNat p)) := by
  rw [toE2_ofK', toBF64_kOfNat, ← hp]
  rfl

theorem valsE_eq (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (hκ : κ < 20) (hℓ : ℓ ≤ 8) {t : ℕ}
    (rs : List RndF) (hi : List FE2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t)
    (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Whir.laneVal z (Whir.rowAt rows k) s = FE2.toE2 (lane s)) :
    Whir.valsE z h ℓ κ hh (rs.map RndF.dec) (hi.map FE2.toE2) ps rows k =
      FE2.toE2 (valAtF κ ℓ rs hi p lane) := by
  unfold Whir.valsE
  simp only [valAtF]
  rw [domE_eq h hh (ps k) p hp, highEval_eq κ ℓ hκ hℓ, foldRowE_eq _ ℓ rs _ lane (fun v => hl _),
    bitsToNat_zero, toE2_sub']

theorem fvE_eq (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List RndF) (ps : Fin t → Fin (2 ^ h))
    (rows : List (List K)) (k : Fin t) (p : ℕ) (hp : (ps k : ℕ) = p) (lane : ℕ → FE2)
    (hl : ∀ s, Whir.laneVal z (Whir.rowAt rows k) s = FE2.toE2 (lane s)) :
    Whir.fvE z h ℓ hh (rs.map RndF.dec) ps rows k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) ℓ rs lane 0) := by
  unfold Whir.fvE
  rw [domE_eq h hh (ps k) p hp, foldRowE_eq _ ℓ rs _ lane (fun v => hl _), bitsToNat_zero]

end Lvm6.V

end ScopeLvm6VTwO

section ScopeLvm6VTwO2
-- New for lvm6 (WP TWO): the fast twin of W1's deployed opening `whirP`, part 2: the rounds, the weights (W1's
-- closures `WtE`, folded by substituting the challenge, valid for multiaffine weights: `wFolds_eq`), the glue, the
-- tail sumcheck, a level with a next one (`tw_mid`), the final level (`tw_fin`), and **`tw_whirP`**.

/-!
# The opening in the word field (TWO, part 2)

* `fRound`, `fRounds` (`tw_rounds`); `foldsCF` (`foldsC_eq`); `alphasF` (`alphasE_map`).
* **`wFolds_eq`**: a weight affine in its first `j` variables, folded by `j` rounds, is the weight at the rounds'
  challenges: `(wFolds j rs w).2 y = w.2 (α₁ … α_j ++ y)` (W1's `foldTab` doubles the evaluations; this does not).
  `WR κ m w φ`: `w` is admitted (`wokE`: affine in its `m + κ` variables) and `φ` is its fast form.
* `prodLF`, `eqLF`, `colLF`, `mleLF`, `psum`; `glueF` (`wGlueE_eq`), `gluedCF` (`gluedC_eq`).
* `fSumP` (`tw_sumP`), `fTail` (`tw_tail`), **`tw_mid`**, **`tw_fin`**, **`tw_whirP`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir (bitsToNat)

/-! ## Rounds and claims -/

/-- Fast `roundP chalE2 g`. -/
def fRound (g : ℕ) : VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrp g 1) fun v => VF.pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩

theorem tw_round (g : ℕ) : TwinF RndF.dec (Whir.roundP Whir.chalE2 g) (fRound g) := by
  unfold Whir.roundP fRound
  exact tw_bind tw_readF fun _ => tw_bind tw_readF fun _ => tw_bind tw_readF fun _ =>
    tw_bind tw_readF fun _ => tw_bind (tw_grp g 1) fun _ => tw_pure (by simp only [RndF.dec, toE2_getD])

/-- Fast `roundsP chalE2 g n`. -/
def fRounds (g : ℕ) : ℕ → VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRound g) fun r => VF.bind (fRounds g n) fun rs => VF.pure (r :: rs)

theorem tw_rounds (g : ℕ) : ∀ n, TwinF (List.map RndF.dec) (Whir.roundsP Whir.chalE2 g n) (fRounds g n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun r => Whir.roundsP Whir.chalE2 g n >>= fun rs => pure (r :: rs)) (tw_round g)
      fun _ => tw_bind (tw_rounds g n) fun _ => tw_pure rfl

theorem headD_map_dec : ∀ rs : List RndF, (rs.map RndF.dec).headD default = RndF.dec (rs.headD default)
  | [] => rfl
  | _ :: _ => rfl

theorem tail_map_dec : ∀ rs : List RndF, (rs.map RndF.dec).tail = rs.tail.map RndF.dec
  | [] => rfl
  | _ :: _ => rfl

/-- The claim after a fold round. -/
def foldClaimF (σ α β u₀ w c₀ c₁ : FE2) : FE2 :=
  u₀ + α * (σ - u₀) + α ^ 2 * w + β * c₀ + α * β * (c₁ - c₀)

theorem toE2_foldClaimF (σ α β u₀ w c₀ c₁ : FE2) :
    FE2.toE2 (foldClaimF σ α β u₀ w c₀ c₁) = Whir.foldClaim (FE2.toE2 σ) (FE2.toE2 α) (FE2.toE2 β)
      (FE2.toE2 u₀) (FE2.toE2 w) (FE2.toE2 c₀) (FE2.toE2 c₁) := by
  simp only [foldClaimF, Whir.foldClaim, ← coe_tE, map_add, map_mul, map_sub, map_pow]

/-- The claim after `j` rounds. -/
def foldsCF : ℕ → List RndF → FE2 → FE2
  | 0, _, σ => σ
  | j + 1, rs, σ =>
    let r := rs.headD default
    foldsCF j rs.tail (foldClaimF σ r.α r.β r.u₀ r.w r.c₀ r.c₁)

theorem foldsC_eq : ∀ (j : ℕ) (rs : List RndF) (σ : FE2),
    Whir.foldsC j (rs.map RndF.dec) (FE2.toE2 σ) = FE2.toE2 (foldsCF j rs σ)
  | 0, _, _ => rfl
  | j + 1, rs, σ => by
    have h := foldsC_eq j rs.tail (foldClaimF σ (rs.headD default).α (rs.headD default).β
      (rs.headD default).u₀ (rs.headD default).w (rs.headD default).c₀ (rs.headD default).c₁)
    rw [toE2_foldClaimF, ← tail_map_dec] at h
    simp only [Whir.foldsC, foldsCF, headD_map_dec]
    exact h

/-- The fold challenges of `j` rounds, first round first. -/
def alphasE : ℕ → List (Whir.Rnd E2) → List E2
  | 0, _ => []
  | j + 1, rs => (rs.headD default).α :: alphasE j rs.tail

def alphasF : ℕ → List RndF → List FE2
  | 0, _ => []
  | j + 1, rs => (rs.headD default).α :: alphasF j rs.tail

theorem alphasE_map : ∀ (j : ℕ) (rs : List RndF), alphasE j (rs.map RndF.dec) = (alphasF j rs).map FE2.toE2
  | 0, _ => rfl
  | j + 1, rs => congrArg₂ List.cons (congrArg Whir.Rnd.α (headD_map_dec rs))
      ((congrArg (alphasE j) (tail_map_dec rs)).trans (alphasE_map j rs.tail))

/-! ## Folding a multiaffine weight -/

theorem MA_le : ∀ (n m : ℕ) (f : List E2 → E2), Whir.MA (n + m) f → Whir.MA n f
  | 0, _, _, _ => trivial
  | n + 1, m, f, h => by
    rw [show n + 1 + m = n + m + 1 by omega] at h
    exact ⟨h.1, fun X => MA_le n m _ (h.2 X)⟩

/-- **The fold of a weight affine in its first `j` variables is the substitution of the challenges.** -/
theorem wFolds_eq : ∀ (j : ℕ) {m : ℕ} (rs : List (Whir.Rnd E2)) (w : Whir.WtE.Wt (m + j)),
    Whir.MA j w.2 → (Whir.wFolds (m := m) Whir.WtE j rs w).2 = fun y => w.2 (alphasE j rs ++ y)
  | 0, _, _, _, _ => rfl
  | j + 1, m, rs, w, h =>
    (wFolds_eq j (m := m) rs.tail (Whir.WtE.wFold w (rs.headD default).α) (Whir.MA.fold h _)).trans
      (funext fun _ => (h.1 _ _).symm)

/-- **A fast weight**: `w` is admitted at `κ` message variables and `m` lanes, and `φ` computes it. -/
abbrev WR (κ m : ℕ) (w : Whir.WtE.Wt (0 + m)) (φ : List FE2 → FE2) : Prop :=
  Whir.wokE κ m w ∧ ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)

theorem wFolds_val (j : ℕ) {m : ℕ} (rs : List RndF) (w : Whir.WtE.Wt (m + j)) (φ : List FE2 → FE2)
    (hma : Whir.MA j w.2) (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (x : List FE2) :
    (Whir.wFolds (m := m) Whir.WtE j (rs.map RndF.dec) w).2 (x.map FE2.toE2) =
      FE2.toE2 (φ (alphasF j rs ++ x)) := by
  rw [wFolds_eq j _ w hma]
  show w.2 (alphasE j (rs.map RndF.dec) ++ x.map FE2.toE2) = _
  rw [alphasE_map, ← List.map_append, hφ]

/-! ## The weights' factors -/

/-- `prodL` in the word field. -/
def prodLF (a : ℕ → FE2 → FE2) : ℕ → List FE2 → FE2
  | 0, _ => 1
  | n + 1, y => a 0 (y.headD 0) * prodLF (fun i => a (i + 1)) n y.tail

theorem toE2_prodLF : ∀ (n : ℕ) (a : ℕ → FE2 → FE2) (a' : ℕ → E2 → E2),
    (∀ i, i < n → ∀ X, FE2.toE2 (a i X) = a' i (FE2.toE2 X)) → ∀ y,
      FE2.toE2 (prodLF a n y) = Whir.prodL a' n (y.map FE2.toE2)
  | 0, _, _, _, _ => toE2_one'
  | n + 1, a, a', h, y => by
    have ih := toE2_prodLF n (fun i => a (i + 1)) (fun i => a' (i + 1))
      (fun i hi X => h (i + 1) (by omega) X)
    cases y with
    | nil =>
      show FE2.toE2 (a 0 0 * prodLF _ n []) = a' 0 0 * Whir.prodL _ n []
      rw [toE2_mul', h 0 (by omega), ih []]
      rfl
    | cons x y =>
      show FE2.toE2 (a 0 x * prodLF _ n y) = a' 0 (FE2.toE2 x) * Whir.prodL _ n (y.map FE2.toE2)
      rw [toE2_mul', h 0 (by omega), ih y]

theorem toE2_sum {ι : Type} (s : Finset ι) (f : ι → FE2) :
    FE2.toE2 (∑ i ∈ s, f i) = ∑ i ∈ s, FE2.toE2 (f i) := map_sum tE f s

/-- The OOD weight `eq(z, ·)` on `ν` variables. -/
def eqLF (ν : ℕ) (z y : List FE2) : FE2 :=
  prodLF (fun i X => z.getD i 0 * X + (1 - z.getD i 0) * (1 - X)) ν y

theorem toE2_eqLF (ν : ℕ) (z y : List FE2) :
    FE2.toE2 (eqLF ν z y) = Whir.eqL (ν := ν) (Whir.gv (z.map FE2.toE2)) (y.map FE2.toE2) :=
  toE2_prodLF ν _ _ (fun i hi X => by
    rw [dif_pos hi, toE2_add', toE2_mul', toE2_mul', toE2_sub', toE2_sub', toE2_one', toE2_getD]
    rfl) y

/-- The query weight at a position from its table `W = nwF (K(p))`. -/
def colLF (κ : ℕ) (W : List FK) (y : List FE2) : FE2 :=
  prodLF (fun i X => (1 - X) + FE2.mulK X (W.getD i 0)) κ y

theorem toE2_colLF (κ p : ℕ) (hκ : κ ≤ 20) (y : List FE2) :
    FE2.toE2 (colLF κ (nwF (kOfNat p)) y) = Whir.colL κ p (y.map FE2.toE2) :=
  toE2_prodLF κ _ _ (fun i hi X => by
    rw [toE2_add', toE2_sub', toE2_one', FE2.toE2_mulK, nwF_spec _ i (by omega), toBF64_kOfNat]
    rfl) y

/-- The final message's multilinear extension (`mleL (msgOf κ s)`). -/
def mleLF (κ : ℕ) (s y : List FE2) : FE2 :=
  ∑ c : Fin κ → Bool, s.getD (bitsToNat c) 0 *
    prodLF (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y

theorem toE2_mleLF (κ : ℕ) (s y : List FE2) :
    FE2.toE2 (mleLF κ s y) = Whir.mleL (Whir.msgOf κ (s.map FE2.toE2)) (y.map FE2.toE2) := by
  simp only [mleLF, Whir.mleL, Whir.msgOf]
  rw [toE2_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [toE2_mul', toE2_getD, toE2_prodLF κ _
    (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) (fun i hi X => ?_) y]
  rw [dif_pos hi, dif_pos hi]
  by_cases hc : c ⟨i, hi⟩ = true
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, toE2_sub', toE2_one']

/-- `(Σ_{k<n} λ^(k+2) f(k), λ^(n+2))`, with a running power. -/
def psum (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, lam * lam)
  | n + 1 => let r := psum lam f n; (r.1 + r.2 * f n, r.2 * lam)

theorem toE2_psum (lam : FE2) (f : ℕ → FE2) : ∀ n,
    FE2.toE2 (psum lam f n).1 = ∑ k ∈ Finset.range n, FE2.toE2 lam ^ (k + 2) * FE2.toE2 (f k) ∧
    FE2.toE2 (psum lam f n).2 = FE2.toE2 lam ^ (n + 2)
  | 0 => ⟨by simp [psum], by simp [psum, pow_two]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := toE2_psum lam f n
    refine ⟨?_, ?_⟩
    · show FE2.toE2 ((psum lam f n).1 + (psum lam f n).2 * f n) = _
      rw [toE2_add', toE2_mul', h1, h2, Finset.sum_range_succ]
    · show FE2.toE2 ((psum lam f n).2 * lam) = _
      rw [toE2_mul', h2]
      ring

/-! ## The tail sumcheck -/

/-- The round polynomial `c₀ + (c − 2c₀ − c₂) r + c₂ r²`. -/
def roundPolyF (c c₀ c₂ r : FE2) : FE2 := c₀ + (c - 2 * c₀ - c₂) * r + c₂ * r ^ 2

theorem toE2_roundPolyF (c c₀ c₂ r : FE2) :
    FE2.toE2 (roundPolyF c c₀ c₂ r) =
      Whir.roundPoly (FE2.toE2 c) (FE2.toE2 c₀) (FE2.toE2 c₂) (FE2.toE2 r) := by
  simp only [roundPolyF, Whir.roundPoly, ← coe_tE, map_add, map_mul, map_sub, map_pow, map_ofNat]

/-- Fast `sumP chalE2 g Φ M n τ c`. -/
def fSumP (g : ℕ) (φ μ : List FE2 → FE2) : ℕ → List FE2 → FE2 → VF Bool
  | 0, τ, c => VF.pure (decide (φ τ * μ τ = c))
  | n + 1, τ, c => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₂ => VF.bind (fGrp g 0) fun v =>
      fSumP g φ μ n (τ ++ [v.getD 0 0]) (roundPolyF c c₀ c₂ (v.getD 0 0))

theorem tw_sumP (g : ℕ) (Φ M : List E2 → E2) (φ μ : List FE2 → FE2)
    (hΦ : ∀ x : List FE2, Φ (x.map FE2.toE2) = FE2.toE2 (φ x))
    (hM : ∀ x : List FE2, M (x.map FE2.toE2) = FE2.toE2 (μ x)) :
    ∀ (n : ℕ) (τF : List FE2) (cF : FE2) (τ : List E2) (c : E2), τ = τF.map FE2.toE2 → c = FE2.toE2 cF →
      TwinF id (Whir.sumP Whir.chalE2 g Φ M n τ c) (fSumP g φ μ n τF cF)
  | 0, τF, cF, _, _, hτ, hc => by
    subst hτ hc
    refine tw_pure ?_
    show decide _ = decide _
    rw [hΦ, hM, ← toE2_mul']
    exact decide_eq_decide.mpr ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩
  | n + 1, τF, cF, _, _, hτ, hc => by
    subst hτ hc
    show TwinF id (Whir.readF Whir.chalE2 >>= fun c₀ => Whir.readF Whir.chalE2 >>= fun c₂ =>
      Whir.chalE2.grp g 0 >>= fun v => Whir.sumP Whir.chalE2 g Φ M n (τF.map FE2.toE2 ++ [v.getD 0 0])
        (Whir.roundPoly (FE2.toE2 cF) c₀ c₂ (v.getD 0 0))) (fSumP g φ μ (n + 1) τF cF)
    exact tw_bind tw_readF fun c₀ => tw_bind tw_readF fun c₂ => tw_bind (tw_grp g 0) fun v =>
      tw_sumP g Φ M φ μ hΦ hM n _ _ _ _
        (by rw [List.map_append, List.map_cons, List.map_nil, toE2_getD])
        (by rw [toE2_roundPolyF, toE2_getD])

/-! ## The final level -/

end Lvm6.V

end ScopeLvm6VTwO2

section ScopeLvm6Stmt
/-
# The top-level statements of lvm6 and the certificate's assembly (WP S; BLUEPRINT §5 T5–T9)

The programs are written by later work packages (`prog6` and `VS` by V1, `EX` and `extX` by X2,
the circuit's relation by CA–CD), so each statement here is a `Prop` about them, named as the
theorem that will prove it (`Stmt.node6V` is what `node6` proves, and so on). **Load-bearing**:
everything in this file; the certificate depends on exactly the fields of `Open6`.

* **`schemeOf prog sh vk`** (decision of 2026-11-22, WP ASM): the compiled scheme of `FORMAT6.md`
  v2.4 is V1's `Lvm6.V.schemeP (toV sh) vk (prog sh vk)`: V1's specified scheme `scheme6V`
  (statements are the header's bytes, the seed is `a₀ ‖ HDR`, v2.5, the check `hdrOkWith` (magic, `b`, `n`,
  `c'`, `vk`, statement), read widths `rwOf (sched6 sh)`, challenges `chalOf`: `chal6` and the PoW
  lane are its lanes 0–1 and 2, `e2OfE_chalOf`, `powOK6_iff`) with the interactive program `prog`
  in place of the schedule walk. WP ASM instantiates `prog` with the composed phase programs
  `Lvm6.prog6` (`Lvm6AsmProg`); V1's `replay_refines` turns the executable walk into this scheme.
* **`Stmt.refines6`** (T7): `V_S` accepting on a log implies the compiled verifier accepting.
* **`Stmt.VS_queries`**: `V_S` asks at most `qS` queries.
* **`Stmt.node6V`** (T6): a header the executable checks accept (statement `c`, key `vk`) and a
  stack satisfying the good relation give the relation for the witness read from the stack (`witOf6`: the blocks in leaf
  mode; in node mode the left child from `STREAM` and the right `W` leaf with `σ_leaf`).
  `Good6 rest = TreeOk ∧ rest`: the tree part is frozen, `rest` (sponge, typed, mini-bus,
  `STREAM`), `childOf` and `sigLeafOf` are §T parameters. **`node6_leaf`** proves the leaf case now.
* **`ExtEq6 EX K`** (T8 `ext_eq6`): on every available log (`Avail`), the extractor is the
  specification extractor `Eideal K` of the knowledge certificate `K` (T5 `kcert6`).
* **`Stmt.computes6`** (T8): `extX` computes `EX` within `2^47 + 8192·t`.
* **`submissionOf VS EX extX`**, **`declared6`**, **`Open6`** and **`certified_of`** (T9): the
  certificate against `declared6` from the six obligations of `Open6`, proved here.

**Constants** (decision of 2026-11-22): `qV = qVlvm = 16384` everywhere (`claim.json`,
`LvmVerifier`); `declared6`'s fuel `2^47 + 8192·t` is the value `claim.json` takes at CERT.
The static guard of BLUEPRINT §2.4 (`V = W ∘ guard ∘ V_S`) is CERT's: instantiate `VS` with the
guarded program.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast Lvm.T LeanVM.Parameters
open RecursionFast.WitnessSending (encode decode encodeF)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal

/-! ## The compiled scheme (T5's object) -/

/-- **The compiled scheme** of the interactive program `prog` (of the header's bytes) at the shape
`sh` under the key `vk`: V1's specified scheme of `sched6 sh` with `P := prog sh vk`. -/
def schemeOf (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape)
    (vk : Digest) : Lvm.FS.Scheme :=
  V.schemeP (toV sh) vk (prog sh vk)

/-! ## T5, T8: the knowledge certificate and the extractor -/

section Ext

variable {S : Lvm.FS.Scheme} {R : Digest → Wit → Prop}

end Ext

/-- The declared fuel `2^47 + 8192·t`. -/
def fuel6 (t : ℕ) : ℕ := 2 ^ 47 + 8192 * t

/-! ## T9: the submission and its certificate -/

/-- **The submission** with `S` branch `VS`: `'S'` → `VS`, otherwise witness sending; the honest
prover sends the witness (`δ = 0`); `ε = 2^-128`; fuel `2^47 + 8192·t`. -/
def submissionOf (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) :
    Submission where
  V := Vwith VS
  P := fun _ _ w => .ret (encodeF w)
  E := EX
  ext := extX
  ε := ((1 / 2 ^ 128 : ℚ≥0) : ℝ≥0)
  δ := ((0 : ℚ≥0) : ℝ≥0)
  qV := qVlvm
  fuel := fuel6

section Assembly

variable (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg)

theorem submissionOf_ε : (submissionOf VS EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 := by
  simp only [submissionOf]; push_cast; rw [one_div, inv_pow]

theorem submissionOf_δ : (submissionOf VS EX extX).δ = 0 := by simp [submissionOf]

end Assembly

end Lvm6

end ScopeLvm6Stmt

section ScopeLvm6Step16Def
-- Lightweight zero-legacy Step-16 `1-SP` constants (`magicB`, `isB`, `isBH`, `pzB = 74728`, `mem6B`,
-- `fuel6B`, `declared6B`, `submissionOfB`). Replaces legacy `Lvm6UnionBV` / `Lvm6UnionBExt` imports so
-- `CompactBVerify` and `Solution` stay 100% free of legacy 3L modules.

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast

/-- Step-16 `1-SP` (Shape B) magic (version 3). -/
def magicB : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x03]

/-- **A version-3 proof**: byte 7 is `3`. -/
def isB (π : Proof) : Bool := π.data.getD 7 0 == 0x03

/-- **A version-3 statement** (header bytes): byte 7 is `3`. -/
def isBH (x : List UInt8) : Bool := x.getD 7 0 == 0x03

/-- **The statement's version byte is the proof's.** -/
theorem isBH_take (π : Proof) (n : ℕ) (hn : 8 ≤ n) : isBH (π.data.toList.take n) = isB π := by
  simp only [isBH, isB, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_take,
    show 7 < n by omega, if_true, Array.getElem?_toList]

end Lvm6.Cert

namespace Lvm6.XB

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X
open scoped NNReal

/-- The canonical unpacked `S` proof size of Step-16 `1-SP` (`P17B.piLen = 74,728 B`). -/
def pzB : ℕ := 74728

/-- Base heap size for the 3-level Step-16 extractor (`2^36` words). -/
def mem6B : ℕ := 68719476736

/-- Declared extractor fuel (`2^48 + 8192 * t`). -/
def fuel6B (t : ℕ) : ℕ := 281474976710656 + 8192 * t

/-- Declared claim with `fuel_base = 2^48` and `fuel_per_word = 8192`. -/
noncomputable def declared6B : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 281474976710656 + 8192 * t

/-- Submission wrapper with `fuel := fuel6B`. -/
def submissionOfB (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Submission :=
  { submissionOf VS EX extX with fuel := fuel6B }

end Lvm6.XB

end ScopeLvm6Step16Def
end BroadPackedBundle0183Part1

section BroadLvm6VHdr
-- New for lvm6 (WP-V1, part 2): S's bridge `Stmt.hdrView_okV`: a header the scheme's check accepts
-- (`V.hdrOkWith` on its bytes, `u64At`/`digestAt`) has a well-formed view (`hdrView`, `rdU64`/`rdD`) whose
-- statement is `c` and whose key is `vk`.

/-!
# The header codec bridge

* `toNat_rdU64`: S's `rdU64 x o` is `Lvm.u64At` of the same bytes (`toNat_kOfBytes`, `toNat_laneAt`);
* `rdD_eq`: S's `rdD x o` is `Lvm.digestAt` of the same bytes;
* **`hdrView_okV`**: `Stmt.hdrView_okV` (S `5697db44`, `Lvm6Stmt`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.Replay

theorem toNat_rdU64 (x : List UInt8) (o : Nat) : (rdU64 x o).toNat = Lvm.u64At ⟨x.toArray⟩ o := by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat = (Lvm.laneAt ⟨x.toArray⟩ o).toNat
  rw [Lvm.VEq.toNat_kOfBytes, Lvm.VEq.toNat_laneAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lvm.VEq.getD_drop_bytes, get!_bl, bl_mk]

theorem rdD_eq (x : List UInt8) (o : Nat) : rdD x o = Lvm.digestAt ⟨x.toArray⟩ o := by
  apply Vector.ext
  intro i hi
  simp only [rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
  rw [Lvm.VEq.getD_drop_bytes, get!_bl, bl_mk]

theorem rdU64_eq_zero (x : List UInt8) (o : Nat) : rdU64 x o = 0 ↔ Lvm.u64At ⟨x.toArray⟩ o = 0 := by
  rw [← toNat_rdU64]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩

theorem rdU64_eq_one (x : List UInt8) (o : Nat) : rdU64 x o = 1 ↔ Lvm.u64At ⟨x.toArray⟩ o = 1 := by
  rw [← toNat_rdU64]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩

private theorem hdrView_stmt (sh : Shape) (x : List UInt8) :
    stmtOf (hdrView sh x) = V.stmtWith leafStmt nodeStmt ⟨x.toArray⟩ := by
  simp only [stmtOf, hdrView, V.stmtWith, rdU64_eq_zero, rdD_eq, toNat_rdU64, leafStmtF_eq, nodeStmtF_eq]

theorem hdrView_of_checks (sh : Shape) (vk c : Digest) (x : List UInt8) {magicOK : Bool}
    (h : let bytes : ByteArray := ⟨x.toArray⟩
      (magicOK && decide (Lvm.digestAt bytes 88 = vk) &&
        (Lvm.u64At bytes 8 == 0 || Lvm.u64At bytes 8 == 1) &&
        Lvm.u64At bytes 16 == 2 ^ sh.logN &&
        (Lvm.u64At bytes 8 != 0 || decide (Lvm.digestAt bytes 56 = Lvm.zeroDigest)) &&
        decide (c = V.stmtWith leafStmt nodeStmt bytes)) = true) :
    HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk := by
  obtain ⟨h, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hc'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hvk⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [hdrView, rdU64_eq_zero, rdU64_eq_one] using
      (Bool.or_eq_true_iff.mp hb).imp beq_iff_eq.mp beq_iff_eq.mp
  · simpa only [hdrView, toNat_rdU64] using beq_iff_eq.mp hn
  · intro h0
    simp only [hdrView, rdU64_eq_zero] at h0
    simp only [hdrView, rdD_eq]
    rcases Bool.or_eq_true_iff.mp hc' with h1 | h1
    · exact absurd h0 (bne_iff_ne.mp h1)
    · exact of_decide_eq_true h1
  · simp [hdrView]
  · rw [stmtOk, hdrView_stmt]
    exact hc
  · simpa only [hdrView, rdD_eq] using of_decide_eq_true hvk

end Lvm6
end BroadLvm6VHdr
