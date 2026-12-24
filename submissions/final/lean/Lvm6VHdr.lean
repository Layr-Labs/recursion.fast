import Lvm6VTw
import Lvm6WhirProg
import Lvm6VMulB
import LvmLog
import PackedBundle0144Part1
import LvmWhirParamsJ
import PackedBundle0187Part1
import LvmFrontMech
import PackedBundle0124
import RecursionFast.Library.PaperTheorem
import PackedBundle0049
import PackedBundle0090Part2
import LvmXComputes
import LvmFSGen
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

theorem fe2MulKB_eq (a : FE2) (k : FK) : fe2MulKB a k = FE2.mulK a k := by
  unfold fe2MulKB FE2.mulK
  rw [fkMulB_eq, fkMulB_eq]

/-- `W_{i+1}(a) = W_i(a)² + W_i(e_i)·W_i(a) = (W_i(a) + W_i(e_i))·W_i(a)`. -/
@[inline] def vStep (r w : FK) : FK := fkMulB (w + r) w

theorem vStep_eq (r w : FK) : vStep r w = w * w + r * w := by
  rw [vStep, fkMulB_eq, add_mul]

/-- `[W_i(a), …, W_{i+n}(a)]` from `W_i(a)` and the roots `W_{i+j}(e_{i+j})`, `j < n`. -/
def vanL : List FK → FK → List FK
  | [], w => [w]
  | r :: rs, w => w :: vanL rs (vStep r w)

theorem vanL_length : ∀ (rs : List FK) (w : FK), (vanL rs w).length = rs.length + 1
  | [], _ => rfl
  | _ :: rs, _ => by simp only [vanL, List.length_cons, vanL_length rs]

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

theorem toE2_headD' (l : List FE2) : FE2.toE2 (l.headD 0) = (l.map FE2.toE2).headD 0 := map_headD tE l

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

section ScopeLvmCertSGen
-- WP-14 (ASM). New for lvm (BLUEPRINT §7.1–7.2, A15, A16): the `S` branch's scheme for WP-5's
-- compiler, the top-level shape of the IOP verifier `P_S`, the doom root, the witness of an
-- accepted `S` proof, and a generic `KCert` from a whole-program `Spec` (leanVM
-- `Spec.toCertOfLead`, `LV/formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Cert.lean`, ported as
-- `LvmSpecRulesCert`; the top-level shape follows leanVM `EndToEnd/Sound/Assemble.lean`'s
-- `realSpec`: the commitments' doom, then the phases, then the stacked openings).















-- ===== end of `LvmCompileKS` =====

-- ===== merged from `LvmSubmission` (GOLF module merge: `LvmSubmission.lean` is now a stub importing `LvmCertS`) =====
section
-- WP-14 (ASM). New for lvm (BLUEPRINT §7.1 "glue", A15); the pattern is FR's
-- `FRSubmission4Fin`/`FRNodeRows4RepF` (`certificate_sub4F`, `boundsOK`, `boundsOK_claim`) at
-- rf-k@8bff272b, with the `S` branch's soundness from WP-5's compiler (`kstate_of_kcert`,
-- `KState.congr`) instead of FR's per-chain potential.

/-!
# The submission and its certificate from named obligations

`subWith VS E ext` is the submission with

* `V := Vwith VS` (`'S'` → `VS`, otherwise the witness-sending decision, `LvmVerifier`);
* `P := encodeF` (the `W` kind; `δ = 0`, `LvmVerifier.complete`);
* `E`, `ext`: the extractor's specification and program (WP-13a: `Eden … (extIRWith piSz dec)`
  on the domain, the search/`W` branch outside it);
* `ε = 2^-128` and `δ = 0` as casts from `ℚ≥0` (gate rule 4), `qV = 16384`,
  `fuel t = 2^46 + 2^13 t` (`Lvm.X.fuel`).

**`certificate_subWith`**: the contract's `Certificate (subWith VS E ext)` from five obligations,
whose statements are final (they are generic in `VS`, `E`, `ext`; the final assembly instantiates
them):

| name | statement | owner |
|---|---|---|
| `hq` | `∀ H vk c π, isS π → |(VS vk c π).queries H| ≤ qVlvm` | WP-11a driver / WP-14 |
| `hc` | `Computes ext E Lvm.X.fuel` | WP-13a |
| `hsz` | `ext.body.size ≤ progCap` | WP-13a |
| `hEW` | `∀ c π L, isS π = false → E c π L = decode π` | WP-13a (FR `ext_W`) |
| `hS` | `∀ vk, SSound VS E vk` | WP-14 (`LvmCertS`), WP-13a (`E = Ex`) |

**`SSound VS E vk`**: a scheme `Sc` (WP-5 `Scheme`) and a knowledge certificate
`K : KCert Sc (Rel (accV VS vk))` with `εFS K ≤ 2^-128`, such that `VS` accepting an `'S'` proof on a
log implies `Sc.V` accepting it (`KState.congrV`'s condition), and `E` equal to `Sc.Ex K.ext` on
accepted `'S'` proofs over logs of potential below `1` (`μ K L < 1`: no bad entry, and the replayed
history is outside doom and luck, `LvmCertSGood.final_good`), or else a witness of the relation
(FR's search branch outside the domain). The proof is `KState.congr` on `kstate_of_kcert K`, then `KState.mono` and
`KState.ks`.

The current instance and its open obligations are in `LvmSubmissionS`.
-/

namespace Lvm.T

open RecursionFast
open RecursionFast.WitnessSending (encode decode encodeF)
open scoped NNReal

/-- The `S` proof size at `P20` (`sizes_P20`: 464,544 bytes). -/
def piSz : ℕ := Lvm.piSize Lvm.P20

/-- **The submission** with SNARK branch `VS`, extractor specification `E` and program `ext`. -/
def subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) : Submission where
  V := Vwith VS
  P := fun _ _ w => .ret (encodeF w)
  E := E
  ext := ext
  ε := ((1 / 2 ^ 128 : ℚ≥0) : ℝ≥0)
  δ := ((0 : ℚ≥0) : ℝ≥0)
  qV := qVlvm
  fuel := Lvm.X.fuel

section Facts
variable (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)

theorem subWith_acc : (subWith VS E ext).acc = accV VS := acc_eq VS _ rfl rfl

theorem subWith_ε : (subWith VS E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 := by
  simp only [subWith]; push_cast; rw [one_div, inv_pow]

theorem subWith_δ : (subWith VS E ext).δ = 0 := by simp [subWith]

end Facts

/-- **The `S` branch's knowledge soundness** (see the module docstring). -/
def SSound (VS : SProg) (E : Digest → Proof → Log → Option Wit) (vk : Digest) : Prop :=
  ∃ (Sc : Lvm.FS.Scheme) (K : Lvm.FS.KCert Sc (Rel (accV VS vk))),
    Sc.CapCommitOK ∧
    Lvm.FS.Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧
    (∀ L c π, isS π = true → (VS vk c π).runLog L = some true → (Sc.V c π).runLog L = some true) ∧
    (∀ L c π, isS π = true → L.length ≤ logCap → Lvm.FS.Scheme.μ K L < 1 →
      (Sc.V c π).runLog L = some true →
      (∃ w, E c π L = some w ∧ Rel (accV VS vk) c w) ∨ E c π L = Sc.Ex K.ext c π L)

/-- **Knowledge soundness of `Vwith VS`** under the key `vk`, from `SSound` and `E`'s `W` branch. -/
theorem ks_subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm)
    (hEW : ∀ c π L, isS π = false → E c π L = decode π) (vk : Digest) (hS : SSound VS E vk) :
    KS (Rel ((subWith VS E ext).acc vk)) ((subWith VS E ext).V vk) (subWith VS E ext).E
      (subWith VS E ext).ε (subWith VS E ext).qV := by
  obtain ⟨Sc, K, hCap, hε, hV, hE⟩ := hS
  rw [subWith_acc, subWith_ε]
  have k := (Lvm.FS.KState.congr (Lvm.FS.Scheme.kstate_of_kcert K hCap) (V' := Vwith VS vk) (E' := E) (by
    intro L c π hl hμ hacc
    cases h : isS π
    · left
      obtain ⟨w, hw, hR⟩ := V_W_runLog VS vk c π h hacc
      exact ⟨w, by rw [hEW c π L h, hw], hR⟩
    · rw [V_S VS vk c π h] at hacc
      have hv := hV L c π h hacc
      rcases hE L c π h hl hμ hv with hw | he
      · exact .inl hw
      · exact .inr ⟨hv, he⟩)).mono hε
  exact k.ks fun H c π => V_queries_le VS H (hq H) vk c π

/-- **The contract's `Certificate`** of `subWith VS E ext` from the five obligations. -/
theorem certificate_subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm)
    (hc : Computes ext E Lvm.X.fuel) (hsz : ext.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → E c π L = decode π) (hS : ∀ vk, SSound VS E vk) :
    Certificate (subWith VS E ext) where
  secure vk := ks_subWith VS E ext hq hEW vk (hS vk)
  complete vk := by
    rw [subWith_δ]; exact complete VS _ rfl rfl rfl vk
  computes := hc
  cap := ⟨by rw [subWith_ε]; rfl, by rw [subWith_δ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
    Lvm.X.fuel_le_budget, hsz⟩

/-! ## The declared claim -/

/-- The submission's numbers are within `D`'s, and `D`'s fuel within the budget. -/
def BoundsOK (D : Declared) (S : Submission) : Prop :=
  S.ε ≤ D.ε ∧ S.δ ≤ D.δ ∧ S.qV ≤ D.qV ∧ ∀ t, S.fuel t ≤ D.fuel t ∧ D.fuel t ≤ extractorBudget t

/-- **The certificate against a declared claim.** -/
theorem certificateR_of {D : Declared} {S : Submission} (hC : Certificate S) (hb : BoundsOK D S) :
    CertificateR D S := ⟨hC, hb⟩

/-- **The bounds at `claim.json`'s numbers** (the rendered forms of `render-challenge.py`):
`error 1/2^128`, `completeness_error 0`, `qV 16384`, `fuel_base 2^46`, `fuel_per_word 8192`. -/
theorem boundsOK_claim (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) :
    BoundsOK ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext) := by
  refine ⟨?_, by simp [subWith], le_of_eq rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
  · simp only [subWith]; push_cast; norm_num
  · simp [subWith, Lvm.X.fuel, Lvm.X.fuelBase, Lvm.X.fuelPerWord]
  · simp only [extractorBudget]; omega

/-- **The obligations** of a submission `subWith VS E ext` (the five hypotheses of
`certificate_subWith`). -/
def OpenWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) : Prop :=
  (∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm) ∧ Computes ext E Lvm.X.fuel ∧
    ext.body.size ≤ progCap ∧ (∀ c π L, isS π = false → E c π L = decode π) ∧
    ∀ vk, SSound VS E vk

/-- The certificate of `subWith VS E ext` against `claim.json`, from its obligations. -/
theorem certificateR_claim (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (h : OpenWith VS E ext) :
    CertificateR ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext) :=
  certificateR_of (certificate_subWith VS E ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (boundsOK_claim VS E ext)

end Lvm.T
end

end ScopeLvmCertSGen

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

/-- **The next level's weight** (`wGlueE` on the substituted weight `φ`): `φ + λ eq(z, ·) + Σ λ^(k+2) col_k`. -/
def glueF (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Whir.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Whir.TailOut E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Whir.gv (zv.map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Whir.wGlueE κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Whir.eqL o.z (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Whir.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ, hz, hlam, ← toE2_eqLF (ko + 1) zv x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t,
    ← (toE2_psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1, glueF, toE2_add', toE2_add',
    toE2_mul']

/-- **The next level's claim** `σ + λ y + Σ_{k<t} λ^(k+2) c_k`. -/
def gluedCF (σ y lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  σ + lam * y + (psum lam (fun k => cs.getD k 0) t).1

theorem gluedC_eq (t : ℕ) (σ y lam : FE2) (cs : List FE2) :
    Whir.gluedC (FE2.toE2 σ) (FE2.toE2 y) (FE2.toE2 lam) (fun k : Fin t => FE2.toE2 (cs.getD k 0)) =
      FE2.toE2 (gluedCF σ y lam t cs) := by
  rw [Whir.gluedC, gluedCF, toE2_add', toE2_add', toE2_mul', (toE2_psum lam _ t).1,
    ← Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) * FE2.toE2 (cs.getD k 0)) t]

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

/-! ## A level's interface -/

/-- A level's interface output in the word field. -/
structure TailOutF where
  hi : List FE2
  zv : List FE2
  y : FE2
  qv : List FE2
  c : List FE2

/-- Its value. -/
noncomputable def TailOutF.dec {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (o : TailOutF) :
    Whir.TailOut E2 L.ko L.t n :=
  ⟨o.hi.map FE2.toE2, Whir.gv (o.zv.map FE2.toE2), FE2.toE2 o.y, Whir.qPos L (o.qv.map FE2.toE2),
    Whir.qLam L (o.qv.map FE2.toE2), fun k => FE2.toE2 (o.c.getD k 0)⟩

/-- Fast `tailP`: the high part, the next commitment, the bind, the OOD group and value, the query group, the
openings, and the values `valsF` derives from the opened rows. -/
def fTail (nh ht wd i gO ko gQ kq : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOutF :=
  VF.bind (fE2Reads nh) fun hi => VF.bind fSep fun _ => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrp gO ko) fun zv => VF.bind fReadF fun y => VF.bind (fGrp gQ (kq + 1)) fun qv =>
  VF.bind (fQuery i (psF qv)) fun r => fun π tr => some (⟨hi, zv, y, qv, valsF π hi qv r⟩, tr)

theorem tw_tail {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ht wd i gO gQ : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) (psF : List FE2 → List ℕ)
    (hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos L (qv.map FE2.toE2) k : ℕ)) = psF qv)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2)
    (hv : ∀ π hi qv (r : RowsF) (k : Fin L.t), vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π) k =
      FE2.toE2 ((valsF π hi qv r).getD k 0)) :
    TwinF (TailOutF.dec L) (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals)
      (fTail L.nh ht wd i gO L.ko gQ L.kq psF valsF) := by
  unfold Whir.tailP fTail
  refine tw_bind (tw_readFs L.nh) fun hi => tw_bind tw_sep fun _ => tw_bind (tw_commit ht wd) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grp gO L.ko) fun zv => tw_bind tw_readF fun y => tw_bind (tw_grp gQ (L.kq + 1)) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query i (psF qv)) fun π r rows hr tr => ?_
  subst hr
  refine Option.Rel.some ⟨?_, rfl⟩
  show Whir.TailOut.mk _ _ _ _ _ (fun k => FE2.toE2 ((valsF π hi qv r).getD k 0)) =
    Whir.TailOut.mk _ _ _ _ _ (vals (hi.map FE2.toE2) (Whir.qPos L (qv.map FE2.toE2)) (r.dec π))
  congr 1
  funext k
  exact (hv π hi qv r k).symm

/-! ## A level with a next one -/

theorem getD_ofFn {t : ℕ} (f : Fin t → FE2) (k : ℕ) (hk : k < t) : (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk]
  rfl

/-- A mid level's values at its `t` positions. -/
def valsMidF (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtF κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

theorem ladP_claim {n ℓ : ℕ} {lad : Whir.Lad E2 Whir.WtE n ℓ} {w : Whir.WtE.Wt (0 + ℓ)} {s s' : E2}
    {fp : VF Bool} (h : s = s') (H : TwinF id (Whir.ladP Whir.chalE2 lad w s') fp) :
    TwinF id (Whir.ladP Whir.chalE2 lad w s) fp := h ▸ H

/-- **Fast level with a next one**: the rounds, the interface, then the next level on the glued weight and claim. -/
def fMid (i ko ℓ h h' ℓ' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs =>
  VF.bind (fTail ℓ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) ko gQ kq (posListF h c t) (valsMidF z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueF ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

/-- **A level with a next one**: from a fast form of an admitted weight, and the next level's twin. -/
theorem tw_mid (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : Whir.Lad E2 Whir.WtE (2 ^ h') ℓ') (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (Whir.ladP Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (Whir.ladP Whir.chalE2
      (.mid (Whir.midE i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w (FE2.toE2 σ))
      (fMid i ko ℓ h h' ℓ' kq t c gQ z frest φ σ) := by
  rw [Whir.ladP]
  unfold fMid
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midE i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs => tw_bind (tw_tail _ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) gQ _ (posListF h c t) hps
    (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · refine ladP_claim ?_ (hrest _ _ _ ⟨Whir.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le _ (fun y => φ (alphasF ℓ rs ++ y))
        (fun x => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 x) _ o.zv rfl
        (o.qv.getD (kq + 1) 0) (toE2_getD _ _).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-! ## The final level -/

noncomputable abbrev finLit : Whir.FinLv E2 Whir.WtE (2 ^ 17) 5 :=
  Whir.finEOfI Params17.levels 2 8 5 17 3 26 7 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The final level's row check in the word field. -/
def finRowsOK (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 26, foldRowF (FE2.ofK (kOfNat (posNF 17 7 qv k))) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF 8 5 s (nwF (kOfNat (posNF 17 7 qv k))))

set_option maxRecDepth 10000 in
theorem finRowsOK_iffL (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOK π rs s qv r = true ↔ ∀ k : Fin finLit.Fv.t,
      finLit.fv (rs.map RndF.dec) (Whir.fPos finLit.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLit.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (finLit.Fv.dom (Whir.fPos finLit.Fv (qv.map FE2.toE2) k)) := by
  unfold finRowsOK
  rw [decide_eq_true_iff]
  refine forall_congr' fun k => ?_
  have hp := posE2_val 17 7 4 26 (by norm_num) (by norm_num) qv k
  show _ ↔ Whir.fvE false 17 5 (by norm_num) (rs.map RndF.dec)
      (Whir.posE2 17 7 4 26 (by norm_num) (by norm_num) (fun i => (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (Whir.fpolyE 8 5 (s.map FE2.toE2) Whir.lane0).eval
      (Whir.domE 17 (by norm_num) (Whir.posE2 17 7 4 26 (by norm_num) (by norm_num)
        (fun i => (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 17 5 (by norm_num) rs _ (r.dec π) k (posNF 17 7 qv k) hp _
    (fun s => laneVal_eq false π r k s), domE_eq 17 (by norm_num) _ _ hp,
    fpolyEval_eq 8 5 (by norm_num) (by norm_num) s]
  exact ⟨fun h => congrArg FE2.toE2 h, fun h => FE2.toE2_injective h⟩

theorem finRowsOK_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOK π rs s qv r = true ↔ ∀ k : Fin Whir.finD.Fv.t,
      Whir.finD.fv (rs.map RndF.dec) (Whir.fPos Whir.finD.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (Whir.finD.Fv.fpoly (s.map FE2.toE2) Whir.lane0).eval
          (Whir.finD.Fv.dom (Whir.fPos Whir.finD.Fv (qv.map FE2.toE2) k)) := by
  rw [Whir.finD_eq]
  exact finRowsOK_iffL π rs s qv r

/-- **The fast final level**: rounds, final polynomial, bind, position group, openings, row check, tail sumcheck. -/
def fFin (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 9 5) fun rs => VF.bind (fE2Reads 261) fun s => VF.bind fSep fun _ => VF.bind (fGrp 17 3) fun qv =>
  VF.bind (fQuery 2 (posListF 17 7 26 qv)) fun r => fun π tr =>
    if finRowsOK π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) 8 [] (foldsCF 5 rs σ) π tr
    else none

theorem tw_fin (w : Whir.WtE.Wt (0 + 5)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 8 5 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.fin Whir.finD) w (FE2.toE2 σ)) (fFin φ σ) := by
  rw [Whir.finD_eq, Whir.ladP]
  unfold Whir.finP fFin
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.fPos finLit.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 17 7 26 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 17 7 4 26 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 9 5) fun rs => tw_bind (tw_readFs 261) fun s => tw_bind tw_sep fun _ => tw_bind (tw_grp 17 3) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 2 (posListF 17 7 26 qv)) fun π r rows hr tr => ?_
  subst hr
  by_cases hok : finRowsOK π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOK_iffL π rs s qv r).mp hok)]
    exact tw_sumP 2 (Whir.wFolds Whir.WtE 5 (rs.map RndF.dec) w).2 (Whir.mleL (Whir.msgOf 8 (s.map FE2.toE2)))
      (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) (wFolds_val 5 rs w φ (MA_le 5 8 w.2 hw.1.2) hw.2)
      (fun x => (toE2_mleLF 8 s x).symm) 8 [] (foldsCF 5 rs σ) [] _ rfl (foldsC_eq 5 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h => hok ((finRowsOK_iffL π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

theorem tw_L1 (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (Whir.ladP Whir.chalE2 (.mid Whir.mid1 (.fin Whir.finD)) w (FE2.toE2 σ))
      (fMid 1 12 4 19 17 5 6 38 6 17 false fFin φ σ) := by
  rw [Whir.mid1_eq]
  exact tw_mid 1 12 4 19 8 5 17 6 38 6 17 (6584 - 5) false
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ tw_fin w φ σ hw

/-- A batched claim from a weight and a value in the word field (`FClaim.dec`'s form). -/
def clDec (f : List FE2 → FE2) (v : FE2) : (List E2 → E2) × E2 :=
  (fun x => FE2.toE2 (f (x.map FE2.ofE2)), FE2.toE2 v)

/-- The first 22 entries of a word-field list, zero-padded (W1's `padD` in the word field; `M = 22`). -/
def padF (y : List FE2) : List FE2 := List.ofFn fun i : Fin 22 => y.getD i 0

theorem padD_map (x : List FE2) : Whir.padD (x.map FE2.toE2) = (padF x).map FE2.toE2 :=
  List.ext_getElem (by simp [Whir.padD, padF]) fun i _ _ => by
    simp only [Whir.padD, padF, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

/-- A table affine in its first `n` variables stays so when read on the first `n` entries, zero-padded. -/
theorem MA_ofFn_getD' : ∀ (n : ℕ) (f : List E2 → E2), Whir.MA n f →
    Whir.MA n fun y => f (List.ofFn fun i : Fin n => y.getD i 0)
  | 0, _, _ => trivial
  | n + 1, f, h => by
    have hc : ∀ (X : E2) (x : List E2), (List.ofFn fun i : Fin (n + 1) => (X :: x).getD i 0) =
        X :: List.ofFn fun i : Fin n => x.getD i 0 := fun X x => by simp [List.ofFn_succ]
    refine ⟨fun X x => ?_, fun X => ?_⟩
    · simp only [hc]
      exact h.1 X _
    · simp only [hc]
      exact MA_ofFn_getD' n (fun y => f (X :: y)) (h.2 X)

/-- **The fast deployed opening** of a claim given in the word field (the claim is read on the first 22
entries, zero-padded, as W1's `w₀` reads it through `padD`). -/
def fWhir (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMid 0 16 5 21 19 4 9 56 6 18 true
    (fMid 1 12 4 19 17 5 6 38 6 17 false fFin)
    (fun y => f ((padF y).drop 5 ++ (padF y).take 5)) v

/-- **`fWhir` is a fast twin of W1's deployed opening `whirP`**, for a claim whose level-0 table `w₀` (the
weight read on the first 22 entries, zero-padded, rotated) is affine in each of its 22 variables (`wokE`'s `MA`;
`Whir.MA_w₀` gives it from S's `Multiaffine 22`). -/
theorem tw_whirPw (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 22 (Whir.w₀ (clDec f v)).2) :
    TwinF id (Whir.whirP (clDec f v)) (fWhir f v) := by
  have hval : ∀ x : List FE2, (Whir.w₀ (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y => f ((padF y).drop 5 ++ (padF y).take 5)) x) := fun x => by
    show FE2.toE2 (f (((Whir.padD (x.map FE2.toE2)).drop 5 ++
      (Whir.padD (x.map FE2.toE2)).take 5).map FE2.ofE2)) = _
    rw [padD_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  unfold Whir.whirP Whir.ladD
  rw [Whir.mid0_eq]
  exact tw_mid 0 16 5 21 13 4 19 9 56 6 18 (68539 - 4) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ tw_L1 (Whir.w₀ (clDec f v)) _ v ⟨⟨rfl, hma⟩, hval⟩

/-- **`fWhir` is a fast twin of W1's deployed opening `whirP`**, for a claim whose weight is affine in each
of its 22 variables (in `w₀`'s rotated order; `whirSpecD`'s hypothesis). -/
theorem tw_whirP (f : List FE2 → FE2) (v : FE2)
    (hma : Whir.MA 22 fun y => (clDec f v).1 (y.drop 5 ++ y.take 5)) :
    TwinF id (Whir.whirP (clDec f v)) (fWhir f v) :=
  tw_whirPw f v (MA_ofFn_getD' 22 _ hma)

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

/-- The scheme's program is `prog`. -/
theorem schemeOf_P (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape)
    (vk : Digest) (x : List UInt8) : (schemeOf prog sh vk).P x = prog sh vk x := rfl

/-- The compiled verifier of a family of schemes, as an `S` branch. -/
def schemeV (sc : Digest → Lvm.FS.Scheme) : SProg := fun vk c π => (sc vk).V c π

/-- **`V_S` refines `V'`**: every `S` proof `V_S` accepts on a log, `V'` accepts on it. -/
def Refines (VS V' : SProg) : Prop :=
  ∀ vk L c π, isS π = true → (VS vk c π).runLog L = some true → (V' vk c π).runLog L = some true

/-- **T7 `refines6`**. -/
def Stmt.refines6 (VS : Shape → SProg)
    (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) : Prop :=
  ∀ sh, Refines (VS sh) (schemeV (schemeOf prog sh))

/-- **`VS_queries`**: at most `qS` queries, on every proof and oracle. -/
def Stmt.VS_queries (VS : Shape → SProg) : Prop :=
  ∀ sh vk c π (H : ByteArray → Digest), ((VS sh vk c π).queries H).length ≤ sh.qS

/-! ## T6: rows give the relation -/

/-- **The witness an accepted `S` proof proves** (BLUEPRINT §2.1): the stack's blocks in leaf
mode; in node mode the left child and the right `W` leaf `⟨encode (leaf blocks), [], σ_leaf⟩`. -/
def witOf6 (x : Hdr) (q : Stack) (child : Signed) (σl : Sig) : Wit :=
  if x.b = 0 then .leaf (blocksOf q)
  else .node x.c' (leafStmt x.h x.n.toNat) child ⟨encode (.leaf (blocksOf q)), [], σl⟩

/-- **The good relation**: the tree relation for the header's root, and the rest (`rest`: sponge,
typed phases, mini-bus, `STREAM`; `FORMAT6.md` §T). -/
def Good6 (rest : Hdr → Stack → Prop) (x : Hdr) (q : Stack) : Prop := TreeOk q x.h ∧ rest x q

/-- **Node soundness** for `V_S`, key pinned (NODE §3): a well-formed header whose statement is `c`
and whose key is `vk` (the circuit checks the child's signature under the header's key), and a good
stack, give the relation for the witness read from the stack. -/
def NodeSound6V (VS : SProg) (vk : Digest) (Good : Hdr → Stack → Prop) (child : Stack → Signed)
    (sigLeaf : Stack → Sig) : Prop :=
  ∀ c x q, HdrWF P17 x → stmtOk c x = true → x.vk = vk → Good x q →
    Rel (accV VS vk) c (witOf6 x q (child q) (sigLeaf q))

/-- **The bridge from the scheme's header check to `node6`'s view** (open; V1 part 2 or F1): a
header the scheme accepts (`hdrOkWith` on its bytes) has a well-formed view whose statement is
`c` and whose key is `vk`. `kcert6`'s extraction uses it to apply `node6V` to the scheme's
statements. -/
def Stmt.hdrView_okV : Prop :=
  ∀ (vk c : Digest) (x : List UInt8), x.length = hdrLen P17 →
    V.hdrOkWith leafStmt nodeStmt (2 ^ P17.logN) vk c ⟨x.toArray⟩ = true →
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk

/-- **T6 `node6`, key pinned**, at the node's shape `P17` (PORT17; was `P18`), for the circuit's relation
`rest` and readers of `STREAM`. -/
def Stmt.node6V (VS : Shape → SProg) (rest : Hdr → Stack → Prop) (childOf : Stack → Signed)
    (sigLeafOf : Stack → Sig) : Prop :=
  ∀ vk, NodeSound6V (VS P17) vk (Good6 rest) childOf sigLeafOf

/-- **`node6` in leaf mode** (proved): the tree relation alone gives the leaf relation. -/
theorem node6_leaf (VS : SProg) (vk : Digest) (rest : Hdr → Stack → Prop)
    (child : Stack → Signed) (sigLeaf : Stack → Sig) {c : Digest} {x : Hdr} {q : Stack}
    (hwf : HdrWF P17 x) (hok : stmtOk c x = true) (hb : x.b = 0) (hg : Good6 rest x q) :
    Rel (accV VS vk) c (witOf6 x q (child q) (sigLeaf q)) := by
  have hc : c = stmtOf x := of_decide_eq_true hok
  rw [witOf6, ite_eq_left hb]
  refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
  rw [length_blocksOfAt, treeOk_sound hg.1, hc, stmtOf, ite_eq_left hb, leafStmtF_eq, hwf.n_eq]
  rfl

/-! ## T5, T8: the knowledge certificate and the extractor -/

section Ext

variable {S : Lvm.FS.Scheme} {R : Digest → Wit → Prop}

/-- **An available log** for an `S` proof: within `logCap`, of potential below `1` (no bad entry,
outside doom and luck), and the compiled verifier accepts on it. -/
def Avail (K : Lvm.FS.KCert S R) (c : Digest) (π : Proof) (L : Log) : Prop :=
  isS π = true ∧ L.length ≤ logCap ∧ Lvm.FS.Scheme.μ K L < 1 ∧ (S.V c π).runLog L = some true

/-- **The ideal extractor** of a knowledge certificate: replay, then its extraction map. -/
def Eideal (K : Lvm.FS.KCert S R) : Digest → Proof → Log → Option Wit := S.Ex K.ext

/-- **T8 `ext_eq6`**: on every available log, the extractor is the ideal one. -/
def ExtEq6 (EX : Digest → Proof → Log → Option Wit) (K : Lvm.FS.KCert S R) : Prop :=
  ∀ c π L, Avail K c π L → EX c π L = Eideal K c π L

end Ext

/-- The declared fuel `2^47 + 8192·t`. -/
def fuel6 (t : ℕ) : ℕ := 2 ^ 47 + 8192 * t

/-- **T8 `computes6`**. -/
def Stmt.computes6 (extX : XProg) (EX : Digest → Proof → Log → Option Wit) : Prop :=
  Computes extX EX fuel6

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

/-- **The declared claim** of lvm6, in `render-challenge.py`'s rendered form. -/
noncomputable def declared6 : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 140737488355328 + 8192 * t

/-- **The six obligations of the certificate** at `P17` (BLUEPRINT T5–T8). -/
structure Open6 (VS : Shape → SProg) (prog : Shape → Digest → List UInt8 → VerifierProgram Bool)
    (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Prop where
  /-- `VS_queries` at `P17`. -/
  queries : ∀ vk c π (H : ByteArray → Digest), ((VS P17 vk c π).queries H).length ≤ P17.qS
  /-- `refines6` at `P17`. -/
  refines : Refines (VS P17) (schemeV (schemeOf prog P17))
  /-- Structured cap-before-sample discipline (`K_ref = 7`). -/
  capOK : ∀ vk, (schemeOf prog P17 vk).CapCommitOK
  /-- `kcert6`, `εFS_kcert6` and `ext_eq6` (T5, T8). -/
  sound : ∀ vk, ∃ K : Lvm.FS.KCert (schemeOf prog P17 vk) (Rel (accV (VS P17) vk)),
    Lvm.FS.Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K
  /-- The extractor decodes `W` proofs. -/
  wBranch : ∀ c π L, isS π = false → EX c π L = decode π
  /-- `computes6`. -/
  computes : Computes extX EX fuel6
  /-- The program within `progCap` statements. -/
  size : extX.body.size ≤ progCap

section Assembly

variable (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg)

theorem submissionOf_acc : (submissionOf VS EX extX).acc = accV VS := acc_eq VS _ rfl rfl

theorem submissionOf_ε : (submissionOf VS EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 := by
  simp only [submissionOf]; push_cast; rw [one_div, inv_pow]

theorem submissionOf_δ : (submissionOf VS EX extX).δ = 0 := by simp [submissionOf]

end Assembly

/-- **T9 assembly** (`certified`'s shape): the six obligations give the certificate against
`declared6`. -/
theorem certified_of {VS : Shape → SProg}
    {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {EX : Digest → Proof → Log → Option Wit} {extX : XProg} (h : Open6 VS prog EX extX) :
    CertificateR declared6 (submissionOf (VS P17) EX extX) := by
  have hq : ∀ H vk c π, isS π = true → ((VS P17 vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => (h.queries vk c π H).trans (by decide)
  refine ⟨⟨fun vk => ?_, fun vk => ?_, h.computes, ?_⟩, ?_⟩
  · obtain ⟨K, hε, hE⟩ := h.sound vk
    rw [submissionOf_acc, submissionOf_ε]
    have k := (Lvm.FS.KState.congr (Lvm.FS.Scheme.kstate_of_kcert K (h.capOK vk))
      (V' := Vwith (VS P17) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        cases hs : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VS P17) vk c π hs hacc
          exact ⟨w, by rw [h.wBranch c π L hs, hw], hR⟩
        · rw [V_S (VS P17) vk c π hs] at hacc
          have hv := h.refines vk L c π hs hacc
          exact .inr ⟨hv, hE c π L ⟨hs, hl, hμ, hv⟩⟩)).mono hε
    exact k.ks fun H c π => V_queries_le (VS P17) H (hq H) vk c π
  · rw [submissionOf_δ]; exact complete (VS P17) _ rfl rfl rfl vk
  · refine ⟨by rw [submissionOf_ε]; rfl, by rw [submissionOf_δ]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, h.size⟩
    simp only [submissionOf, fuel6, extractorBudget]; omega
  · refine ⟨?_, by simp [submissionOf, declared6], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [submissionOf, declared6]; push_cast; norm_num
    · simp [submissionOf, declared6, fuel6]
    · simp only [declared6, extractorBudget]; omega

end Lvm6

end ScopeLvm6Stmt

section ScopeLvm6WOnly
-- lvm6 A0: the witness-sending-only submission on the season-1 frame, at the v6 relation.



/-!
# The `W`-only submission (S branch off)

The season-1 frame `subWith VS E ext` (`LvmCertSGen`) with:

* the verifier runs as `Lvm6VTw.VwithT VSoff`, proved equal to `Vwith VSoff` (`submissionW_eq`);
* **`VSoff`**: the SNARK branch rejects every proof (`.ret false`, no query);
* **`schemeW`**: a compiled scheme whose header parser accepts no proof, with the trivial knowledge
  certificate `kcertW` (no doom, no luck), so `SSound VSoff E vk` holds for every `E` and `vk`;
* **`extW`**: the season-1 extractor program `extWith pzW decW` with the empty SNARK decoder
  `decW = .blk []`; on a `W` proof its denotation is `WitnessSending.decode π` (`eden_W`), the leaf
  being the v6 `Wit.leaf xs` through the Library's encoding;
* **`EW`**: the program's denotation on the contract's domain, outside it `decode π` for a `W`
  proof and nothing for an `S` proof.

`certifiedW` is the certificate against `claim.json`'s numbers (`certificateR_claim`): knowledge
error `2^-128` per query (the Fiat–Shamir bound of the empty scheme), perfect completeness of the
witness-sending prover for every leaf `|xs| ≤ leafCap` and every accepted node, `qV = 16384`, fuel
`2^46 + 2^13 t`.
-/

set_option autoImplicit false

namespace Lvm6.W

open RecursionFast Lvm.T Lvm.FS Lvm.X
open RecursionFast.WitnessSending (encode decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-! ## The scheme that accepts nothing, and its certificate -/

/-- A compiled scheme whose header parser rejects every proof. -/
def schemeW : Scheme where
  Stmt := List UInt8
  P := fun _ => .ret false
  enc := id
  enc_inj := Function.injective_id
  hdr := fun _ => none
  ok := fun _ _ => false
  capOf := fun _ _ => 0
  q0 := Lvm.q0Bytes
  q0_short := by decide
  decE := eOfBytes
  decK := kOfBytes
  chal := chalOf
  chal_sum := chalOf_sum

theorem after_ret_false {h : List Ev} {p : VerifierProgram Bool}
    (hp : (VerifierProgram.ret false : VerifierProgram Bool).after h = some p) : p = .ret false := by
  cases h with
  | nil => simpa [VerifierProgram.after] using hp.symm
  | cons e es => cases e <;> simp [VerifierProgram.after] at hp

/-- The empty doom certificate of `.ret false`. -/
noncomputable def certW : Cert (VerifierProgram.ret false : VerifierProgram Bool) where
  D _ := False
  ε _ := 0
  read _ _ _ hD := hD.elim
  grind _ _ hD := hD.elim
  commit _ _ _ _ hD := hD.elim
  group _ _ _ _ hD := hD.elim
  final _ _ hD := hD

/-- **The trivial knowledge certificate** of `schemeW`, for any relation. -/
noncomputable def kcertW (R : Digest → Wit → Prop) : KCert schemeW R where
  cert _ := certW
  ε := 0
  cert_ε _ _ _ _ hD := hD.elim
  ε_lt_one := zero_lt_one
  B _ _ := False
  εB := 0
  εB_lt_one := zero_lt_one
  B_nil _ := id
  B_read _ _ _ _ := id
  B_commit _ _ _ _ _ := id
  B_group _ _ hp hk _ := by
    have := after_ret_false hp
    subst this
    rcases hk with ⟨k, hk⟩ | ⟨i, ps, k, hk⟩ <;> cases hk
  ext _ _ _ := .leaf []
  extract _ _ hp _ _ _ := by have := after_ret_false hp; cases this

theorem εFS_kcertW (R : Digest → Wit → Prop) : Scheme.εFS (kcertW R) ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold Scheme.εFS
  show (0 : ℝ≥0) + 0 + (badCount : ℝ≥0) / 2 ^ 256 ≤ _
  rw [zero_add, zero_add]
  exact badCount_div_le.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)

/-- `schemeW`'s compiled verifier accepts nothing. -/
theorem schemeW_rejects (c : Digest) (π : Proof) (L : Log) : (schemeW.V c π).runLog L ≠ some true := by
  rw [Scheme.runLog_V]
  simp [schemeW]

/-- **The SNARK branch off.** -/
def VSoff : SProg := fun _ _ _ => .ret false

/-- **`SSound` with the SNARK branch off**, for every extractor. -/
theorem sSound_off (E : Digest → Proof → Log → Option Wit) (vk : Digest) : SSound VSoff E vk :=
  ⟨schemeW, kcertW (Rel (accV VSoff vk)),
    (fun _ _ _ _ _ _ ha => by cases after_ret_false ha), εFS_kcertW _,
    fun L c π _ h => by simp [VSoff, OProg.runLog] at h,
    fun L c π _ _ _ h => (schemeW_rejects c π L h).elim⟩

/-! ## The extractor -/

/-- The SNARK decoder: nothing. -/
def decW : XIR := .blk []

/-- The SNARK proof size the parse tests (irrelevant: both branches are `decW`-free). -/
def pzW : ℕ := 0

theorem decOk_decW : DecOk pzW decW where
  pz_lt := by decide
  wf := by simp [decW, WF]
  safe := fun _ _ _ _ _ _ => Safe.blk []
  cost := fun t => by simp [decW, cost, blkSteps, decBudget, fuelBase, fuelPerWord]; omega
  outs := fun t => by simp [decW, outs]
  size := by simp [decW, sizeIR, blkSteps]

/-- **The extractor program.** -/
def extW : XProg := extWith pzW decW

/-- The contract's `Computes` domain. -/
def InDomW (c : Digest) (π : Proof) (L : Log) : Prop :=
  π.size ≤ 8 * outCap ∧ (∀ e ∈ L, e.1.size < 2 ^ 64) ∧ (extractorInput c π L).length ≤ 2 ^ 64

instance (c : Digest) (π : Proof) (L : Log) : Decidable (InDomW c π L) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The extractor specification**: the denotation on the domain; outside it a `W` proof decoded
and nothing for an `S` proof. -/
def EW (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if InDomW c π L then Eden memX mpwX (extIRWith pzW decW) c π L
  else if isS π then none else decode π

theorem computesW : Computes extW EW fuel := fun c π L h1 h2 h3 => by
  obtain ⟨o, ho, hl, hd⟩ := computesWith decOk_decW c π L h1 h2 h3
  exact ⟨o, ho, hl, hd.trans (if_pos ⟨h1, h2, h3⟩).symm⟩

theorem lowByte (w : Word) : (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : Word).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The low byte of tape word 5 is the proof's first byte. -/
theorem tape_byte0 (c : Digest) (π : Proof) (L : Log) {b : UInt8} (h0 : π.data[0]? = some b) :
    ((extractorInput c π L).getD 5 0).toNat % 256 = b.toNat := by
  have hpos : 0 < π.size := by
    rcases Nat.eq_zero_or_pos π.size with h | h
    · simp [Array.size_eq_zero_iff.mp h] at h0
    · exact h
  have := tape_getD_proof c π L (j := 0) (by (clear * - hpos; omega))
  rw [Nat.add_zero] at this
  rw [this]
  have hw := wordByte_packBytes π.data.toList 0
  simp only [wordByte, Nat.zero_div, Nat.zero_mod, pow_zero, Nat.div_one] at hw
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    rw [packBytes_length, ← WitnessSending.size_eq_length]; (clear * - hpos; omega)), Option.getD_some] at hw
  have h1 : π.data.toList.getD 0 0 = b := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, h0, Option.getD_some]
  rw [h1] at hw
  rw [← hw, Nat.toUInt8_eq, UInt8.toNat_ofNat']

theorem parse_isK (pz : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rIsK = (if I.getD 5 0 &&& 0xFF = kindS then 1 else 0) := by
  have hs := hM.1
  simp only [regs] at hs
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0,
    rIsK, rIsSz]
  simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]

/-- **The extractor on a `W` proof** is the witness-sending decoder, on every log. -/
theorem eden_W (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden memX mpwX (extIRWith pzW decW) c π L = decode π := by
  have hwf := wf_extIRWith (pz := pzW) decOk_decW.wf
  have hreg : regs ≤ memX := by simp only [regs, memX]; norm_num
  have h0 : Inv (initSt (memX + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (memX + mpwX * (extractorInput c π L).length)
  rw [Eden, den]
  generalize initSt (memX + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pzW) s0).M := inv_sem _ hwf.1 h0
  have hk5 := parse_isK pzW (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pzW) s0).o = s0.o := parse_o _ _ _
  rw [extIRWith, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pzW) s0 = s1 at h1 hk5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [if_neg hk, semXIR_ite, show decW = .blk [] from rfl, ite_self]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [lowByte, getD_toArray, tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    simp [semXIR, hpo, WitnessSending.decode, he, packBytes]

/-- **`EW` on a `W` proof** is the witness-sending decoder, on every log. -/
theorem EW_W (c : Digest) (π : Proof) (L : Log) (hW : isS π = false) : EW c π L = decode π := by
  by_cases hD : InDomW c π L
  · rw [EW, if_pos hD]
    exact eden_W c π L (lt_of_le_of_lt hD.1 (by simp only [outCap]; norm_num)) hW
  · rw [EW, if_neg hD, if_neg (by simp [hW])]

/-! ## The submission and its certificate -/

/-- **The `W`-only submission**: `subWith VSoff EW extW` with its verifier run as the byte-level
twin `VwithT VSoff` (`Lvm6VWFast`; `VwithT_eq`: the same function as `Vwith VSoff`). -/
def submissionW : Submission := { subWith VSoff EW extW with V := Lvm6.VTw.VwithT VSoff }

/-- The twin changes nothing: `submissionW` is `subWith VSoff EW extW`. -/
theorem submissionW_eq : submissionW = subWith VSoff EW extW := by
  simp only [submissionW, Lvm6.VTw.VwithT_eq]
  rfl

/-- The certificate of `subWith VSoff EW extW` against `claim.json`'s numbers. -/
theorem certifiedW0 :
    CertificateR ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VSoff EW extW) :=
  certificateR_claim _ _ _
    ⟨fun H vk c π _ => by simp [VSoff, OProg.queries], computesW, size_extWith decOk_decW.size,
      fun c π L h => EW_W c π L h, fun vk => sSound_off EW vk⟩

/-- **The certificate of the `W`-only submission** against `claim.json`'s numbers. -/
theorem certifiedW :
    CertificateR ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ submissionW := by
  rw [submissionW_eq]
  exact certifiedW0

end Lvm6.W

end ScopeLvm6WOnly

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

theorem hdrView_of_ok (sh : Shape) (vk c : Digest) (x : List UInt8)
    (h : V.hdrOkWith leafStmt nodeStmt (2 ^ sh.logN) vk c ⟨x.toArray⟩ = true) :
    HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk := by
  unfold V.hdrOkWith at h
  exact hdrView_of_checks sh vk c x h

/-- **`Stmt.hdrView_okV`** (S `5697db44`: the key read at offset 88 is the checked `vk`). -/
theorem hdrView_okV : Stmt.hdrView_okV :=
  fun vk c x _ h ↦ hdrView_of_ok P17 vk c x h

end Lvm6
end BroadLvm6VHdr
