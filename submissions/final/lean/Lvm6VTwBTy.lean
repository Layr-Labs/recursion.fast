-- New for H6 (shape B, helper L3); C12 (H+, task W1): the computable twin of shape B's typed phase
-- (`Lvm6PhBTySpec.typedProgB`): the zerocheck over Q2 (21 τ), the lookup's link group, the wiring sumcheck over Q2
-- with the hot term (22 rounds, no final check), the three-claim check (`Φ_Q` evaluated three times), the access derived from
-- the wiring's final claim, the lookup's row side (no `S_flat` relayout, Idea 024); the lookup's public parts and
-- stack claims evaluated by tables and seed blocks.
import Lvm6VTwBFold
import Lvm6VTwTMb
import Lvm6PhBTySpec

/-!
# Fast twin: the shape-B typed phase

* `fZeroQ2`/`tw_zeroQ2`.
* `facQ2_toE2`, `virtBF`, `toE2_virtBF`.
* The lookup's public parts and claims by tables and seed blocks, in any field (`F`; `kG` read through a ring map
  `κ : FK →+* F`): `eqSumF` (`Σ_{x < 2^k} eq(a, x)·eq(b, x)` as a product, `sum_eqAtF_mul_eqSumF`), `readPubG`,
  `readWG`, `seedWG`, `idxWG`, `sepWG`; **`readWG_eq`**, **`seedWG_eq`**, **`idxSep_eq`** (the spec's sums over the
  `2^12` entries and the read rows are these), and their images under ring maps.
* The row side in any field: `mirror3G`, `selHiG`, `chunkAtG`, `rowsStartG`, `rowsFinG`, `hotDenG`.
* `fHotLinkB`, `fWireSumQ2H` (with the length of `r_y ‖ t_y`), `fHotAccessB`, `fHotRowsB` and their twins;
  `readClaimBF`, `seedClaimBF` with their decodings.
* `OutBF`, `outBD`; **`fTypedProgB`**, **`tw_typedProgB : TwinF outBD (typedProgB Ti pwA pwB tabs acc pB) (fTypedProgB …)`**
  under the deployed layout facts (`Ti.Ok`, `TyLayOk Ti`, `StreamRegs6 Ti`), an evaluator `ev` of `Φ_Q`
  (`PhiOk ev Ti.Q Ti.lay`), and copy B's public words `pwB (toE2 y) = pwBF y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire)
open Lvm6.QD (TyLayOk StreamRegs6)
open Lvm6.Q2 (facQ2)
open Lvm6.Node.Mb (seedBlocks6 mbBlk6)
open Lvm6.PhBTab (hotReads HotRead entryWord sepE sepOf idxSepAt readPub readClaimB seedClaimB hotM hotW hotD
  hotChunk copyLog P6 seedBlocks6_length rChunk ptrBlk gHotL gHotA gHotR hotLinkB hotDen hotAccessB hotRowsB
  rowsStart rowsFin chunkAt mirror3 selHi)
open Finset (range)

/-! ## Zerocheck over Q2 -/

/-- **Fast `PhB.zeroProgQ2`.** -/
def fZeroQ2 : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem tw_zeroQ2 : TwinF l2D PhB.zeroProgQ2 fZeroQ2 := by
  unfold PhB.zeroProgQ2 fZeroQ2
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 2) fun v2 => ?_
  have hv : PhB.abc3 (scD rf).2 (v2.map FE2.toE2) =
      ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2).map FE2.toE2 := by
    simp only [scD, PhB.abc3, List.map_cons, List.map_nil, toE2_getD, toE2_mul', toE2_add', toE2_zero']
  rw [hv]
  generalize ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2) = v
  refine tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-! ## The copy factor and the deferred check's executable part -/

theorem facQ2_toE2 (a b : FE2) : facQ2 (FE2.toE2 a) (FE2.toE2 b) = FE2.toE2 (facQ2 a b) := by
  simp only [facQ2, ← coe_tE, map_add, map_mul, map_one]

/-- `PhB.virtB` in the word field: `eq([t_y],0)·virt(pw_A) + eq([t_y],1)·virt(pw_B(y))`. -/
def virtBF (Ti : TInst6) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (ry : List FE2) (ty y : FE2) : FE2 :=
  eqAtF [ty] 0 * virtF Ti pwA ry + eqAtF [ty] 1 * virtF Ti (pwBF y) ry

theorem toE2_virtBF {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (ry : List FE2) (hry : ry.length = yVars)
    (ty y : FE2) :
    FE2.toE2 (virtBF Ti pwA pwBF ry ty y) = PhB.virtB Ti pwA pwB (ry.map FE2.toE2) (FE2.toE2 ty) (FE2.toE2 y) := by
  simp only [virtBF, PhB.virtB, PhB.cB, toE2_add', toE2_mul', toE2_virtF hok hlay _ _ hry, hpw, toE2_eqAtF,
    List.map_cons, List.map_nil]

/-! ## The lookup's public parts and claims by tables and seed blocks -/

section HotTables
open Finset

section Gen
variable {F : Type} [Field F]

/-- One coordinate of `Σ_x eq(a, x)·eq(b, x)` over a bit: `1 + a + b` when both coordinates are present, `1` when
one is, `0` when neither is (characteristic 2). -/
def eqStepF : Option F → Option F → F
  | some x, some z => 1 + x + z
  | some _, none => 1
  | none, some _ => 1
  | none, none => 0

/-- **`Σ_{x < 2^k} eq(a, x)·eq(b, x)` as a product** over the `k` low coordinates (`sum_eqAtF_mul_eqSumF`). -/
def eqSumF : ℕ → List F → List F → F
  | 0, a, b => E2V.eqAtF a 0 * E2V.eqAtF b 0
  | k + 1, a, b => eqStepF a.head? b.head? * eqSumF k a.tail b.tail

/-- A cube index split at bit `k`: `eq(l, a + 2^k·b) = eq(l_{<k}, a)·eq(l_{≥k}, b)` (any length of `l`). -/
theorem eqAtF_lo_hi : ∀ (k : ℕ) (l : List F) {a : ℕ}, a < 2 ^ k → ∀ b : ℕ,
    E2V.eqAtF l (a + 2 ^ k * b) = E2V.eqAtF (l.take k) a * E2V.eqAtF (l.drop k) b
  | 0, l, a, ha, b => by
    obtain rfl : a = 0 := by simpa using ha
    simp
  | k + 1, [], a, ha, b => by simp [E2V.eqAtF]
  | k + 1, r :: rs, a, ha, b => by
    have e : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by rw [pow_succ]; ring
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
    rw [e]
    simp only [E2V.eqAtF, List.take_succ_cons, List.drop_succ_cons, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ two_pos]
    rw [eqAtF_lo_hi k rs ha' b, mul_assoc]

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_eqStepF (a b : Option F) : φ (eqStepF a b) = eqStepF (a.map φ) (b.map φ) := by
  rcases a with _ | x <;> rcases b with _ | z <;> simp [eqStepF]

theorem map_eqSumF : ∀ (k : ℕ) (a b : List F), φ (eqSumF k a b) = eqSumF k (a.map φ) (b.map φ)
  | 0, a, b => by simp only [eqSumF, map_mul, Lvm6.V.map_eqAtF]
  | k + 1, a, b => by
    simp only [eqSumF, map_mul, map_eqStepF, map_eqSumF k, List.head?_map, List.map_tail]

end Gen

/-- **The pairing of two equality weights over `2^k` indices** (characteristic 2). -/
theorem sum_eqAtF_mul_eqSumF : ∀ (k : ℕ) (a b : List E2),
    ∑ x ∈ range (2 ^ k), E2V.eqAtF a x * E2V.eqAtF b x = eqSumF k a b
  | 0, a, b => by simp [eqSumF]
  | k + 1, a, b => by
    rw [sum_cube_succW, eqSumF, ← sum_eqAtF_mul_eqSumF k a.tail b.tail, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    rcases a with _ | ⟨r, a⟩ <;> rcases b with _ | ⟨s, b⟩ <;>
      simp only [eqAtF_even, eqAtF_odd, eqStepF, List.head?_cons, List.head?_nil, List.tail_cons,
        List.tail_nil, show ∀ n, E2V.eqAtF ([] : List E2) n = 1 from fun _ ↦ rfl]
    · linear_combination h2
    · linear_combination (s * E2V.eqAtF b w) * h2
    · linear_combination (r * E2V.eqAtF a w) * h2
    · linear_combination (r * s * E2V.eqAtF a w * E2V.eqAtF b w) * h2

/-! ## The lookup's public parts and claims as sums over tables and seed blocks -/

section HotVA
open Lvm6.Node.Mb (capTaus6 alignW mbTOf6_get_read)
open Lvm6.PhBTab (base6_mbT wa6 wv6 placeReads readsOf readOrder readOrder_perm relW)

attribute [local irreducible] capTaus6

/-- Column `i` of a table when it is a stack column `.com false w`: `w` (`0` otherwise). -/
def comColW (t : Tab) (i : ℕ) : ℕ :=
  match t.cols[i]? with
  | some (.com false w) => w
  | _ => 0

/-- Cap read `k`'s clamped address and value words, read off the verifier's load-time tables `V.base6.Ti.mbT`
(`capAV6_eq`). `HotRead.addr` and `HotRead.val` reach the same words through `wa6`/`wv6`, which rebuild the cap
words from the whole program on every call. -/
def capAV6 (k : ℕ) : ℕ × ℕ :=
  match V.base6.Ti.mbT[seedBlocks6.length + k]? with
  | some t => (comColW t 0, comColW t 1)
  | none => (0, 0)

theorem capAV6_eq {k : ℕ} (hk : k < capTaus6.length) :
    capAV6 k = (alignW P6 capTaus6[k] (wa6 k), alignW P6 capTaus6[k] (wv6 k)) := by
  unfold capAV6
  rw [base6_mbT, mbTOf6_get_read P6 wa6 wv6 hk]
  rfl

/-- Every placed table's cap read is one of `ks`, at that read's height. -/
theorem placeReads_k (t : ℕ) : ∀ (ks : List ℕ) (u : ℕ) {r : HotRead}, r ∈ placeReads t ks u →
    r.k ∈ ks ∧ r.τ = capTaus6.getD r.k 0
  | [], _, _, h => absurd h List.not_mem_nil
  | k :: ks, u, r, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨List.mem_cons_self .., rfl⟩
    · obtain ⟨h1, h2⟩ := placeReads_k t ks _ h'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- **Each read table is a cap read's, at its height.** -/
theorem hotReads_k {r : HotRead} (hr : r ∈ hotReads) : ∃ hk : r.k < capTaus6.length, r.τ = capTaus6[r.k] := by
  have key : ∀ t, r ∈ readsOf t → ∃ hk : r.k < capTaus6.length, r.τ = capTaus6[r.k] := fun t h ↦ by
    obtain ⟨h1, h2⟩ := placeReads_k t readOrder 0 h
    have hk : r.k < capTaus6.length := List.mem_range.mp (readOrder_perm.mem_iff.mp h1)
    exact ⟨hk, by rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]⟩
  rcases List.mem_append.mp hr with h | h
  · exact key 0 h
  · exact key 1 h

/-- The read tables with their value and address words, `(r, r.val, r.addr)` per `hotReads` entry
(`hotReadsVA_eq`), the words read off `V.base6.Ti.mbT` (`capAV6`). -/
def hotReadsVA : List (HotRead × ℕ × ℕ) :=
  hotReads.map fun r ↦ (r, relW r.t (capAV6 r.k).2, relW r.t (capAV6 r.k).1)

theorem hotReadsVA_eq : hotReadsVA = hotReads.map fun r ↦ (r, r.val, r.addr) := by
  refine List.map_congr_left fun r hr ↦ ?_
  obtain ⟨hk, hτ⟩ := hotReads_k hr
  simp only [capAV6_eq hk, HotRead.val, HotRead.addr, hτ]

end HotVA

section GenHot
variable {F : Type} [Field F]

/-- The separators' part of the read sum with the separators read through `κ` (`readPub` at `κ = kG`). -/
def readPubG (κ : FK →+* F) (τ : List F) : F :=
  (hotReads.map fun r ↦ E2V.eqAtF (τ.drop r.τ) (r.u0 / 2 ^ r.τ) * κ r.sep).sum

/-- **The read claim's weight, factored per table**: `eq(τ_hi, u0/2^τ)·Σ_x eq(τ_lo, x)·eq(X_lo, x)·(eq(X_hi, val/2^τ)
+ γ_h·eq(X_hi, addr/2^τ))` (`readWG_eq`). -/
def readWG (τ : List F) (γh : F) (X : List F) : F :=
  (hotReads.map fun r ↦ E2V.eqAtF (τ.drop r.τ) (r.u0 / 2 ^ r.τ) * eqSumF r.τ (τ.take r.τ) (X.take r.τ) *
    (E2V.eqAtF (X.drop r.τ) (r.val / 2 ^ r.τ) + γh * E2V.eqAtF (X.drop r.τ) (r.addr / 2 ^ r.τ))).sum

/-- `readWG` through `hotReadsVA`, the form the verifier evaluates (`readWGc_eq`). -/
def readWGc (τ : List F) (γh : F) (X : List F) : F :=
  (hotReadsVA.map fun p ↦ E2V.eqAtF (τ.drop p.1.τ) (p.1.u0 / 2 ^ p.1.τ) * eqSumF p.1.τ (τ.take p.1.τ) (X.take p.1.τ) *
    (E2V.eqAtF (X.drop p.1.τ) (p.2.1 / 2 ^ p.1.τ) + γh * E2V.eqAtF (X.drop p.1.τ) (p.2.2 / 2 ^ p.1.τ))).sum

/-- **`readWGc` is `readWG`.** -/
theorem readWGc_eq (τ : List F) (γh : F) (X : List F) : readWGc τ γh X = readWG τ γh X := by
  simp only [readWGc, readWG, hotReadsVA_eq, List.map_map, Function.comp_def]

/-- **The seed claim's weight, factored per seed block** (`seedWG_eq`): entry `x + 16·(b + 128·t)` of block `b` of
copy `t` holds stream word `16·seedBlocks6[b] + x`, at `stB t` (l34: a seed block is an aligned run of 16 words). -/
def seedWG (rj X : List F) : F :=
  ∑ t ∈ range 2, ∑ b ∈ range seedBlocks6.length, E2V.eqAtF (rj.drop 4) (b + 128 * t) *
    eqSumF 4 (rj.take 4) (X.take 4) * E2V.eqAtF (X.drop 4) (NodeB.stB t (16 * seedBlocks6.getD b 0) / 16)

/-- **The entries' addresses at an index point, factored per seed block** (`idxSepAt`'s first part; `idxSep_eq`):
`g^(sb + 16·seedBlocks6[b] + x) = g^(sb + 16·seedBlocks6[b])·g^x`. -/
def idxWG (κ : FK →+* F) (r : List F) : F :=
  (∑ x ∈ range 16, E2V.eqAtF (r.take 4) x * κ (FK.x ^ x)) *
    ∑ b ∈ range seedBlocks6.length, (∑ t ∈ range 2, E2V.eqAtF (r.drop 4) (b + 128 * t)) *
      κ (FK.x ^ (P6.sb + 16 * seedBlocks6.getD b 0))

/-- **The entries' separators at an index point, factored per copy** (`idxSepAt`'s second part; `idxSep_eq`). -/
def sepWG (κ : FK →+* F) (r : List F) : F :=
  (∑ x ∈ range 16, E2V.eqAtF (r.take 4) x) *
    ∑ t ∈ range 2, κ (sepOf t) * ∑ b ∈ range seedBlocks6.length, E2V.eqAtF (r.drop 4) (b + 128 * t)

end GenHot

/-- `kG` as a ring map. -/
def kGHom : FK →+* E2 := tE.comp FE2.ofKRingHom

theorem kGHom_apply (a : FK) : kGHom a = Lvm6.Mb.kG a := rfl

/-- An index `x + 16·(b + 128·t)` as copy `t`, block `b`, cell `x`. -/
theorem idx_split {t b x : ℕ} (hb : b < 128) (hx : x < 16) :
    (x + 16 * (b + 128 * t)) / 2 ^ copyLog = t ∧ (x + 16 * (b + 128 * t)) % 2 ^ copyLog / 2 ^ mbBlk6 = b ∧
      (x + 16 * (b + 128 * t)) % 2 ^ mbBlk6 = x := by
  simp only [copyLog, mbBlk6]
  omega

/-- The seeded entries of the index space, by copy, block and cell. -/
theorem entryWord_split {t b x : ℕ} (ht : t < 2) (hb : b < 128) (hx : x < 16) :
    entryWord (x + 16 * (b + 128 * t)) =
      if b < seedBlocks6.length then some (NodeB.stB t (16 * seedBlocks6.getD b 0 + x)) else none := by
  obtain ⟨h1, h2, h3⟩ := idx_split (t := t) hb hx
  simp only [entryWord, h1, h2, h3, ht, true_and, mbBlk6]
  norm_num

/-- The seed blocks fit in a copy's 128 blocks. -/
theorem seedBlocks6_le : seedBlocks6.length ≤ 128 := by rw [seedBlocks6_length]; norm_num

/-- A seeded entry's stream word. -/
theorem entryWord_seed {t b x : ℕ} (ht : t < 2) (hb : b < seedBlocks6.length) (hx : x < 16) :
    entryWord (x + 16 * (b + 128 * t)) = some (NodeB.stB t (16 * seedBlocks6.getD b 0 + x)) := by
  rw [entryWord_split ht (hb.trans_le seedBlocks6_le) hx, ite_eq_left hb]

/-- A sum over `range N` split at `L ≤ N`. -/
theorem sum_range_split {M : Type*} [AddCommMonoid M] {L N : ℕ} (hL : L ≤ N) (f : ℕ → M) :
    ∑ i ∈ range N, f i = ∑ i ∈ range L, f i + ∑ i ∈ range (N - L), f (L + i) := by
  rw [← Finset.sum_range_add, Nat.add_sub_cancel' hL]

/-- **A sum over the index space of a function vanishing off the seeds**, by copy, block and cell. -/
theorem sum_seeds (r : List E2) (G : ℕ → E2) (hG : ∀ j, entryWord j = none → G j = 0) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * G j = ∑ t ∈ range 2, ∑ b ∈ range seedBlocks6.length,
      ∑ x ∈ range 16, E2V.eqAtF (r.take 4) x * E2V.eqAtF (r.drop 4) (b + 128 * t) * G (x + 16 * (b + 128 * t)) := by
  rw [show 2 ^ hotW = 16 * (128 * 2) by norm_num [hotW], sum_range_mulW, sum_range_mulW]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [sum_range_split seedBlocks6_le]
  have hz : ∑ i ∈ range (128 - seedBlocks6.length), ∑ x ∈ range 16,
      E2V.eqAtF r (x + 16 * (seedBlocks6.length + i + 128 * t)) *
        G (x + 16 * (seedBlocks6.length + i + 128 * t)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hb : ¬ seedBlocks6.length + i < seedBlocks6.length := by omega
    have hn : entryWord (x + 16 * (seedBlocks6.length + i + 128 * t)) = none := by
      rw [entryWord_split (mem_range.mp ht) (by have := mem_range.mp hi; omega) (mem_range.mp hx), ite_eq_right hb]
    rw [hG _ hn, mul_zero]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [show 16 = 2 ^ 4 by norm_num, eqAtF_lo_hi 4 r (by simpa using mem_range.mp hx)]

/-- A read table's three columns are aligned to its height. -/
theorem hotRead_dvd {r : HotRead} (hr : r ∈ hotReads) :
    2 ^ r.τ ∣ r.u0 ∧ 2 ^ r.τ ∣ r.val ∧ 2 ^ r.τ ∣ r.addr := by
  have ht := Lvm6.PhBTab.hotRead_t_lt hr
  have hτ := Lvm6.PhBTab.hotRead_τ_le hr
  obtain ⟨hk, hτk⟩ := hotReads_k hr
  -- C29: a height-5 or height-6 read's blocks are blocks of `hotBlocksB` (`hot_of_read`); lower ones lie in one 16-word page
  have hal : ∀ w, (5 ≤ r.τ → (Lvm6.Node.Mb.alignW P6 r.τ w - 9 * 2 ^ 20) / 2 ^ 6 ∈ NodeB.hotBlocksB) →
      2 ^ r.τ ∣ Lvm6.PhBTab.relW r.t (Lvm6.Node.Mb.alignW P6 r.τ w) := fun w hw ↦
    (Lvm6.PhBTab.relW_align ht hτ (Lvm6.Node.Mb.alignW_ok P6 (hτ.trans (by decide)) w).1
      (by rcases Nat.lt_or_ge r.τ 5 with h5 | h6
          · exact Or.inl (by omega)
          · exact Or.inr (hw (by omega)))).1
  have hhot : 5 ≤ r.τ → ((Lvm6.Node.Mb.alignW P6 r.τ (Lvm6.PhBTab.wa6 r.k) - 9 * 2 ^ 20) / 2 ^ 6 ∈ NodeB.hotBlocksB ∧
      (Lvm6.Node.Mb.alignW P6 r.τ (Lvm6.PhBTab.wv6 r.k) - 9 * 2 ^ 20) / 2 ^ 6 ∈ NodeB.hotBlocksB) := fun h6 ↦ by
    have e6 : 5 ≤ Lvm6.Node.Mb.capTaus6[r.k] := hτk ▸ h6
    rw [hτk]; exact Lvm6.PhBTab.hot_of_read hk e6
  exact ⟨Nat.dvd_of_mod_eq_zero (Lvm6.PhBTab.hotRead_aligned hr), hal _ fun h6 ↦ (hhot h6).2,
    hal _ fun h6 ↦ (hhot h6).1⟩

/-- **The read claim's weight is `readWG`.** -/
theorem readWG_eq (τ : List E2) (γh v : E2) (X : List E2) : readWG τ γh X = (readClaimB τ γh v).1 X := by
  simp only [readWG, readClaimB]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  obtain ⟨hu, hv, ha⟩ := hotRead_dvd hr
  have key : ∀ x ∈ range (2 ^ r.τ), E2V.eqAtF τ (r.u0 + x) *
      (E2V.eqAtF X (r.val + x) + γh * E2V.eqAtF X (r.addr + x)) =
      (E2V.eqAtF (τ.drop r.τ) (r.u0 / 2 ^ r.τ) * (E2V.eqAtF (X.drop r.τ) (r.val / 2 ^ r.τ) +
        γh * E2V.eqAtF (X.drop r.τ) (r.addr / 2 ^ r.τ))) * (E2V.eqAtF (τ.take r.τ) x * E2V.eqAtF (X.take r.τ) x) := by
    intro x hx
    have hx := mem_range.mp hx
    rw [show r.u0 + x = x + 2 ^ r.τ * (r.u0 / 2 ^ r.τ) by rw [Nat.mul_div_cancel' hu, add_comm],
      show r.val + x = x + 2 ^ r.τ * (r.val / 2 ^ r.τ) by rw [Nat.mul_div_cancel' hv, add_comm],
      show r.addr + x = x + 2 ^ r.τ * (r.addr / 2 ^ r.τ) by rw [Nat.mul_div_cancel' ha, add_comm],
      eqAtF_lo_hi _ τ hx, eqAtF_lo_hi _ X hx, eqAtF_lo_hi _ X hx]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_eqAtF_mul_eqSumF]
  ring

/-- **The seed claim's weight is `seedWG`.** -/
theorem seedWG_eq (rj : List E2) (v : E2) (X : List E2) : seedWG rj X = (seedClaimB rj v).1 X := by
  simp only [seedClaimB]
  rw [sum_seeds rj _ fun j h ↦ by rw [h]; rfl]
  unfold seedWG
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := mem_range.mp hb
  have key : ∀ x ∈ range 16, E2V.eqAtF (rj.take 4) x * E2V.eqAtF (rj.drop 4) (b + 128 * t) *
      (entryWord (x + 16 * (b + 128 * t))).elim 0 (E2V.eqAtF X) =
      (E2V.eqAtF (rj.drop 4) (b + 128 * t) * E2V.eqAtF (X.drop 4) (NodeB.stB t (16 * seedBlocks6.getD b 0) / 16)) *
        (E2V.eqAtF (rj.take 4) x * E2V.eqAtF (X.take 4) x) := by
    intro x hx
    have hx := mem_range.mp hx
    rw [entryWord_seed (mem_range.mp ht) hb' hx, Option.elim_some,
      show NodeB.stB t (16 * seedBlocks6.getD b 0 + x) = x + 2 ^ 4 * (NodeB.stB t (16 * seedBlocks6.getD b 0) / 16) by
        have h16 : NodeB.stB t (16 * seedBlocks6.getD b 0) % 16 = 0 := by
          unfold NodeB.stB SPB.streamSlotB; split_ifs <;> omega
        rw [NodeB.stB_add t (by omega)]; omega,
      eqAtF_lo_hi 4 X (by simpa using hx)]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, show (16 : ℕ) = 2 ^ 4 by norm_num, sum_eqAtF_mul_eqSumF]
  ring

/-- The index column at an index point is `idxWG`. -/
theorem idxAt_eq (r : List E2) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * Lvm6.Mb.kG (Lvm6.PhBTab.idxOf j) = idxWG kGHom r := by
  rw [sum_seeds r _ fun j h ↦ by rw [← kGHom_apply, Lvm6.PhBTab.idxOf, h]; exact map_zero kGHom]
  unfold idxWG
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hb' := mem_range.mp hb
  obtain ⟨-, h2, h3⟩ := idx_split (t := t) (hb'.trans_le seedBlocks6_le) (mem_range.mp hx)
  rw [← kGHom_apply, Lvm6.PhBTab.idxOf, entryWord_seed (mem_range.mp ht) hb' (mem_range.mp hx), Option.isSome_some,
    ite_eq_left rfl, h2, h3, pow_add, map_mul, show 2 ^ mbBlk6 = 16 from rfl]
  ring

/-- The separator column at an index point is `sepWG`. -/
theorem sepAt_eq (r : List E2) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * Lvm6.Mb.kG (sepE j) = sepWG kGHom r := by
  rw [sum_seeds r _ fun j h ↦ by rw [← kGHom_apply, sepE, h]; exact map_zero kGHom]
  unfold sepWG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hb' := mem_range.mp hb
  obtain ⟨h1, -, -⟩ := idx_split (t := t) (hb'.trans_le seedBlocks6_le) (mem_range.mp hx)
  rw [← kGHom_apply, sepE, entryWord_seed (mem_range.mp ht) hb' (mem_range.mp hx), Option.isSome_some, ite_eq_left rfl,
    h1]
  ring

/-- **The entries' fixed columns at an index point are `idxWG`, `sepWG`.** -/
theorem idxSep_eq (r : List E2) : idxSepAt r = (idxWG kGHom r, sepWG kGHom r) := by
  unfold idxSepAt
  rw [idxAt_eq, sepAt_eq]

/-- `readPubG` at `kG` is `readPub`. -/
theorem readPubG_eq (τ : List E2) : readPubG kGHom τ = readPub τ := rfl

section MapHot
variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

theorem map_readPubG (κ : FK →+* F) (τ : List F) : φ (readPubG κ τ) = readPubG (φ.comp κ) (τ.map φ) := by
  simp only [readPubG, map_list_sum, List.map_map, Function.comp_def, map_mul, Lvm6.V.map_eqAtF, List.map_drop,
    RingHom.comp_apply]

theorem map_readWG (τ : List F) (γh : F) (X : List F) :
    φ (readWG τ γh X) = readWG (τ.map φ) (φ γh) (X.map φ) := by
  simp only [readWG, map_list_sum, List.map_map, Function.comp_def, map_mul, map_add, Lvm6.V.map_eqAtF,
    map_eqSumF, List.map_drop, List.map_take]

theorem map_seedWG (rj X : List F) : φ (seedWG rj X) = seedWG (rj.map φ) (X.map φ) := by
  simp only [seedWG, map_sum, map_mul, Lvm6.V.map_eqAtF, map_eqSumF, List.map_drop, List.map_take]

theorem map_idxWG (κ : FK →+* F) (r : List F) : φ (idxWG κ r) = idxWG (φ.comp κ) (r.map φ) := by
  simp only [idxWG, map_sum, map_mul, Lvm6.V.map_eqAtF, List.map_drop, List.map_take, RingHom.comp_apply]

theorem map_sepWG (κ : FK →+* F) (r : List F) : φ (sepWG κ r) = sepWG (φ.comp κ) (r.map φ) := by
  simp only [sepWG, map_sum, map_mul, Lvm6.V.map_eqAtF, List.map_drop, List.map_take, RingHom.comp_apply]

end MapHot

end HotTables

/-! ## The lookup's row side in any field -/

section GenRows
variable {F : Type} [Field F]

/-- `mirror3` in any field. -/
def mirror3G (X : List F) : F := (X.map fun z ↦ z * (1 + z)).prod

/-- `selHi` in any field. -/
def selHiG (y : List F) : F := ((y.drop hotW).map (1 + ·)).prod

/-- `chunkAt` in any field. -/
def chunkAtG (sl : List F) (i : ℕ) (X : List F) : F :=
  ∑ v ∈ range (2 ^ hotChunk), E2V.eqAtF X v * sl.getD (8 * i + v) 0

/-- `rowsStart` in any field. -/
def rowsStartG (access : F) (α rj : List F) : F :=
  access + ∑ i ∈ range hotD, α.getD i 0 * mirror3G (rChunk rj i)

/-- `rowsFin` in any field. -/
def rowsFinG (sl α rj : List F) : F :=
  ∏ i ∈ range hotD, chunkAtG sl i (rChunk rj i) +
    ∑ i ∈ range hotD, α.getD i 0 * chunkAtG sl i (rChunk rj i) * chunkAtG sl i ((rChunk rj i).map (1 + ·))

/-- `hotDen` in any field, the fixed columns by `idxWG`, `sepWG`. -/
def hotDenG (κ : FK →+* F) (l : List F) (ρ m : F) (ry2 : List F) : F :=
  ρ * selHiG ry2 *
    (m + l.getD hotM 0 * idxWG κ (ry2.take hotW) + l.getD (hotM + 1) 0 * sepWG κ (ry2.take hotW))

variable {F' : Type} [Field F'] (φ : F →+* F')

theorem map_rChunk (rj : List F) (i : ℕ) : (rChunk rj i).map φ = rChunk (rj.map φ) i := by
  simp only [rChunk, List.map_take, List.map_drop]

theorem map_mirror3G (X : List F) : φ (mirror3G X) = mirror3G (X.map φ) := by
  simp only [mirror3G, map_list_prod, List.map_map, Function.comp_def, map_mul, map_add, map_one]

theorem map_selHiG (y : List F) : φ (selHiG y) = selHiG (y.map φ) := by
  simp only [selHiG, map_list_prod, List.map_map, Function.comp_def, map_add, map_one, List.map_drop]

theorem map_chunkAtG (sl : List F) (i : ℕ) (X : List F) : φ (chunkAtG sl i X) = chunkAtG (sl.map φ) i (X.map φ) := by
  simp only [chunkAtG, map_sum, map_mul, Lvm6.V.map_eqAtF, map_getD]

theorem map_rowsStartG (access : F) (α rj : List F) :
    φ (rowsStartG access α rj) = rowsStartG (φ access) (α.map φ) (rj.map φ) := by
  simp only [rowsStartG, map_add, map_sum, map_mul, map_getD, map_mirror3G, map_rChunk]

theorem map_rowsFinG (sl α rj : List F) : φ (rowsFinG sl α rj) = rowsFinG (sl.map φ) (α.map φ) (rj.map φ) := by
  have h1 : ∀ i, ((rChunk rj i).map (1 + ·)).map φ = (rChunk (rj.map φ) i).map (1 + ·) := fun i ↦ by
    rw [← map_rChunk, List.map_map, List.map_map]
    exact List.map_congr_left fun z _ ↦ by simp
  simp only [rowsFinG, map_add, map_sum, map_prod, map_mul, map_getD, map_chunkAtG, map_rChunk, h1]

theorem map_hotDenG (κ : FK →+* F) (l : List F) (ρ m : F) (ry2 : List F) :
    φ (hotDenG κ l ρ m ry2) = hotDenG (φ.comp κ) (l.map φ) (φ ρ) (φ m) (ry2.map φ) := by
  simp only [hotDenG, map_mul, map_add, map_selHiG, map_getD, map_idxWG, map_sepWG, List.map_take]

end GenRows

theorem rowsStartG_eq (access : E2) (α rj : List E2) : rowsStartG access α rj = rowsStart access α rj := rfl

theorem rowsFinG_eq (sl α rj : List E2) : rowsFinG sl α rj = rowsFin sl α rj := rfl

theorem hotDenG_eq (l : List E2) (ρ m : E2) (ry2 : List E2) : hotDenG kGHom l ρ m ry2 = hotDen l ρ m ry2 := by
  rw [hotDen, idxSep_eq]
  rfl

/-! ## The lookup's programs -/

/-- **Fast `hotLinkB`**: `(τ, γ_h, γ₂)` (`G(4) D(13)`), then `S_com`. -/
def fHotLinkB : VF (List FE2 × FE2) :=
  VF.bind (fE2SampleN gHotL (hotM + 2)) fun l => VF.bind (fE2Reads 1) fun s => VF.pure (l, s.getD 0 0)

theorem tw_hotLinkB : TwinF scD hotLinkB fHotLinkB := by
  unfold hotLinkB fHotLinkB
  exact tw_bind (tw_e2SampleN _ _) fun l => tw_bind (tw_e2Reads 1) fun s => tw_pure (by simp only [scD, toE2_getD])

/-- `PhB.WireOutH` in the word field. -/
abbrev WireOutHF : Type := (FE2 × FE2) × (List FE2 × FE2) × List FE2 × List FE2 × FE2

/-- Its decoding. -/
def woD (r : WireOutHF) : PhB.WireOutH :=
  ((FE2.toE2 r.1.1, FE2.toE2 r.1.2), scD r.2.1, r.2.2.1.map FE2.toE2, r.2.2.2.1.map FE2.toE2, FE2.toE2 r.2.2.2.2)

/-- **Fast `PhB.wireSumQ2H v S`** (`(γ, ρ)`, 22 rounds from `wBatch_γ(v) + ρ·S`, `vs`, `rv`, `m`). -/
def fWireSumQ2H (v : List FE2) (S : FE2) : VF WireOutHF :=
  VF.bind (fE2SampleN gGamma 2) fun gr =>
  VF.bind (fSumcheck gWire (wBatchF (gr.getD 0 0) v + gr.getD 1 0 * S) 3 (List.replicate (yVars + 1) none))
    fun rf => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 1) fun rv => VF.bind (fE2Reads 1) fun m =>
      VF.pure ((gr.getD 0 0, gr.getD 1 0), rf, vs, rv, m.getD 0 0)

theorem tw_wireSumQ2H (v : List FE2) (S : FE2) (v' : List E2) (S' : E2) (hv : v' = v.map FE2.toE2)
    (hS : S' = FE2.toE2 S) :
    TwinP (fun r => r.2.1.1.length = yVars + 1) woD (PhB.wireSumQ2H v' S') (fWireSumQ2H v S) := by
  subst hv hS
  unfold PhB.wireSumQ2H fWireSumQ2H
  refine tw_bindG (tw_e2SampleN _ 2) fun gr => ?_
  beta_reduce
  rw [← toE2_getD, ← toE2_getD, ← toE2_wBatchF, ← toE2_mul', ← toE2_add']
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf => tw_bindG (tw_e2Reads 4) fun vs =>
    tw_bindG (tw_e2Reads 1) fun rv => tw_bindG (tw_e2Reads 1) fun m =>
      twP_pure (by simp only [woD, scD, toE2_getD]) hrf

/-- `hotDen` in the word field. -/
def hotDenF (l : List FE2) (ρ m : FE2) (ry2 : List FE2) : FE2 := hotDenG FE2.ofKRingHom l ρ m ry2

theorem toE2_hotDenF (l : List FE2) (ρ m : FE2) (ry2 : List FE2) :
    FE2.toE2 (hotDenF l ρ m ry2) =
      hotDen (l.map FE2.toE2) (FE2.toE2 ρ) (FE2.toE2 m) (ry2.map FE2.toE2) := by
  rw [← hotDenG_eq, hotDenF, ← coe_tE, map_hotDenG]
  rfl

/-- **Fast `hotAccessB`**: `require den ≠ 0`, then `(fin + wire)·den⁻¹` (`den` computed once). -/
def fHotAccessB (l : List FE2) (ρ fin wire m : FE2) (ry2 : List FE2) : VF FE2 :=
  let den := hotDenF l ρ m ry2
  VF.guard (decide (den ≠ 0)) (VF.pure ((fin + wire) * den⁻¹))

theorem tw_hotAccessB (l : List FE2) (ρ fin wire m : FE2) (ry2 : List FE2) (l' : List E2) (ρ' fin' wire' m' : E2)
    (ry2' : List E2) (h1 : l' = l.map FE2.toE2) (h2 : ρ' = FE2.toE2 ρ) (h3 : fin' = FE2.toE2 fin)
    (h4 : wire' = FE2.toE2 wire) (h5 : m' = FE2.toE2 m) (h6 : ry2' = ry2.map FE2.toE2) :
    TwinF FE2.toE2 (hotAccessB l' ρ' fin' wire' m' ry2') (fHotAccessB l ρ fin wire m ry2) := by
  subst h1 h2 h3 h4 h5 h6
  unfold hotAccessB fHotAccessB
  dsimp only
  rw [← toE2_hotDenF]
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · rw [← toE2_zero', Ne, toE2_eq_iff]
    simp
  · rw [toE2_mul', toE2_add', FE2.toE2_inv]

/-- `rowsStart` in the word field. -/
def rowsStartF (access : FE2) (α rj : List FE2) : FE2 := rowsStartG access α rj

/-- `rowsFin` in the word field. -/
def rowsFinF (sl α rj : List FE2) : FE2 := rowsFinG sl α rj

theorem toE2_rowsStartF (access : FE2) (α rj : List FE2) :
    FE2.toE2 (rowsStartF access α rj) = rowsStart (FE2.toE2 access) (α.map FE2.toE2) (rj.map FE2.toE2) := by
  rw [rowsStartF, ← coe_tE, map_rowsStartG]
  rfl

theorem toE2_rowsFinF (sl α rj : List FE2) :
    FE2.toE2 (rowsFinF sl α rj) = rowsFin (sl.map FE2.toE2) (α.map FE2.toE2) (rj.map FE2.toE2) := by
  rw [rowsFinF, ← coe_tE, map_rowsFinG]
  rfl

theorem toE2_expandHot (sent : List FE2) :
    (PhBTab.expandHot sent).map FE2.toE2 = PhBTab.expandHot (sent.map FE2.toE2) := by
  simp only [PhBTab.expandHot, List.map_flatMap, Function.comp_def, List.map_append, List.map_cons,
    List.map_nil, List.map_take, List.map_drop, toE2_add', toE2_one', toE2_sumF]

/-- **Fast `hotRowsB τ r_j access`**: `α` (`G(1) D(3)`), 12 rounds at `τ`, 28 reads expanded to 32 slices, the final check; the
pointer column's slice claim. -/
def fHotRowsB (τ rj : List FE2) (access : FE2) : VF SliceF :=
  VF.bind (fE2SampleN gHotA hotD) fun α =>
  VF.bind (fSumcheck gHotR (rowsStartF access α rj) (hotD + 1) (τ.map some)) fun lv =>
  VF.bind (fE2Reads 28) fun sent =>
  let sl := PhBTab.expandHot sent
  VF.guard (decide (lv.2 = rowsFinF sl α rj)) (VF.pure ⟨lv.1 ++ selPtF ptrBlk 11, sl⟩)

theorem tw_hotRowsB (τ rj : List FE2) (access : FE2) (τ' rj' : List E2) (access' : E2)
    (h1 : τ' = τ.map FE2.toE2) (h2 : rj' = rj.map FE2.toE2) (h3 : access' = FE2.toE2 access) :
    TwinF SliceF.dec (hotRowsB τ' rj' access') (fHotRowsB τ rj access) := by
  subst h1 h2 h3
  unfold hotRowsB fHotRowsB
  refine tw_bind (tw_e2SampleN _ _) fun α => ?_
  have h := tw_sumcheck gHotR (hotD + 1) (τ.map some) (rowsStartF access α rj)
  rw [toE2_rowsStartF, ← map_some_toE2] at h
  refine tw_bind h fun lv => tw_bind (tw_e2Reads 28) fun sl => tw_guard _ _ ?_ (tw_pure ?_)
  · simp only [scD]
    rw [← toE2_expandHot, ← toE2_rowsFinF]
    exact toE2_eq_iff _ _
  · simp only [SliceF.dec, scD, List.map_append, toE2_expandHot]
    simp only [← coe_tE, map_selPtF]

/-! ## The lookup's stack claims -/

/-- **The read claim in the word field** (weight `readWG`, evaluated as `readWGc`). -/
def readClaimBF (τ : List FE2) (γh v : FE2) : FClaim := ⟨readWGc τ γh, v⟩

/-- **The seed claim in the word field** (weight `seedWG`). -/
def seedClaimBF (rj : List FE2) (v : FE2) : FClaim := ⟨seedWG rj, v⟩

theorem readClaimBF_dec (τ : List FE2) (γh v : FE2) :
    (readClaimBF τ γh v).dec = readClaimB (τ.map FE2.toE2) (FE2.toE2 γh) (FE2.toE2 v) := by
  refine Prod.ext (funext fun X => ?_) rfl
  simp only [FClaim.dec, readClaimBF, readWGc_eq, ← coe_tE, map_readWG]
  rw [coe_tE, map_toE2_ofE2, readWG_eq _ _ (FE2.toE2 v)]

theorem seedClaimBF_dec (rj : List FE2) (v : FE2) :
    (seedClaimBF rj v).dec = seedClaimB (rj.map FE2.toE2) (FE2.toE2 v) := by
  refine Prod.ext (funext fun X => ?_) rfl
  simp only [FClaim.dec, seedClaimBF, ← coe_tE, map_seedWG]
  rw [coe_tE, map_toE2_ofE2, seedWG_eq _ (FE2.toE2 v)]

/-- `readPub` in the word field. -/
def readPubF (τ : List FE2) : FE2 := readPubG FE2.ofKRingHom τ

theorem toE2_readPubF (τ : List FE2) : FE2.toE2 (readPubF τ) = readPub (τ.map FE2.toE2) := by
  rw [readPubF, ← coe_tE, map_readPubG]
  rfl

/-! ## The typed phase -/

/-- What the fast typed phase hands on (`PhB.OutB` in the word field). -/
structure OutBF where
  /-- The wiring point `r_y ‖ t_y`. -/
  ry2 : List FE2
  /-- The single committed region sum. -/
  rv : List FE2
  /-- The lookup's stack claims. -/
  cl : List FClaim
  /-- The pointer slice claim. -/
  ptr : SliceF

/-- Its decoding. -/
def outBD (o : OutBF) : PhB.OutB :=
  ⟨o.ry2.map FE2.toE2, o.rv.map FE2.toE2, o.cl.map FClaim.dec, o.ptr.dec⟩

/-- **Fast `PhB.typedProgB`** (`ev` evaluates `Φ_Q`; copy B's public words `pwBF y_B`; `tabs` is not read). -/
def fTypedProgB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (_tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2 fun z => VF.bind fHotLinkB fun lk =>
  VF.bind (fWireSumQ2H z.2 (lk.2 + lk.1.getD (hotM + 1) 0 * readPubF (lk.1.take hotM))) fun w =>
  VF.bind (fAccProgB ev (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.bind (fHotAccessB lk.1 w.1.2 w.2.1.2 (wGF w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
      virtBF Ti pwA pwBF (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1) fun access =>
  VF.bind (fHotRowsB (lk.1.take hotM) (w.2.1.1.take hotW) access) fun ptr =>
  VF.pure ⟨w.2.1.1, w.2.2.2.1, [readClaimBF (lk.1.take hotM) (lk.1.getD hotM 0) lk.2,
    seedClaimBF (w.2.1.1.take hotW) w.2.2.2.2], ptr⟩

theorem tw_typedProgB {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (_hS : StreamRegs6 Ti)
    {ev : List FE2 → FE2} (htab : PhiOk ev Ti.Q Ti.lay) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (tabs : List Tab) (acc : List FE2 × FE2)
    (pB : List FE2) (acc' : List E2 × E2) (pB' : List E2)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) (hpB : pB' = pB.map FE2.toE2) :
    TwinF outBD (PhB.typedProgB Ti pwA pwB tabs acc' pB') (fTypedProgB Ti ev pwA pwBF tabs acc pB) := by
  subst hacc hpB
  unfold PhB.typedProgB fTypedProgB
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine tw_bind tw_hotLinkB fun lk => ?_
  refine twP_bind (tw_wireSumQ2H z.2 _ _ _ rfl (by
    simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_readPubF, List.map_take])) fun w hw => ?_
  have hry : (w.2.1.1.take yVars).length = yVars := by simp [hw]
  have hacc := tw_accProgB htab (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
    (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1
  rw [← facQ2_toE2, toE2_getD, toE2_getD, List.map_append, List.map_take, List.map_take] at hacc
  refine tw_bind hacc fun yB => ?_
  refine tw_bind (tw_hotAccessB _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ rfl rfl) fun access => ?_
  · rw [toE2_mul', toE2_wGF, toE2_add', toE2_sumF, toE2_virtBF hok hlay pwA pwB pwBF hpw _ hry, toE2_getD,
      List.map_take]
    rfl
  refine tw_bind (tw_hotRowsB _ _ _ _ _ _ (by simp [scD, List.map_take]) (by simp [woD, scD, List.map_take]) rfl)
    fun ptr => tw_pure ?_
  simp only [outBD, List.map_cons, List.map_nil, readClaimBF_dec, seedClaimBF_dec, List.map_take, toE2_getD]
  rfl

end Lvm6.V
