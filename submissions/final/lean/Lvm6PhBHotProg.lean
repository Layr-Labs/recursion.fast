-- New for C12 (H+, task S2): the programs of shape B's one-hot lookup on the verifier's side (refv `verify_typed_b`'s
-- link group and deferred step, `hot::verify_rows`, `proto/b-hotwire` 620d261) and their doom specifications: the
-- link group, the access derived from the wiring's final claim, the row side. The wiring sumcheck with the index side
-- (`wireSumQ2H`) is in `Lvm6PhBTyWire`; the composition in `Lvm6PhBTySpec`.
import Lvm6PhBHotRel
import Lvm6KBridge

/-!
# The lookup's programs and their doom

* The public parts: **`readPub τ`** (`HotLayout::read_pub`: the separators' part of the read sum,
  `Σ_r eq(τ_{≥τ_r}, u0_r / 2^τ_r)·sep_r`), **`idxSepAt r`** (`idx_sep_at`: the entries' fixed columns at an index
  point, as multilinear extensions).
* The stack claims: **`readClaimB τ γ_h S_com`** (`read_weight_at`: `Σ_u eq(τ, u)·([v(u)] + γ_h·[a(u)])` by read
  tables) and **`seedClaimB r_j m`** (`seed_weight_at`: `Σ_j eq(r_j, j)·[M(j)]`); `holds_readClaimB`,
  `holds_seedClaimB` (their truth as row and entry sums), `readClaim_rowSum` (the read value and `readPub` give the
  rows' batched sum), `mGamma_eq` (`M_γ(r_j)` from the seed value and `idxSepAt`).
* The programs, byte for byte refv's:
  - **`hotLinkB`**: `G(4) D(13)` (`τ`, `γ_h`, `γ₂`), then `E(1)` (`S_com`);
  - **`hotAccessB`**: `den = ρ·Π_{h ≥ 12}(1 + r_h)·(m + γ_h·idx + γ₂·sep)`, `require den ≠ 0`,
    `access = (fin + wire)·den⁻¹` (no transcript items);
  - **`hotRowsB`**: `G(1) D(3)` (`α`), 12 equality rounds `R(4, 3)` at `τ`, `E(28)` (seven slices per chunk), the final check,
    and the pointer column's slice claim at `r_u ‖ bits(ptrBlk)`.
* The doom: **`hotLinkSpecB`** (`¬LookupRelB` escapes at `errG gHotL 13`: `hot_link_poly`), **`hotAccessSpecB`**
  (the `require`), **`hotRowsSpecB`** (from doom of "`access = acc_q(τ, r_j)` and the four mirror deficits are `0`"
  to doom of the pointer slice claim: `α` at `errG gHotA 1`, the rounds at `errG gHotR 4`).
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Node.Mb Lvm6.NodeB Finset
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-! ## The public parts -/

/-- **The separators' part of the read sum** (`HotLayout::read_pub`): over the read tables,
`eq(τ_{≥τ_r}, u0_r / 2^τ_r)·sep_r` (a table's rows are aligned, so this is `Σ_u eq(τ, u)·s(u)`: `readPub_eq`). -/
def readPub (τ : List E2) : E2 :=
  (hotReads.map fun r ↦ eqAtF (τ.drop r.τ) (r.u0 / 2 ^ r.τ) * Lvm6.Mb.kG r.sep).sum

/-- **The entries' fixed columns at an index point** (`HotLayout::idx_sep_at`): the multilinear extensions of the
addresses `idxOf` and of the separators `sepE` over the `2^12` entries (both `0` past the seeds). -/
def idxSepAt (r : List E2) : E2 × E2 :=
  (∑ j ∈ range (2 ^ hotW), eqAtF r j * Lvm6.Mb.kG (idxOf j), ∑ j ∈ range (2 ^ hotW), eqAtF r j * Lvm6.Mb.kG (sepE j))

/-! ## The stack claims -/

/-- **The read claim** (`HotLayout::read_weight_at`, value `S_com`): the weight
`Σ_r Σ_{x < 2^τ_r} eq(τ, u0_r + x)·(eq(X, val_r + x) + γ_h·eq(X, addr_r + x))` over the read tables, i.e. the rows'
values and addresses batched by `γ_h` and weighted by `eq(τ, u)`. -/
def readClaimB (τ : List E2) (γh v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (hotReads.map fun r ↦ ∑ x ∈ range (2 ^ r.τ),
    eqAtF τ (r.u0 + x) * (eqAtF X (r.val + x) + γh * eqAtF X (r.addr + x))).sum, v)

/-- **The seed claim** (`HotLayout::seed_weight_at`, value `m`): the weight `Σ_j eq(r_j, j)·eq(X, entryWord j)` over
the seeded entries, i.e. the entries' stream words read at the index point `r_j`. -/
def seedClaimB (rj : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ j ∈ range (2 ^ hotW), eqAtF rj j * (entryWord j).elim 0 (eqAtF X), v)

/-- The entries' stream words at an index point: `M(r_j) = Σ_j eq(r_j, j)·M(j)` (the seed claim's true value). -/
def seedVal (q : Lvm6.Stack) (rj : List E2) : E2 := ∑ j ∈ range (2 ^ hotW), eqAtF rj j * (entMIS q j).1

/-- The rows' values and addresses batched by `γ_h` and weighted by `eq(τ, u)` (the read claim's true value). -/
def readVal (q : Lvm6.Stack) (τ : List E2) (γh : E2) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * ((rowVAS q u).1 + γh * (rowVAS q u).2.1)

/-! ## The claims' truth -/

/-- A weight `eq(·, w)` against the cube picks the word `w`. -/
theorem sum_pick (μ : ℕ) {w : ℕ} (hw : w < 2 ^ μ) (G : ℕ → E2) :
    ∑ x ∈ range (2 ^ μ), eqAtF (bitsF x μ : List E2) w * G x = G w := by
  rw [sum_eq_single w]
  · rw [eqAtF_bitsF_lt hw hw, ite_eq_left rfl, one_mul]
  · intro x hx hne
    rw [eqAtF_bitsF_lt (mem_range.mp hx) hw, ite_eq_right (Ne.symm hne), zero_mul]
  · intro h; exact absurd (mem_range.mpr hw) h

/-- A read table's height is at most `6`. -/
theorem hotRead_τ_le {r : HotRead} (hr : r ∈ hotReads) : r.τ ≤ 6 := by
  have key : ∀ t, r ∈ readsOf t → r.τ ≤ 6 := fun t h ↦ by
    have hm : r.τ ∈ (readsOf t).map HotRead.τ := List.mem_map_of_mem h
    rw [readsOf, placeReads_τ] at hm
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hm
    rw [← hk, List.getD_eq_getElem?_getD]
    cases h' : capTaus6[k]? with
    | none => simp
    | some a => exact mbStatic6.τle a (List.mem_iff_getElem?.mpr ⟨k, h'⟩)
  rcases List.mem_append.mp hr with h | h
  exacts [key 0 h, key 1 h]

/-- A read table's rows lie at the start of a block of its height. -/
theorem hotRead_aligned {r : HotRead} (hr : r ∈ hotReads) : r.u0 % 2 ^ r.τ = 0 := by
  have h := List.all_eq_true.mp hotReads_placed.1 r hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1

/-- A read table's value and address cells lie in the B stack. -/
theorem hotRead_cells {r : HotRead} (hr : r ∈ hotReads) {x : ℕ} (hx : x < 2 ^ r.τ) :
    r.val + x < 2 ^ 23 ∧ r.addr + x < 2 ^ 23 := by
  have ht := hotRead_t_lt hr
  have hτ := hotRead_τ_le hr
  have hal : ∀ w, relW r.t (alignW P6 r.τ w) + 2 ^ r.τ ≤ 2 ^ 23 := fun w ↦
    (relW_align ht hτ (alignW_ok P6 (hτ.trans (by decide)) w).1).2
  exact ⟨by have := hal (wv6 r.k); rw [HotRead.val]; omega, by have := hal (wa6 r.k); rw [HotRead.addr]; omega⟩

/-- A seeded entry's stream word lies in the B stack. -/
theorem entryWord_lt {j w : ℕ} (h : entryWord j = some w) : w < 2 ^ 23 := by
  simp only [entryWord] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h.symm
  have hb : seedBlocks6.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 < 2 ^ 14 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2, Option.getD_some]
    exact mbStatic6.seedLt _ (List.getElem_mem _)
  have hx := Nat.mod_lt j (show 0 < 2 ^ mbBlk6 by positivity)
  have ht := hc.1
  generalize seedBlocks6.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 = b at hb
  generalize j / 2 ^ copyLog = t at ht
  have := soB_le t
  simp only [mbBlk6] at hx ⊢
  omega

/-- **The read claim holds iff its value is the rows' batched sum.** -/
theorem holds_readClaimB (q : Lvm6.Stack) (τ : List E2) (γh v : E2) :
    Lvm6.StackClaim6.Holds 23 (readClaimB τ γh v) q ↔ readVal q τ γh = v := by
  have e : ∀ x, (readClaimB τ γh v).1 (Lvm6.boolPt 23 x) * algebraMap K E2 (q x) =
      (hotReads.map fun (r : HotRead) ↦ ∑ y ∈ range (2 ^ r.τ), eqAtF τ (r.u0 + y) *
        (eqAtF (bitsF x 23 : List E2) (r.val + y) * algebraMap K E2 (q x) +
          γh * (eqAtF (bitsF x 23 : List E2) (r.addr + y) * algebraMap K E2 (q x)))).sum := fun x ↦ by
    rw [readClaimB, Lvm6.Ty.boolPt_eq_bitsF, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
    rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ by ring
  unfold Lvm6.StackClaim6.Holds
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (readClaimB τ γh v).1 (Lvm6.boolPt 23 x) * algebraMap K E2 (q x)),
    sum_congr rfl fun x _ ↦ e x, sum_list_map_comm, readVal,
    sum_rowVAS q (eqAtF τ) (fun t ↦ t.1 + γh * t.2.1) (by simp)]
  refine Eq.congr_left (congrArg List.sum (List.map_congr_left fun r hr ↦ ?_))
  rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨h1, h2⟩ := hotRead_cells hr (mem_range.mp hy)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_pick 23 h1, sum_pick 23 h2]

/-- **The seed claim holds iff its value is the entries' stream words at `r_j`.** -/
theorem holds_seedClaimB (q : Lvm6.Stack) (rj : List E2) (v : E2) :
    Lvm6.StackClaim6.Holds 23 (seedClaimB rj v) q ↔ seedVal q rj = v := by
  unfold Lvm6.StackClaim6.Holds
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (seedClaimB rj v).1 (Lvm6.boolPt 23 x) * algebraMap K E2 (q x)) (2 ^ 23)]
  refine Eq.congr_left ?_
  simp only [seedClaimB, Lvm6.Ty.boolPt_eq_bitsF, sum_mul]
  rw [sum_comm, seedVal]
  refine sum_congr rfl fun j _ ↦ ?_
  cases h : entryWord j with
  | none => simp [entMIS, h]
  | some w =>
    simp only [entMIS, h, Option.elim, mul_assoc]
    rw [← mul_sum, sum_pick 23 (entryWord_lt h)]

/-- An entry's address and separator are its fixed columns' (both `0` past the seeds). -/
theorem entMIS_fix (q : Lvm6.Stack) (j : ℕ) :
    (entMIS q j).2.1 = Lvm6.Mb.kG (idxOf j) ∧ (entMIS q j).2.2 = Lvm6.Mb.kG (sepE j) := by
  cases h : entryWord j with
  | none => simp [entMIS, idxOf, sepE, h, Lvm6.Ty.kG_zero]
  | some w => simp [entMIS, h]

/-- **`M_γ` at an index point** is the seed value batched with the fixed columns `idxSepAt`. -/
theorem mGamma_eq (q : Lvm6.Stack) (γh γ2 : E2) (X : List E2) :
    mGamma q γh γ2 X = seedVal q X + γh * (idxSepAt X).1 + γ2 * (idxSepAt X).2 := by
  simp only [mGamma, seedVal, idxSepAt, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [entGamma, (entMIS_fix q j).1, (entMIS_fix q j).2]
  ring

/-- **`readPub` is the rows' separators weighted by `eq(τ, u)`** (the read tables are aligned blocks). -/
theorem readPub_eq (q : Lvm6.Stack) {τ : List E2} (hτ : τ.length = hotM) :
    readPub τ = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * (rowVAS q u).2.2 := by
  rw [sum_rowVAS q (eqAtF τ) (fun t ↦ t.2.2) rfl, readPub]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  dsimp only
  rw [← sum_mul]
  congr 1
  have hτr : r.τ ≤ τ.length := by rw [hτ]; exact (hotRead_τ_le hr).trans (by decide)
  have hl : (τ.take r.τ).length = r.τ := List.length_take_of_le hτr
  obtain ⟨k, hk⟩ : 2 ^ r.τ ∣ r.u0 := Nat.dvd_of_mod_eq_zero (hotRead_aligned hr)
  have hp : 0 < 2 ^ r.τ := by positivity
  have key : ∀ x ∈ range (2 ^ r.τ), eqAtF τ (r.u0 + x) = eqAtF (τ.take r.τ) x * eqAtF (τ.drop r.τ) k := by
    intro x hx
    have hx' := mem_range.mp hx
    conv_lhs => rw [← List.take_append_drop r.τ τ]
    rw [eqAtF_append, eqAtF_mod (τ.take r.τ), hl, hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hx',
      Nat.mul_add_div hp, Nat.div_eq_of_lt hx', add_zero]
  rw [sum_congr rfl key, ← sum_mul, hk, Nat.mul_div_cancel_left _ hp]
  have h1 := Lvm.E2V.sum_eqAtF (τ.take r.τ)
  rw [hl] at h1
  rw [h1, one_mul]

/-- **The read value and `readPub` give the rows' batched sum**: when the read claim holds,
`S_com + γ₂·readPub(τ) = Σ_u eq(τ, u)·(v + γ_h a + γ₂ s)(u)` (the start's `S`). -/
theorem readClaim_rowSum (q : Lvm6.Stack) {τ : List E2} (hτ : τ.length = hotM) (γh γ2 v : E2)
    (h : Lvm6.StackClaim6.Holds 23 (readClaimB τ γh v) q) :
    v + γ2 * readPub τ = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * rowGamma q γh γ2 u := by
  rw [← (holds_readClaimB q τ γh v).mp h, readPub_eq q hτ, readVal, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ ↦ by rw [rowGamma]; ring

/-! ## The row side's algebra -/

/-- Slice `b` of the pointer column at a row point `ru`: `Σ_u eq(ru, u)·bit_b(q(ptrBase + u))` (the value the row
side reads as `s_b`). -/
def ptrSlice (q : Lvm6.Stack) (ru : List E2) (b : ℕ) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF ru u * Lvm6.bitE (q (ptrBase + u)) b

/-- `ẽ_i(ru, X)`: chunk `i` of the pointer column at the row point `ru`, read at a chunk's point `X`. -/
def chunkEP (q : Lvm6.Stack) (ru : List E2) (i : ℕ) (X : List E2) : E2 :=
  ∑ v ∈ range (2 ^ hotChunk), eqAtF X v * ptrSlice q ru (8 * i + v)

/-- **The row side's summand** at a row point `ru`: `Π_i ẽ_i(ru, r_i) + Σ_i α_i·ẽ_i(ru, r_i)·ẽ_i(ru, 1 + r_i)`
(`r_i` chunk `i`'s coordinates of the index point `r_j`). -/
def rowG (q : Lvm6.Stack) (α rj ru : List E2) : E2 :=
  ∏ i ∈ range hotD, chunkEP q ru i (rChunk rj i) +
    ∑ i ∈ range hotD, α.getD i 0 * chunkEP q ru i (rChunk rj i) * chunkEP q ru i ((rChunk rj i).map (1 + ·))

theorem ptrSlice_bitsF (q : Lvm6.Stack) {u : ℕ} (hu : u < 2 ^ hotM) (b : ℕ) :
    ptrSlice q (bitsF u hotM) b = Lvm6.bitE (q (ptrBase + u)) b :=
  sum_eqAtF_bitsF hu _

theorem chunkEP_bitsF (q : Lvm6.Stack) {u : ℕ} (hu : u < 2 ^ hotM) (i : ℕ) (X : List E2) :
    chunkEP q (bitsF u hotM) i X = chunkE q u i X :=
  sum_congr rfl fun v _ ↦ by rw [ptrSlice_bitsF q hu]; rfl

/-- **The row side's start on the cube**: `Σ_u eq(τ, u)·rowG(u) = acc_q(τ, r_j) + Σ_i α_i·(D_i + π₃(r_i))`, `D_i` the
mirror deficits. -/
theorem rows_nil (q : Lvm6.Stack) (α rj τ : List E2) :
    eqCubeSumF τ hotM (rowG q α rj) [] = hotAcc q τ rj +
      ∑ i ∈ range hotD, α.getD i 0 * (mirrorDef q τ (rChunk rj i) i + mirror3 (rChunk rj i)) := by
  rw [eqCubeSumF_nil]
  have e : ∀ u ∈ range (2 ^ hotM), eqAtF τ u * rowG q α rj (bitsF u hotM) =
      eqAtF τ u * ∏ i ∈ range hotD, chunkE q u i (rChunk rj i) + ∑ i ∈ range hotD, α.getD i 0 *
        (eqAtF τ u * (chunkE q u i (rChunk rj i) * chunkE q u i ((rChunk rj i).map (1 + ·)))) := fun u hu ↦ by
    simp only [rowG, chunkEP_bitsF q (mem_range.mp hu)]
    rw [mul_add, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
  rw [sum_congr rfl e, sum_add_distrib, sum_comm, hotAcc]
  refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_sum, mirrorDef, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- An `eq`-weighted sum is affine in each coordinate of the point. -/
theorem polyLEF_eqSum (pre post : List E2) (s : Finset ℕ) (c : ℕ → E2) :
    PolyLEF 1 fun x ↦ ∑ v ∈ s, eqAtF (pre ++ x :: post) v * c v :=
  PolyLEF.sum s fun v _ ↦ ((polyLEF_eqAtF pre post v).const_mul (c v)).congr fun _ ↦ mul_comm _ _

/-- A product of polynomial functions has the sum of their degrees. -/
theorem polyLEF_prod_range (d : ℕ → ℕ) (f : ℕ → E2 → E2) :
    ∀ n, (∀ i < n, PolyLEF (d i) (f i)) → PolyLEF (∑ i ∈ range n, d i) fun x ↦ ∏ i ∈ range n, f i x
  | 0, _ => (PolyLEF.const 0 1).congr fun _ ↦ by simp
  | n + 1, h => by
    rw [sum_range_succ]
    exact ((polyLEF_prod_range d f n fun i hi ↦ h i (by omega)).mul (h n (by omega))).congr
      fun _ ↦ (prod_range_succ _ _).symm

theorem polyLEF_chunkEP (q : Lvm6.Stack) (pre post : List E2) (i : ℕ) (X : List E2) :
    PolyLEF 1 fun x ↦ chunkEP q (pre ++ x :: post) i X :=
  PolyLEF.sum _ fun v _ ↦ (polyLEF_eqSum pre post _ _).const_mul (eqAtF X v)

/-- **The row side's summand has degree `≤ 4` in each row coordinate.** -/
theorem polyLEF_rowG (q : Lvm6.Stack) (α rj pre post : List E2) :
    PolyLEF 4 fun x ↦ rowG q α rj (pre ++ x :: post) := by
  have hp := polyLEF_prod_range (fun _ ↦ 1) (fun i x ↦ chunkEP q (pre ++ x :: post) i (rChunk rj i)) hotD
    fun i _ ↦ polyLEF_chunkEP q pre post i _
  have hs : PolyLEF 2 fun x ↦ ∑ i ∈ range hotD, α.getD i 0 * chunkEP q (pre ++ x :: post) i (rChunk rj i) *
      chunkEP q (pre ++ x :: post) i ((rChunk rj i).map (1 + ·)) :=
    PolyLEF.sum _ fun i _ ↦
      ((polyLEF_chunkEP q pre post i _).const_mul (α.getD i 0)).mul (polyLEF_chunkEP q pre post i _)
  exact PolyLEF.add (hp.mono (by simp)) (hs.mono (by norm_num))

/-- A window `[a, a + b)` of `pre ++ x :: post` that covers position `|pre|` is `pre`'s part, `x`, then `post`'s. -/
theorem takeDrop_cons {α : Type} (pre post : List α) (x : α) {a b : ℕ} (h1 : a ≤ pre.length)
    (h2 : pre.length < a + b) :
    ((pre ++ x :: post).drop a).take b = pre.drop a ++ x :: post.take (a + b - pre.length - 1) := by
  rw [List.drop_append_of_le_length h1, List.take_append, List.take_of_length_le (by simp; omega),
    List.length_drop, show b - (pre.length - a) = (a + b - pre.length - 1) + 1 by omega, List.take_succ_cons]

/-- A window `[a, a + b)` of `pre ++ x :: post` that misses position `|pre|` does not depend on `x`. -/
theorem takeDrop_const {α : Type} (pre post : List α) (x x' : α) {a b : ℕ}
    (h : pre.length < a ∨ a + b ≤ pre.length) :
    ((pre ++ x :: post).drop a).take b = ((pre ++ x' :: post).drop a).take b := by
  rcases h with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = pre.length + (k + 1) := ⟨a - pre.length - 1, by omega⟩
    simp [List.drop_append]
  · rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]

/-- A suffix of `pre ++ x :: post` past position `|pre|` does not depend on `x`. -/
theorem drop_cons_const {α : Type} (pre post : List α) (x x' : α) {a : ℕ} (h : pre.length < a) :
    (pre ++ x :: post).drop a = (pre ++ x' :: post).drop a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = pre.length + (k + 1) := ⟨a - pre.length - 1, by omega⟩
  simp [List.drop_append]

/-- A chunk read at an index point is affine in the coordinate at `|pre|` when that coordinate lies in chunk `i`,
and constant otherwise. -/
theorem polyLEF_chunkE_slot (q : Lvm6.Stack) (u i : ℕ) (pre post : List E2) :
    PolyLEF (if hotChunk * i ≤ pre.length ∧ pre.length < hotChunk * i + hotChunk then 1 else 0)
      fun x ↦ chunkE q u i (rChunk (pre ++ x :: post) i) := by
  split_ifs with h
  · exact (polyLEF_eqSum _ _ _ _).congr fun x ↦ by
      rw [chunkE, rChunk, takeDrop_cons pre post x h.1 h.2]
  · refine (PolyLEF.const 0 (chunkE q u i (rChunk (pre ++ 0 :: post) i))).congr fun x ↦ ?_
    rw [rChunk, rChunk, takeDrop_const pre post x 0 (by omega)]

/-- A coordinate lies in at most one of the four chunks. -/
theorem sum_slot_le (n : ℕ) :
    ∑ i ∈ range hotD, (if hotChunk * i ≤ n ∧ n < hotChunk * i + hotChunk then 1 else 0) ≤ 1 := by
  simp only [sum_range_succ, sum_range_zero, hotChunk]
  split_ifs <;> omega

/-- A candidate's access is affine in each coordinate of the index point. -/
theorem polyLEF_hotAcc (q : Lvm6.Stack) (τ pre post : List E2) :
    PolyLEF 1 fun x ↦ hotAcc q τ (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun u _ ↦ PolyLEF.const_mul ?_ _
  exact (polyLEF_prod_range _ _ hotD fun i _ ↦ polyLEF_chunkE_slot q u i pre post).mono (sum_slot_le _)

/-- `M_γ` is affine in each coordinate of the index point. -/
theorem polyLEF_mGamma (q : Lvm6.Stack) (γh γ2 : E2) (pre post : List E2) :
    PolyLEF 1 fun x ↦ mGamma q γh γ2 (pre ++ x :: post) :=
  polyLEF_eqSum pre post _ _

/-- **The hot term has degree `≤ 2` in each wiring coordinate**: in an index coordinate it is the product of two
affine factors (the access and `M_γ`; the selector is constant), past the index only the selector moves. -/
theorem polyLEF_hotTerm (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) (pre post : List E2) :
    PolyLEF 2 fun x ↦ hotTerm q τ γh γ2 ρ (pre ++ x :: post) := by
  by_cases h : pre.length < hotW
  · have ht : ∀ x, (pre ++ x :: post).take hotW = pre ++ x :: post.take (hotW - pre.length - 1) := fun x ↦ by
      simpa using takeDrop_cons pre post x (a := 0) (b := hotW) (Nat.zero_le _) (by omega)
    have hs : ∀ x, selHi (pre ++ x :: post) = selHi (pre ++ 0 :: post) := fun x ↦ by
      rw [selHi, selHi, drop_cons_const pre post x 0 h]
    refine (((polyLEF_hotAcc q τ pre (post.take (hotW - pre.length - 1))).const_mul
      (ρ * selHi (pre ++ 0 :: post))).mul
      (polyLEF_mGamma q γh γ2 pre (post.take (hotW - pre.length - 1)))).congr fun x ↦ ?_
    rw [hotTerm, ht x, hs x]
  · have ht : ∀ x, (pre ++ x :: post).take hotW = (pre ++ 0 :: post).take hotW := fun x ↦ by
      simpa using takeDrop_const pre post x 0 (a := 0) (b := hotW) (by omega)
    have hs : ∀ x, selHi (pre ++ x :: post) =
        ((pre.drop hotW).map (1 + ·)).prod * (1 + x) * (post.map (1 + ·)).prod := fun x ↦ by
      rw [selHi, List.drop_append_of_le_length (by omega)]
      simp [List.prod_append, mul_assoc]
    refine ((((PolyLEF.affine 1 1).const_mul ((pre.drop hotW).map (1 + ·)).prod).mul
      (PolyLEF.const 0 ((post.map (1 + ·)).prod * ρ * hotAcc q τ ((pre ++ 0 :: post).take hotW) *
        mGamma q γh γ2 ((pre ++ 0 :: post).take hotW)))).mono (by norm_num)).congr fun x ↦ ?_
    rw [hotTerm, ht x, hs x]
    ring

/-- **The pointer slice claim gives the slices**: if it holds at `r_u ‖ bits(ptrBlk)`, its value `z` is the pointer
column's slice `z` at `r_u`. -/
theorem ptrSlice_of_holds (q : Lvm6.Stack) {ru : List E2} (hru : ru.length = hotM) (sl : Fin 64 → E2)
    (h : Lvm6.SliceClaim.Holds 23 ⟨ru ++ selPtF ptrBlk 11, sl⟩ q) (z : Fin 64) : ptrSlice q ru z = sl z := by
  refine Eq.trans ?_ (h z)
  have hlen : (ru ++ selPtF ptrBlk 11 : List E2).length = 23 := by simp [hru, selPtF]
  have hpt : ∀ x, Lvm6.eqPt (ru ++ selPtF ptrBlk 11) (Lvm6.boolPt 23 x) =
      eqAtF ru x * eqAtF (bitsF ptrBlk 11 : List E2) (x / 2 ^ hotM) := fun x ↦ by
    rw [← hlen, Lvm6.K.eqPt_boolPt, eqAtF_append, hru, selPtF_eq_bitsF]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ Lvm6.eqPt (ru ++ selPtF ptrBlk 11) (Lvm6.boolPt 23 x) *
    Lvm6.bitE (q x) z) (2 ^ 23)]
  simp only [hpt]
  rw [show 2 ^ 23 = ptrBase + (2 ^ hotM + (2 ^ 23 - ptrBase - 2 ^ hotM)) by decide, sum_range_add _ ptrBase,
    sum_range_add _ (2 ^ hotM)]
  have hoff : ∀ x, x < ptrBase ∨ x < 2 ^ 23 ∧ ptrBase + 2 ^ hotM ≤ x →
      eqAtF (bitsF ptrBlk 11 : List E2) (x / 2 ^ hotM) = 0 := fun x hx ↦ by
    rw [eqAtF_bitsF_lt (by decide) (by simp only [ptrBase, hotM] at hx ⊢; omega),
      ite_eq_right (by simp only [ptrBase, ptrBlk, hotM] at hx ⊢; omega)]
  have h0 : ∑ x ∈ range ptrBase, eqAtF ru x * eqAtF (bitsF ptrBlk 11 : List E2) (x / 2 ^ hotM) *
      Lvm6.bitE (q x) z = 0 := sum_eq_zero fun x hx ↦ by
    rw [hoff x (.inl (mem_range.mp hx)), mul_zero, zero_mul]
  have h2 : ∑ y ∈ range (2 ^ 23 - ptrBase - 2 ^ hotM), eqAtF ru (ptrBase + (2 ^ hotM + y)) *
      eqAtF (bitsF ptrBlk 11 : List E2) ((ptrBase + (2 ^ hotM + y)) / 2 ^ hotM) *
        Lvm6.bitE (q (ptrBase + (2 ^ hotM + y))) z = 0 := sum_eq_zero fun y hy ↦ by
    have hy' := mem_range.mp hy
    rw [hoff _ (.inr ⟨by simp only [ptrBase, hotM] at hy' ⊢; omega, by omega⟩), mul_zero, zero_mul]
  rw [h0, h2, zero_add, add_zero, ptrSlice]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  rw [eqAtF_bitsF_lt (by decide) (by simp only [ptrBase, hotM] at hu' ⊢; omega),
    ite_eq_left (by simp only [ptrBase, ptrBlk, hotM] at hu' ⊢; omega), mul_one, eqAtF_mod ru (ptrBase + u),
    eqAtF_mod ru u, hru, show (ptrBase + u) % 2 ^ hotM = u % 2 ^ hotM by simp only [ptrBase, hotM]; omega]

/-! ## The programs -/

/-- **The link group and the read sum's committed part** (refv `verify_typed_b`): `G(4) D(13)`, the draws
`(τ, γ_h, γ₂)` (`τ` the first 12), then `E(1)`, `S_com`. -/
def hotLinkB : VerifierProgram (List E2 × E2) :=
  Lvm6.Mb.e2SampleN gHotL (hotM + 2) >>= fun l ↦ e2Reads 1 >>= fun s ↦ pure (l, s.getD 0 0)

/-- **The deferred step's denominator**: `ρ·Π_{h ≥ 12}(1 + r_h)·(m + γ_h·idx(r_j) + γ₂·sep(r_j))` at the wiring
point `ry2` (22 coordinates, `r_j` its first 12), with the link draws `l = (τ, γ_h, γ₂)`. -/
def hotDen (l : List E2) (ρ m : E2) (ry2 : List E2) : E2 :=
  ρ * selHi ry2 *
    (m + l.getD hotM 0 * (idxSepAt (ry2.take hotW)).1 + l.getD (hotM + 1) 0 * (idxSepAt (ry2.take hotW)).2)

/-- **The access at `r_j`, derived** (refv's deferred step): `require den ≠ 0`, then `(fin + wire)·den⁻¹`. No
transcript items. -/
def hotAccessB (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) : VerifierProgram E2 :=
  VerifierProgram.require (hotDen l ρ m ry2 ≠ 0) >>= fun _ ↦ pure ((fin + wire) * (hotDen l ρ m ry2)⁻¹)

/-- `ẽ_i(X)` from the read slices (`chunk_at`): `Σ_{v < 8} eq(X, v)·s_{8i + v}`. -/
def chunkAt (sl : List E2) (i : ℕ) (X : List E2) : E2 :=
  ∑ v ∈ range (2 ^ hotChunk), eqAtF X v * sl.getD (8 * i + v) 0

/-- The row side's starting claim: `access + Σ_i α_i·π₃(r_i)`. -/
def rowsStart (access : E2) (α rj : List E2) : E2 :=
  access + ∑ i ∈ range hotD, α.getD i 0 * mirror3 (rChunk rj i)

/-- The row side's final value from the slices: `Π_i ẽ_i(r_i) + Σ_i α_i·ẽ_i(r_i)·ẽ_i(1 + r_i)`. -/
def rowsFin (sl α rj : List E2) : E2 :=
  ∏ i ∈ range hotD, chunkAt sl i (rChunk rj i) +
    ∑ i ∈ range hotD, α.getD i 0 * chunkAt sl i (rChunk rj i) * chunkAt sl i ((rChunk rj i).map (1 + ·))

/-- Restore the eighth slice of each one-hot chunk. The full list is checked
both in the row equation and by the pointer slice claim. -/
def expandHot {F : Type} [Field F] (sent : List F) : List F :=
  (List.range hotD).flatMap fun i ↦
    let seven := (sent.drop (7 * i)).take 7
    seven ++ [1 + sumF seven]

/-- **The row side** (refv `hot::verify_rows`): `G(1) D(3)` (`α`), 12 equality rounds at `τ` (`R(4, 3)`: four values
read, `h₀` derived), `E(28)` (seven slices per chunk), `require` the final value; returns the pointer column's slice claim at
`r_u ‖ bits(ptrBlk)` (the slices past 32 are `0`). -/
def hotRowsB (τ rj : List E2) (access : E2) : VerifierProgram Lvm6.SliceClaim :=
  Lvm6.Mb.e2SampleN gHotA hotD >>= fun α ↦
    sumcheckE2 gHotR (rowsStart access α rj) (hotD + 1) (τ.map some) >>= fun lv ↦
      e2Reads 28 >>= fun sent ↦
        let sl := expandHot sent
        VerifierProgram.require (lv.2 = rowsFin sl α rj) >>= fun _ ↦
          pure ⟨lv.1 ++ selPtF ptrBlk 11, fun z ↦ sl.getD z.1 0⟩

/-! ## The doom of the lookup's programs -/

/-- **The final value from true slices is the summand at `r_u`.** -/
theorem rowsFin_of_holds (q : Lvm6.Stack) {ru : List E2} (hru : ru.length = hotM) (sl α rj : List E2)
    (h : Lvm6.SliceClaim.Holds 23 ⟨ru ++ selPtF ptrBlk 11, fun z ↦ sl.getD z.1 0⟩ q) :
    rowsFin sl α rj = rowG q α rj ru := by
  have hc : ∀ i < hotD, ∀ X, chunkAt sl i X = chunkEP q ru i X := fun i hi X ↦
    sum_congr rfl fun v hv ↦ by
      have hb : 8 * i + v < 64 := by have := mem_range.mp hv; simp only [hotD, hotChunk] at hi this ⊢; omega
      exact congrArg _ (ptrSlice_of_holds q hru _ h ⟨8 * i + v, hb⟩).symm
  unfold rowsFin rowG
  rw [prod_congr rfl fun i hi ↦ hc i (mem_range.mp hi) _]
  exact congrArg _ (sum_congr rfl fun i hi ↦ by rw [hc i (mem_range.mp hi), hc i (mem_range.mp hi)])


/-- Reading entry `i` of `List.ofFn y` with default `0` is `y i`. -/
theorem getD_ofFn {n : ℕ} (y : Fin n → E2) (i : Fin n) : (List.ofFn y).getD i 0 = y i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- A sum over `range hotD` of `α_i·f i` with `α = List.ofFn y` is the sum over `Fin 4` of `y i·f i`. -/
theorem sum_ofFn_getD (y : Fin (3 + 1) → E2) (f : ℕ → E2) :
    ∑ i ∈ range hotD, (List.ofFn y).getD i 0 * f i = ∑ i : Fin (3 + 1), y i * f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (List.ofFn y).getD i 0 * f i) hotD]
  exact Fintype.sum_congr _ _ fun i ↦ by rw [getD_ofFn]

/-- **What the link group establishes** for a candidate whose stack is `q`, at the draws `l = (τ, γ_h, γ₂)`: the wiring
rounds' frame at the empty prefix and the read-sum deficit `0`. -/
def LinkOK (q : Lvm6.Stack) (l : List E2) : Prop :=
  RmB q (l.take hotM) [] ∧ readSumDef q (l.take hotM) (l.getD hotM 0) (l.getD (hotM + 1) 0) = 0

section Spec

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **The link group's doom**: from doom of "`LookupRelB` and `A`" to doom of "`LinkOK` and `A`" at the draws (one
polynomial of degree `≤ 13` per failing candidate, `hot_link_poly`: `errG gHotL 13`); lead `0`. -/
noncomputable def hotLinkSpecB (hst : Stable C) (hfin : ∀ h, (C h).Finite) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (st : β → Lvm6.Stack) (A : β → Prop) (he : (L₀ : ℝ≥0∞) * errG gHotL (hotM + 1) + 0 ≤ εmax) (hε : εmax < 1)
    (hT : T ≤ εmax) :
    Spec hotLinkB (Doomed C (fun q ↦ LookupRelB (st q) ∧ A q))
      (fun o h ↦ o.1.length = hotM + 2 ∧ Doomed C (fun q ↦ LinkOK (st q) o.1 ∧ A q) h) εmax 0 T := by
  unfold hotLinkB
  refine (Lvm6.Mb.e2SampleNSpecPoly (n := hotM + 1) (d := hotM + 1) (T := 0) hst hfin hcard (by norm_num) _
    (fun ys q ↦ LinkOK (st q) ys ∧ A q) (fun q hq ↦ ?_) he hε).bind' fun l ↦ ?_
  · by_cases hA : A q
    · obtain ⟨P, hP, hd, hz⟩ := hot_link_poly (st q) fun hL ↦ hq ⟨hL, hA⟩
      refine ⟨P, hP, hd, fun y hy ↦ hz y hy.1.1 ?_⟩
      rw [← getD_ofFn y ⟨hotM, by omega⟩, ← getD_ofFn y ⟨hotM + 1, by omega⟩]
      exact hy.1.2
    · exact ⟨1, one_ne_zero, by simp, fun y hy ↦ absurd hy.2 hA⟩
  · by_cases hl : l.length = hotM + 2
    · refine ((e2ReadsSpec hst (fun q ↦ LinkOK (st q) l ∧ A q) hT 0).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl).bind' fun s ↦ ?_
      refine (Spec.ret (Post := fun o h ↦ o.1.length = hotM + 2 ∧ Doomed C (fun q ↦ LinkOK (st q) o.1 ∧ A q) h)
        (l, s.getD 0 0)).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      intro h hp
      exact ⟨hl, hp.2⟩
    · exact Spec.dead.mono (fun _ hp ↦ hl hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- **The access step**: past `require den ≠ 0`, the returned access is `(fin + wire)·den⁻¹`, and a history
predicate that holds of that value whenever `den ≠ 0` holds of the return. No prover move: the lead is the
follower's. -/
noncomputable def hotAccessSpecB (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) (P : E2 → List Ev → Prop) :
    Spec (hotAccessB l ρ fin wire m ry2)
      (fun h ↦ hotDen l ρ m ry2 ≠ 0 → P ((fin + wire) * (hotDen l ρ m ry2)⁻¹) h)
      (fun a h ↦ hotDen l ρ m ry2 ≠ 0 ∧ a = (fin + wire) * (hotDen l ρ m ry2)⁻¹ ∧ P a h) εmax T T := by
  unfold hotAccessB
  exact (Spec.require (Post := fun _ h ↦ hotDen l ρ m ry2 ≠ 0 ∧ P ((fin + wire) * (hotDen l ρ m ry2)⁻¹) h)
    fun _ hp hc ↦ ⟨hc, hp hc⟩).bind' fun _ ↦
    (Spec.ret (Post := fun a h ↦ hotDen l ρ m ry2 ≠ 0 ∧ a = (fin + wire) * (hotDen l ρ m ry2)⁻¹ ∧ P a h)
      ((fin + wire) * (hotDen l ρ m ry2)⁻¹)).mono (fun _ hp ↦ ⟨hp.1, rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl

/-- The `α` group's polynomial: a candidate whose access or a mirror deficit is wrong has the nonzero affine
polynomial `(access + acc_q) + Σ_i α_i·D_i` in `α` vanishing wherever the row side's start is its cube sum. -/
theorem rows_alpha_poly (q : Lvm6.Stack) (τ rj : List E2) (access : E2)
    (hq : ¬ (access = hotAcc q τ rj ∧ ∀ i < hotD, mirrorDef q τ (rChunk rj i) i = 0)) :
    ∃ P : MvPolynomial (Fin (3 + 1)) E2, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ y : Fin (3 + 1) → E2, rowsStart access (List.ofFn y) rj = eqCubeSumF τ hotM (rowG q (List.ofFn y) rj) [] →
        MvPolynomial.eval y P = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = access + hotAcc q τ rj := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → E2, D = fun i ↦ mirrorDef q τ (rChunk rj i) i := ⟨_, rfl⟩
  have hev : ∀ y : Fin (3 + 1) → E2, MvPolynomial.eval y
      (MvPolynomial.C a + ∑ i : Fin (3 + 1), MvPolynomial.X i * MvPolynomial.C (D i)) =
        a + ∑ i : Fin (3 + 1), y i * D i := fun y ↦ by
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine ⟨MvPolynomial.C a + ∑ i : Fin (3 + 1), MvPolynomial.X i * MvPolynomial.C (D i), fun h0 ↦ hq ?_, ?_,
    fun y hy ↦ ?_⟩
  · have ha0 : a = 0 := by
      have h00 := hev 0
      rw [h0, map_zero] at h00
      simpa using h00.symm
    refine ⟨CharTwo.add_eq_zero.mp (ha ▸ ha0), fun i hi ↦ ?_⟩
    have hi4 : i < 3 + 1 := hi
    have h1 := hev (Pi.single ⟨i, hi4⟩ 1)
    rw [h0, map_zero, ha0, zero_add, Finset.sum_eq_single ⟨i, hi4⟩ (fun k _ hk ↦ by
      rw [Pi.single_eq_of_ne hk, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same,
      one_mul] at h1
    rw [hD] at h1
    exact h1.symm
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  · rw [hev]
    rw [rowsStart, rows_nil, sum_ofFn_getD, sum_ofFn_getD] at hy
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    have hs : ∑ i : Fin (3 + 1), y i * (mirrorDef q τ (rChunk rj i) i + mirror3 (rChunk rj i)) =
        ∑ i : Fin (3 + 1), y i * D i + ∑ i : Fin (3 + 1), y i * mirror3 (rChunk rj i) := by
      rw [← sum_add_distrib]; exact Fintype.sum_congr _ _ fun i ↦ by rw [hD]; ring
    rw [hs] at hy
    rw [ha]
    linear_combination hy + (hotAcc q τ rj + ∑ i : Fin (3 + 1), y i * D i) * h2

/-- **The row side's doom**: from doom of "the access is `acc_q(τ, r_j)`, the four mirror deficits are `0`, and `R`"
to doom of "the pointer slice claim holds and `R`" (`α` at `errG gHotA 1`, the rounds at `errG gHotR 4`, the final
check exact); lead `0`. -/
noncomputable def hotRowsSpecB (hst : Stable C) (hfin : ∀ h, (C h).Finite) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (st : β → Lvm6.Stack) (R : β → Prop) {τ : List E2} (hτ : τ.length = hotM) (rj : List E2) (access : E2)
    (hα : (L₀ : ℝ≥0∞) * errG gHotA 1 + T ≤ εmax) (hr : (L₀ : ℝ≥0∞) * errG gHotR 4 + T ≤ εmax)
    (hε : εmax < 1) (hT : T ≤ εmax) :
    Spec (hotRowsB τ rj access)
      (Doomed C (fun q ↦ (access = hotAcc (st q) τ rj ∧ ∀ i < hotD, mirrorDef (st q) τ (rChunk rj i) i = 0) ∧ R q))
      (fun (p : Lvm6.SliceClaim) h ↦ Doomed C (fun q ↦ p.Holds 23 (st q) ∧ R q) h) εmax 0 T := by
  unfold hotRowsB
  refine (Lvm6.Mb.e2SampleNSpecPoly (n := 3) (d := 1) (T := T) hst hfin hcard (by norm_num) _
    (fun α q ↦ rowsStart access α rj = eqCubeSumF τ hotM (rowG (st q) α rj) [] ∧ R q) (fun q hq ↦ ?_) hα
      hε).bind' fun α ↦ ?_
  · by_cases hR : R q
    · obtain ⟨P, hP, hd, hz⟩ := rows_alpha_poly (st q) τ rj access fun h ↦ hq ⟨h, hR⟩
      exact ⟨P, hP, hd, fun y hy ↦ hz y hy.1⟩
    · exact ⟨1, one_ne_zero, by simp, fun y hy ↦ absurd hy.2 hR⟩
  refine ((eqSumcheckGSpec hst hcard R (Fm := fun q acc ↦ eqCubeSumF τ hotM (rowG (st q) α rj) acc)
    (eqCubeSumF_eqFamily τ hotM 4 hτ _ fun q pre post ↦ polyLEF_rowG (st q) α rj pre post) (count := hotD + 1)
    (by norm_num) (by norm_num) (g := gHotR) (by norm_num) hr τ [] _ (by simp)).mono (fun _ hp ↦ hp.2)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lv ↦ ?_
  exact if hlv : lv.1.length = hotM then
    ((e2ReadsSpec hst (fun q ↦ lv.2 = eqCubeSumF τ hotM (rowG (st q) α rj) ([] ++ lv.1) ∧ R q) hT 27).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun sent ↦
      let sl := expandHot sent
      (Spec.require (Post := fun _ h ↦ Doomed C (fun q ↦
          (⟨lv.1 ++ selPtF ptrBlk 11, fun z ↦ sl.getD z.1 0⟩ : Lvm6.SliceClaim).Holds 23 (st q) ∧ R q) h)
        fun _ hp hc q hq hH ↦ hp.2 q hq ⟨by
          rw [List.nil_append, eqCubeSumF_full _ _ _ hlv hτ, hc, rowsFin_of_holds (st q) hlv sl α rj hH.1],
          hH.2⟩).bind' fun _ ↦
        Spec.ret (Post := fun (p : Lvm6.SliceClaim) h ↦ Doomed C (fun q ↦ p.Holds 23 (st q) ∧ R q) h) _
  else Spec.dead.mono (fun _ hp ↦ hlv (hp.1.trans hτ)) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Spec

end Lvm6.PhBTab
