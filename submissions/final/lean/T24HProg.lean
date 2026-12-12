/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the Hotwire lookup's
  programs, claims and doom at T24 (`Lvm6.PhBTab.T24H`, a substitution twin of PR #78's `Lvm6PhBHotProg` and of the
  entry-side part of `Lvm6VTwBTy`), and the bridges from R11's frozen T24 definitions (`readClaimB24`,
  `seedClaimB24`, `readPub24`, `hotDen24`, `hotAccessB24`, used by R11's fast verifier through `typedProgB24`) to
  the twins.

  Model-assisted (claude-opus-5-5); human-directed. Proofs are PR #78's with the T24 names substituted, except
  `hotRead_cells` (the aligned-down words' bound) and the bridges.
-/
import T24HRel

set_option autoImplicit false

namespace Lvm6.PhBTab.T24H

open Lvm LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Node.Mb Lvm6.NodeB Finset
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
open Lvm6.Ty (TInst6)
open Lvm6.Node.T24 (seedBlocks24)
open Lvm6.V.T24B (relW24 capAV24 hotReads24 seedWG24 idxWG24 sepWG24 hotDenG24 hotReadsVA24 readPubG24)
open Lvm6.V (kGHom kGHom_apply idx_split sum_range_split sum_eqAtF_mul_eqSumF eqAtF_lo_hi)

attribute [local irreducible] seedBlocks24 capTaus6 capRegs6

/-- **The entries' fixed columns at an index point** (`HotLayout::idx_sep_at`): the multilinear extensions of the
addresses `idxOf` and of the separators `sepE` over the `2^12` entries (both `0` past the seeds). -/
def idxSepAt (r : List E2) : E2 × E2 :=
  (∑ j ∈ range (2 ^ hotW), eqAtF r j * Lvm6.Mb.kG (idxOf j), ∑ j ∈ range (2 ^ hotW), eqAtF r j * Lvm6.Mb.kG (sepE j))

/-- **The read claim** (`HotLayout::read_weight_at`, value `S_com`): the weight
`Σ_r Σ_{x < 2^τ_r} eq(τ, u0_r + x)·(eq(X, val_r + x) + γ_h·eq(X, addr_r + x))` over the read tables, i.e. the rows'
values and addresses batched by `γ_h` and weighted by `eq(τ, u)`. -/
def readClaimB (Ti : TInst6) (τ : List E2) (γh v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (hotReads.map fun r ↦ ∑ x ∈ range (2 ^ r.τ),
    eqAtF τ (r.u0 + x) * (eqAtF X ((valK Ti r.t r.k) + x) + γh * eqAtF X ((addrK Ti r.t r.k) + x))).sum, v)

/-- **The seed claim** (`HotLayout::seed_weight_at`, value `m`): the weight `Σ_j eq(r_j, j)·eq(X, entryWord j)` over
the seeded entries, i.e. the entries' stream words read at the index point `r_j`. -/
def seedClaimB (rj : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ j ∈ range (2 ^ hotW), eqAtF rj j * (entryWord j).elim 0 (eqAtF X), v)

/-- The entries' stream words at an index point: `M(r_j) = Σ_j eq(r_j, j)·M(j)` (the seed claim's true value). -/
def seedVal (q : Lvm6.Stack) (rj : List E2) : E2 := ∑ j ∈ range (2 ^ hotW), eqAtF rj j * (entMIS q j).1

/-- The rows' values and addresses batched by `γ_h` and weighted by `eq(τ, u)` (the read claim's true value). -/
def readVal (Ti : TInst6) (q : Lvm6.Stack) (τ : List E2) (γh : E2) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * ((rowVAS Ti q u).1 + γh * (rowVAS Ti q u).2.1)

/-- A read table's value and address cells lie in the B stack. -/
theorem hotRead_cells (Ti : TInst6) {r : HotRead} (hr : r ∈ hotReads) {x : ℕ} (hx : x < 2 ^ r.τ) :
    (valK Ti r.t r.k) + x < 2 ^ 23 ∧ (addrK Ti r.t r.k) + x < 2 ^ 23 := by
  have ht := hotRead_t_lt hr
  have hτ := hotRead_τ_le hr
  have hτk := hotRead_τ_eq hr
  have h1 : valK Ti r.t r.k + 2 ^ r.τ ≤ 2 ^ 23 := by
    have := blk_add_le (τ := r.τ) (by omega) (relW24_lt (y := (capAV24 Ti r.k).2) ht)
    unfold valK; rw [← hτk]; exact this
  have h2 : addrK Ti r.t r.k + 2 ^ r.τ ≤ 2 ^ 23 := by
    have := blk_add_le (τ := r.τ) (by omega) (relW24_lt (y := (capAV24 Ti r.k).1) ht)
    unfold addrK; rw [← hτk]; exact this
  exact ⟨by omega, by omega⟩

/-- A seeded entry's stream word lies in the B stack. -/
theorem entryWord_lt {j w : ℕ} (h : entryWord j = some w) : w < 2 ^ 23 := by
  simp only [entryWord] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h.symm
  have hb : seedBlocks24.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 < 2 ^ 14 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2, Option.getD_some]
    exact seedBlocks24_lt _ (List.getElem_mem _)
  have hx := Nat.mod_lt j (show 0 < 2 ^ mbBlk6 by positivity)
  have ht := hc.1
  generalize seedBlocks24.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 = b at hb
  generalize j / 2 ^ copyLog = t at ht
  have := soB_le t
  simp only [mbBlk6] at hx ⊢
  omega

/-- **The read claim holds iff its value is the rows' batched sum.** -/
theorem holds_readClaimB (Ti : TInst6) (q : Lvm6.Stack) (τ : List E2) (γh v : E2) :
    Lvm6.StackClaim6.Holds 23 (readClaimB Ti τ γh v) q ↔ readVal Ti q τ γh = v := by
  have e : ∀ x, (readClaimB Ti τ γh v).1 (Lvm6.boolPt 23 x) * algebraMap K E2 (q x) =
      (hotReads.map fun (r : HotRead) ↦ ∑ y ∈ range (2 ^ r.τ), eqAtF τ (r.u0 + y) *
        (eqAtF (bitsF x 23 : List E2) ((valK Ti r.t r.k) + y) * algebraMap K E2 (q x) +
          γh * (eqAtF (bitsF x 23 : List E2) ((addrK Ti r.t r.k) + y) * algebraMap K E2 (q x)))).sum := fun x ↦ by
    rw [readClaimB, Lvm6.Ty.boolPt_eq_bitsF, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
    rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ by ring
  unfold Lvm6.StackClaim6.Holds
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (readClaimB Ti τ γh v).1 (Lvm6.boolPt 23 x) * algebraMap K E2 (q x)),
    sum_congr rfl fun x _ ↦ e x, sum_list_map_comm, readVal,
    sum_rowVAS Ti q (eqAtF τ) (fun t ↦ t.1 + γh * t.2.1) (by simp)]
  refine Eq.congr_left (congrArg List.sum (List.map_congr_left fun r hr ↦ ?_))
  rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨h1, h2⟩ := hotRead_cells Ti hr (mem_range.mp hy)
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
theorem readPub_eq (Ti : TInst6) (q : Lvm6.Stack) {τ : List E2} (hτ : τ.length = hotM) :
    readPub τ = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * (rowVAS Ti q u).2.2 := by
  rw [sum_rowVAS Ti q (eqAtF τ) (fun t ↦ t.2.2) rfl, readPub]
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
theorem readClaim_rowSum (Ti : TInst6) (q : Lvm6.Stack) {τ : List E2} (hτ : τ.length = hotM) (γh γ2 v : E2)
    (h : Lvm6.StackClaim6.Holds 23 (readClaimB Ti τ γh v) q) :
    v + γ2 * readPub τ = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * rowGamma Ti q γh γ2 u := by
  rw [← (holds_readClaimB Ti q τ γh v).mp h, readPub_eq Ti q hτ, readVal, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ ↦ by rw [rowGamma]; ring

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

/-- **The deferred step's denominator**: `ρ·Π_{h ≥ 12}(1 + r_h)·(m + γ_h·idx(r_j) + γ₂·sep(r_j))` at the wiring
point `ry2` (22 coordinates, `r_j` its first 12), with the link draws `l = (τ, γ_h, γ₂)`. -/
def hotDen (l : List E2) (ρ m : E2) (ry2 : List E2) : E2 :=
  ρ * selHi ry2 *
    (m + l.getD hotM 0 * (idxSepAt (ry2.take hotW)).1 + l.getD (hotM + 1) 0 * (idxSepAt (ry2.take hotW)).2)

/-- **The access at `r_j`, derived** (refv's deferred step): `require den ≠ 0`, then `(fin + wire)·den⁻¹`. No
transcript items. -/
def hotAccessB (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) : VerifierProgram E2 :=
  VerifierProgram.require (hotDen l ρ m ry2 ≠ 0) >>= fun _ ↦ pure ((fin + wire) * (hotDen l ρ m ry2)⁻¹)

/-- **What the link group establishes** for a candidate whose stack is `q`, at the draws `l = (τ, γ_h, γ₂)`: the wiring
rounds' frame at the empty prefix and the read-sum deficit `0`. -/
def LinkOK (Ti : TInst6) (q : Lvm6.Stack) (l : List E2) : Prop :=
  RmB q (l.take hotM) [] ∧ readSumDef Ti q (l.take hotM) (l.getD hotM 0) (l.getD (hotM + 1) 0) = 0



section Spec

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **The link group's doom**: from doom of "`LookupRelB Ti` and `A`" to doom of "`LinkOK Ti` and `A`" at the draws (one
polynomial of degree `≤ 13` per failing candidate, `hot_link_poly Ti`: `errG gHotL 13`); lead `0`. -/
noncomputable def hotLinkSpecB (Ti : TInst6) (hst : Stable C) (hfin : ∀ h, (C h).Finite) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (st : β → Lvm6.Stack) (A : β → Prop) (he : (L₀ : ℝ≥0∞) * errG gHotL (hotM + 1) + 0 ≤ εmax) (hε : εmax < 1)
    (hT : T ≤ εmax) :
    Spec hotLinkB (Doomed C (fun q ↦ LookupRelB Ti (st q) ∧ A q))
      (fun o h ↦ o.1.length = hotM + 2 ∧ Doomed C (fun q ↦ LinkOK Ti (st q) o.1 ∧ A q) h) εmax 0 T := by
  unfold hotLinkB
  refine (Lvm6.Mb.e2SampleNSpecPoly (n := hotM + 1) (d := hotM + 1) (T := 0) hst hfin hcard (by norm_num) _
    (fun ys q ↦ LinkOK Ti (st q) ys ∧ A q) (fun q hq ↦ ?_) he hε).bind' fun l ↦ ?_
  · by_cases hA : A q
    · obtain ⟨P, hP, hd, hz⟩ := hot_link_poly Ti (st q) fun hL ↦ hq ⟨hL, hA⟩
      refine ⟨P, hP, hd, fun y hy ↦ hz y hy.1.1 ?_⟩
      rw [← getD_ofFn y ⟨hotM, by omega⟩, ← getD_ofFn y ⟨hotM + 1, by omega⟩]
      exact hy.1.2
    · exact ⟨1, one_ne_zero, by simp, fun y hy ↦ absurd hy.2 hA⟩
  · by_cases hl : l.length = hotM + 2
    · refine ((e2ReadsSpec hst (fun q ↦ LinkOK Ti (st q) l ∧ A q) hT 0).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl).bind' fun s ↦ ?_
      refine (Spec.ret (Post := fun o h ↦ o.1.length = hotM + 2 ∧ Doomed C (fun q ↦ LinkOK Ti (st q) o.1 ∧ A q) h)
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


end Spec

/-! ## The entry side, factored per seed block (PR #78 `Lvm6VTwBTy`'s, `seedBlocks24`) -/

/-- The seeded entries of the index space, by copy, block and cell. -/
theorem entryWord_split {t b x : ℕ} (ht : t < 2) (hb : b < 128) (hx : x < 16) :
    entryWord (x + 16 * (b + 128 * t)) =
      if b < seedBlocks24.length then some (soB t + 16 * seedBlocks24.getD b 0 + x) else none := by
  obtain ⟨h1, h2, h3⟩ := idx_split (t := t) hb hx
  simp only [entryWord, h1, h2, h3, ht, true_and, mbBlk6]
  norm_num

/-- The seed blocks fit in a copy's 128 blocks. -/
theorem seedBlocks24_le : seedBlocks24.length ≤ 128 := by rw [seedBlocks24_length]; norm_num

/-- A seeded entry's stream word. -/
theorem entryWord_seed {t b x : ℕ} (ht : t < 2) (hb : b < seedBlocks24.length) (hx : x < 16) :
    entryWord (x + 16 * (b + 128 * t)) = some (soB t + 16 * seedBlocks24.getD b 0 + x) := by
  rw [entryWord_split ht (hb.trans_le seedBlocks24_le) hx, ite_eq_left hb]

/-- **A sum over the index space of a function vanishing off the seeds**, by copy, block and cell. -/
theorem sum_seeds (r : List E2) (G : ℕ → E2) (hG : ∀ j, entryWord j = none → G j = 0) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * G j = ∑ t ∈ range 2, ∑ b ∈ range seedBlocks24.length,
      ∑ x ∈ range 16, E2V.eqAtF (r.take 4) x * E2V.eqAtF (r.drop 4) (b + 128 * t) * G (x + 16 * (b + 128 * t)) := by
  rw [show 2 ^ hotW = 16 * (128 * 2) by norm_num [hotW], sum_range_mulW, sum_range_mulW]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [sum_range_split seedBlocks24_le]
  have hz : ∑ i ∈ range (128 - seedBlocks24.length), ∑ x ∈ range 16,
      E2V.eqAtF r (x + 16 * (seedBlocks24.length + i + 128 * t)) *
        G (x + 16 * (seedBlocks24.length + i + 128 * t)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hb : ¬ seedBlocks24.length + i < seedBlocks24.length := by omega
    have hn : entryWord (x + 16 * (seedBlocks24.length + i + 128 * t)) = none := by
      rw [entryWord_split (mem_range.mp ht) (by have := mem_range.mp hi; omega) (mem_range.mp hx), ite_eq_right hb]
    rw [hG _ hn, mul_zero]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [show 16 = 2 ^ 4 by norm_num, eqAtF_lo_hi 4 r (by simpa using mem_range.mp hx)]

/-- **The seed claim's weight is `seedWG24`.** -/
theorem seedWG_eq (rj : List E2) (v : E2) (X : List E2) : seedWG24 rj X = (seedClaimB rj v).1 X := by
  simp only [seedClaimB]
  rw [sum_seeds rj _ fun j h ↦ by rw [h]; rfl]
  unfold seedWG24
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := mem_range.mp hb
  have hsoB : soB t = 16 * (soB t / 16) := by simp only [soB]; omega
  have key : ∀ x ∈ range 16, E2V.eqAtF (rj.take 4) x * E2V.eqAtF (rj.drop 4) (b + 128 * t) *
      (entryWord (x + 16 * (b + 128 * t))).elim 0 (E2V.eqAtF X) =
      (E2V.eqAtF (rj.drop 4) (b + 128 * t) * E2V.eqAtF (X.drop 4) (soB t / 16 + seedBlocks24.getD b 0)) *
        (E2V.eqAtF (rj.take 4) x * E2V.eqAtF (X.take 4) x) := by
    intro x hx
    have hx := mem_range.mp hx
    rw [entryWord_seed (mem_range.mp ht) hb' hx, Option.elim_some,
      show soB t + 16 * seedBlocks24.getD b 0 + x = x + 2 ^ 4 * (soB t / 16 + seedBlocks24.getD b 0) by omega,
      eqAtF_lo_hi 4 X (by simpa using hx)]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, show (16 : ℕ) = 2 ^ 4 by norm_num, sum_eqAtF_mul_eqSumF]
  ring

/-- The index column at an index point is `idxWG24`. -/
theorem idxAt_eq (r : List E2) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * Lvm6.Mb.kG (Lvm6.PhBTab.T24H.idxOf j) = idxWG24 kGHom r := by
  rw [sum_seeds r _ fun j h ↦ by rw [← kGHom_apply, Lvm6.PhBTab.T24H.idxOf, h]; exact map_zero kGHom]
  unfold idxWG24
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hb' := mem_range.mp hb
  obtain ⟨-, h2, h3⟩ := idx_split (t := t) (hb'.trans_le seedBlocks24_le) (mem_range.mp hx)
  rw [← kGHom_apply, Lvm6.PhBTab.T24H.idxOf, entryWord_seed (mem_range.mp ht) hb' (mem_range.mp hx), Option.isSome_some,
    ite_eq_left rfl, h2, h3, pow_add, map_mul, show 2 ^ mbBlk6 = 16 from rfl]
  ring

/-- The separator column at an index point is `sepWG24`. -/
theorem sepAt_eq (r : List E2) :
    ∑ j ∈ range (2 ^ hotW), E2V.eqAtF r j * Lvm6.Mb.kG (sepE j) = sepWG24 kGHom r := by
  rw [sum_seeds r _ fun j h ↦ by rw [← kGHom_apply, sepE, h]; exact map_zero kGHom]
  unfold sepWG24
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hb' := mem_range.mp hb
  obtain ⟨h1, -, -⟩ := idx_split (t := t) (hb'.trans_le seedBlocks24_le) (mem_range.mp hx)
  rw [← kGHom_apply, sepE, entryWord_seed (mem_range.mp ht) hb' (mem_range.mp hx), Option.isSome_some, ite_eq_left rfl,
    h1]
  ring

/-- **The entries' fixed columns at an index point are `idxWG24`, `sepWG24`.** -/
theorem idxSep_eq (r : List E2) : idxSepAt r = (idxWG24 kGHom r, sepWG24 kGHom r) := by
  unfold idxSepAt
  rw [idxAt_eq, sepAt_eq]

theorem hotDenG_eq (l : List E2) (ρ m : E2) (ry2 : List E2) : hotDenG24 kGHom l ρ m ry2 = hotDen l ρ m ry2 := by
  rw [hotDen, idxSep_eq]
  rfl


/-! ## R11's frozen T24 definitions are the twins' -/

theorem readPub24_eq (τ : List E2) : V.T24B.R11F.readPub24 τ = Lvm6.PhBTab.readPub τ := by
  unfold V.T24B.R11F.readPub24 readPubG24 Lvm6.PhBTab.readPub
  rw [hotReads24_eq]; rfl

theorem readClaimB24_eq (Ti : TInst6) (τ : List E2) (γh v : E2) :
    V.T24B.R11F.readClaimB24 Ti τ γh v = readClaimB Ti τ γh v := by
  unfold V.T24B.R11F.readClaimB24 readClaimB hotReadsVA24
  rw [hotReads24_eq]
  congr 1
  funext X
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  have hu : 2 ^ r.τ * (r.u0 / 2 ^ r.τ) = r.u0 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hotRead_aligned hr))
  have hτk := hotRead_τ_eq hr
  simp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [valK, addrK, ← hτk, hu, Nat.add_comm x]

theorem seedClaimB24_eq (rj : List E2) (v : E2) : V.T24B.R11F.seedClaimB24 rj v = seedClaimB rj v := by
  refine Prod.ext (funext fun X ↦ ?_) rfl
  rw [← V.T24B.R11F.seedWG24_spec rj v X, seedWG_eq rj v X]

theorem hotDen24_eq (l : List E2) (ρ m : E2) (ry2 : List E2) :
    V.T24B.R11F.hotDen24 l ρ m ry2 = hotDen l ρ m ry2 :=
  hotDenG_eq l ρ m ry2

theorem hotAccessB24_eq (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) :
    V.T24B.R11F.hotAccessB24 l ρ fin wire m ry2 = hotAccessB l ρ fin wire m ry2 := by
  unfold V.T24B.R11F.hotAccessB24 hotAccessB; rw [hotDen24_eq]

end Lvm6.PhBTab.T24H
