-- Milestone B3-3: Concrete `VInner4 -> RecursionFast.Rel` Soundness Interface Scaffold for B3-4
-- (ZERO `sorry`, ZERO `axiom`, standard axioms only).
--
-- Packages:
--   1. Exact architectural blueprint & module-by-module reuse inventory for Milestone B3-4
--      (`VInner4 -> RecursionFast.Rel`) and Milestone B3-5 (`Step-16 1-SP M21-[8,5]-Mask160 -> Solution.lean`);
--   2. Proved 2-circuit `Φ_both(s, ·) = (1 + s) · Φ_Pure4 + s · Φ_Leaf4` fast-vs-spec equivalences
--      (`inner4PhiBoth_eq_spec`, `inner4PhiBothG_eq_spec`) matching `qacc6_both` (`hdrLenPure4 = 840 B`);
--   3. Mode-dispatched `Inner4ModeWitness` (`b = 0` Leaf4, `b = 1` Step-2 Leaf4+Leaf4, `b = 2` Steps-3..15
--      Pure4+Leaf4) with proved `Inner4ModeWitness.toRel` into `RecursionFast.Rel acc`;
--   4. Modular `Inner4B34Obligations` structure + proved `toBound` / `toKS_96` / `toKS_120` / `toKS`
--      bridge theorems turning B3-4's 3-mode phase soundness into concrete `RecursionFast.KS`!
import Lvm6Inner4Cert

/-!
# Milestone B3-4 & B3-5 Soundness Blueprint & Reuse Inventory

## 1. Exact Reuse Inventory for Milestone B3-4 (`VInner4 -> RecursionFast.Rel`)

### A. Reused Verbatim (ZERO rewrite needed)
- **Arithmetic & Q-gadget core (`Lvm6Q*`, `Lvm6Ty*`, `Lvm6Gsp*`)**:
  `Lvm6QLink`, `Lvm6QSig`, `Lvm6QTree`, `Lvm6QAcc`, `Lvm6QWire`, `Lvm6QZero`, `Lvm6QSp`, `Lvm6QSpMulti`,
  `TInst6`, `TGoodE`, `TGood6`, `memTi`, `regSumW`, `nonReadd_of_tgoodE`, `readdOk_of_chk6`, `mbRead_seeded6`.
- **Two-circuit typed phase & stack relocation (`Lvm6PhB*`, `Lvm6NodeB*`)**:
  `Phi_two` / `typedProgB` 2-child accumulation, `regClaimB`, `ComRegOk`, `viewB_eq_vB_add_wViewB`.
- **Fast 2-level `SharedWithKs` `Phi_Q` evaluators (`Lvm6VPhi*`, `Lvm6VPhiInner4`)**:
  `phiFastLeaf4_eq`, `phiFastLeaf4G_eq`, `phiFastPure4_eq`, `phiFastPure4G_eq`, `fast2LOkLeaf4`, `fast2LOkPure4`.
- **Deployed circuits, static guards, and 4-ary `lv = 6` WHIR soundness (already complete in B3-1..B3-3)**:
  - `Lvm6Inner4Q`: `progLeaf4`, `progPure4`, `hdrCopyLeaf4_spec`, `hdrCopyPure4_spec`,
    `qsigLeaf4_sound`, `qsigPure4_sound` (`K9`-safe!), `pure4_lanes_aligned`, `mkIsB2` / `inv3K_sel`.
  - `Lvm6Inner4Link`: `planLeaf4_t8`, `planPure4_t7`, `plans4_verified` (`walkPlanOnly4`/`walkOpensOnly4`, `K9`-safe).
  - `Lvm6Inner4Asm`: `guardLeaf4`, `guardPure4`, `guardInner4All = true`, `guardInner4All_ok`,
    `StaticOkLeaf4`, `StaticOkPure4` (reusing `Lvm6NodeBits*`, `Lvm6NodeCells*`, `Lvm6NodeGuardB*`,
    `Lvm6NodeKS*`, `Lvm6NodeLayF*`, `Lvm6GspGrd`, `Lvm6GspAsm`).
  - `Lvm6WhirInner4Ary` + `Lvm6Inner4Cert`: `FullBad4`, `ladLeaf4_t8_ok_{96,120}`, `ladPure4_t7_ok_{96,120}`,
    `VInner4Fast_queries_le`, `VInner4Fast_guardGate_accept`, `mkGuardedInner4Bound`,
    `ks_inner4_guarded_96`, `ks_inner4_guarded_120`, `ks_inner4_guarded`.

### B. Newly Instantiated for 4-ary `lv = 6` `Static-449` in B3-4 (6 focused modules)
1. **`Lvm6Inner4Phases`**: Instantiate the 3-mode transcript verifier decision `FInner4 : ByteArray → List NV4 → Bool`
   (`b = 0`: `treeG6 18 + ring + open4` using `phiFastLeaf4G`; `b ∈ {1, 2}`: `spG6MultiD8 12 + ksLinkG6_2 + ty6_2 + ring + open4`
   using `inner4PhiBothG`), and prove `FInner4` refines the ideal 3-mode verifier program.
2. **`Lvm6Inner4Link4Sound`**: Instantiate `Lvm6NodeChild`-style stream reassembly for 4-ary `lv = 6`
   (`linkProgram4`, word-aligned `128 B` 4-ary nodes, `cap4` 4-chunk queries) -> child proof replay under `¬ FullBad4 L`.
3. **`Lvm6Inner4SpD8Sound`**: Prove `spG6MultiD8 12` (`S = 3, D = 8`, explicit `Y` with ZERO aliasing) +
   `ksLinkG6_2` (2-half `κs = 12`, `split = 1568`, `isB2`-switched `B_0 ∈ {1564, 1083}`) soundness ->
   `SGoodInner4 q` (`4,096` Keccak rows matching both child trace digests + both child static WOTS signatures).
4. **`Lvm6Inner4Ty2Sound`**: Instantiate `Lvm6PhBClaims` `Phi_two` + 44-var `qacc6_both` soundness for `ty6_2`,
   proving `Copy 0` selects `tiLeaf4` (`b = 1`) vs `tiPure4` (`b = 2`) via `isB2` and `Copy 1 = tiLeaf4`.
5. **`Lvm6Inner4Whir4Ext`**: Instantiate 4-ary `lv = 6` `OpeningIface` from `ladLeaf4_t8_ok` / `ladPure4_t7_ok`
   and `openSpecLS` to define the interactive potential `μI : Log → ℝ≥0` with step drift `εI ≤ (epsIBNum4 + 1)·2^-139`.
6. **`Lvm6Inner4Node`**: Assemble (1)–(5) + `qsigLeaf4_sound` / `qsigPure4_sound` + `StaticOkLeaf4` / `StaticOkPure4`
   into `Inner4B34Obligations`, invoking `Inner4B34Obligations.toKS` below for concrete
   `RecursionFast.KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 FInner4) vk) E errorCap Lvm.T.qVlvm`.

## 2. Exact Scope for Milestone B3-5 (`Step-16 1-SP M21-[8,5]-Mask160 -> Solution.lean`)
- Exact measured 2-child Step-16 stack footprint (`step16_static449_2child_com_audit`):
  `com0 (Leaf4) = 461,312 u32 (3,604 pages, 4 W planes)` + `com1 (Pure4_2child) = 363,392 u32 (2,839 pages, 5 W planes)` +
  fixed `403,456 u32` = `1,228,160 u32` (`9,595` active `B = 64` pages, `9 <= 32` `W` planes).
- Fits ZERO-compression inside certified `1SP-M21-[8,5]-Mask160 [25, 24] q = [18, 14]`
  (`L0 = 640 B` `5p` tag `645 B`, `L1 = 496 B` `4p` `L1Recover` tag `501 B`, `1,310,720 u32` cap,
  `+82,560 u32` = `+645` spare pages, `285.2M` Merkle perms = `11.4 s` `NoPoW @ 30.5M`, `0/100k` Floor-safe,
  projected `~44,749 B` @ `2^96` / `~47,717 B` @ `2^120`, with optional `-576 B` narrowing to `Mask152` `608 B` once
  the Step-16 `B = 64` page relocation table `comMovesInner4_{0,1}` is frozen).
- Wire the Step-16 `1-SP` circuit (`S = 1, D = 24, κs = 12, Y = 0`) + `Driver2LFast` + `MCHG` opening into
  `cert_1SP_M21_85_2524_Mask160_{96,120}` and swap `Solution.lean` (`RecursionFast.Challenge.certified`) & `RFBadge`.
-/

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Rel

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal ENNReal

/-! ## 1. Combined 2-circuit `Φ_both` evaluator & fast-vs-spec equivalence -/

/-- Fast 2-circuit `Φ_both(s, r) = (1 + s) · Φ_Pure4(r) + s · Φ_Leaf4(r)` matching `qacc6_both` (`44` vars):
at `s = 0` evaluates `Pure4` (`b ∈ {1, 2}`), at `s = 1` evaluates `Leaf4` (`b = 0`). -/
def inner4PhiBoth (s : Lvm.FE2) (r : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiFastPure4 r + s * phiFastLeaf4 r

/-- Specification-level `Φ_both` using the unoptimized `PT.eval` reference tables (`phiPPure4`, `phiPLeaf4`). -/
def inner4PhiBothSpec (s : Lvm.FE2) (r : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiPPure4.eval r + s * phiPLeaf4.eval r

theorem inner4PhiBoth_eq_spec (s : Lvm.FE2) (r : List Lvm.FE2) :
    inner4PhiBoth s r = inner4PhiBothSpec s r := by
  unfold inner4PhiBoth inner4PhiBothSpec
  rw [phiFastPure4_eq, phiFastLeaf4_eq]

theorem inner4PhiBoth_zero (r : List Lvm.FE2) :
    inner4PhiBoth 0 r = phiPPure4.eval r := by
  rw [inner4PhiBoth_eq_spec]
  simp [inner4PhiBothSpec]

theorem inner4PhiBoth_one (r : List Lvm.FE2) :
    inner4PhiBoth 1 r = phiPLeaf4.eval r := by
  rw [inner4PhiBoth_eq_spec]
  unfold inner4PhiBothSpec
  have h2 : (1 : Lvm.FE2) + 1 = 0 := by decide
  rw [h2, zero_mul, zero_add, one_mul]

/-- Fast `γ`-batched 2-circuit evaluator `Φ_both,γ(s, r_xy)` (`41`-var point, using `SharedWithKs`). -/
def inner4PhiBothG (s γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiFastPure4G γ rxy + s * phiFastLeaf4G γ rxy

theorem inner4PhiBothG_eq_spec (s γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    inner4PhiBothG s γ rxy =
      inner4PhiBothSpec s ([0, 0] ++ rxy) + γ * inner4PhiBothSpec s ([1, 0] ++ rxy) +
        (γ * γ) * (inner4PhiBothSpec s ([0, 1] ++ rxy) + inner4PhiBothSpec s ([1, 1] ++ rxy)) := by
  unfold inner4PhiBothG inner4PhiBothSpec
  rw [phiFastPure4G_eq, phiFastLeaf4G_eq, phiFastPure4_eq, phiFastLeaf4_eq]
  ring

/-! ## 2. Mode-dispatched witness soundness target (`b ∈ {0, 1, 2}` -> `RecursionFast.Rel acc`) -/

/-- Exact 3-mode target witness relation discharged by B3-4 for `VInner4`:
* `b = 0` (`Leaf4`, `824 B` header): `w = .leaf xs`, `xs.length = 2^17 ≤ leafCap`, `c = leafStmt (dataRoot xs) (2^17)`,
  with `dataRoot xs` matching header `h` (`digestAt hdr 24`).
* `b = 1` (Step-2 2-child `Pure4`: `Copy 0 = Leaf4`, `Copy 1 = Leaf4`, `840 B` header) and
* `b = 2` (Steps-3..15 2-child `Pure4`: `Copy 0 = Pure4`, `Copy 1 = Leaf4`, `840 B` header):
  `w = .node c₁ c₂ p₁ p₂` where `c₁ = digestAt hdr 56`, `c₂ = digestAt hdr 24`, `c = nodeStmt c₁ c₂`,
  and both child signed proofs `p₁`, `p₂` are accepted by `acc`. -/
def Inner4ModeWitness (acc : Digest → Signed → Bool) (c : Digest) (hdr : ByteArray) : ℕ → Wit → Prop
  | 0, .leaf xs =>
      xs.length = 2 ^ 17 ∧
      xs.length ≤ leafCap ∧
      dataRoot xs = Lvm.digestAt hdr 24 ∧
      c = leafStmt (dataRoot xs) xs.length
  | 1, .node c₁ c₂ p₁ p₂ =>
      c₁ = Lvm.digestAt hdr 56 ∧
      c₂ = Lvm.digestAt hdr 24 ∧
      c = nodeStmt c₁ c₂ ∧
      acc c₁ p₁ = true ∧ acc c₂ p₂ = true
  | 2, .node c₁ c₂ p₁ p₂ =>
      c₁ = Lvm.digestAt hdr 56 ∧
      c₂ = Lvm.digestAt hdr 24 ∧
      c = nodeStmt c₁ c₂ ∧
      acc c₁ p₁ = true ∧ acc c₂ p₂ = true
  | _, _ => False

theorem Inner4ModeWitness.toRel {acc : Digest → Signed → Bool} {c : Digest} {hdr : ByteArray}
    {b : ℕ} {w : Wit} (h : Inner4ModeWitness acc c hdr b w) :
    RecursionFast.Rel acc c w := by
  cases w with
  | leaf xs =>
    match b with
    | 0 => exact ⟨h.2.1, h.2.2.2⟩
    | 1 => exact False.elim h
    | 2 => exact False.elim h
    | n + 3 => exact False.elim h
  | node c₁ c₂ p₁ p₂ =>
    match b with
    | 0 => exact False.elim h
    | 1 => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | 2 => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | n + 3 => exact False.elim h

/-! ## 3. Modular B3-4 soundness obligations -> concrete `RecursionFast.KS` bridge -/

/-- Exact modular Milestone B3-4 proof obligations for `VInner4Fast (guardGate4 F) vk` targeting
`RecursionFast.Rel acc`. Separating the 3 modes (`leafCase`, `step2Case`, `recCase`) lets B3-4 prove
each circuit branch independently after `guardInner4All_ok` has already discharged `StaticOkLeaf4 ∧ StaticOkPure4`,
`hdrOkWith4 = true`, and `b ∈ {0, 1, 2}` automatically. -/
structure Inner4B34Obligations (acc : Digest → Signed → Bool)
    (F : ByteArray → List NV4 → Bool) (E : Digest → Proof → Log → Option Wit)
    (vk : Digest) (εI : ℝ≥0) where
  /-- Interactive soundness potential over 4-ary `lv = 6` oracle logs. -/
  μI : Log → ℝ≥0
  /-- Initial potential is zero on the empty log. -/
  empty : μI [] = 0
  /-- Per-query expected potential drift bounded by `εI` on collision-free logs (`¬ FullBad4 L`). -/
  step : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256
  /-- Mode `b = 0` (`Leaf4`): `treeG6 18` + `qsigLeaf4_sound` + `linkProgram4` + `ccGoLeaf4` extraction. -/
  leafCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true →
    Lvm.u64At π 8 = 0 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 43)) 0 w
  /-- Mode `b = 1` (Step-2 2-child `Pure4`: `Leaf4 + Leaf4`): `spG6MultiD8 12` + `ksLinkG6_2` (`isB2 = 0`) +
  `ty6_2` (`Copy 0 = Leaf4`, `Copy 1 = Leaf4`) + `qsigPure4_sound` + `ccGoPure4` extraction. -/
  step2Case : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 1 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 1 w
  /-- Mode `b = 2` (Steps-3..15 2-child `Pure4`: `Pure4 + Leaf4`): `spG6MultiD8 12` + `ksLinkG6_2` (`isB2 = 1`) +
  `ty6_2` (`Copy 0 = Pure4`, `Copy 1 = Leaf4`) + `qsigPure4_sound` + `ccGoPure4` extraction. -/
  recCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 2 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 2 w

namespace Inner4B34Obligations

/-- Compile `Inner4B34Obligations` into an `Inner4InteractiveBound (RecursionFast.Rel acc)`. -/
def toBound {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (O : Inner4B34Obligations acc F E vk εI) :
    Inner4InteractiveBound (RecursionFast.Rel acc) (guardGate4 F) E vk εI :=
  mkGuardedInner4Bound O.μI O.empty O.step fun L c π hlen hnb hμ hSL hSP hhdr hmode hacc => by
    rcases hmode with hb0 | hb1 | hb2
    · have hml : modeHdrLen4 π = hdrLen4 43 := by simp [modeHdrLen4, hb0]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.leafCase L c π hlen hnb hμ hSL hhdr hb0 hacc
      exact ⟨w, hE, hW.toRel⟩
    · have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb1]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.step2Case L c π hlen hnb hμ hSL hSP hhdr hb1 hacc
      exact ⟨w, hE, hW.toRel⟩
    · have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb2]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.recCase L c π hlen hnb hμ hSL hSP hhdr hb2 hacc
      exact ⟨w, hE, hW.toRel⟩

/-- Direct B3-4 -> `RecursionFast.KS` bridge at `logCap <= 2^96` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem toKS_96 {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 96)
    (hε : εI ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_guarded_96 hcap hε O.toBound

/-- Direct B3-4 -> `RecursionFast.KS` bridge at `logCap <= 2^120` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem toKS_120 {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 120)
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_guarded_120 hcap hε O.toBound

/-- Direct B3-4 -> `RecursionFast.KS` bridge at active contract `logCap` (`2^96` or `2^120`, `qVlvm = 16,384`). -/
theorem toKS {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm :=
  ks_inner4_guarded hε O.toBound

end Inner4B34Obligations

/-- Top-level Milestone B3-3 -> B3-4 scaffold verification theorem (zero `sorry`, standard axioms only). -/
theorem b3_4_scaffold_verified :
    (∀ s r, inner4PhiBoth s r = inner4PhiBothSpec s r) ∧
    (∀ r, inner4PhiBoth 0 r = phiPPure4.eval r) ∧
    (∀ r, inner4PhiBoth 1 r = phiPLeaf4.eval r) ∧
    (∀ s γ rxy, inner4PhiBothG s γ rxy =
      inner4PhiBothSpec s ([0, 0] ++ rxy) + γ * inner4PhiBothSpec s ([1, 0] ++ rxy) +
        (γ * γ) * (inner4PhiBothSpec s ([0, 1] ++ rxy) + inner4PhiBothSpec s ([1, 1] ++ rxy))) ∧
    (∀ (acc : Digest → Signed → Bool) F E vk εI,
      εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 →
      Inner4B34Obligations acc F E vk εI →
      KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm) :=
  ⟨inner4PhiBoth_eq_spec, inner4PhiBoth_zero, inner4PhiBoth_one, inner4PhiBothG_eq_spec,
   fun _ _ _ _ _ hε O => O.toKS hε⟩

end Lvm6.Inner4Ary.Rel
