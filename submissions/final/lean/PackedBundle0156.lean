import PackedBundle0146
import PackedBundle0102
import PackedBundle0132

section ScopeLvmKeccakCallerPhases
-- New for lvm (WP-8): V_S phases 4–7 composed under `Spec.bind'` (BLUEPRINT §3.2, §4.1–4.2), and the
-- table relations they consume tied to `chain_of_CH` and the sponge digests.


/-!
# The `CH` and `KS` phases, composed

* `CHRel`: the `CH` table's constraints (the region, the tied output lanes `0 … 3`, the link
  bitwise, the constant lanes); **`chain_of_CHRel`**: with the two boundary claims (A1) and
  `1 ≤ n ≤ 2^h`, they prove `chainEnd s n = hd`.
* `KSRel`: the `KS` table's constraints (the region, all 25 output lanes tied, the sponge link);
  **`spongeRel_of_KSRel`**: they are `SpongeRel` (`LvmSpongeTable`), whence the digests.
* **`chPhaseSpec`** (V_S phases 4–5: `callerSpec` then `chLinkSpec`), **`ksPhaseSpec`** (6–7:
  `callerSpec` then `ksLinkSpec`), **`kgSpec`** (4–7): from doom of the relations and `R` to doom of
  every claim the phases leave for the openings, and `R`. Each phase's claims are carried by the
  next phase's `R`; the leads chain as the calculus requires (a phase's follower lead is the next
  phase's lead, the groups that straddle two phases bounded by the `hring…` hypotheses).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-! ## The relations -/

/-- **`CH`'s constraints** on its 64-slot block (`Y` lanes at slots `ys … ys + 3`). -/
structure CHRel (h ys : ℕ) (col : ℕ → K) : Prop where
  /-- The middle state is twelve rounds of the input on every row. -/
  region : RegionValid h col
  /-- The output lanes `0 … 3` are the permutation's on every row. -/
  out : OutRel h 4 col (chY h ys col)
  /-- The link on lanes `0 … 7`, bitwise. -/
  bits : LinkBits h ys col
  /-- The constant lanes `8 … 24`. -/
  consts : ConstLanes h col

/-- `KS`'s output lanes as a row-by-lane table. -/
def ksYRow (hk y2 : ℕ) (main ks : ℕ → K) (i l : ℕ) : K := ksY hk y2 main ks l i

/-- **`KS`'s constraints** (V_S's layout: `Y` lanes `0 … 13` in the block, `14 … 24` at `y2`; messages from `M`
below the split `2^hk − 2^xl`, from `X` (`2^xl` rows) from it; lvm2 CR-K, KS14). -/
structure KSRel (hk xl y2 : ℕ) (rows : List ℕ) (main ks : ℕ → K) (M X : ℕ → ℕ → K) : Prop where
  /-- The middle state is twelve rounds of the input on every row. -/
  region : RegionValid hk ks
  /-- All 25 output lanes are the permutation's on every row. -/
  out : OutRel hk 25 ks (ksY hk y2 main ks)
  /-- The sponge link. -/
  link : SpongeLink hk rows ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X)

/-- **`KS`'s constraints are a sponge table** (`SpongeRel`, whence `traceDigest_of_KS`,
`wotsLeaf_of_KS`, `wotsStep_of_KS`, `sigNode_of_KS`, …), `cont i = [i ∈ rows]`. -/
theorem spongeRel_of_KSRel {hk xl y2 : ℕ} {rows : List ℕ} {main ks : ℕ → K} {M X : ℕ → ℕ → K}
    (H : KSRel hk xl y2 rows main ks M X) (h0 : 0 ∉ rows) :
    SpongeRel hk ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X) (fun i ↦ decide (i ∈ rows)) where
  out i hi l hl := H.out l hl i hi
  link i hi l hl := by simpa using H.link i hi l hl
  cont0 := by simpa using h0

/-! ## The phases composed -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The claims a Keccak phase with caller claims leaves (`CallerPost` without the lengths). -/
def CallerClaims (h nt : ℕ) (qk : ℕ → K) (Y : ℕ → ℕ → K)
    (co : List E × List E × (List ColumnClaim × List E × List E) × (E × (List E → E))) : Prop :=
  RingColTrue h qk co.2.2.2 ∧ (∀ c ∈ co.2.2.1.1, colTrue h qk c) ∧ TiedTrue h nt Y co.1 co.2.1

/-- The claims the `CH` link leaves. -/
def ChLinkClaims (h : ℕ) (col : ℕ → K) (lo : ChLinkOut) : Prop :=
  RingColTrue h col lo.ringIn ∧ RingColTrue h col lo.ringY ∧ ConstClaims h col lo.shift.1

/-- **V_S phases 4–5**: the `CH` Keccak phase with caller claims, then the `CH` link. -/
noncomputable def chPhaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (P ys : ℕ)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (col : β → ℕ → K) (R : β → Prop)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hr0 : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((P + 4 + 9 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) :
    Spec (callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
        VerifierProgram.ret (co, lo))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q) ∧ R q))
      (fun out hist ↦ (out.1.1.length = P + 4 ∧ out.1.2.1.length = 25 ∧
        out.2.shift.1.length = P + 4) ∧
        Doomed C (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q))
          out.1 ∧ ChLinkClaims (P + 4) (col q) out.2 ∧ R q) hist)
      εmax (((P + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard P 4 (by norm_num) col (fun q ↦ chY (P + 4) ys (col q))
      (fun q ↦ LinkBits (P + 4) ys (col q) ∧ ConstLanes (P + 4) (col q) ∧ R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, ho, hb, hc, hR⟩ ↦ ⟨⟨hv, ho, hb, hc⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco : co.1.length = P + 4 ∧ co.2.1.length = 25 then
    ((chLinkSpec hst hcard (P + 4) ys hys hys' col
        (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) co ∧ R q) h2 hr0 hrT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hb, hc, ⟨hring, hcol, htied⟩, hR⟩ ↦
        ⟨hring, hcol, htied, hb, hc, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co, lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1, hco.2, hd.1⟩,
        Doomed.mono hd.2 fun _ ⟨hcl, ⟨hin, hy, hcc⟩, hR⟩ ↦ ⟨hin, hy, hcc, hcl, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1, hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The claims the `KS` link leaves. -/
def KsLinkClaims (hk xl : ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K)
    (lo : List E × (List E × E) × List E) : Prop :=
  KsClaims hk xl ks Y M X (lo.1.drop hk) lo.2.1.1 lo.2.2

/-- **V_S phases 6–7**: the `KS` Keccak phase with all 25 lanes tied, then the sponge link. -/
noncomputable def ksPhaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (Pk xl y2 : ℕ)
    (hxl : xl ≤ Pk + 4) (rows : List ℕ) (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ (Pk + 4)) (main ks : β → ℕ → K) (M X : β → ℕ → ℕ → K)
    (R : β → Prop) (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hT : T ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) :
    Spec (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
        VerifierProgram.ret (co, lo))
      (Doomed C (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q))
      (fun out hist ↦ (out.1.1.length = Pk + 4 ∧ out.1.2.1.length = 25 ∧
        out.2.2.1.1.length = Pk + 4) ∧ Doomed C (fun q ↦
        CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.1 ∧
        KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q) out.2 ∧
          R q) hist)
      εmax (((Pk + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard Pk 25 le_rfl ks (fun q ↦ ksY (Pk + 4) y2 (main q) (ks q))
      (fun q ↦ SpongeLink (Pk + 4) rows (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q))
        (ksMsg (ksSplitN (Pk + 4) xl) (M q) (X q)) ∧ R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, ho, hl, hR⟩ ↦ ⟨⟨hv, ho, hl⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco : co.1.length = Pk + 4 ∧ co.2.1.length = 25 then
    ((ksLinkSpec hst hcard (Pk + 4) xl hxl rows hnd hrows ks
        (fun q ↦ ksYRow (Pk + 4) y2 (main q) (ks q)) M X
        (fun q ↦ CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) co ∧ R q)
        h2 hT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun _ ⟨hl, ⟨hring, hcol, htied⟩, hR⟩ ↦
        ⟨hring, hcol, htied, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co, lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1, hco.2, hd.1⟩, Doomed.mono hd.2 fun _ ⟨hcl, hk, hR⟩ ↦ ⟨hk, hcl, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1, hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **V_S phases 4–7**: `CH` (Keccak with caller claims, link), then `KS` (Keccak with all lanes
tied, sponge link), from doom of both tables' relations and `R` to doom of every claim they leave
and `R`. -/
noncomputable def kgSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (P ys Pk xl y2 : ℕ)
    (hys : ys % 4 = 0) (hys' : ys / 4 < 16) (hxl : xl ≤ Pk + 4) (rows : List ℕ)
    (hnd : rows.Nodup) (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ (Pk + 4))
    (col main ks : β → ℕ → K) (M X : β → ℕ → ℕ → K) (R : β → Prop)
    (h46 : (L₀ : ℝ≥0∞) * errE 46 ≤ εmax) (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hr0 : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + 0 ≤ εmax)
    (hrK : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax)
    (hrL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((P + 4 + 9 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax)
    (hrKL : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) ≤ εmax) (hT : T ≤ εmax) :
    Spec ((callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
          VerifierProgram.ret (co, lo)) >>= fun ch ↦
        (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
          VerifierProgram.ret (co, lo)) >>= fun kso ↦ VerifierProgram.ret (ch, kso))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q) ∧
        KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q))
      (fun out hist ↦ ((out.1.1.1.length = P + 4 ∧ out.1.1.2.1.length = 25 ∧
          out.1.2.shift.1.length = P + 4) ∧ (out.2.1.1.length = Pk + 4 ∧
          out.2.1.2.1.length = 25 ∧ out.2.2.2.1.1.length = Pk + 4)) ∧ Doomed C (fun q ↦
        (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) out.1.1 ∧
          ChLinkClaims (P + 4) (col q) out.1.2) ∧
        (CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.2.1 ∧
          KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q)
            out.2.2) ∧ R q) hist)
      εmax (((P + 4 : ℕ) : ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  (chPhaseSpec hst hcard P ys hys hys' col
      (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q) ∧ R q) h46 h2 hr0 hrK
      hrL).bind' fun ch ↦
  if hch : ch.1.1.length = P + 4 ∧ ch.1.2.1.length = 25 ∧ ch.2.shift.1.length = P + 4 then
    ((ksPhaseSpec hst hcard Pk xl y2 hxl rows hnd hrows main ks M X
        (fun q ↦ (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) ch.1 ∧
          ChLinkClaims (P + 4) (col q) ch.2) ∧ R q) h46 h2 hT hrKL).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hk, hc, hR⟩ ↦ ⟨hc.1, hc.2, hk, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kso ↦
    (Spec.ret (ch, kso)).mono
      (fun _ hd ↦ ⟨⟨hch, hd.1⟩, Doomed.mono hd.2 fun _ ⟨hc, hk, hR⟩ ↦ ⟨hk.1, hk.2, hc, hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hch hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG

end ScopeLvmKeccakCallerPhases

section ScopeLvmWireSpec
-- New for lvm2 (WP T-W): the tape's wiring phase (BLUEPRINT2 §1.2 T3–T4) as doom specifications on
-- leanVM's DSL. The pieces are v1's: plain sumcheck rounds (`sumcheckSpec`, `LvmKeccakRounds`), the
-- lane sumcheck before a ring switch (`G2`/`sliceExt_y`, `LvmChainTableLinkMath`) made generic in the
-- block (`slotSpec`), and ring switching with a carried predicate (`ringColSpec`); the kernels are
-- T-K's (`LvmWireKernel`).





-- ===== merged from `LvmTapeRel` (GOLF module merge: `LvmTapeRel.lean` is now a stub importing `LvmWireSpec`) =====
section
-- New for lvm2 (WP T-W): the tape relation (BLUEPRINT2 §1.1) and the chain it proves. The chain
-- induction is v1's `chain_of_CH` (`LvmChainTable`, K2-LC's induction over K2-LS `BlockPerm`s through
-- `chainStep_pad43`) with the committed input replaced by the virtual one.

/-!
# The tape relation

The chain region of the tape has `2^w` rows (`w = 20`); row `x` is chain step `x + 1`. Only the
digest lanes `D x l` (`l < 4`) are committed; the input of a row is **virtual** (`chainIn`), an affine
function of the committed digests, the public start `s` and the public mask `[i < n]`:

| row | `in(i)` |
|---|---|
| `i = 0` | `Pad43(s)` |
| `1 ≤ i < n` | `Pad43(D[i − 1])` |
| `n ≤ i` | `0` |

* `ChainTapeRel`: what the tape's Keccak phases (T1, T2 and the wiring T3–T4) prove about `D`:
  (a) lanes `0 … 3` of `Keccak-f(in(x))` are `D x` on every row `x < 2^w`; (c) `D[n − 1] = hd`.
* **`chain_of_tape`**: `1 ≤ n ≤ 2^w` and `ChainTapeRel` give `chainEnd s n = hd`. Dead rows
  (`x ≥ n`) are forced to `Keccak-f(0)` and carry no statement.

**The sponge region (stage S3, optional, BLUEPRINT2 §11).** Rows `2^w + j`, `j < 2^hs`, are v1's `KS`
rows with a virtual input: lane `l` of row `j` is `cont_j·Y_l[j − 1] + [l < 17]·Msg_l[j]`, the
virtual column `ksVirt` read as `inState`; the rest of the tape (rows up to `2^(w+1)`) is void (zero
input). `Msg = msgOf hr M XM`: `C_rec`'s `M` below `2^hr`, `C_main`'s `XM` above (R-BP2's B2: `XM`'s
lower half is never read, so its value carries no statement).

* `TapeRel`: `ChainTapeRel` and (b): all 25 lanes of `Keccak-f(in(2^w + j))` are `Y j`.
* **`spongeRel_of_tape`**: with `cont 0 = false`, the sponge region is v1's `SpongeRel` on `ksVirt`
  (K2-LS's `spongeRel_of_KSRel` with the link now definitional), whence `traceDigest_of_KS`,
  `wotsLeaf_of_KS`, `wotsStep_of_KS`, `sigNode_of_KS` unchanged; `msgOf_eq_ksMsg` is v1's message
  map.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge

/-! ## The virtual input -/

/-- Bit `j` of row `x` of a lane table `F x l` (bit `j % 64` of lane `j / 64`). -/
def rowBits (F : ℕ → ℕ → K) (x j : ℕ) : Bool := (F x (j / 64)).toBitVec.getLsbD (j % 64)

/-- **The virtual input of a chain row** from the start `s`, the length `n` and the digest lanes `D`. -/
def chainIn (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) (i : ℕ) : RecursionFast.Keccak.State :=
  if i = 0 then pad43St (digestBits s)
  else if i < n then pad43St (rowBits D (i - 1))
  else zeroSt

/-- **The chain part of `TapeRel`** (BLUEPRINT2 §1.1 (a) and (c), stage S2). -/
structure ChainTapeRel (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (hd : RecursionFast.Digest)
    (D : ℕ → ℕ → K) : Prop where
  /-- (a) The digest lanes are the permutation's output on every row of the chain region. -/
  out : ∀ x < 2 ^ w, ∀ l < 4, D x l = laneWord (keccakF1600 (chainIn s n D x)) l
  /-- (c) The last live row is the claimed chain end. -/
  last : ∀ l < 4, D (n - 1) l = K.ofLane (RecursionFast.Keccak.blockLane hd.toArray l)

/-! ## The chain -/

/-- The digest bits of a row whose lanes `0 … 3` are those of `Keccak-f(a)`. -/
theorem rowBits_eq {D : ℕ → ℕ → K} {x : ℕ} {a : RecursionFast.Keccak.State}
    (hout : ∀ l < 4, D x l = laneWord (keccakF1600 a) l) {j : ℕ} (hj : j < 256) :
    rowBits D x j = digestBits (stDigest (RecursionFast.Keccak.keccakF a)) j := by
  rw [rowBits, hout _ (by (clear * - hj; omega)), digestBits, dite_eq_left hj,
    stDigest_bit _ (by (clear * - hj; omega)) (Nat.mod_lt _ (by decide)), keccakF1600_eq',
    show 8 * (j / 8) + j % 8 = j from Nat.div_add_mod j 8, stBit, dite_eq_left (by (clear * - hj; omega)), laneWord,
    K.ofLane, lane_eq _ (by (clear * - hj; omega))]
  rfl

/-! ## The sponge region (S3) -/

/-- The virtual `KS` input column: word `j + 2^hs·l` is `cont_j·Y_l[j − 1] + [l < 17]·Msg_l[j]`. -/
def ksVirt (hs : ℕ) (Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool) (k : ℕ) : K :=
  (if cont (k % 2 ^ hs) then Y (k % 2 ^ hs - 1) (k / 2 ^ hs) else 0) +
    (if k / 2 ^ hs < 17 then Msg (k % 2 ^ hs) (k / 2 ^ hs) else 0)

/-- The message lanes: `M` (from `C_rec`) below `2^hr`, `XM` (from `C_main`) above. -/
def msgOf (hr : ℕ) (M XM : ℕ → ℕ → K) (j l : ℕ) : K := if j < 2 ^ hr then M j l else XM j l

/-- **The virtual input of a tape row**: the chain region below `2^w`, the sponge region
`2^w + j` (`j < 2^hs`), zero above. -/
def tapeIn (w hs : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool)
    (i : ℕ) : RecursionFast.Keccak.State :=
  if i < 2 ^ w then chainIn s n D i
  else if i - 2 ^ w < 2 ^ hs then inState hs (ksVirt hs Y Msg cont) 0 (i - 2 ^ w)
  else zeroSt

/-- **The tape relation** (BLUEPRINT2 §1.1, stage S3): (a), (c) on the chain region and (b). -/
structure TapeRel (w hs : ℕ) (s : RecursionFast.Digest) (n : ℕ) (hd : RecursionFast.Digest)
    (D Y Msg : ℕ → ℕ → K) (cont : ℕ → Bool) : Prop where
  /-- (a) and (c). -/
  chain : ChainTapeRel w s n hd D
  /-- (b) All 25 lanes of a sponge row's permutation output are `Y`. -/
  sponge : ∀ j < 2 ^ hs, ∀ l < 25,
    Y j l = laneWord (keccakF1600 (tapeIn w hs s n D Y Msg cont (2 ^ w + j))) l

/-- **`spongeRel_of_tape`**: the tape's sponge region is a sponge table (`SpongeRel`) on the
virtual input column, with the message lanes `Msg` and `cont` (`cont 0 = false`). -/
theorem spongeRel_of_tape {w hs : ℕ} {s hd : RecursionFast.Digest} {n : ℕ} {D Y Msg : ℕ → ℕ → K}
    {cont : ℕ → Bool} (H : TapeRel w hs s n hd D Y Msg cont) (h0 : cont 0 = false) :
    SpongeRel hs (ksVirt hs Y Msg cont) Y Msg cont where
  out i hi l hl := by
    rw [H.sponge i hi l hl, tapeIn, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - w i; omega))), if_pos (by (clear * - hi; omega)), Nat.add_sub_cancel_left]
  link i hi l hl := by
    rw [ksVirt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos hs), Nat.div_eq_of_lt hi, zero_add]
  cont0 := h0

/-- v1's message map (`ksMsg`, `X` indexed from `2^r`) is `msgOf` with `XM` indexed by the row. -/
theorem msgOf_eq_ksMsg (hr : ℕ) (M XM : ℕ → ℕ → K) :
    msgOf hr M XM = ksMsg (2 ^ hr) M (fun i l ↦ XM (i + 2 ^ hr) l) := by
  funext j l
  unfold msgOf ksMsg
  split_ifs with h
  · rfl
  · show XM j l = XM (j - 2 ^ hr + 2 ^ hr) l
    rw [Nat.sub_add_cancel (by (clear * - hr j h; omega))]

end Lvm.KG
end
-- ===== end of `LvmTapeRel` =====

/-!
# The wiring phase (stage S2: the chain)

The tape's GKR (T-G) ends at the **input claim** on the virtual inputs (`InClaimTrue`):

  `C_in = Σ_{i<2^w} ι(i)·⟨ω, in(i)⟩`,  `ι = Lvm.WK.iota ρ μ`,  `⟨ω, a⟩ = Σ_{j<1600} ω_j·a_j`

(`ρ`, `μ`, `ω`, `C_in` the claim's `point`, `mu`, `weights`, `value`). With `chainIn`
(`LvmTapeRel`) it is an identity in the committed digests `D` (**`wire_identity_ch`**):

  `C_in = const + Σ_{x<2^w} K_ch(x)·G_D(x)`,
  `const = ι(0)·⟨ω, Pad43(s)⟩ + ⟨ω, c43⟩·Σ_{i=1}^{m} ι(i)`,
  `K_ch(x) = ι(x + 1)·[x + 1 ≤ m]` (T-K's `msK ρ μ 0 m`), `G_D(x) = Σ_{p<256} ω_{8+p}·bit_p(D[x])`,

`m = n − 1`. `wireChProg` (V_S's wire phase at S2) is, read for read and sample for sample:

```
sc ← w plain rounds of degree 2 on C_in + const;  g ← 1 scalar (g_D);
require sc.final = K̃_ch(σ)·g_D;                       -- `msEval ρ μ σ 0 m`
slotProg D: 2 plain rounds of degree 2 on g_D;  64 slices at (σ, τ, sel(dsel));
            require final = Σ_z W̃_z(τ)·slice_z;  ringSwitch (6 samples)
```

* `slotProg`/**`slotSpec`** (T4, generic): a claim `v = Σ_{o<2^b} Σ_{z<64} W(o, z)·S_z(pt, o)` on the
  64 bit slices `S_z(pt, o)` of slot `o` of a block of `2^b` slots of `2^k` words (`slotSum`) is
  reduced by `b` rounds to 64 slice claims at `(pt, τ, sel(blk))`, then ring-switched to one claim
  on the column (`RingColTrue`). D is the block `dsel` of 4 slots of `2^w` words: lane `l` of row
  `x` is word `x + 2^w·(l + 4·dsel)` of `C_main` (`dOf`).
* **`wireChSpec`**: from doom of `InClaimTrue ∧ R` to doom of the ring claim on `C_main` and `R`.
  Groups: each wiring and slot round `L₀·2/|E|`; the ring switch `6·L₀/|E|` plus the follower's
  lead. Lead `0` (the phase starts with a read).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal

/-! ## The input claim -/

/-- `⟨ω, a⟩`: the position weights `ω` paired with the 1600 bits of a state. -/
def omegaDot (ω : List E) (a : RecursionFast.Keccak.State) : E :=
  ∑ j ∈ range 1600, ω.getD j 0 * bitE (sbit a j)

/-- **The GKR's input claim** on the virtual inputs `inp i` of the rows `i < 2^lg`. -/
def InClaimTrue (lg : ℕ) (inp : ℕ → RecursionFast.Keccak.State) (claim : KeccakClaim) : Prop :=
  claim.value = ∑ i ∈ range (2 ^ lg), iota claim.point claim.mu i * omegaDot claim.weights (inp i)

/-- **T-G's GKR end is the input claim** (`tapeGkrSpec`'s post, one segment, `P + 1` pack
coordinates): T-G's `claimTrue_tapeStates`, unfolded. The glue uses `.mpr` (`claimTrue_of_inClaim`): doom of
`ClaimTrue` gives doom of `InClaimTrue`. -/
theorem inClaim_iff_tape {P : ℕ} (I : ℕ → RecursionFast.Keccak.State) (c : KeccakClaim) :
    ClaimTrue (tapeStates P I 24) P c ↔ InClaimTrue (P + 5) I c := by
  rw [claimTrue_tapeStates]
  rfl

/-- The direction the doom glue needs: a true input claim is a true GKR claim. -/
theorem claimTrue_of_inClaim {P : ℕ} (I : ℕ → RecursionFast.Keccak.State) (c : KeccakClaim)
    (h : InClaimTrue (P + 5) I c) : ClaimTrue (tapeStates P I 24) P c :=
  (inClaim_iff_tape I c).mpr h

/-- **T-G's post is the wiring phase's pre** (doom of the GKR claim gives doom of the input claim). -/
theorem doomed_inClaim_of_tape {β : Type} {C : List Ev → Set β} {P : ℕ}
    (Iq : β → ℕ → RecursionFast.Keccak.State) (c : KeccakClaim) (R : β → Prop) {hist : List Ev}
    (hd : Doomed C (fun q ↦ ClaimTrue (tapeStates P (Iq q) 24) P c ∧ R q) hist) :
    Doomed C (fun q ↦ InClaimTrue (P + 5) (Iq q) c ∧ R q) hist :=
  Doomed.mono hd fun q ⟨h, hR⟩ ↦ ⟨claimTrue_of_inClaim (Iq q) c h, hR⟩

/-! ## The wiring identity -/

/-- `⟨ω, Pad43(y)⟩` for the 256 digest bits `y`. -/
def padDot (ω : List E) (y : ℕ → Bool) : E := ∑ j ∈ range 1600, ω.getD j 0 * bitE (pad43Bit y j)

/-- `⟨ω, c43⟩`: the constant bits of `Pad43` (`0x43`, `0x01` at bit 264, `0x80` at bit 1087). -/
def c43Dot (ω : List E) : E := padDot ω (fun _ ↦ false)

/-- The digest part of a row: `G_D(x) = Σ_{p<256} ω_{8+p}·bit_p(D[x])`. -/
def gDT (ω : List E) (D : ℕ → ℕ → K) (x : ℕ) : E :=
  ∑ p ∈ range 256, ω.getD (8 + p) 0 * bitE (rowBits D x p)

/-- **The wiring target** `C_in + const` (characteristic two), with T-K's threshold evaluator:
`Σ_{i=1}^{m} ι(i) = thrEval ρ μ m − ι(0)`. -/
def wireTarget (s : RecursionFast.Digest) (n : ℕ) (claim : KeccakClaim) : E :=
  claim.value + iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)

theorem omegaDot_pad43 (ω : List E) (y : ℕ → Bool) : omegaDot ω (pad43St y) = padDot ω y := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [← stBit_eq_sbit _ hj', pad43St, stBit_ofBits _ hj']

theorem omegaDot_zero (ω : List E) : omegaDot ω zeroSt = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [← stBit_eq_sbit _ (Finset.mem_range.1 hj), stBit_zeroSt, bitE_false, mul_zero]

/-- `Pad43`'s pairing splits into the constant bits and the digest bits. -/
theorem padDot_split (ω : List E) (y : ℕ → Bool) :
    padDot ω y = c43Dot ω + ∑ p ∈ range 256, ω.getD (8 + p) 0 * bitE (y p) := by
  have hj : ∀ j, bitE (pad43Bit y j) = bitE (pad43Bit (fun _ ↦ false) j) +
      if 8 ≤ j ∧ j < 264 then bitE (y (j - 8)) else 0 := by
    intro j
    unfold pad43Bit
    split_ifs <;> first | omega | simp
  rw [c43Dot, padDot, padDot, Finset.sum_congr rfl fun j _ ↦ by rw [hj j, mul_add],
    Finset.sum_add_distrib]
  refine congrArg (HAdd.hAdd _) ?_
  rw [show 1600 = 8 + (256 + 1336) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range 8, ω.getD j 0 * (if 8 ≤ j ∧ j < 264 then bitE (y (j - 8)) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [if_neg (by have := Finset.mem_range.1 hj; (clear * - this; omega)), mul_zero]
  have h3 : ∑ j ∈ range 1336, ω.getD (8 + (256 + j)) 0 *
      (if 8 ≤ 8 + (256 + j) ∧ 8 + (256 + j) < 264 then bitE (y (8 + (256 + j) - 8)) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - j; omega))), mul_zero]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [if_pos (by have := Finset.mem_range.1 hp; (clear * - this; omega)), Nat.add_sub_cancel_left]

/-- **The wiring identity (chain)**: the input claim's sum over the chain rows is the constant plus
the kernel-weighted digest parts. -/
theorem wire_identity_ch (ρ μ ω : List E) (s : RecursionFast.Digest) {n : ℕ} (D : ℕ → ℕ → K)
    {w : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w) :
    ∑ i ∈ range (2 ^ w), iota ρ μ i * omegaDot ω (chainIn s n D i) =
      iota ρ μ 0 * padDot ω (digestBits s) + c43Dot ω * ∑ i ∈ range (n - 1), iota ρ μ (i + 1) +
        ∑ x ∈ range (2 ^ w), msK ρ μ 0 (n - 1) x * gDT ω D x := by
  have hp := Nat.two_pow_pos w
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by (clear * - hp; omega)⟩
  -- each row `x + 1`: its input is `Pad43(D[x])` below `n`, zero above
  have hrow : ∀ x, iota ρ μ (x + 1) * omegaDot ω (chainIn s n D (x + 1)) =
      msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x) := by
    intro x
    rw [chainIn, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))), msK, Nat.zero_add]
    split_ifs with h1 h2 h2
    · rw [omegaDot_pad43, padDot_split, Nat.add_sub_cancel, gDT]
    · (clear * - hn h1 h2; omega)
    · (clear * - hn h1 h2; omega)
    · rw [omegaDot_zero, mul_zero, zero_mul]
  have hlast : msK ρ μ 0 (n - 1) M * (c43Dot ω + gDT ω D M) = 0 := by
    rw [msK, if_neg (by (clear * - hn hN hM; omega)), zero_mul]
  have hK : ∑ x ∈ range (2 ^ w), msK ρ μ 0 (n - 1) x = ∑ i ∈ range (n - 1), iota ρ μ (i + 1) := by
    rw [show 2 ^ w = (n - 1) + (2 ^ w - (n - 1)) by (clear * - hn hN hM; omega), Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := range (2 ^ w - (n - 1))) fun x _ ↦ by rw [msK, if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n x; omega)))],
      add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [msK, if_pos (by have := Finset.mem_range.1 hi; (clear * - this; omega)), Nat.zero_add]
  rw [hM] at hK
  rw [hM, Finset.sum_range_succ', Finset.sum_congr rfl fun x _ ↦ hrow x]
  rw [show (∑ x ∈ range M, msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x)) =
      ∑ x ∈ range (M + 1), msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x) by
    rw [Finset.sum_range_succ, hlast, add_zero]]
  rw [← hK, chainIn, if_pos rfl, omegaDot_pad43, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [mul_comm (c43Dot ω)]
  ring

/-! ## The wiring sumcheck -/

/-- The extension of a table over `2^k` rows at `pt`. -/
def extE (k : ℕ) (pt : List E) (f : ℕ → E) : E := ∑ x ∈ range (2 ^ k), eqAt pt x * f x

/-- The wiring sumcheck's family (chain): `Σ_x K̃_ch(x)·G̃_D(x)` over the rows not bound. -/
noncomputable def wireChF (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : ℕ → ℕ → K) (acc : List E) : E :=
  cubeSum (fun pt ↦ extE w pt (msK ρ μ 0 m) * extE w pt (gDT ω D)) w acc

theorem wireChF_plain {β : Type} (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : β → ℕ → ℕ → K) :
    PlainFamily (fun q acc ↦ wireChF w ρ μ ω m (D q) acc) 2 w :=
  cube_plainFamily _ w fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post

theorem wireChF_nil (w : ℕ) (ρ μ ω : List E) (m : ℕ) (D : ℕ → ℕ → K) :
    wireChF w ρ μ ω m D [] = ∑ x ∈ range (2 ^ w), msK ρ μ 0 m x * gDT ω D x := by
  rw [wireChF, cubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [extE, extE, sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

/-- The family's end: `K̃_ch(σ)` is T-K's `msEval`. -/
theorem wireChF_end {w : ℕ} (ρ μ ω : List E) {m : ℕ} (D : ℕ → ℕ → K) {σ : List E}
    (hσ : σ.length = w) (h4 : 4 ≤ w) (hρ : w - 4 ≤ ρ.length) (hm : m < 2 ^ w) :
    wireChF w ρ μ ω m D σ = msEval ρ μ σ 0 m * extE w σ (gDT ω D) := by
  subst hσ
  rw [wireChF, cubeSum_full _ rfl, extE, sum_msK_zero ρ μ σ m h4 hρ hm]

/-! ## Slot reductions (T4) -/

/-- Slice `z` of slot `o` of block `blk` (`2^b` slots of `2^k` words) at the rows' point `pt`. -/
def slotSlice (k b blk : ℕ) (col : ℕ → K) (pt : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ k), eqAt pt x * bitE ((col (x + 2 ^ k * (o + 2 ^ b * blk))).toBitVec.getLsbD z)

/-- The slot weights `W(o, z)` paired with the block's slices. -/
def slotSum (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) : E :=
  ∑ o ∈ range (2 ^ b), ∑ z ∈ range 64, W o z * slotSlice k b blk col pt o z

/-- `W̃_z(τ) = Σ_o eq(τ, o)·W(o, z)`, the slot weights at the slot point. -/
def slotWE (b : ℕ) (W : ℕ → ℕ → E) (τ : List E) (z : ℕ) : E :=
  ∑ o ∈ range (2 ^ b), eqAt τ o * W o z

/-- What a slot reduction returns. -/
structure SlotOut where
  /-- The slot point `τ` and the last claim. -/
  sl : List E × E
  /-- The 64 slices at `(pt, τ, sel(blk))`. -/
  sv : List E
  /-- Their ring switch. -/
  ring : E × (List E → E)

/-- **A slot reduction** (T4): `b` plain rounds, 64 slices, the check, the ring switch. -/
def slotProg (b sb blk : ℕ) (W : ℕ → ℕ → E) (pt : List E) (v : E) : VerifierProgram SlotOut :=
  sumcheck v 3 (List.replicate b none) >>= fun sl ↦
  VerifierProgram.readScalars 64 >>= fun sv ↦
  VerifierProgram.require (sl.2 = ∑ z ∈ range 64, slotWE b W sl.1 z * sv.getD z 0) >>= fun _ ↦
  ringSwitch (pt ++ sl.1 ++ selectorPoint blk sb) sv >>= fun ring ↦
  VerifierProgram.ret ⟨sl, sv, ring⟩

/-- The slot rounds' family: `Σ_z W̃_z(τ)·S̃_z(pt, τ)` over the slot bits not bound. -/
noncomputable def slotF (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E)
    (acc : List E) : E :=
  cubeSum (fun τ ↦ ∑ z ∈ range 64, slotWE b W τ z *
    ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z) b acc

theorem slotF_plain {β : Type} (k b blk : ℕ) (W : ℕ → ℕ → E) (col : β → ℕ → K) (pt : List E) :
    PlainFamily (fun q acc ↦ slotF k b blk W (col q) pt acc) 2 b :=
  cube_plainFamily _ b fun _ pre post ↦ PolyLE.sum _ fun _ _ ↦ polyLE_mle_mul _ _ _ _ pre post

theorem slotF_nil (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) :
    slotF k b blk W col pt [] = slotSum k b blk W col pt := by
  rw [slotF, cubeSum_nil, slotSum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [slotWE, sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

theorem slotF_end (k b blk : ℕ) (W : ℕ → ℕ → E) (col : ℕ → K) (pt : List E) {τ : List E}
    (hτ : τ.length = b) :
    slotF k b blk W col pt τ = ∑ z ∈ range 64, slotWE b W τ z *
      ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z := by
  rw [slotF, cubeSum_full _ hτ]

/-- **The slices of a block**: the column's bit slices at `(pt, τ, sel(blk))` are the block's
slices at `pt` weighted by `eq(τ, ·)`. -/
theorem sliceExt_slot {k b sb blk h : ℕ} (hk : k + b + sb = h + 6) (hblk : blk < 2 ^ sb)
    (col : ℕ → K) {pt τ : List E} (hpt : pt.length = k) (hτ : τ.length = b) (z : ℕ) :
    sliceExt h col (pt ++ τ ++ selectorPoint blk sb) z =
      ∑ o ∈ range (2 ^ b), eqAt τ o * slotSlice k b blk col pt o z := by
  unfold sliceExt
  have hsel : selectorPoint blk sb = bitsE blk sb := by
    rw [selectorPoint_eq_boolPoint]
    clear hblk hk
    induction sb generalizing blk with
    | zero => rfl
    | succ n ih =>
      rw [boolPoint_succ, bitsE, ih, Nat.testBit_zero]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one blk with h0 | h1 <;> simp [*]
  have hsl : (τ ++ selectorPoint blk sb).length = b + sb := by
    simp [hτ, selectorPoint]
  have e1 := col_split (s := τ ++ selectorPoint blk sb) hpt
    (fun n ↦ bitE ((col n).toBitVec.getLsbD z))
  rw [hsl, ← List.append_assoc, show k + (b + sb) = h + 6 by (clear * - hk; omega)] at e1
  rw [e1]
  have e2 := col_split (h := b) (a := τ) (s := selectorPoint blk sb) hτ
    (fun o ↦ ∑ x ∈ range (2 ^ k), eqAt pt x * bitE ((col (x + 2 ^ k * o)).toBitVec.getLsbD z))
  rw [show (selectorPoint blk sb).length = sb by simp [selectorPoint]] at e2
  rw [e2, hsel, sum_eqAt_bitsE hblk]
  rfl

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A slot reduction** as a specification: from doom of `v = slotSum ∧ R` to doom of the ring
claim on the column and `R`. Each round `L₀·2/|E|`; the ring switch `6·L₀/|E|` plus `T`. -/
noncomputable def slotSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    {k b sb blk h : ℕ} (hk : k + b + sb = h + 6) (hblk : blk < 2 ^ sb) (W : ℕ → ℕ → E)
    (col : β → ℕ → K) (R : β → Prop) {pt : List E} (hpt : pt.length = k) (v : E)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (slotProg b sb blk W pt v) (Doomed C (fun q ↦ v = slotSum k b blk W (col q) pt ∧ R q))
      (fun out hist ↦ out.sl.1.length = b ∧
        Doomed C (fun q ↦ RingColTrue h (col q) out.ring ∧ R q) hist) εmax 0 T :=
  ((sumcheckSpec (T := 0) hst hcard R (slotF_plain k b blk W col pt) (count := 3) (by norm_num)
      (by norm_num) zero_le h2 b [] v (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨hv.trans (slotF_nil k b blk W (col q) pt), hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hm : sl.1.length = b then
    ((doomReadN (T := (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T) hst
        (fun q ↦ sl.2 = slotF k b blk W (col q) pt ([] ++ sl.1) ∧ R q) hrT 63).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sv ↦
    if hy : sv.length = 64 then
      (Spec.require (Pre := fun hist ↦ sv.length = 63 + 1 ∧
          Doomed C (fun q ↦ sl.2 = slotF k b blk W (col q) pt ([] ++ sl.1) ∧ R q) hist)
        (Post := fun _ hist ↦ Doomed C (fun q ↦
          slicesTrue h (col q) (pt ++ sl.1 ++ selectorPoint blk sb) sv ∧ R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq : slicesTrue h (col q)
            (pt ++ sl.1 ++ selectorPoint blk sb) sv ∧ R q) ↦ ⟨by
          have hsl := hq.1
          rw [List.nil_append, slotF_end _ _ _ _ _ _ hm, hcond]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [hsl.2.2 z (Finset.mem_range.1 hz)]
          exact congrArg (HMul.hMul _) (sliceExt_slot hk hblk (col q) hpt hm z), hq.2⟩)).bind' fun _ ↦
      (ringColSpec (T := T) hst hcard h col R (pt ++ sl.1 ++ selectorPoint blk sb) sv
          ⟨by simp [hpt, hm, selectorPoint]; omega, hy⟩).bind' fun ring ↦
        (Spec.ret (⟨sl, sv, ring⟩ : SlotOut)).mono (fun _ hd ↦ ⟨hm, hd⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The chain wiring phase -/

/-- `D`'s lanes in `C_main`: lane `l` of row `x` at word `x + 2^w·(l + 4·dsel)`. -/
def dOf (w dsel : ℕ) (col : ℕ → K) (x l : ℕ) : K := col (x + 2 ^ w * (l + 4 * dsel))

/-- `D`'s slot weights: `W(l, z) = ω_{8 + 64l + z}`. -/
def dW (ω : List E) (l z : ℕ) : E := ω.getD (8 + 64 * l + z) 0

/-- **`G̃_D` is `D`'s slot sum.** -/
theorem gD_slot (w dsel : ℕ) (ω : List E) (col : ℕ → K) (pt : List E) :
    extE w pt (gDT ω (dOf w dsel col)) = slotSum w 2 dsel (dW ω) col pt := by
  simp only [extE, gDT, slotSum, slotSlice, Finset.mul_sum]
  rw [Finset.sum_comm, show 256 = 4 * 64 from rfl, sum_range_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  have hz' := Finset.mem_range.1 hz
  simp only [rowBits, dOf, dW, show (64 * l + z) / 64 = l by (clear * - hz'; omega),
    show (64 * l + z) % 64 = z by (clear * - hz'; omega), show 8 + (64 * l + z) = 8 + 64 * l + z by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  ring

/-- **The wiring sumcheck's claim is the input claim**: `C_in + const = Σ_x K_ch(x)·G_D(x)` gives
`InClaimTrue` on the virtual chain inputs. -/
theorem inClaim_of_target {w : ℕ} (s : RecursionFast.Digest) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w)
    (claim : KeccakClaim) (hρ : claim.point.length + 4 = w) (D : ℕ → ℕ → K)
    (hv : wireTarget s n claim = wireChF w claim.point claim.mu claim.weights (n - 1) D []) :
    InClaimTrue w (chainIn s n D) claim := by
  rw [wireChF_nil] at hv
  have hS := sum_range_iota_succ claim.point claim.mu (n - 1) (by rw [hρ]; (clear * - hn hN; omega))
  rw [CharTwo.sub_eq_add] at hS
  rw [InClaimTrue, wire_identity_ch _ _ _ s D hn hN, hS]
  rw [wireTarget] at hv
  linear_combination hv - (iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)) *
      CharTwo.two_eq_zero (R := E)

/-- What the chain wiring phase returns. -/
structure WireChOut where
  /-- The wiring point `σ` and the final claim. -/
  sc : List E × E
  /-- `[g_D]`. -/
  g : List E
  /-- `D`'s slot reduction. -/
  d : SlotOut

/-- **The chain wiring phase** (S2: T3 with `T = K_ch·G_D`, T4's `D` row). -/
def wireChProg (w sb dsel : ℕ) (s : RecursionFast.Digest) (n : ℕ) (claim : KeccakClaim) :
    VerifierProgram WireChOut :=
  sumcheck (wireTarget s n claim) 3 (List.replicate w none) >>= fun sc ↦
  VerifierProgram.readScalars 1 >>= fun g ↦
  VerifierProgram.require (sc.2 = msEval claim.point claim.mu sc.1 0 (n - 1) * g.getD 0 0) >>=
    fun _ ↦
  slotProg 2 sb dsel (dW claim.weights) sc.1 (g.getD 0 0) >>= fun d ↦
  VerifierProgram.ret ⟨sc, g, d⟩

/-- **The chain wiring phase** as a specification: from doom of the GKR's input claim on the
virtual chain inputs and `R` to doom of the ring claim on `D`'s block of `C_main` and `R`. -/
noncomputable def wireChSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    {w sb dsel h : ℕ} (hw : w + 2 + sb = h + 6) (hsel : dsel < 2 ^ sb)
    (s : RecursionFast.Digest) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 2 ^ w)
    (claim : KeccakClaim) (hρ : claim.point.length + 4 = w)
    (colM : β → ℕ → K) (R : β → Prop)
    (h2 : (L₀ : ℝ≥0∞) * errE 2 + 0 ≤ εmax)
    (hrT : (∑ _i ∈ range 6, (L₀ : ℝ≥0∞) * errE 1) + T ≤ εmax) :
    Spec (wireChProg w sb dsel s n claim)
      (Doomed C (fun q ↦ InClaimTrue w (chainIn s n (dOf w dsel (colM q))) claim ∧ R q))
      (fun out hist ↦ out.sc.1.length = w ∧ out.d.sl.1.length = 2 ∧
        Doomed C (fun q ↦ RingColTrue h (colM q) out.d.ring ∧ R q) hist) εmax 0 T :=
  have h4 : 4 ≤ w := by omega
  have hρ' : w - 4 ≤ claim.point.length := by omega
  ((sumcheckSpec (T := 0) hst hcard R (wireChF_plain w claim.point claim.mu claim.weights (n - 1)
      (fun q ↦ dOf w dsel (colM q))) (count := 3) (by norm_num) (by norm_num) zero_le h2 w []
      (wireTarget s n claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨inClaim_of_target s hn hN claim hρ (dOf w dsel (colM q)) hv, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sc ↦
  if hs : sc.1.length = w then
    ((doomReadN (T := 0) hst (fun q ↦ sc.2 = wireChF w claim.point claim.mu claim.weights (n - 1)
        (dOf w dsel (colM q)) ([] ++ sc.1) ∧ R q) zero_le 0).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun g ↦
    (Spec.require (Pre := fun hist ↦ g.length = 0 + 1 ∧ Doomed C (fun q ↦ sc.2 =
        wireChF w claim.point claim.mu claim.weights (n - 1) (dOf w dsel (colM q)) ([] ++ sc.1) ∧
          R q) hist)
      (Post := fun _ hist ↦ Doomed C (fun q ↦
        g.getD 0 0 = slotSum w 2 dsel (dW claim.weights) (colM q) sc.1 ∧ R q) hist)
      (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq : g.getD 0 0 =
          slotSum w 2 dsel (dW claim.weights) (colM q) sc.1 ∧ R q) ↦ ⟨by
        have hg := hq.1
        rw [List.nil_append, wireChF_end _ _ _ _ hs h4 hρ' (by omega), hcond, hg, gD_slot], hq.2⟩)).bind'
      fun _ ↦
    (slotSpec (T := T) hst hcard (k := w) (b := 2) hw hsel (dW claim.weights) colM R hs (g.getD 0 0)
        h2 hrT).bind' fun d ↦
    (Spec.ret (⟨sc, g, d⟩ : WireChOut)).mono (fun _ hd ↦ ⟨hs, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm.KG

end ScopeLvmWireSpec
