import LvmGrandProductSecurity
import LvmKeccakCallerRing
import LvmFrontBusSpec
import LvmFrontMech
import PackedBundle0132
import PackedBundle0102

section BroadPackedBundle0146
section ScopeLvmAccSpec
-- new for lvm (AC-S, BLUEPRINT §12 A23): phase 3b, the accumulator fold, on the wire. Reuses WP-8's
-- zero test `Lvm.KG.zeroSpec` (`LvmKeccakCallerRing`, leanVM's `zt_escape`), WP-2's `readNSuccSpec`,
-- `Spec.sampleE`/`readE`/`require`, the Schwartz-Zippel bound `sz_escape` (`LvmKeccakRounds`) and
-- WP-14's `Spec.orStable` (`LvmCertSFrame`).

/-!
# Phase 3b: folding the incoming accumulator with the proof's own fixed claims

BLUEPRINT §12.4: after the table sumcheck, the verifier samples `κ ∈ E^dk`, reads the `D + 1`
coefficients `h₀ … h_D` of a line polynomial, samples `t`, reads one scalar that must be zero, and
checks `h(0) = acc_in.y`, `h(1) = y_own(κ)` and `AccOk (line(t), h(t))`, where
`line(t) = a + t·(a + b)` (characteristic two) runs from `a = acc_in.pt` to `b = r ++ κ`.

Generic in the evaluator `Φ` (the fixed multilinear polynomial) and in `y_own`, `b`:

* `line`, `hEval` (Horner), `hPoly`; **`lineDeg_mle`**: the restriction of any multilinear
  extension to a line is a polynomial of degree at most the number of variables;
* `accProg`: the phase on the wire;
* `AccHyp`: what the instance must give (`Φ ∘ line` of degree `≤ D`, the endpoints, and
  `y_own(κ) − Φ(b(κ)) = Σ_w eq(κ, w)·δ_w` for the claims' errors `δ`); `AccGood`: the pass check
  holds, `Φ(a) = y_in` (`AccOk acc_in`) and every `δ_w` is zero;
* **`accBadSpec`**: outside `AccGood` the phase never returns in doom; escape `1/|E|` per `κ_j`
  (the `dk` samples are one group, charged `dk/|E|` as the lead), `D/|E|` at `t` (§12.6's table);
* **`accSpecG`**: from `¬AccGood ∨ M` to `M` for any predicate `M` the phase keeps
  (`Spec.orStable`); the instance takes `M` = the committed claims' doom;
* **`accProg_complete`** (non-vacuity): under `AccGood` the honest coefficients pass for every `t`.
-/

namespace Lvm.Acc

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr CompPoly CMlPolynomialEval Polynomial Finset
open scoped ENNReal

/-! ## Outside `AccGood`: the phase never returns in doom -/

section Bad

variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}

/-- The one candidate of a history-free doom. -/
abbrev unitC : List Ev → Set Unit := fun _ ↦ Set.univ

theorem stable_unitC : Stable unitC := fun _ _ _ ↦ rfl

theorem ncard_unitC (h : List Ev) : (unitC h).ncard ≤ 1 := by simp [unitC]

theorem doomed_unitC {A : Unit → Prop} {h : List Ev} : Doomed unitC A h ↔ ¬ A () := by
  constructor
  · intro hd ha; exact hd () (Set.mem_univ _) ha
  · intro hn q _ hq; exact hn hq

end Bad

section Spec

variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}

end Spec

end Lvm.Acc

end ScopeLvmAccSpec

section ScopeLvmKeccakCaller
-- New for lvm (WP-8): the Keccak GKR with caller claims (BLUEPRINT §4.1–4.2, §11 A6), on WP-2's port
-- of leanVM's `gkrSpec` (`LvmKeccakGkr`).

/-!
# The Keccak phase with the caller's output claims

V_S's phases 4 (`CH`) and 6 (`KS`) run, on a 64-slot block `qk` of `2^h` steps:

```
r ← h challenges;  v ← 25 scalars (all output lanes, bound before any lane challenge, A6);
res ← verifyKeccak h r v;  ring ← ringSwitch res.slicePoint res.slices
```

leanVM's `OutputClaim` is one value per lane at one instance point (`keccak_gkr/src/lib.rs:124-133`);
leanVM's `gkrSpec` starts from doom of "the lane claims against the committed middle state hold
at `inst`, and the middle state agrees with twelve rounds of the input at `inst`" (`midAgree`),
and leaves the region's validity at every step to the phase that draws `inst`. Here that phase
is the `r` samples themselves: they are a **zero test** of 64 tables over the steps (`callDelta`):
the 25 middle-state mismatches `midDelta`, and for each tied lane `l < nt` the mismatch between the
caller's column `Y l` and lane `l` of the permutation's output. So:

* Pre: doom of `RegionValid ∧ OutRel ∧ R` (the middle state is twelve rounds of the input at every
  step, and `Y l x = keccakF(in_x)[l]` for every tied lane and step);
* Post: doom of `RingColTrue (the switched slices) ∧ colTrue (the committed-output word) ∧
  TiedTrue (Ỹ_l(r) = v_l for the tied lanes) ∧ R`.

Groups: the `h` samples at `L₀/|E|` each (lead), the GKR's (largest `L₀·46/|E|`), ring
switching's six at `L₀/|E|`. Instances: `CH` ties lanes `0 … 3` to slots `52 … 55` (`chY`), `KS`
ties all 25 (`nt = 25`; V_S's `ksOutputClaims0` layout is the caller's choice of `Y`).
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-! ## The relation and the claims -/

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

/-- The caller's tied lanes `l < nt` are the permutation's output lanes at every step. -/
def OutRel : Prop := ∀ l < nt, ∀ x < 2 ^ h, Y l x = laneWord (keccakF1600 (inState h col 0 x)) l

theorem lane_ofLane' (w : UInt64) : K.lane (K.ofLane w) = w := rfl

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}

end Lvm.KG

end ScopeLvmKeccakCaller

section ScopeLvmSpongeTableLink
-- New for lvm (WP-8): the KS sponge link as a doom specification (BLUEPRINT §4.2): V_S's `M3.v0` KS link
-- (`ksLink0`, `contShift`) on leanVM's DSL.

-- ===== merged from `LvmChainTableLinkMath` (GOLF module merge: `LvmChainTableLinkMath.lean` is now a stub importing `LvmSpongeTableLink`) =====
section
-- New for lvm (WP-8): the algebra of the CH link (BLUEPRINT §4.1): V_S's `M3.v0` link formulas over `E`,
-- the zero-test tables and the identities the link's specification (`LvmChainTableLink`) needs.

/-!
# The `CH` link: formulas and identities

The link `in_{x+1} = Pad43(Y_x)` (`x + 1 < 2^h`) is checked bitwise on lanes `0 … 7` by a zero test
at `(ρ, λ, ζ) ∈ E^h × E^3 × E^6` and a shift sumcheck, and on lanes `8 … 24` (constants) by a zero
test riding on the shift sumcheck's challenges. With `ω(l, p) = eq(λ, l)·eq(ζ, p)`:

* `padWeightE`, `padConstE`, `chShiftTargetE`, `chSc2TargetE`, `wtE`: V_S's `padWeight`,
  `padConst`, `chShiftTarget0`, `chSc2Target0`, `wt` (`LvmDecideV0`) over `E`, with `eqAt` for the
  verifier's `eq` tables;
* **`padSum_eq`**: `Σ_{l<8, p<64} ω(l,p)·Pad43(y)[64l + p] = padConst + Σ_{m<4, q<64} W(m,q)·y[64m + q]`;
* `linkDelta`, `constDelta`: the zero-test tables; **`linkBits_of_zero`**, **`const_of_zero`**: they
  vanish exactly on the relation; **`linkZero_iff`**: at full length the link table's extension is
  `target + F(0)`, the shift sumcheck's claim (`shiftSum`);
* the sumcheck families `Fsh` (shift, `h` rounds) and `G2` (the `Y` lane, 2 rounds) and their ends
  (`Fsh_end`, `G2_nil`, `G2_end`) in the slices at `(ρ', λ, 0, 0, 0)` and `(ρ', μ, sel(ys/4))`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Finset

/-! ## The zero-test tables -/

variable (h ys : ℕ) (col : ℕ → K)

theorem idx_div {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) / 2 ^ h = t := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hx, zero_add]

theorem idx_mod {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) % 2 ^ h = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

variable (lam zeta : List E)

end Lvm.KG
end
-- ===== end of `LvmChainTableLinkMath` =====

-- ===== merged from `LvmChainTableLink` (GOLF module merge: `LvmChainTableLink.lean` is now a stub importing `LvmSpongeTableLink`) =====
section
-- New for lvm (WP-8): the CH link as a doom specification (BLUEPRINT §4.1, §7.2 `linkSpec`). The
-- sumcheck with a riding zero test (`sumcheckZSpec`) is leanVM's `sumcheckSpec` (`LvmKeccakRounds`)
-- with the zero test of `zeroOn_escape` carried along the rounds.

/-!
# The `CH` link

`chLinkProg` is V_S's phase 5 (`LvmDecide`, with `M3.v0`'s `chShiftTarget0`, `chSc2Target0`,
`chLink0`) on leanVM's DSL, read for read and sample for sample:

```
chal ← h + 9 challenges (ρ, λ, ζ);  shift ← h plain rounds of degree 2 on chShiftTarget;
inS ← 64 scalars;  ringIn ← ringSwitch (ρ', λ, 0, 0, 0) inS;
sc2 ← 2 plain rounds on chSc2Target;  yS ← 64 scalars;  ringY ← ringSwitch (ρ', μ, sel(ys/4)) yS;
5 challenges (unused);  require sc2.2 = Eq'(ρ, ρ')·Σ_q W̃(μ, q)·yS_q
```

**`chLinkSpec`**: from doom of `LinkBits ∧ ConstLanes ∧ R` (the link `in_{x+1} = Pad43(Y_x)` on every
row but the last, A9) to doom of the two ring claims (`RingColTrue`), the 17 constant-lane claims
at `ρ'` (`ConstClaims`) and `R`. Groups: `ρλζ`, `(h + 9)·L₀/|E|` (lead); each shift round
`L₀·2/|E|`, the constant lanes' zero test riding on the same challenges; each ring switch
`6·L₀/|E|`; each `Y`-lane round `L₀·2/|E|`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β}

variable [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

end Lvm.KG
end
-- ===== end of `LvmChainTableLink` =====

/-!
# The `KS` sponge link

For every row `i < 2^hk` and lane `l < 25`: `in_i[l] = cont_i·Y_{i−1}[l] + [l < 17]·Msg_l[i]`, where
`Msg_l[i]` is `C_rec`'s stream column `M_l` below the split `s = 2^hk − 2^xl` and `C_main`'s `X_l` (17 columns
of `2^xl` rows) from it, and `cont_i = [i ∈ rows]` (V_S's `contRows`, `0 ∉ rows`). This is
`SpongeRel.link` (`LvmSpongeTable`) with `msg = ksMsg s`. (lvm2 CR-K, KS14: at `P20` `hk = 14`, `xl = 10`, the
split 15,360 and the selector `x₁₃x₁₂x₁₁x₁₀`; v1's layout is `xl = hk − 1`, split `2^(hk−1)`, selector `x_{hk−1}`.)
The rows from the split are the subcube whose coordinates `xl … hk − 1` are all one, so their weight at `ρ'`
is `sel(ρ') · eq(ρ'_{<xl}, ·)` with `sel(ρ') = Π_{j ≥ xl} ρ'_j` (`selX`, `eqAt_split`).

`ksLinkProg` is V_S's phase 7, read for read:

```
kchal ← hk + 5 challenges (ρ, λ);  kshift ← hk plain rounds of degree 2 on the claim 0;
vals ← 4 scalars (Y_ω(ρ'), in_ω(ρ'), M_ω(ρ') on the rows below the split, X_ω(ρ'_{<xl}));
require f = Sc(ρ, ρ')·Y_ω + eq(ρ, ρ')·(in_ω + M_ω + sel(ρ')·X_ω)
```

**`ksLinkSpec`**: from doom of `SpongeLink ∧ R` to doom of the four combined claims (`KsClaims`)
and `R`. `contShiftE_eq` proves V_S's `contShift` (a sum over the rows of `cont`) is the shifted
kernel's extension. Groups: `ρλ`, `(hk + 5)·L₀/|E|`; each round `L₀·2/|E|`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Finset
open scoped ENNReal

/-! ## V_S's formulas over `E` -/

/-- The message lane `l` of row `i`: `M` below the split `s`, `X` (indexed from the split) from it. -/
def ksMsg (s : ℕ) (M X : ℕ → ℕ → K) (i l : ℕ) : K := if i < s then M i l else X (i - s) l

/-- The split of `2^hk` rows when `X` has `2^xl`: `2^hk − 2^xl`. -/
def ksSplitN (hk xl : ℕ) : ℕ := 2 ^ hk - 2 ^ xl

theorem ksSplitN_add {hk xl : ℕ} (hxl : xl ≤ hk) : ksSplitN hk xl + 2 ^ xl = 2 ^ hk := by
  have := Nat.pow_le_pow_right two_pos hxl
  unfold ksSplitN; (clear * - this; omega)

/-- **The sponge link** on every row (`SpongeRel.link`, `cont i = [i ∈ rows]`). -/
def SpongeLink (hk : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y msg : ℕ → ℕ → K) : Prop :=
  ∀ i < 2 ^ hk, ∀ l < 25,
    ks (i + 2 ^ hk * l) = (if i ∈ rows then Y (i - 1) l else 0) + (if l < 17 then msg i l else 0)

variable (hk xl : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam : List E)

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

end Lvm.KG

end ScopeLvmSpongeTableLink
end BroadPackedBundle0146

section BroadPackedBundle0156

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
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-! ## The chain wiring phase -/

/-- `D`'s lanes in `C_main`: lane `l` of row `x` at word `x + 2^w·(l + 4·dsel)`. -/
def dOf (w dsel : ℕ) (col : ℕ → K) (x l : ℕ) : K := col (x + 2 ^ w * (l + 4 * dsel))

end Lvm.KG

end ScopeLvmWireSpec
end BroadPackedBundle0156

section BroadLvmKeccakCallerTape
-- New for lvm2 (WP T-V, stage S2): the tape caller (lvm2 BLUEPRINT2 §1.2 T1–T5, §2.2, §5): V_S's
-- tape and wire phases as one program of the verifier language, and their specification from the
-- chain part of `TapeRel` (T-W's `ChainTapeRel.out`) to the claims on `C_main`.

/-!
# The tape caller (S2)

V_S's phases 4–5 at stage S2 (`LvmDecideTape.dTape`, `dWire`), over `E`:

```
r ← w challenges;  v ← 25 scalars;  claim ← tapeGkr w r v;  wo ← wireChProg w sb dsel s n claim
```

* T1: `r` is a zero test of the four digest lanes against the permutation's output on the virtual
  inputs (`chainIn`); the 25 scalars are `a_l = Z̃_l(r)` (lanes `l ≥ 4` free, BLUEPRINT2 §1.5).
  The table is `tapeDelta` (`w + 2` variables, the two lane bits not sampled):
  `zeroOn_tapeDelta_iff` (it vanishes iff `TapeOut`), `tapeDelta_zeroOn` (the output claims and
  `TiedD` at `r` make its extension vanish there).
* T2: T-G's `tapeGkr` (`tapeGkrSpec`: doom of the 25 output claims to doom of the input claim).
* T3–T4: T-W's `wireChProg` (`wireChSpec`), glued by `doomed_inClaim_of_tape`.
* The claims left for the openings: the four tied lanes `D̃_l(r) = a_l` (`TiedD`), the ring claim on
  `C_main`; T5's boundary claims `D̃_l(bits(n − 1)) = h_l` are placed by V_S directly.

**`tapeSpec`**: from doom of "`D` is the permutation's output on `chainIn` at every row" (T-W's
`ChainTapeRel.out`) and `R`, to doom of the ring claim, the tied lanes' claims and `R`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal

/-- `D`'s lane `l < 4` of row `x` is the permutation's output lane on the virtual input (T-W's
`ChainTapeRel.out`, BLUEPRINT2 §1.1 `TapeRel` (a)). -/
def TapeOut (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) : Prop :=
  ∀ x < 2 ^ w, ∀ l < 4, D x l = laneWord (keccakF1600 (chainIn s n D x)) l

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}

end Lvm.KG
end BroadLvmKeccakCallerTape
