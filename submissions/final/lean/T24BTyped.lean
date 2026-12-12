/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the typed phase of the
  T24 step-16 verifier, its fast twin and multiaffinity.

  PR #78's typed phase `PhB.typedProgB` reads the Hotwire lookup through the parent's read inventory (`hotReads`,
  `seedBlocks6`, the static `capAV6`). R11's frozen fast verifier (`T24B.fTypedProgBBS24`) uses the T24 inventory
  instead (`hotReads24`, `seedBlocks24`, and `capAV24 Ti` off the instance's tables). This module gives the T24 spec
  and proves the fast program is its twin.

  * The T24 lookup claims in `E2`, in sum-of-`eq` form:
    * `readClaimB24 Ti`: per read `p`, `Σ_{x<2^τ} eq(τ, x + 2^τ·⌊u0/2^τ⌋)·(eq(X, x + 2^τ·⌊val/2^τ⌋) + γ_h·eq(X, …addr…))`;
    * `seedClaimB24`;
    * `readPub24`, `hotDen24` (the fast generic forms at `kGHom`).

    With aligned words (`2^τ ∣ u0, val, addr`) the read claim is PR #78's `readClaimB` form. Alignment of the T24
    `val`/`addr` words is **not** structural at T24: they come from the instance's tables. It belongs to the
    semantic obligation (`hbus_view` at T24) and is not assumed here.
  * **`readWGc24_spec`**, **`seedWG24_spec`**: the factored weights the verifier evaluates equal these claims (any
    words; `eqAtF_lo_hi` and `sum_eqAtF_mul_eqSumF`).
  * `map_*24` (ring-map transport), `toE2_readPubF24`, `toE2_hotDenF24`, `tw_hotAccessB24`, `readClaimBF24_dec`,
    `seedClaimBF24_dec`.
  * `PhB.R11F.typedProgB24`: PR #78's `typedProgB` with the T24 lookup pieces.
  * **`tw_typedProgB24 : TwinF outBD (typedProgB24 …) (T24B.fTypedProgBBS24 …)`** (PR #78's `tw_typedProgB`).
  * **`typedProgB24_ma`** (the typed stack claims `claimsOnStackB24` are multiaffine), `MAOKB24`, **`maokB24`**.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BClaims
import T24BSpongeSpec

set_option autoImplicit false

namespace Lvm6.V.T24B.R11F

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6)
open Lvm6.QD (TyLayOk)
open Lvm6.PhBTab (HotRead sepOf soB hotM hotW)
open Lvm6.Node.T24 (seedBlocks24 capTaus24)
open Finset (range mem_range)

/-! ## 1. The T24 lookup's claims and fixed values in `E2` -/

/-- `readPub` at T24 (the separators' part of the read sum). -/
def readPub24 (τ : List E2) : E2 := readPubG24 kGHom τ

/-- `hotDen` at T24 (the entries' fixed columns at T24's seed blocks). -/
def hotDen24 (l : List E2) (ρ m : E2) (ry2 : List E2) : E2 := hotDenG24 kGHom l ρ m ry2

/-- **The T24 read claim**: per T24 read (`hotReadsVA24 Ti`), `2^τ` entries' `eq` weights. -/
def readClaimB24 (Ti : TInst6) (τ : List E2) (γh v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ((hotReadsVA24 Ti).map fun p ↦ ∑ x ∈ range (2 ^ p.1.τ),
    E2V.eqAtF τ (x + 2 ^ p.1.τ * (p.1.u0 / 2 ^ p.1.τ)) *
      (E2V.eqAtF X (x + 2 ^ p.1.τ * (p.2.1 / 2 ^ p.1.τ)) +
        γh * E2V.eqAtF X (x + 2 ^ p.1.τ * (p.2.2 / 2 ^ p.1.τ)))).sum, v)

/-- **The T24 seed claim**: entry `x + 16·(b + 128·t)` holds stream word `soB t + 16·seedBlocks24[b] + x`. -/
def seedClaimB24 (rj : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ t ∈ range 2, ∑ b ∈ range seedBlocks24.length, ∑ x ∈ range 16,
    E2V.eqAtF rj (x + 16 * (b + 128 * t)) * E2V.eqAtF X (x + 16 * (soB t / 16 + seedBlocks24.getD b 0)), v)

/-- `hotAccessB` at T24: `require den ≠ 0`, then `(fin + wire)·den⁻¹`. -/
def hotAccessB24 (l : List E2) (ρ fin wire m : E2) (ry2 : List E2) : VerifierProgram E2 :=
  VerifierProgram.require (hotDen24 l ρ m ry2 ≠ 0) >>= fun _ ↦ pure ((fin + wire) * (hotDen24 l ρ m ry2)⁻¹)

/-- **The factored read weight is the T24 read claim's** (`readWG_eq` without alignment). -/
theorem readWGc24_spec (Ti : TInst6) (τ : List E2) (γh v : E2) (X : List E2) :
    readWGc24 Ti τ γh X = (readClaimB24 Ti τ γh v).1 X := by
  simp only [readWGc24, readClaimB24]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  have key : ∀ x ∈ range (2 ^ p.1.τ), E2V.eqAtF τ (x + 2 ^ p.1.τ * (p.1.u0 / 2 ^ p.1.τ)) *
      (E2V.eqAtF X (x + 2 ^ p.1.τ * (p.2.1 / 2 ^ p.1.τ)) +
        γh * E2V.eqAtF X (x + 2 ^ p.1.τ * (p.2.2 / 2 ^ p.1.τ))) =
      (E2V.eqAtF (τ.drop p.1.τ) (p.1.u0 / 2 ^ p.1.τ) * (E2V.eqAtF (X.drop p.1.τ) (p.2.1 / 2 ^ p.1.τ) +
        γh * E2V.eqAtF (X.drop p.1.τ) (p.2.2 / 2 ^ p.1.τ))) *
        (E2V.eqAtF (τ.take p.1.τ) x * E2V.eqAtF (X.take p.1.τ) x) := by
    intro x hx
    have hx := mem_range.mp hx
    rw [eqAtF_lo_hi _ τ hx, eqAtF_lo_hi _ X hx, eqAtF_lo_hi _ X hx]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_eqAtF_mul_eqSumF]
  ring

/-- **The factored seed weight is the T24 seed claim's** (`seedWG_eq`). -/
theorem seedWG24_spec (rj : List E2) (v : E2) (X : List E2) : seedWG24 rj X = (seedClaimB24 rj v).1 X := by
  simp only [seedWG24, seedClaimB24]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have key : ∀ x ∈ range 16, E2V.eqAtF rj (x + 16 * (b + 128 * t)) *
      E2V.eqAtF X (x + 16 * (soB t / 16 + seedBlocks24.getD b 0)) =
      (E2V.eqAtF (rj.drop 4) (b + 128 * t) * E2V.eqAtF (X.drop 4) (soB t / 16 + seedBlocks24.getD b 0)) *
        (E2V.eqAtF (rj.take 4) x * E2V.eqAtF (X.take 4) x) := by
    intro x hx
    have hx : x < 2 ^ 4 := by simpa using mem_range.mp hx
    have e1 := eqAtF_lo_hi 4 rj hx (b + 128 * t)
    have e2 := eqAtF_lo_hi 4 X hx (soB t / 16 + seedBlocks24.getD b 0)
    simp only [show (2 : ℕ) ^ 4 = 16 by norm_num] at e1 e2
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, show (16 : ℕ) = 2 ^ 4 by norm_num, sum_eqAtF_mul_eqSumF]
  ring

/-! ## 2. Ring-map transport -/

section MapHot24
variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

theorem map_readPubG24 (κ : FK →+* F) (τ : List F) : φ (readPubG24 κ τ) = readPubG24 (φ.comp κ) (τ.map φ) := by
  simp only [readPubG24, map_list_sum, List.map_map, Function.comp_def, map_mul, Lvm6.V.map_eqAtF, List.map_drop,
    RingHom.comp_apply]

theorem map_readWGc24 (Ti : TInst6) (τ : List F) (γh : F) (X : List F) :
    φ (readWGc24 Ti τ γh X) = readWGc24 Ti (τ.map φ) (φ γh) (X.map φ) := by
  simp only [readWGc24, map_list_sum, List.map_map, Function.comp_def, map_mul, map_add, Lvm6.V.map_eqAtF,
    map_eqSumF, List.map_drop, List.map_take]

theorem map_seedWG24 (rj X : List F) : φ (seedWG24 rj X) = seedWG24 (rj.map φ) (X.map φ) := by
  simp only [seedWG24, map_sum, map_mul, Lvm6.V.map_eqAtF, map_eqSumF, List.map_drop, List.map_take]

theorem map_idxWG24 (κ : FK →+* F) (r : List F) : φ (idxWG24 κ r) = idxWG24 (φ.comp κ) (r.map φ) := by
  simp only [idxWG24, map_sum, map_mul, Lvm6.V.map_eqAtF, List.map_drop, List.map_take, RingHom.comp_apply]

theorem map_sepWG24 (κ : FK →+* F) (r : List F) : φ (sepWG24 κ r) = sepWG24 (φ.comp κ) (r.map φ) := by
  simp only [sepWG24, map_sum, map_mul, Lvm6.V.map_eqAtF, List.map_drop, List.map_take, RingHom.comp_apply]

theorem map_hotDenG24 (κ : FK →+* F) (l : List F) (ρ m : F) (ry2 : List F) :
    φ (hotDenG24 κ l ρ m ry2) = hotDenG24 (φ.comp κ) (l.map φ) (φ ρ) (φ m) (ry2.map φ) := by
  simp only [hotDenG24, map_mul, map_add, map_selHiG, map_getD, map_idxWG24, map_sepWG24, List.map_take]

end MapHot24

theorem toE2_readPubF24 (τ : List FE2) : FE2.toE2 (readPubF24 τ) = readPub24 (τ.map FE2.toE2) := by
  rw [readPubF24, ← coe_tE, map_readPubG24]
  rfl

theorem toE2_hotDenF24 (l : List FE2) (ρ m : FE2) (ry2 : List FE2) :
    FE2.toE2 (hotDenF24 l ρ m ry2) =
      hotDen24 (l.map FE2.toE2) (FE2.toE2 ρ) (FE2.toE2 m) (ry2.map FE2.toE2) := by
  rw [hotDenF24, ← coe_tE, map_hotDenG24]
  rfl

theorem tw_hotAccessB24 (l : List FE2) (ρ fin wire m : FE2) (ry2 : List FE2) (l' : List E2)
    (ρ' fin' wire' m' : E2) (ry2' : List E2) (h1 : l' = l.map FE2.toE2) (h2 : ρ' = FE2.toE2 ρ)
    (h3 : fin' = FE2.toE2 fin) (h4 : wire' = FE2.toE2 wire) (h5 : m' = FE2.toE2 m) (h6 : ry2' = ry2.map FE2.toE2) :
    TwinF FE2.toE2 (hotAccessB24 l' ρ' fin' wire' m' ry2') (fHotAccessB24 l ρ fin wire m ry2) := by
  subst h1 h2 h3 h4 h5 h6
  unfold hotAccessB24 fHotAccessB24
  dsimp only
  rw [← toE2_hotDenF24]
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · rw [← toE2_zero', Ne, toE2_eq_iff]
    simp
  · rw [toE2_mul', toE2_add', FE2.toE2_inv]

theorem readClaimBF24_dec (Ti : TInst6) (τ : List FE2) (γh v : FE2) :
    (readClaimBF24 Ti τ γh v).dec = readClaimB24 Ti (τ.map FE2.toE2) (FE2.toE2 γh) (FE2.toE2 v) := by
  refine Prod.ext (funext fun X => ?_) rfl
  simp only [FClaim.dec, readClaimBF24, ← coe_tE, map_readWGc24]
  rw [coe_tE, map_toE2_ofE2, readWGc24_spec _ _ _ (FE2.toE2 v)]

theorem seedClaimBF24_dec (rj : List FE2) (v : FE2) :
    (seedClaimBF24 rj v).dec = seedClaimB24 (rj.map FE2.toE2) (FE2.toE2 v) := by
  refine Prod.ext (funext fun X => ?_) rfl
  simp only [FClaim.dec, seedClaimBF24, ← coe_tE, map_seedWG24]
  rw [coe_tE, map_toE2_ofE2, seedWG24_spec _ (FE2.toE2 v)]

end Lvm6.V.T24B.R11F

/-! ## 3. The T24 typed phase (spec) and its multiaffinity -/

namespace Lvm6.PhB.R11F

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 wGE)
open Lvm6.Q2 (facQ2)
open Lvm6.PhBTab (HotRead soB hotM hotW hotLinkB hotRowsB)
open Lvm6.Node.T24 (seedBlocks24)
open Lvm6.V.T24B.R11F (readPub24 hotAccessB24 readClaimB24 seedClaimB24)
open Lvm.M3 (Tab)
open Finset

/-- **The typed phase of shape B at T24**: PR #78's `typedProgB` with the T24 lookup pieces. -/
noncomputable def typedProgB24 (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (_tabs : List Tab)
    (acc : List E2 × E2) (pB : List E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦ hotLinkB >>= fun lk ↦
    wireSumQ2H z.2 (lk.2 + lk.1.getD (hotM + 1) 0 * readPub24 (lk.1.take hotM)) >>= fun w ↦
      Fold3.accProgB Ti.Q Ti.lay (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 >>= fun yB ↦
        hotAccessB24 lk.1 w.1.2 w.2.1.2 (wGE w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
            virtB Ti pwA pwB (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1 >>= fun access ↦
          hotRowsB (lk.1.take hotM) (w.2.1.1.take hotW) access >>= fun ptr ↦
            pure ⟨w.2.1.1, w.2.2.2.1, [readClaimB24 Ti (lk.1.take hotM) (lk.1.getD hotM 0) lk.2,
              seedClaimB24 (w.2.1.1.take hotW) w.2.2.2.2], ptr⟩

theorem isMA_readClaimB24 (Ti : TInst6) (τ : List E2) (γh v : E2) (ν : ℕ) :
    Lvm6.IsMA ν (readClaimB24 Ti τ γh v).1 := by
  refine (Lvm6.isMA_listSum (fun (p : HotRead × ℕ × ℕ) X ↦ ∑ x ∈ Finset.range (2 ^ p.1.τ),
      eqAtF τ (x + 2 ^ p.1.τ * (p.1.u0 / 2 ^ p.1.τ)) *
        (eqAtF X (x + 2 ^ p.1.τ * (p.2.1 / 2 ^ p.1.τ)) + γh * eqAtF X (x + 2 ^ p.1.τ * (p.2.2 / 2 ^ p.1.τ))))
      (Lvm6.V.T24B.hotReadsVA24 Ti) fun p _ ↦
    Lvm6.isMA_finsetSum _ _ fun x _ ↦ ((Lvm6.isMA_eqAtF ν _).add ((Lvm6.isMA_eqAtF ν _).smul γh)).smul _).congr
    fun X _ ↦ ?_
  simp only [readClaimB24]

theorem isMA_seedClaimB24 (rj : List E2) (v : E2) (ν : ℕ) : Lvm6.IsMA ν (seedClaimB24 rj v).1 := by
  refine (Lvm6.isMA_finsetSum (Finset.range 2) (fun t X ↦ ∑ b ∈ Finset.range seedBlocks24.length,
      ∑ x ∈ Finset.range 16, eqAtF rj (x + 16 * (b + 128 * t)) *
        eqAtF X (x + 16 * (soB t / 16 + seedBlocks24.getD b 0))) fun t _ ↦
    Lvm6.isMA_finsetSum (Finset.range seedBlocks24.length) (fun b X ↦ ∑ x ∈ Finset.range 16,
      eqAtF rj (x + 16 * (b + 128 * t)) * eqAtF X (x + 16 * (soB t / 16 + seedBlocks24.getD b 0))) fun b _ ↦
    Lvm6.isMA_finsetSum (Finset.range 16) (fun x X ↦ eqAtF rj (x + 16 * (b + 128 * t)) *
      eqAtF X (x + 16 * (soB t / 16 + seedBlocks24.getD b 0))) fun x _ ↦
      (Lvm6.isMA_eqAtF ν _).smul _).congr fun X _ ↦ ?_
  simp only [seedClaimB24]

/-- **The T24 typed stack claims are multiaffine** (`MAOKB.typed` at T24; PR #78's `typedProgB_ma`). -/
theorem typedProgB24_ma (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab)
    (acc : List E2 × E2) (pB : List E2) (μ : ℕ) :
    RetAll (fun o : OutB ↦ ∀ c ∈ Lvm6.V.T24B.claimsOnStackB24 Ti o, c.Multiaffine μ)
      (typedProgB24 Ti pwA pwB tabs acc pB) := by
  unfold typedProgB24
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [Lvm6.V.T24B.claimsOnStackB24, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Lvm6.V.T24B.isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact (Lvm6.V.T24B.isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact (Lvm6.V.T24B.isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact (Lvm6.V.T24B.isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact (isMA_readClaimB24 _ _ _ _ μ).multiaffine
  · exact (isMA_seedClaimB24 _ _ μ).multiaffine

end Lvm6.PhB.R11F

/-! ## 4. The fast typed phase is the T24 spec's twin; `MAOKB` at T24 -/

namespace Lvm6.V.T24B.R11F

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6)
open Lvm6.QD (TyLayOk)
open Lvm6.Q2 (facQ2)
open Lvm6.PhBTab (hotM hotW)

/-- **R11's fast T24 typed phase is the T24 spec's twin** (PR #78's `tw_typedProgB` with `fTypedProgBBS_eq`). -/
theorem tw_typedProgB24 {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) {ev : List FE2 → FE2}
    (htab : PhiOk ev Ti.Q Ti.lay) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (pwBS : FE2 → PwFn)
    (hpw : ∀ y, pwB (FE2.toE2 y) = (pwBS y).f) (tabs : List Tab) (acc : List FE2 × FE2) (pB : List FE2)
    (acc' : List E2 × E2) (pB' : List E2) (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2))
    (hpB : pB' = pB.map FE2.toE2) :
    TwinF outBD (PhB.R11F.typedProgB24 Ti pwA pwB tabs acc' pB') (fTypedProgBBS24 Ti ev pwA pwBS tabs acc pB) := by
  subst hacc hpB
  have hv : ∀ ry ty y, virtBFS Ti pwA pwBS ry ty y = virtBF Ti pwA (fun y => (pwBS y).f) ry ty y :=
    fun _ _ _ => rfl
  unfold PhB.R11F.typedProgB24 fTypedProgBBS24
  simp only [fZeroQ2B_eq, fWireSumQ2HB_eq, fHotRowsBB_eq, hv]
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine tw_bind tw_hotLinkB fun lk => ?_
  refine twP_bind (tw_wireSumQ2H z.2 _ _ _ rfl (by
    simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_readPubF24, List.map_take])) fun w hw => ?_
  have hry : (w.2.1.1.take yVars).length = yVars := by simp [hw]
  have hacc := tw_accProgB htab (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
    (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1
  rw [← facQ2_toE2, toE2_getD, toE2_getD, List.map_append, List.map_take, List.map_take] at hacc
  refine tw_bind hacc fun yB => ?_
  refine tw_bind (tw_hotAccessB24 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ rfl rfl) fun access => ?_
  · rw [toE2_mul', toE2_wGF, toE2_add', toE2_sumF,
      toE2_virtBF hok hlay pwA pwB (fun y => (pwBS y).f) hpw _ hry, toE2_getD, List.map_take]
    rfl
  refine tw_bind (tw_hotRowsB _ _ _ _ _ _ (by simp [scD, List.map_take]) (by simp [woD, scD, List.map_take]) rfl)
    fun ptr => tw_pure ?_
  simp only [outBD, List.map_cons, List.map_nil, readClaimBF24_dec, seedClaimBF24_dec, List.map_take, toE2_getD]
  rfl

/-- **`MAOKB` at T24**: PR #78's `MAOKB` with the T24 sponge body and typed phase. -/
structure MAOKB24 (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) ProgB.commitB
  sponge : RetAll (fun t : Lvm6.TreeOut => ∀ c ∈ t.claims, c.Multiaffine P17B.M) SPB.spongeBodyB24
  typed : ∀ x pB, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.R11F.typedProgB24 (iB x).Ti (iB x).pwA ((iB x).pwB pB) (iB x).tabs (iB x).acc pB)
  ring : ∀ s p st, (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B s p st)

/-- **Every T24 instance map is `MAOKB24` at `claimsOnStackB24`** (PR #78's `maokB`). -/
theorem maokB24 (iB : Hdr → ProgB.InstB) : MAOKB24 iB (fun x o => claimsOnStackB24 (iB x).Ti o) where
  commit := commitB_ma
  sponge := spongeBodyB24_ma
  typed := fun x pB => PhB.R11F.typedProgB24_ma _ _ _ _ _ _ P17B.M
  ring := ringPhaseB_ma P17B

end Lvm6.V.T24B.R11F
