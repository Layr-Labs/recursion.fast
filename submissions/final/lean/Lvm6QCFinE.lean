import Lvm6QCStmt
import Lvm6WhirWok
import Lvm6QCWhir
import Lvm6QKRound
import LvmE2QWKitSem
import LvmWhirCode
import Lvm6RingMap
import Lvm6FSGroup
import Lvm6QKLayKit
import LvmE2VBaseLemmas

section
-- Lvm6QCFinW
section
-- Lvm6QCFin
section
-- Lvm6QCFinStmt
-- New for lvm6 (WP CC8). The frozen statements of the final WHIR level in the node circuit (CC-8):
-- the re-execution of W1's `finP` at `chalE2` with the deployed terminal check `chkE` (the tail
-- sumcheck), the weight at the final point as a cell (NODE §6a: `wFinG`), and the glue step that
-- builds that cell level by level (`docs/lvm6/stages/CC-circuit.md`, "CC8").

/-!
# CC-8's frozen statements

**Layout** (FORMAT6 v2.2.1 §6.6, `i = 4`, W1's `finP` order, CC's lane conventions): from lane `a`,
`ℓ` fold rounds (27 lanes each), the final polynomial's `nf` scalars `E(nf)`, the query group
`G(gq) D(kq)`, the `t` openings of `lev` at width `wdI` (cursor `finOpenAt`, first leaf word at
`cursor − 4`, as `layTail`), then the `κ` tail rounds `R(2, gT)` (14 lanes each) from
`cursor + t·openStride lev` (CC §2's lane after the openings).

**The gadgets the statement takes** (as CC-3 takes `posG`, `valsG`):
* `posG` meets `PosOK Fv.pos` (CC-3a's form);
* `fvG rc` meets `ValsAt` for the verifier's row fold `fv rs` (no high part: `hi` is ignored),
  whenever the cells `rc` represent the rounds `rs`;
* `fpG` meets `FpAt Fv`: the final polynomial `fpoly s` at the positions' domain points;
* `wG` meets `WAt Pre w` (**NODE §6a's `wC`**): on memories with `Pre`, from cells of the level's
  rounds and of the tail challenges `τ` (`w.1` of them), its output is the folded weight's table at `τ`, i.e.
  `chkE`'s `Φ(τ)`. `Pre` carries what the cell needs from the earlier levels (their cells represent
  their outputs), so the ghost weight `w` of `finP` is replaced by a cell.

**The statements**:
* `FinHarStmt Fv G` (**CC-8**): `G posG fvG fpG wG g gT κ ℓ lev wdI a σc gate` re-executes
  `finP WtE chalE2 Fv g gq i ℓ fv (chkE gT κ) w σ` on `layFin`, and on memories with `Pre` whose
  cell `σc` holds the claim `σ`, the program returns `true`.
* `WhAt κ whG`: a gadget giving `Ŵ_i(K(x))` for `i < κ` at a position cell `x` (CC-3b's table).
* `WGlueStmt G` (**CC-8g**, the glue step of `wFinG`): from a weight gadget `wGp` for an admitted
  weight `w` of a level (`wokE`), a `Ŵ` gadget and the cells of that level's rounds and interface,
  `G wGp whG rcP oc` is a weight gadget for the next level's weight `wGlueE … (wFolds ℓ rs w) o`.

Category A (CC8): `layFin`, `finOpenAt`, `FinOutC`, `FpAt`, `WAt`, `WhAt` and the statements;
`finP`, `chkE`, `fvE`, `WtE`, `wGlueE`, `wokE` are W1's.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)

/-! ## Geometry -/

/-- The final level's openings' cursor: the lane after the query group. -/
def finOpenAt (nf kq ℓ a : ℕ) : ℕ := a + 27 * ℓ + 2 * nf + 9 + 10 + 9 * kq

/-- **The final level's slots** from lane `a`: `ℓ` fold rounds, `E(nf)`, `B`, `G(gq) D(kq)`, the `t`
openings, the `κ` tail rounds `R(2, gT)`. -/
def layFin (nf kq t κ : ℕ) (lev : Level) (wdI g gq gT ℓ a : ℕ) : List OEv :=
  layRounds g ℓ a ++ bl (layItems [.E nf, .B, .G gq, .D kq] (a + 27 * ℓ)) ++
    [.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
    bl (layItems (rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev))

/-- The final level's cells: the rounds, the scalars, the positions, the tail challenges. -/
structure FinOutC where
  rc : List RndC
  s : List C2
  ps : List Cell
  tau : List C2

/-! ## The gadgets -/

/-- **A final-polynomial gadget**: from the scalars' cells and the position cells, the final
polynomial `fpoly s` at the positions' domain points. -/
def FpAt {n : ℕ} (Fv : Whir.FinIface E2 n) (G : List C2 → List Cell → Cell → BM (List C2)) :
    Prop :=
  ∀ (c : Ctx) (M : Mem) (sc : List C2) (ps : List Cell) (gate : Cell), gate.val M = 1 →
    HsA c M (G sc ps gate) fun fs ↦ ∀ p : Fin Fv.t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        fs.map (ev2 M) = List.ofFn fun k ↦ (Fv.fpoly (sc.map (ev2 M)) Whir.lane0).eval (Fv.dom (p k))

/-- **A weight gadget** for the weight `w` on `ℓ` rounds, on memories with `Pre`: from cells
representing the `ℓ` rounds `rs` and cells `τ` for the weight's `w.1` remaining variables, the folded
weight's table at `τ`. (INT3: `τ.length = w.1` added. Over every `τ`, W1's level-0 weight `w₀`, which
reads its point through `padD`, and the claim gadgets at `τ ++ α₀` disagree for `τ.length ≠ 18`;
every call site uses `τ` of that length: the tail challenges of `finP` (`w.1 = κ`, `FinHarStmt`), the
glue's `α' ++ τ` (`wokE`'s `w.1 = ko + 1 = ℓ' + κ'`).) -/
def WAt {ℓ : ℕ} (Pre : Mem → Prop) (w : Whir.WtE.Wt (0 + ℓ))
    (G : List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (rc : List RndC) (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
    rs.length = ℓ → ∀ (τ : List C2), τ.length = w.1 → ∀ (gate : Cell), gate.val M = 1 →
      HsA c M (G rc τ gate) fun o ↦ ev2 M o = (Whir.wFolds Whir.WtE ℓ rs w).2 (τ.map (ev2 M))

/-- **A `Ŵ` gadget**: at a `K` cell `x`, the values `Ŵ_i(K(x))` for `i < κ`. -/
def WhAt (κ : ℕ) (G : Cell → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem) (x gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun ws ↦ ws.map (ev2 M) =
      (List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits (kToNat (kv M x))))

/-! ## The frozen statements -/

/-- **CC-8, the final level** (statement): for the code facts `Fv`, the verifier's row fold `fv`,
and gadgets meeting `PosOK`, `ValsAt` (for `fv rs` when the cells represent `rs`), `FpAt` and
`WAt Pre w`, and a weight on the `κ` tail variables (`w.1 = κ`, INT3: `WAt` is now asked only at
points of `w.1` variables, here the `κ` tail challenges), the generator re-executes
`finP WtE chalE2 Fv g gq i ℓ fv (chkE gT κ) w σ` on `layFin`; on memories with `Pre` where `σc` holds
`σ`, the program returns `true`. -/
def FinHarStmt {n : ℕ} (Fv : Whir.FinIface E2 n)
    (G : ((Fin (Fv.kq + 1) → C2) → Cell → BM (List Cell)) →
      (List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) →
      (List C2 → List Cell → Cell → BM (List C2)) → (List RndC → List C2 → Cell → BM C2) →
      ℕ → ℕ → ℕ → ℕ → Level → ℕ → ℕ → C2 → Cell → BM FinOutC) : Prop :=
  ∀ (fv : List (Whir.Rnd E2) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → E2) posG fvG fpG
    (ℓ : ℕ) (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) wG,
    PosOK Fv.pos posG →
    (∀ c M rc rs, RndsRep M rc rs → ValsAt c M (fun _ ↦ fv rs) (fun _ ↦ fvG rc)) →
    FpAt Fv fpG → WAt Pre w wG →
    ∀ (g gq gT i κ : ℕ), g ≤ 64 → gq ≤ 64 → gT ≤ 64 → w.1 = κ →
    ∀ (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2) (gate : Cell),
      HarO gate (G posG fvG fpG wG g gT κ ℓ lev wdI a σc gate)
        (Whir.finP Whir.WtE Whir.chalE2 Fv g gq i ℓ fv (Whir.chkE gT κ) w σ)
        (layFin Fv.nf Fv.kq Fv.t κ lev wdI g gq gT ℓ a)
        fun M _ out ↦ Pre M → ev2 M σc = σ → out = true

/-- **CC-8g, the glue step of `wFinG`** (statement): for an admitted weight `w` of a level
(`wokE (ko + 1) ℓ`) with a weight gadget `wGp` on `Pre`, a `Ŵ` gadget for `ko + 1` values, and
cells `rcP`, `oc` of that level's rounds and interface, `G wGp whG rcP oc` is a weight gadget for
the next level's weight `wGlueE κ' ℓ' ko t h (wFolds ℓ rs w) o`, on the memories with `Pre` where
`rcP`, `oc` represent the `ℓ` rounds `rs` and the interface's output `o`. -/
def WGlueStmt (G : (List RndC → List C2 → Cell → BM C2) → (Cell → Cell → BM (List C2)) →
    List RndC → TailOutC → List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (κ' ℓ' ko t h ℓ : ℕ), 0 + ℓ' + κ' = ko + 1 → ∀ (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop)
    wGp whG, Whir.wokE (ko + 1) ℓ w → WAt Pre w wGp → WhAt (ko + 1) whG →
    ∀ (rcP : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC) (o : Whir.TailOut E2 ko t (2 ^ h)),
      rs.length = ℓ →
      WAt (ℓ := ℓ') (fun M ↦ Pre M ∧ RndsRep M rcP rs ∧ TailRep M oc o)
        (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o) (G wGp whG rcP oc)

end Lvm6.QC

end

-- New for lvm6 (WP CC8). The final WHIR level in the node circuit (CC-8 of `Lvm6QCFinStmt`): the
-- generator `finGen` and its HAR `finHar`, with the gadgets it places itself: the claim folded by
-- the level's rounds (`foldsCG`), the row check (`chkEqsG`), the tail sumcheck (season 1's `sc2`,
-- re-executing W1's `sumP`), the final message's multilinear extension at the tail point (`mleG`)
-- and the terminal check `wC · m̃(τ) = claim`.

/-!
# The final level (generator and HAR)

Every gadget here is one generator call per instance with no instance constant in its body
(PHI-decision §3.2 item 4): a round's claim fold `foldCG`, a row check `chkEqG`, a fold step of the
message table `mleStep`; lanes enter as stream cells (`ld2`), the rest as cells.

* `roundPoly_ev2`, **`sc2_runsSum`**: `sc2 R q claim` re-executes W1's `sumP` (`R(2, g)` rounds,
  `c₁ = claim + c₂` in characteristic 2), for any `Φ`, `M` and start claim equal to the cell's.
* `foldCG`, `foldsCG`, `hs_foldsCG`: `foldClaim` per round, `foldsC` over the rounds' cells.
* `chkEqsG`, `hsA_chkEqsG`: pairwise asserted equality of two lists of cells.
* `mleL_succ`, `mleG`, `hs_mleG`: `mleL (s ∘ bitsToNat)` at `τ`, by folding the table `τ_0` first.
* `finGen`; **`finHar Fv : FinHarStmt Fv (finGen Fv.nf Fv.t)`** (CC-8).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)

variable {c : Ctx} {M : Mem}

theorem two_E2 : (2 : E2) = 0 := CharTwo.two_eq_zero

theorem ev2_of_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by
  show FE2.ringEquivE2 (z.val M) = 0
  rw [hz, map_zero]

/-- A cell assertion pulls through any family of postconditions. -/
theorem hsA_pi {α : Type} {ι : Sort _} {m : BM α} {P : ι → α → Prop}
    (h : ∀ i, HsA c M m (P i)) : HsA c M m fun o ↦ ∀ i, P i o :=
  fun p hh ha i ↦ h i p hh ha

theorem ev2_getD {z : C2} (hz2 : ev2 M z = 0) : ∀ (l : List C2) (j : ℕ),
    ev2 M (l.getD j z) = (l.map (ev2 M)).getD j 0
  | [], j => by simp [hz2]
  | x :: l, j => by
    cases j with
    | zero => rfl
    | succ j => exact ev2_getD hz2 l j

theorem getD_of_map {l : List C2} {n : ℕ} {G : ℕ → FE2} (hl : l.map (C2.val M) = (List.range n).map G)
    {j : ℕ} (hj : j < n) (d : C2) : (l.getD j d).val M = G j := by
  have hlen : l.length = n := by simpa using congrArg List.length hl
  have h := List.getElem_of_eq hl (by simp only [List.length_map]; omega : j < (l.map (C2.val M)).length)
  simp only [List.getElem_map, List.getElem_range] at h
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h

/-! ## The tail sumcheck -/

theorem roundPoly_ev2 {claim c0 c2 r x : C2}
    (hx : x.val M = scStep2 (c0.val M) (c2.val M) (r.val M) (claim.val M)) :
    Whir.roundPoly (ev2 M claim) (ev2 M c0) (ev2 M c2) (ev2 M r) = ev2 M x := by
  have e : ev2 M x = ((ev2 M claim + ev2 M c2) + ev2 M c2 * ev2 M r) * ev2 M r + ev2 M c0 := by
    simp only [ev2, hx, scStep2, FE2.toE2_add, FE2.fe2_mul_eq]
  rw [e, Whir.roundPoly]
  linear_combination (-(ev2 M c0) - ev2 M c2) * ev2 M r * two_E2

/-- **`sc2` re-executes W1's tail sumcheck** `sumP` from the claim the cell holds: the challenges
are the answers' lanes, the terminal check reads the final claim cell. -/
theorem sc2_runsSum {g : ℕ} (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2 R q claim) fun o ↦ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2)
  | 0, q, claim => hs_pure fun Φ Mf τ cl ↦ runsO_of_eq rfl (runsO_pure fun hcl ↦ by
      subst hcl
      simp)
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc2_runsSum hg R (q + 14) rc.2) fun res hres ↦ hs_pure fun Φ Mf τ cl ↦ ?_
    have hl : bl (layItems (rep (R + 1) (rnd 2 g)) q) = bl (layItems [.E 1] q) ++
        (bl (layItems [.E 1] (q + 2)) ++ (bl (layItems [.G g, .D 0] (q + 4)) ++
          bl (layItems (rep R (rnd 2 g)) (q + 14)))) := by
      rw [rep_succ, lay_rnd2]
      simp [layItems, bl]
    show RunsO M _ (Whir.readF Whir.chalE2 >>= fun c₀ ↦ Whir.readF Whir.chalE2 >>= fun c₂ ↦
      Whir.chalE2.grp g 0 >>= fun v ↦ Whir.sumP Whir.chalE2 g Φ Mf R (τ ++ [v.getD 0 0])
        (Whir.roundPoly cl c₀ c₂ (v.getD 0 0))) _
    refine runsO_bind' hl (runsO_readF M q) fun c0 hc0 ↦ runsO_bind' rfl (runsO_readF M (q + 2))
      fun c2 hc2 ↦ runsO_bind' rfl (runsO_ground M hg 0 (q + 4)) fun v hv ↦ ?_
    have hr : v.getD 0 0 = ev2 M (ld2 (q + 5)) := by rw [hv]; rfl
    rw [hr]
    refine runsO_mono (hres Φ Mf (τ ++ [ev2 M (ld2 (q + 5))]) _) fun b hb hcl ↦ ?_
    rw [hb (by rw [hcl, hc0, hc2]; exact roundPoly_ev2 h2), h1]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]

/-- `sc2 R q claim`'s challenges are `R` cells (with `sc2_runsSum`, for `finHar`'s `WAt` at the tail point). -/
theorem sc2_runsSumL {g : ℕ} (hg : g ≤ 64) (R q : ℕ) (claim : C2) :
    Hs c M (sc2 R q claim) fun o ↦ o.1.length = R ∧ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2) :=
  fun p hp ↦ ⟨by rw [(hs_sc2 (c := c) (M := M) R q claim p hp).1]; simp [sc2Ans],
    sc2_runsSum hg R q claim p hp⟩

/-! ## The claim through the rounds -/

/-- **One round's claim fold** (`foldClaim`, characteristic 2):
`α·(α·w + σ + u₀) + β·(α·(c₁ + c₀) + c₀) + u₀`. -/
def foldCG (σ : C2) (r : RndC) : BM C2 :=
  g2Add σ r.u₀ >>= fun a1 ↦ g2Mul r.α r.w a1 >>= fun a2 ↦ g2Add r.c₁ r.c₀ >>= fun d ↦
    g2Mul r.α d r.c₀ >>= fun b1 ↦ g2Mul r.β b1 r.u₀ >>= fun b2 ↦ g2Mul r.α a2 b2

theorem hs_foldCG (σ : C2) (r : RndC) : Hs c M (foldCG σ r) fun x ↦ ∀ rr, RndRep M r rr →
    ev2 M x = Whir.foldClaim (ev2 M σ) rr.α rr.β rr.u₀ rr.w rr.c₀ rr.c₁ := by
  refine hs_bind (hs_g2Add _ _) fun a1 h1 ↦ hs_bind (hs_g2Mul _ _ _) fun a2 h2 ↦
    hs_bind (hs_g2Add _ _) fun d hd ↦ hs_bind (hs_g2Mul _ _ _) fun b1 hb1 ↦
    hs_bind (hs_g2Mul _ _ _) fun b2 hb2 ↦ hs_mono (hs_g2Mul _ _ _) fun x hx rr hr ↦ ?_
  obtain ⟨hu, hw, hc0, hc1, hα, hβ⟩ := hr
  rw [ev2_mul hx, ev2_mul hb2, ev2_mul hb1, ev2_add hd, ev2_mul h2, ev2_add h1, ← hu, ← hw, ← hc0,
    ← hc1, ← hα, ← hβ]
  simp only [Whir.foldClaim]
  linear_combination (ev2 M r.α * ev2 M r.u₀ + ev2 M r.α * ev2 M r.β * ev2 M r.c₀) * two_E2

/-- The claim folded by the rounds' cells, first round first. -/
def foldsCG : C2 → List RndC → BM C2
  | σ, [] => pure σ
  | σ, r :: rc => foldCG σ r >>= fun σ' ↦ foldsCG σ' rc

theorem hs_foldsCG : ∀ (rc : List RndC) (σ : C2), Hs c M (foldsCG σ rc) fun x ↦
    ∀ rs, RndsRep M rc rs → ev2 M x = Whir.foldsC rs.length rs (ev2 M σ)
  | [], σ => hs_pure fun rs hr ↦ by cases hr; rfl
  | r :: rc, σ => hs_bind (hs_foldCG σ r) fun σ' h' ↦ hs_mono (hs_foldsCG rc σ') fun x hx rs hr ↦ by
    cases hr with
    | cons hr1 hr2 =>
      rw [hx _ hr2, h' _ hr1]
      rfl

/-! ## The row check -/

/-- `x = y` asserted (`x + y = 0`). -/
def chkEqG (x y : C2) (gate : Cell) : BM Unit := g2Add x y >>= fun d ↦ g2Assert d gate

/-- Pairwise asserted equality. -/
def chkEqsG : List C2 → List C2 → Cell → BM Unit
  | x :: xs, y :: ys, gate => chkEqG x y gate >>= fun _ ↦ chkEqsG xs ys gate
  | _, _, _ => pure ()

theorem hsA_chkEqsG {gate : Cell} (hg : gate.val M = 1) : ∀ xs ys : List C2,
    HsA c M (chkEqsG xs ys gate) fun _ ↦ xs.length = ys.length → xs.map (ev2 M) = ys.map (ev2 M)
  | [], [] => hsA_pure fun _ ↦ rfl
  | [], _ :: _ => hsA_pure fun h ↦ absurd h (by simp)
  | _ :: _, [] => hsA_pure fun h ↦ absurd h (by simp)
  | x :: xs, y :: ys => by
    refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_mono (hsA_g2Assert d gate hg) fun _ h0 ↦ (show ev2 M x = ev2 M y from ?_)) fun _ hxy ↦
      hsA_mono (hsA_chkEqsG hg xs ys) fun _ h hl ↦ ?_
    · have h3 : x.val M + y.val M = 0 := by rw [← hd]; exact h0
      simp only [ev2]
      congr 1
      linear_combination h3 - fe2_add_self (y.val M)
    · simp only [List.map_cons, hxy, h (by simpa using hl)]

/-! ## The message's multilinear extension -/

theorem mleL_zero (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := 0) (fun u ↦ f (bitsToNat u)) y = f 0 := by
  simp [Whir.mleL, Whir.prodL, bitsToNat]

/-- **One variable of the multilinear extension**: the table folded by the first coordinate. -/
theorem mleL_succ (κ : ℕ) (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := κ + 1) (fun u ↦ f (bitsToNat u)) y =
      Whir.mleL (κ := κ) (fun u ↦ (1 - y.headD 0) * f (2 * bitsToNat u) +
        y.headD 0 * f (2 * bitsToNat u + 1)) y.tail := by
  have hP : ∀ (b : Bool) (u : Fin κ → Bool),
      Whir.prodL (fun i X ↦ if h : i < κ + 1 then
        (if (Fin.cons b u : Fin (κ + 1) → Bool) ⟨i, h⟩ then X else 1 - X) else 1) (κ + 1) y =
      (if b then y.headD 0 else 1 - y.headD 0) *
        Whir.prodL (fun i X ↦ if h : i < κ then (if u ⟨i, h⟩ then X else 1 - X) else 1) κ y.tail := by
    intro b u
    rw [Whir.prodL]
    congr 1
    congr 1
    funext i X
    by_cases hi : i < κ
    · rw [dif_pos (by omega : i + 1 < κ + 1), dif_pos hi]
      rfl
    · rw [dif_neg (by omega : ¬(i + 1 < κ + 1)), dif_neg hi]
  unfold Whir.mleL
  rw [Whir.sum_cube_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  beta_reduce
  rw [hP false u, hP true u, LeanVM.Protocol.Whir.Sound.bitsToNat_cons,
    LeanVM.Protocol.Whir.Sound.bitsToNat_cons]
  simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [add_comm 1 (2 * bitsToNat u)]
  ring

/-- One fold step of the table at `r`: `r·(t_{2j} + t_{2j+1}) + t_{2j}`. -/
def mleStep (z r : C2) (tab : List C2) (j : ℕ) : BM C2 :=
  g2Add (tab.getD (2 * j) z) (tab.getD (2 * j + 1) z) >>= fun d ↦ g2Mul r d (tab.getD (2 * j) z)

/-- **The multilinear extension of a table of `2^κ` cells** at `τ` (`z` a zero cell). -/
def mleG (z : C2) : ℕ → List C2 → List C2 → BM C2
  | 0, tab, _ => pure (tab.getD 0 z)
  | κ + 1, tab, τ => mapB (mleStep z (τ.headD z) tab) (List.range (2 ^ κ)) >>= fun tab' ↦
      mleG z κ tab' τ.tail

theorem hs_mleG {z : C2} (hz : z.val M = 0) : ∀ (κ : ℕ) (tab τ : List C2) (f : ℕ → E2),
    (∀ j, j < 2 ^ κ → ev2 M (tab.getD j z) = f j) →
    Hs c M (mleG z κ tab τ) fun o ↦
      ev2 M o = Whir.mleL (κ := κ) (fun u ↦ f (bitsToNat u)) (τ.map (ev2 M))
  | 0, tab, τ, f, hf => hs_pure (by rw [mleL_zero]; exact hf 0 (by norm_num))
  | κ + 1, tab, τ, f, hf => by
    have hz2 := ev2_of_zero (M := M) hz
    refine hs_bind (hs_mapB _ (fun j ↦ (τ.headD z).val M * ((tab.getD (2 * j) z).val M +
        (tab.getD (2 * j + 1) z).val M) + (tab.getD (2 * j) z).val M)
      (fun j ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
        rw [hr, hd]) _) fun tab' ht ↦ ?_
    refine hs_mono (hs_mleG hz κ tab' τ.tail (fun j ↦ (1 - (τ.map (ev2 M)).headD 0) * f (2 * j) +
      (τ.map (ev2 M)).headD 0 * f (2 * j + 1)) fun j hj ↦ ?_) fun o ho ↦ ?_
    · have hv := getD_of_map ht hj z
      have h0 := hf (2 * j) (by rw [pow_succ]; omega)
      have h1 := hf (2 * j + 1) (by rw [pow_succ]; omega)
      have hτ : (τ.map (ev2 M)).headD 0 = ev2 M (τ.headD z) := by cases τ <;> simp [hz2]
      have e : ev2 M (tab'.getD j z) = ev2 M (τ.headD z) * (ev2 M (tab.getD (2 * j) z) +
          ev2 M (tab.getD (2 * j + 1) z)) + ev2 M (tab.getD (2 * j) z) := by
        simp only [ev2, hv, FE2.toE2_add, FE2.fe2_mul_eq]
      rw [hτ, ← h0, ← h1, e]
      linear_combination (ev2 M (τ.headD z) * ev2 M (tab.getD (2 * j) z)) * two_E2
    · have htl : (τ.map (ev2 M)).tail = τ.tail.map (ev2 M) := by cases τ <;> rfl
      rw [ho, mleL_succ, htl]

/-! ## The final level -/

/-- **The final level's generator**: the rounds' cells, the scalars, the positions (`posG` on the
query group's answers), the row check (`fvG` against `fpG`, asserted pairwise), the claim folded by
the rounds, the tail sumcheck from it, the message's extension and the weight cell `wG` at the tail
point, and the terminal check `wC · m̃(τ) + claim = 0`. -/
def finGen {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2)) (wG : List RndC → List C2 → Cell → BM C2)
    (_g gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : BM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (openRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  chkEqsG fs es gate >>= fun _ ↦
  foldsCG σc rc >>= fun σf ↦
  sc2 κ (ao + t * openStride lev) σf >>= fun sr ↦
  g2Zero σc >>= fun z ↦
  mleG z κ sc sr.1 >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  g2Mul wv mv sr.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

theorem layFin_eq (nf kq t κ : ℕ) (lev : Level) (wdI g gq gT ℓ a : ℕ) :
    layFin nf kq t κ lev wdI g gq gT ℓ a = layRounds g ℓ a ++ (bl (layItems [.E nf] (a + 27 * ℓ)) ++
      ([.b (.d (a + 27 * ℓ + 2 * nf) 0)] ++ (bl (layItems [.G gq, .D kq] (a + 27 * ℓ + 2 * nf + 9)) ++
        ([.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
          bl (layItems (rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev)))))) := by
  simp only [layFin, layItems, bl, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-- **CC-8 proved**: the final level's generator re-executes `finP` with the terminal check `chkE`. -/
theorem finHar {n : ℕ} (Fv : Whir.FinIface E2 n) : FinHarStmt Fv (finGen Fv.nf Fv.t) := by
  intro fv posG fvG fpG ℓ w Pre wG hpos hfv hfp hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate c M hgate
  unfold finGen
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (hsA_pi fun rs ↦ hsA_pi fun (hr : RndsRep M (roundsCells ℓ a) rs) ↦
    hfv c M _ rs hr [] ps _ gate hgate) fun fs hfs ↦ ?_
  refine hsA_bind (hfp c M _ ps gate hgate) fun es hes ↦ ?_
  refine hsA_bind (hsA_chkEqsG hgate fs es) fun _ hEq ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_foldsCG _ σc)) fun σf hσf ↦ ?_
  refine hsA_bind (hsA_of_hs (sc2_runsSumL (M := M) hgT κ _ σf)) fun sr ⟨hsrl, hsr⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero σc)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_mleG hz κ _ sr.1
    (fun j ↦ (((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)).getD j 0)
    fun j _ ↦ ?_)) fun mv hmv ↦ ?_
  · exact ev2_getD (ev2_of_zero hz) _ j
  refine hsA_bind (hsA_pi fun (hP : Pre M) ↦ hsA_pi fun rs ↦
    hsA_pi fun (hr : RndsRep M (roundsCells ℓ a) rs) ↦ hsA_pi fun (hl : rs.length = ℓ) ↦
      hw c M hP _ rs hr hl sr.1 (hsrl.trans hwκ.symm) gate hgate) fun wv hwv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he ↦ ?_
  refine hsA_bind (hsA_g2Assert e gate hgate) fun _ hE ↦ hsA_pure ?_
  -- the program
  unfold Whir.finP
  refine runsO_bind' (layFin_eq _ _ _ _ _ _ _ _ _ _ _) (runsO_roundsP M hg ℓ a) fun rs hrs ↦ ?_
  refine runsO_bind' rfl (runsO_readFs M Fv.nf (a + 27 * ℓ)) fun s hs ↦ ?_
  refine runsO_bind' rfl (runsO_sep M (a + 27 * ℓ + 2 * Fv.nf)) fun _ _ ↦ ?_
  refine runsO_bind' rfl (runsO_ground M hgq Fv.kq (a + 27 * ℓ + 2 * Fv.nf + 9)) fun qv hqv ↦ ?_
  refine runsO_bind' rfl (runsO_query M i _ _) fun rows hrows ↦ ?_
  have hlen : rs.length = ℓ := by rw [← hrs.length_eq]; simp [roundsCells]
  have hsv : ((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M) = s := by
    rw [hs, List.map_map]
    rfl
  have hgv : Whir.fPos Fv qv = Fv.pos (fun j ↦ ev2 M (ansAt (a + 27 * ℓ + 2 * Fv.nf + 9) j)) := by
    unfold Whir.fPos
    congr 1
    funext j
    show qv.getD j 0 = _
    exact ground_ans hqv (j := j) (by omega)
  have hpp : posOf M ps = List.ofFn fun k ↦ (Whir.fPos Fv qv k : ℕ) := by rw [hps, hgv]
  have hf1 := hfs rs hrs (Whir.fPos Fv qv) hpp
  have hf2 := hes (Whir.fPos Fv qv) hpp
  have hcond : ∀ k, fv rs (Whir.fPos Fv qv) rows k =
      (Fv.fpoly s Whir.lane0).eval (Fv.dom (Whir.fPos Fv qv k)) := by
    have hl1 : fs.length = es.length := by
      have a1 := congrArg List.length hf1
      have a2 := congrArg List.length hf2
      simp only [List.length_map, List.length_ofFn] at a1 a2
      omega
    have h := hEq hl1
    rw [hf1, hf2, hsv] at h
    have h' := List.ofFn_injective h
    intro k
    rw [hrows]
    exact congrFun h' k
  rw [if_pos hcond]
  unfold Whir.chkE
  refine runsO_mono (hsr _ _ [] _) fun b hb hP hσ ↦ ?_
  have hσ' : Whir.foldsC ℓ rs σ = ev2 M σf := by rw [hσf rs hrs, hlen, hσ]
  rw [hb hσ', List.nil_append, decide_eq_true_iff, ← hwv hP rs hrs hlen]
  have hm : Whir.mleL (Whir.msgOf κ s) (sr.1.map (ev2 M)) = ev2 M mv := by
    rw [hmv, ← hsv]
    rfl
  rw [hm]
  have h0 : ev2 M wv * ev2 M mv + ev2 M sr.2 = 0 := by
    rw [← ev2_mul he, ev2_of_zero hE]
  linear_combination h0 - ev2 M sr.2 * two_E2

end Lvm6.QC

end

-- New for lvm6 (WP CC8). The glue step of the final weight cell `wFinG` (NODE §6a (ii), CC-8g of
-- `Lvm6QCFinStmt`): from a weight gadget of a level, the next level's weight gadget adds the OOD
-- term `λ·eq(z, y)` and the query terms `λ^(k+2)·∏_i ((1 − y_i) + y_i·Ŵ_i(K(p_k)))` at the point
-- `y` = the next level's fold challenges, then the tail point. The fold of an admitted (multiaffine)
-- table is evaluation (`foldsT_MA`), so the previous level's gadget is called at the longer point.

/-!
# The glue step of `wFinG` (generator and proof)

* `foldsT`, `wFolds_snd`, **`foldsT_MA`**: the folded table is the table at `α ++ y` when it is
  affine in each folded variable.
* `prodFG`, `hsA_prodFG`: a product `∏_{i<n} a_i(y_i)` (W1's `prodL`) with one factor gadget call per
  factor; `eqFac` (`1 + z_i + y_i`) and `colFac` (`1 + y_i·w_i + y_i`) in characteristic 2,
  `eqL_eq`, `colL_eq`.
* `colsG`, `hsA_colsG`: one instance per query position (the `Ŵ` gadget, the factor product, the
  power of `λ` carried as a cell).
* `glueG`; **`glueHar : WGlueStmt glueG`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## Folds of tables -/

/-- A table folded by a list of challenges, first first (W1's `foldTab`). -/
noncomputable def foldsT : List E2 → (List E2 → E2) → (List E2 → E2)
  | [], Φ => Φ
  | α :: as, Φ => foldsT as (Whir.foldTab Φ α)

theorem wFolds_snd : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (w : Whir.WtE.Wt (0 + j)),
    rs.length = j → (Whir.wFolds (m := 0) Whir.WtE j rs w).2 = foldsT (rs.map (·.α)) w.2
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (by simp)
  | _ + 1, [], _, h => absurd h (by simp)
  | j + 1, r :: rs, w, h => wFolds_snd j rs (Whir.WtE.wFold w r.α) (by simpa using h)

/-- **Folding an affine table is evaluating it.** -/
theorem foldsT_MA : ∀ (as : List E2) (Φ : List E2 → E2) (n : ℕ), Whir.MA (as.length + n) Φ →
    ∀ y, foldsT as Φ y = Φ (as ++ y)
  | [], _, _, _, _ => rfl
  | α :: as, Φ, n, h, y => by
    have h' : Whir.MA (as.length + n + 1) Φ := by
      rwa [show as.length + n + 1 = (α :: as).length + n by simp only [List.length_cons]; omega]
    show foldsT as (Whir.foldTab Φ α) y = Φ (α :: (as ++ y))
    rw [foldsT_MA as _ n (Whir.MA.fold h' α) y]
    exact (h'.1 α (as ++ y)).symm

theorem rndsRep_alpha {rc : List RndC} {rs : List (Whir.Rnd E2)} (h : RndsRep M rc rs) :
    (rc.map (·.α)).map (ev2 M) = rs.map (·.α) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.map_cons, ih]
    rw [h1.2.2.2.2.1]

/-! ## Products of affine factors -/

/-- `∏_{i<n} a_i(y_i)` (`y_i` the cells of `y`, the zero `z` past its end), one `fac` call each. -/
def prodFG (z one : C2) : (ℕ → C2 → BM C2) → ℕ → List C2 → BM C2
  | _, 0, _ => pure one
  | fac, n + 1, y => fac 0 (y.headD z) >>= fun f ↦ prodFG z one (fun j ↦ fac (j + 1)) n y.tail >>=
      fun p ↦ g2Mul f p z

theorem hsA_prodFG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (n : ℕ) (fac : ℕ → C2 → BM C2) (a : ℕ → E2 → E2),
      (∀ i x, HsA c M (fac i x) fun r ↦ ev2 M r = a i (ev2 M x)) → ∀ y : List C2,
      HsA c M (prodFG z one fac n y) fun r ↦ ev2 M r = Whir.prodL a n (y.map (ev2 M))
  | 0, _, _, _, _ => hsA_pure hone
  | n + 1, fac, a, hfac, y =>
    hsA_bind (hfac 0 (y.headD z)) fun f hf ↦
      hsA_bind (hsA_prodFG hz hone n (fun j ↦ fac (j + 1)) (fun j ↦ a (j + 1))
        (fun i x ↦ hfac (i + 1) x) y.tail) fun p hp ↦
      hsA_mono (hsA_of_hs (hs_g2Mul f p z)) fun r hr ↦ by
        have e1 : (y.map (ev2 M)).headD 0 = ev2 M (y.headD z) := by
          cases y <;> simp [ev2_of_zero hz]
        have e2 : (y.map (ev2 M)).tail = y.tail.map (ev2 M) := by cases y <;> rfl
        rw [ev2_mul hr, ev2_of_zero hz, add_zero, hf, hp]
        show _ = a 0 ((y.map (ev2 M)).headD 0) * Whir.prodL (fun j ↦ a (j + 1)) n (y.map (ev2 M)).tail
        rw [e1, e2]

theorem prodL_congr : ∀ (n : ℕ) (a b : ℕ → E2 → E2) (y : List E2),
    (∀ i < n, ∀ X, a i X = b i X) → Whir.prodL a n y = Whir.prodL b n y
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, y, h => by
    show a 0 _ * _ = b 0 _ * _
    rw [h 0 (by omega), prodL_congr n _ _ _ fun i hi X ↦ h (i + 1) (by omega) X]

/-- The OOD factor `1 + z_i + y_i` (characteristic 2: `z·y + (1 − z)(1 − y)`). -/
def eqFac (z one : C2) (zs : List C2) (i : ℕ) (x : C2) : BM C2 :=
  g2Add (zs.getD i z) x >>= fun s ↦ g2Add one s

theorem hs_eqFac {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (zs : List C2) (i : ℕ)
    (x : C2) : Hs c M (eqFac z one zs i x) fun r ↦
      ev2 M r = 1 + ((zs.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Add _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr, ev2_add hs, hone, ev2_getD (ev2_of_zero hz)]

/-- The query factor `1 + y_i·w_i + y_i` (characteristic 2: `(1 − y) + y·w`). -/
def colFac (z one : C2) (ws : List C2) (i : ℕ) (x : C2) : BM C2 :=
  g2Mul x (ws.getD i z) x >>= fun t ↦ g2Add one t

theorem hs_colFac {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ws : List C2) (i : ℕ)
    (x : C2) : Hs c M (colFac z one ws i x) fun r ↦
      ev2 M r = 1 + (ev2 M x * (ws.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Mul _ _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr, ev2_mul hs, hone, ev2_getD (ev2_of_zero hz)]

theorem eqL_eq {ν : ℕ} (zv : Fin ν → E2) (zl : List E2) (hz : zl = List.ofFn zv) (y : List E2) :
    Whir.eqL zv y = Whir.prodL (fun i X ↦ 1 + (zl.getD i 0 + X)) ν y := by
  refine prodL_congr ν _ _ y fun i hi X ↦ ?_
  rw [dif_pos hi, hz, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  linear_combination (zv ⟨i, hi⟩ * X - X - zv ⟨i, hi⟩) * two_E2

theorem colL_eq (κ x : ℕ) (wl : List E2)
    (hw : wl = (List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits x)))
    (y : List E2) :
    Whir.colL κ x y = Whir.prodL (fun i X ↦ 1 + (X * wl.getD i 0 + X)) κ y := by
  refine prodL_congr κ _ _ y fun i hi X ↦ ?_
  rw [hw, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  linear_combination (-X) * two_E2

/-! ## The query terms -/

/-- `Σ_k λ^(m+k+2)·col(x_k)`. -/
noncomputable def colsV (lam : E2) (col : ℕ → E2) : List ℕ → ℕ → E2
  | [], _ => 0
  | x :: xs, m => lam ^ (m + 2) * col x + colsV lam col xs (m + 1)

theorem colsV_ofFn (lam : E2) (col : ℕ → E2) : ∀ (t : ℕ) (f : Fin t → ℕ) (m : ℕ),
    colsV lam col (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 2) * col (f k)
  | 0, _, _ => by simp [colsV]
  | t + 1, f, m => by
    rw [List.ofFn_succ, colsV, colsV_ofFn lam col t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 2 = m + ((k.succ : Fin (t + 1)) : ℕ) + 2 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

/-- **The query terms**, one instance per position cell: `pw` the cell of `λ^(m+1)`, `λ^(m+2)`
next, the position's `Ŵ` cells from `whG`, the factor product at `y`, accumulated. -/
def colsG (z one : C2) (whG : Cell → Cell → BM (List C2)) (lam : C2) (y : List C2) (ν : ℕ)
    (gate : Cell) : List Cell → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | x :: xs, pw, acc => g2Mul pw lam z >>= fun pw' ↦ whG x gate >>= fun ws ↦
      prodFG z one (colFac z one ws) ν y >>= fun cv ↦ g2Mul pw' cv acc >>= fun acc' ↦
        colsG z one whG lam y ν gate xs pw' acc'

theorem hsA_colsG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1)
    {whG : Cell → Cell → BM (List C2)} {ν : ℕ} (hwh : WhAt ν whG) {gate : Cell}
    (hg : gate.val M = 1) (lam : C2) (y : List C2) : ∀ (xs : List Cell) (m : ℕ) (pw acc : C2),
      ev2 M pw = ev2 M lam ^ (m + 1) →
      HsA c M (colsG z one whG lam y ν gate xs pw acc) fun r ↦ ev2 M r = ev2 M acc +
        colsV (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [], _, _, _, _ => hsA_pure (by simp [colsV])
  | x :: xs, m, pw, acc, hpw =>
    hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hwh c M x gate hg) fun ws hws ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsG hz hone hwh hg lam y xs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hpw]
        ring)) fun r hr ↦ by
        have hp1 : ev2 M pw' = ev2 M lam ^ (m + 2) := by
          rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hpw]
          ring
        rw [hr, ev2_mul hacc', hp1, hcv, ← colL_eq ν _ _ hws]
        simp only [List.map_cons, colsV]
        ring

/-! ## The glue step -/

/-- **The glue step of `wFinG`**: at the point `y` = the next level's `α` cells then `τ`, the
previous level's weight cell (`wGp` at `y`), plus `λ·eq(z, y)`, plus the query terms. -/
def glueG (wGp : List RndC → List C2 → Cell → BM C2) (whG : Cell → Cell → BM (List C2))
    (rcP : List RndC) (oc : TailOutC) (rc : List RndC) (τ : List C2) (gate : Cell) : BM C2 :=
  let y := rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  g2Zero oc.lam >>= fun z ↦ g2Const 1 z >>= fun one ↦
  prodFG z one (eqFac z one oc.z) oc.z.length y >>= fun ev ↦
  g2Mul oc.lam ev pv >>= fun acc ↦
  colsG z one whG oc.lam y oc.z.length gate oc.ps oc.lam acc

/-- **CC-8g proved**: the glue step builds the next level's weight gadget. -/
theorem glueHar : WGlueStmt glueG := by
  intro κ' ℓ' ko t h ℓ hκ w Pre wGp whG hwok hwp hwh rcP rs oc o hlenP c M hpre rc rs' hr' hl' τ
    hτ gate hgate
  obtain ⟨hP, hrP, hoc⟩ := hpre
  obtain ⟨_, hzs, _, hps, hlam, _⟩ := hoc
  have hν : oc.z.length = ko + 1 := by simpa using congrArg List.length hzs
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  unfold glueG
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = κ' := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
    omega
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone ↦ ?_
  have hone' : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X ↦ 1 + ((oc.z.map (ev2 M)).getD i 0 + X)) (fun i x ↦ hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc hacc ↦ ?_
  have hwh' : WhAt oc.z.length whG := by rw [hν]; exact hwh
  refine hsA_mono (hsA_colsG hz hone' hwh' hgate oc.lam _ oc.ps 0 oc.lam acc (by simp))
    fun r hr ↦ ?_
  -- the table side
  have hma : Whir.MA ((rs'.map (·.α)).length + κ')
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o).2 := by
    rw [List.length_map, hl']
    exact (Whir.hglue_E hκ w hwok rs o).2
  rw [wFolds_snd ℓ' rs' _ hl', foldsT_MA _ _ κ' hma, hr, ev2_mul hacc, hev, hpv, ← hY]
  have hps' : oc.ps.map (fun x ↦ kToNat (kv M x)) = List.ofFn fun k ↦ (o.ps k : ℕ) := hps
  rw [hps', colsV_ofFn, hν, ← eqL_eq o.z _ hzs, hlam]
  show _ = _ + o.lam * _ + _
  simp only [Nat.zero_add]
  ring

end Lvm6.QC

end

section
-- Lvm6QCVals
section
-- Lvm6QCPos
-- New for lvm6 (WP CC). The deployed position gadget (CC-3a): the draw lanes decomposed into
-- asserted bits, the positions `K(p)` as sums of powers of `x` over those bits (W1's `posE2`).

/-!
# Positions from the draws' bits (generator and proof of `PosE2Stmt`)

`posGen B h c kq t ds gate`: `128·(kq + 1)` bit cells at `B, B + 1, …` (draw `j`'s lane 0 at
`B + 128j`, lane 1 at `B + 128j + 64`), each asserted `b·b + b = 0` (so `b ∈ {0, 1}`); each lane
asserted equal to `Σ_{z<64} x^z·b_z` (`laneG`); position `k` is the cell `Σ_{z<h} x^z·b_{off+z}`,
`off = 128·(k / c) + h·(k mod c)` (`posCell`). Rows: `2` per bit, `64 + 1` per lane, `h + 1` per
position. The bits of a word are unique (`rep_injective`: `x^0 … x^63` is a basis, from
`K.eq_sum_bits` and `|K| = 2^64`), so the cells are the digits of `e2Nat` and hold `K(p)`.
**`posE2Har B : PosE2Stmt (posGen B)`** for every base `B` (NODE places the bit cells).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Finset

/-! ## Words and their bits -/

/-- The word with bits `b`: `Σ_{i<64} b_i·x^i`. -/
def rep (b : Fin 64 → Bool) : K := ∑ i : Fin 64, if b i then g ^ (i : ℕ) else 0

/-- The bits of a word. -/
def bitsK (a : K) : Fin 64 → Bool := fun i ↦ a.toBitVec.getLsbD i

theorem rep_bitsK (a : K) : rep (bitsK a) = a := (Ring.K.eq_sum_bits a).symm

theorem bitsK_injective : Function.Injective bitsK := fun a b h ↦
  BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ congrFun h ⟨i, hi⟩)

theorem bitsK_bijective : Function.Bijective bitsK := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bitsK_injective, ?_⟩
  rw [card_K6]
  simp

theorem bitsK_rep (b : Fin 64 → Bool) : bitsK (rep b) = b := by
  obtain ⟨a, rfl⟩ := bitsK_bijective.2 b
  rw [rep_bitsK]

theorem bitsK_ofBits (d z : ℕ) (hz : z < 64) : bitsK (K.ofBits d) ⟨z, hz⟩ = d.testBit z := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.getLsbD z = _
  rw [BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat]
  simp [hz]

theorem kToNat_ofBits {d : ℕ} (hd : d < 2 ^ 64) : kToNat (K.ofBits d) = d := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.toNat = d
  rw [BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

/-- **A sum of powers of `x` over `0/1` values** is the word with those bits. -/
theorem sum_bits_eq_rep {m : ℕ} (hm : m ≤ 64) (T : ℕ → K) (hT : ∀ z < m, T z = 0 ∨ T z = 1) :
    ∑ z ∈ range m, g ^ z * T z = rep fun i ↦ decide ((i : ℕ) < m) && decide (T i = 1) := by
  unfold rep
  rw [← Finset.sum_range (fun i ↦ if (decide (i < m) && decide (T i = 1)) = true then g ^ i else 0),
    ← Finset.sum_range_add_sum_Ico _ hm,
    Finset.sum_eq_zero (s := Ico m 64) fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      simp [show ¬ i < m by omega], add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z < m := Finset.mem_range.mp hz
  rcases hT z hz' with h | h <;> simp [h, hz']

/-! ## Facts on `FK` -/

theorem fk_eq_of_add {a b : FK} (h : a + b = 0) : a = b :=
  calc a = a + (b + b) := by rw [fk_add_self, add_zero]
    _ = (a + b) + b := by ring
    _ = b := by rw [h, zero_add]

theorem k_one_add_one : (1 : K) + 1 = 0 := by
  rw [← FK.toBF64_one, ← FK.toBF64_add, fk_add_self, FK.toBF64_zero]

theorem fk_bool {b : FK} (h : b * b + b = 0) : FK.toBF64 b = 0 ∨ FK.toBF64 b = 1 := by
  have h' : FK.toBF64 b * (FK.toBF64 b + 1) = 0 := by
    rw [mul_add, mul_one, ← FK.toBF64_mul, ← FK.toBF64_add, h, FK.toBF64_zero]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right
    calc FK.toBF64 b = FK.toBF64 b + (1 + 1) := by rw [k_one_add_one, add_zero]
      _ = (FK.toBF64 b + 1) + 1 := by ring
      _ = 1 := by rw [h1, zero_add]

theorem toBF64_sum (s : Finset ℕ) (f : ℕ → FK) :
    FK.toBF64 (∑ i ∈ s, f i) = ∑ i ∈ s, FK.toBF64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FK.toBF64_add, ih]

theorem toBF64_gpow : ∀ z : ℕ, FK.toBF64 (Build.gpow z) = g ^ z
  | 0 => by rw [Build.gpow, pow_zero, FK.toBF64_one, pow_zero]
  | z + 1 => by
    rw [Build.gpow, pow_succ, FK.toBF64_mul, ← Build.gpow, toBF64_gpow z, pow_succ]
    rfl

theorem ofK_zero : FE.ofK 0 = 0 := rfl

/-! ## Gadgets -/

variable {c : Ctx} {M : Mem}

theorem hsA_assert0 {a gate : Cell} (hg : gate.val M = 1) :
    HsA c M (assert0 a gate) fun _ ↦ a.val M = 0 := by
  intro p _ ha
  have := assert0_spec ha
  rwa [hg, one_mul] at this

/-- `b·b + b`, asserted `0`. -/
def boolG (x gate : Cell) : BM Unit := mulAdd .K x x x >>= fun m ↦ assert0 m gate

theorem hsA_boolG {n : ℕ} {gate : Cell} (hg : gate.val M = 1) :
    HsA c M (boolG (kc n) gate) fun _ ↦ M.k n * M.k n + M.k n = 0 :=
  hsA_bind (hsA_of_hs (hs_mulAdd .K (kc n) (kc n) (kc n))) fun m hm ↦
    hsA_mono (hsA_assert0 hg) fun _ h ↦ by
      rw [hm] at h
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add] at h
      exact Build.ofK_inj (h.trans ofK_zero.symm)

/-- The bit cells `B … B + n − 1`, each asserted `0/1`. -/
def boolsG (B : ℕ) (gate : Cell) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => boolsG B gate n >>= fun _ ↦ boolG (kc (B + n)) gate

theorem hsA_boolsG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) : ∀ n,
    HsA c M (boolsG B gate n) fun _ ↦ ∀ i < n, M.k (B + i) * M.k (B + i) + M.k (B + i) = 0
  | 0 => hsA_pure fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | n + 1 => hsA_bind (hsA_boolsG hg n) fun _ h₁ ↦ hsA_mono (hsA_boolG hg) fun _ h₂ i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h₁ i h
      · exact h₂

/-- `acc + Σ_{z<m} x^z·b_{base+z}`. -/
def sumG (B base : ℕ) (acc : Cell) : ℕ → BM Cell
  | 0 => pure acc
  | m + 1 => sumG B base acc m >>= fun a ↦ lin .K (Build.gpow m) 0 a (kc (B + base + m))

theorem hs_sumG (B base : ℕ) (acc : Cell) : ∀ m,
    Hs c M (sumG B base acc m) fun r ↦
      r.val M = acc.val M + FE.ofK (∑ z ∈ range m, Build.gpow z * M.k (B + base + z))
  | 0 => hs_pure (by rw [Finset.sum_range_zero, ofK_zero, add_zero])
  | m + 1 => hs_bind (hs_sumG B base acc m) fun a ha ↦
      hs_mono (hs_lin .K (Build.gpow m) 0 a (kc (B + base + m))) fun r hr ↦ by
        rw [hr, ha, Cell.val_K, ← Build.ofK_mul, ofK_zero, add_zero, Finset.sum_range_succ, Build.ofK_add,
          add_assoc]

/-- A lane asserted equal to its bits' word. -/
def laneG (B base : ℕ) (lane gate : Cell) : BM Unit :=
  sumG B base lane 64 >>= fun a ↦ assert0 a gate

theorem hsA_laneG {B base : ℕ} {lane gate : Cell} (hg : gate.val M = 1) :
    HsA c M (laneG B base lane gate) fun _ ↦
      kv M lane = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hsA_bind (hsA_of_hs (hs_sumG B base lane 64)) fun a ha ↦ hsA_mono (hsA_assert0 hg) fun _ h ↦ by
    rw [ha] at h
    have h0 : (lane.val M).c₀ + ∑ z ∈ range 64, Build.gpow z * M.k (B + base + z) = 0 := congrArg FE.c₀ h
    rw [kv, fk_eq_of_add h0, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]

/-- A position cell: `Σ_{z<h} x^z·b_{base+z}` (from a zero `b_B + b_B`). -/
def posCell (B base h : ℕ) : BM Cell := lin .K 1 0 (kc B) (kc B) >>= fun z ↦ sumG B base z h

theorem hs_posCell (B base h : ℕ) :
    Hs c M (posCell B base h) fun r ↦
      kv M r = ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hs_bind (hs_lin .K 1 0 (kc B) (kc B)) fun z hz ↦ hs_mono (hs_sumG B base z h) fun r hr ↦ by
    have hz0 : (z.val M).c₀ = 0 := by
      rw [hz]
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add]
      show M.k B + 1 * M.k B + 0 = 0
      rw [one_mul, add_zero, fk_add_self]
    have : (r.val M).c₀ = (z.val M).c₀ + ∑ z ∈ range h, Build.gpow z * M.k (B + base + z) :=
      congrArg FE.c₀ hr
    rw [kv, this, hz0, zero_add, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]

/-- The draw cells as a function of `ℕ`. -/
def dsAt {kq : ℕ} (ds : Fin (kq + 1) → C2) (j : ℕ) : C2 :=
  if hj : j < kq + 1 then ds ⟨j, hj⟩ else default

/-- Draws `0 … n − 1`: lane 0 on bits `128j …`, lane 1 on bits `128j + 64 …`. -/
def lanesG (B : ℕ) (gate : Cell) (dd : ℕ → C2) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => lanesG B gate dd n >>= fun _ ↦ laneG B (128 * n) (dd n).re gate >>= fun _ ↦
      laneG B (128 * n + 64) (dd n).im gate

theorem hsA_lanesG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) (dd : ℕ → C2) : ∀ n,
    HsA c M (lanesG B gate dd n) fun _ ↦ ∀ j < n,
      kv M (dd j).re = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + 128 * j + z)) ∧
      kv M (dd j).im = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + (128 * j + 64) + z))
  | 0 => hsA_pure fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | n + 1 => hsA_bind (hsA_lanesG hg dd n) fun _ h₁ ↦ hsA_bind (hsA_laneG hg) fun _ h₂ ↦
      hsA_mono (hsA_laneG hg) fun _ h₃ j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h₁ j h
        · exact ⟨h₂, h₃⟩

/-- Positions `0 … t − 1`. -/
def posCells (B h c : ℕ) : ℕ → BM (List Cell)
  | 0 => pure []
  | t + 1 => posCells B h c t >>= fun ps ↦ posCell B (128 * (t / c) + h * (t % c)) h >>= fun p ↦
      pure (ps ++ [p])

theorem hs_posCells (B h cc : ℕ) : ∀ t,
    Hs c M (posCells B h cc t) fun ps ↦ ps.map (kv M) = (List.range t).map fun k ↦
      ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + (128 * (k / cc) + h * (k % cc)) + z))
  | 0 => hs_pure rfl
  | t + 1 => hs_bind (hs_posCells B h cc t) fun ps hps ↦ hs_bind (hs_posCell B _ h) fun p hp ↦
      hs_pure (by rw [List.map_append, hps, List.range_succ, List.map_append]; simp [hp])

/-- **The deployed position gadget** with its bit cells from `B`. -/
def posGen (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : BM (List Cell) :=
  boolsG B gate (128 * (kq + 1)) >>= fun _ ↦ lanesG B gate (dsAt ds) (kq + 1) >>= fun _ ↦
    posCells B h c t

/-! ## The digits -/

/-- A lane's bits are the asserted bits. -/
theorem lane_bits {T : ℕ → K} {w : K} (hT : ∀ z < 64, T z = 0 ∨ T z = 1)
    (hw : w = ∑ z ∈ range 64, g ^ z * T z) (z : ℕ) (hz : z < 64) :
    (kToNat w).testBit z = decide (T z = 1) := by
  have hrep := congrArg bitsK (hw.trans (sum_bits_eq_rep le_rfl T hT))
  rw [bitsK_rep] at hrep
  have := congrFun hrep ⟨z, hz⟩
  simp only [bitsK] at this
  show w.toBitVec.toNat.testBit z = _
  rw [BitVec.testBit_toNat, this]
  simp [hz]

/-- **A position's digit**: the asserted bits of its draw. -/
theorem digit_eq {h off : ℕ} {T : ℕ → K} (hT : ∀ z < 128, T z = 0 ∨ T z = 1) {re im : K}
    (hre : re = ∑ z ∈ range 64, g ^ z * T z) (him : im = ∑ z ∈ range 64, g ^ z * T (64 + z))
    (hh : h ≤ 64) (hoff : off + h ≤ 128) :
    kToNat (∑ z ∈ range h, g ^ z * T (off + z)) =
      (kToNat re + 2 ^ 64 * kToNat im) / 2 ^ off % 2 ^ h := by
  set N := kToNat re + 2 ^ 64 * kToNat im
  set d := N / 2 ^ off % 2 ^ h
  have hd : d < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hh)
  have hNbit : ∀ n < 128, N.testBit n = decide (T n = 1) := by
    intro n hn
    have hre' := lane_bits (fun z hz ↦ hT z (by omega)) hre
    have him' := lane_bits (T := fun z ↦ T (64 + z)) (fun z hz ↦ hT (64 + z) (by omega)) him
    have hN : N = 2 ^ 64 * kToNat im + kToNat re := by simp only [N]; ring
    rw [hN, Nat.testBit_two_pow_mul_add _ (show LeanVM.Protocol.Verifier.kToNat re < 2 ^ 64 from
      re.toBitVec.isLt)]
    split_ifs with h64
    · exact hre' n h64
    · rw [him' (n - 64) (by omega), show 64 + (n - 64) = n by omega]
  rw [← kToNat_ofBits hd]
  congr 1
  rw [sum_bits_eq_rep hh (fun z ↦ T (off + z)) (fun z hz ↦ hT _ (by omega)), ← rep_bitsK (K.ofBits d)]
  congr 1
  funext i
  rw [bitsK_ofBits d i i.isLt]
  simp only [d, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : (i : ℕ) < h
  · rw [show (i : ℕ) + off = off + i by omega, hNbit (off + i) (by omega)]
    try simp [hi]
  · simp [hi]

/-- **CC-3a proved**: the gadget computes W1's deployed positions, for every bit base `B`. -/
theorem posE2Har (B : ℕ) : PosE2Stmt (posGen B) := by
  intro h c kq t hc ht hch hh cc M ds gate hg
  refine hsA_bind (hsA_boolsG hg _) fun _ hb ↦ hsA_bind (hsA_lanesG hg (dsAt ds) _) fun _ hl ↦
    hsA_of_hs (hs_mono (hs_posCells B h c t) fun ps hps ↦ ?_)
  set T : ℕ → K := fun i ↦ FK.toBF64 (M.k (B + i)) with hTdef
  have hT : ∀ i < 128 * (kq + 1), T i = 0 ∨ T i = 1 := fun i hi ↦ fk_bool (hb i hi)
  have hlen : ps.length = t := by simpa using congrArg List.length hps
  unfold posOf
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hj : k / c < kq + 1 := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have hpk : kv M ps[k] = ∑ z ∈ range h, g ^ z * T (128 * (k / c) + (h * (k % c) + z)) := by
    have e := congrArg (fun l ↦ l[k]?) hps
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_range hk, Option.map_some, Option.some.injEq] at e
    rw [e]
    exact Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega
  have hkc : h * (k % c) + h ≤ 128 := by
    have := Nat.mod_lt k hc
    calc h * (k % c) + h = h * (k % c + 1) := by ring
      _ ≤ h * c := Nat.mul_le_mul_left _ this
      _ ≤ 128 := by rw [Nat.mul_comm]; exact hch
  obtain ⟨hre, him⟩ := hl (k / c) hj
  have hT' : ∀ z < 128, T (128 * (k / c) + z) = 0 ∨ T (128 * (k / c) + z) = 1 :=
    fun z hz ↦ hT _ (by nlinarith)
  have hd := digit_eq (T := fun z ↦ T (128 * (k / c) + z)) hT'
    (re := kv M (dsAt ds (k / c)).re) (im := kv M (dsAt ds (k / c)).im)
    (hre.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega))
    (him.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega)) hh hkc
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [hpk, hd]
  simp only [Whir.posE2, Whir.e2Nat, dsAt, dif_pos hj, ← pow_mul]
  rfl

end Lvm6.QC

end

-- New for lvm6 (WP CCV). The deployed value gadget of a mid level (CC-3b): each opened row's lanes
-- folded at the domain point `K(p)` by the level's rounds, minus the high part `Ŵ_κ·Σ hi_s X_s`
-- at `K(p)` (W1's `valsE`), with the subspace polynomials by their recurrence (LvmNovelBasis's
-- `vanishingAt_succ`), never by their product.

/-!
# The opened values at a mid level (generator and proof of `ValsEStmt`)

Exported for CC-8 (the final level's `fvE` check uses the same fold and the same tables):

* `cW i = W_i(e_i)` (a `K` constant, from the table `wRow` of `W_i(e_j)` by the recurrence
  `W_{i+1}(y) = W_i(y)·(W_i(y) + W_i(e_i))`; `cW_eq`); generation computes `≈ i²` products of `K`
  and one inversion per constant, the circuit none.
* `wConsts z n`: the class constants `W_i(e_i)`, `W_i(e_i)⁻¹` (`i < n`) as cells (`ConstsOK`).
* `vChain z cs (n − 1) 0 x`: the cells `W_0(a) … W_{n−1}(a)` from the point cell `x = a`
  (`w ↦ w·(w + W_i(e_i))`, 2 twin pairs a step; `hs_vChain`); `nStep`: `Ŵ_i(a) = W_i(a)·W_i(e_i)⁻¹`
  (1 twin pair, the inverse a constant cell: no free cell, no assertion); `novG`: `X_s(a)` as the
  product of `Ŵ_i(a)` over the bits of `s` (`hs_novG`).
* `foldG z x j rc ls`: the lanes `ls` (`2^j` cells) folded by the rounds `rc` at `x`
  (`L'(u) = L(2u+1) + (α + β·x)·L(2u)`, a zero round past the end of `rc`; `hs_foldG`), against
  `foldN` and W1's `foldRowE` (`foldRowE_nat`).
* `laneC`, `lanesC`: lane `s` of an opened row as a cell pair (level 0: `⟨word 63 − s, 0⟩`; else
  `⟨word 2s, word 2s + 1⟩`; a zero word or a short row reads the zero cell).
* **Instance class** (PHI-decision §3.2 item 4): `valsPre` (once per level: zero, one, constants),
  then `valAt` (**one call per opened row**, all constants entering as the prelude's cells, the
  row's words and the position as external cells; `hs_valAt`); **`valsGen`** = prelude + one
  instance per position; **`valsEHar : ValsEStmt valsGen`**.

Rows per position: `2n + n` twin pairs for the tables (`n = max (κ + 1) ℓ`), `≤ ℓ·(bits + 1)` for the
novel values, `ℓ + 1` for the high part, `2^ℓ − 1 + ℓ` for the fold, `1` for the difference.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

/-! ## The subspace polynomials' constants -/

/-- One step of the recurrence: `y ↦ y·(y + c)`. -/
def wMul (c y : K) : K := y * (y + c)

/-- The next table row from row `i` (`c = W_i(e_i)` computed once, not per entry). -/
def wStep (i : ℕ) (r : List K) : List K := r.map (wMul (r.getD i 0))

/-- The table row `W_i(e_j)`, `j < n`, by the recurrence (level `0`: `e_j`). LAY4: one recursive call per level
(`wStep`); the earlier text re-evaluated `wRow n i` inside the map's function, `n^i` calls. -/
def wRow (n : ℕ) : ℕ → List K
  | 0 => (List.range n).map basisVec
  | i + 1 => wStep i (wRow n i)

theorem length_wRow (n : ℕ) : ∀ i, (wRow n i).length = n
  | 0 => by simp [wRow]
  | i + 1 => by simp [wRow, wStep, length_wRow n i]

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (e : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j e = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem vanishingAt_zero_idx (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]

theorem wRow_getD (n : ℕ) : ∀ i, i ≤ n → ∀ j < n, (wRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [wRow, getD_map_lt _ _ 0 _ (by simpa using hj), vanishingAt_zero_idx]
    simp [List.getD_eq_getElem?_getD, hj]
  | i + 1, hi, j, hj => by
    rw [wRow, wStep, getD_map_lt _ _ 0 _ (by rw [length_wRow]; exact hj), wMul, wRow_getD n i (by omega) j hj,
      wRow_getD n i (by omega) i (by omega), vanishingAt_succ]
    ring

/-- **`W_i(e_i)`**, from the table (no product over the subspace). -/
def cW (i : ℕ) : K := (wRow (i + 1) i).getD i 0

theorem cW_eq (i : ℕ) : cW i = vanishingAt i (basisVec i) := wRow_getD (i + 1) i (by omega) i (by omega)

/-! ## Values in `E2` -/

variable {c : Ctx} {M : Mem}

theorem hs2_prod {z : C2} (hz : ev2 M z = 0) : ∀ (acc : C2) (xs : List C2),
    Hs c M (g2Prod z acc xs) (fun r ↦ ev2 M r = ev2 M acc * (xs.map (ev2 M)).prod)
  | acc, [] => hs_pure (by simp)
  | acc, x :: xs => hs_bind (hs2_mul acc x z) fun s hs ↦ hs_mono (hs2_prod hz s xs) fun r hr ↦ by
    rw [hr, hs, hz, add_zero, List.map_cons, List.prod_cons, mul_assoc]

/-- A cell pair's value is its two words. -/
theorem ev2_mk (a b : Cell) : ev2 M ⟨a, b⟩ = (⟨kv M a, kv M b⟩ : E2) := rfl

theorem algebraMap_E2 (w : K) : algebraMap K E2 w = (⟨w, 0⟩ : E2) := rfl

theorem kv_re_zero {z : C2} (hz : ev2 M z = 0) : kv M z.re = 0 := congrArg QuadraticAlgebra.re hz

theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ## The tables `W_i(a)`, `Ŵ_i(a)`, `X_s(a)` -/

/-- A `K` constant as a cell pair (from a zero `z`). -/
def kConst (w : K) (z : C2) : BM C2 := g2Const (FE2.ofK (FK.ofBF64 w)) z

theorem hs_kConst (w : K) (z : C2) : Hs c M (kConst w z) fun r ↦ ev2 M r = algebraMap K E2 w :=
  hs_mono (hs_g2Const _ z) fun _ hr ↦ by
    rw [ev2, hr, FE2.toE2_ofK, FK.toBF64_ofBF64]
    rfl

/-- **The class constants** `W_i(e_i)` and `W_i(e_i)⁻¹`, `i < n`, as cells (from a zero `z`). -/
def wConsts (z : C2) (n : ℕ) : BM (List C2 × List C2) :=
  mapB (fun i ↦ kConst (cW i) z) (List.range n) >>= fun cs ↦
    mapB (fun i ↦ kConst (cW i)⁻¹ z) (List.range n) >>= fun ci ↦ pure (cs, ci)

/-- The constants' cells hold `W_i(e_i)` and its inverse. -/
def ConstsOK (M : Mem) (z : C2) (n : ℕ) (k : List C2 × List C2) : Prop :=
  ∀ i < n, ev2 M (k.1.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i)) ∧
    ev2 M (k.2.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹

theorem hs_wConsts {z : C2} (hz : ev2 M z = 0) (n : ℕ) : Hs c M (wConsts z n) (ConstsOK M z n) :=
  hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)) _ fun i _ ↦ hs_kConst _ z) fun cs hcs ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)⁻¹) _ fun i _ ↦ hs_kConst _ z) fun ci hci ↦
      hs_pure fun i hi ↦ ⟨by rw [ev2_getDz hcs hz, getD_range_map _ _ hi, cW_eq],
        by rw [ev2_getDz hci hz, getD_range_map _ _ hi, cW_eq]⟩

/-- One step `w ↦ w·(w + W_i(e_i))` (`W_{i+1}(a)` from `W_i(a)`; `cc` the constant's cell). -/
def vStep (z cc w : C2) : BM C2 := g2Add w cc >>= fun s ↦ g2Mul w s z

/-- `W_i(a), …, W_{i+m}(a)` from the cell `w` of `W_i(a)` (`cs` the constants' cells). -/
def vChain (z : C2) (cs : List C2) : ℕ → ℕ → C2 → BM (List C2)
  | 0, _, w => pure [w]
  | m + 1, i, w => vStep z (cs.getD i z) w >>= fun w' ↦ vChain z cs m (i + 1) w' >>= fun ws ↦
      pure (w :: ws)

theorem hs_vStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (cc w : C2)
    (hc : ev2 M cc = algebraMap K E2 (vanishingAt i (basisVec i)))
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (vStep z cc w) fun r ↦ ev2 M r = algebraMap K E2 (vanishingAt (i + 1) a) :=
  hs_bind (hs2_add w cc) fun s hs ↦ hs_mono (hs2_mul w s z) fun r hr ↦ by
    rw [hr, hs, hz, hw, hc, vanishingAt_succ]
    simp only [map_add, map_mul, map_pow]
    ring

theorem hs_vChain {z : C2} (hz : ev2 M z = 0) (cs : List C2) (N : ℕ)
    (hcs : ∀ i < N, ev2 M (cs.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))) (a : K) :
    ∀ (m i : ℕ) (w : C2), i + m ≤ N → ev2 M w = algebraMap K E2 (vanishingAt i a) →
    Hs c M (vChain z cs m i w) fun ws ↦
      ∀ j ≤ m, ev2 M (ws.getD j z) = algebraMap K E2 (vanishingAt (i + j) a)
  | 0, _, _, _, hw => hs_pure fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa using hw
  | m + 1, i, w, hm, hw => hs_bind (hs_vStep hz i a _ w (hcs i (by omega)) hw) fun w' hw' ↦
    hs_bind (hs_vChain hz cs N hcs a m (i + 1) w' (by omega) hw') fun ws hws ↦ hs_pure fun j hj ↦ by
      rcases j with _ | j
      · simpa using hw
      · rw [List.getD_cons_succ, hws j (by omega), show i + 1 + j = i + (j + 1) by omega]

/-- `Ŵ_i(a) = W_i(a)·W_i(e_i)⁻¹` (`ci` the inverse's cell). -/
def nStep (z ci w : C2) : BM C2 := g2Mul w ci z

theorem hs_nStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (ci w : C2)
    (hc : ev2 M ci = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹)
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (nStep z ci w) fun r ↦ ev2 M r = algebraMap K E2 (normVanishingAt i a) :=
  hs_mono (hs2_mul w ci z) fun r hr ↦ by
    rw [hr, hz, hw, hc, normVanishingAt, map_mul, add_zero]

/-- `X_s(a)`: the product of `Ŵ_i(a)` over the bits `i < 64` of `s` (`one` a one). -/
def novG (z one : C2) (nws : List C2) (s : ℕ) : BM C2 :=
  g2Prod z one (((List.range 64).filter fun i ↦ s.testBit i).map fun i ↦ nws.getD i z)

theorem prod_range_list {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ n,
    ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, prod_range_list f n]
    simp

theorem sum_range_list {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∀ n,
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_list f n]
    simp

theorem prod_map_ite_filter {R : Type} [CommMonoid R] (b : ℕ → Bool) (g : ℕ → R) : ∀ l : List ℕ,
    (l.map fun i ↦ if b i then g i else 1).prod = ((l.filter b).map g).prod
  | [] => rfl
  | x :: l => by
    by_cases h : b x <;> simp [h, prod_map_ite_filter b g l]

theorem hs_novG {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      exact hn i (lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.ge_two_pow_of_testBit hb) hs.le))
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]

/-! ## The fold -/

/-- **The fold on `ℕ`-indexed lanes**: `j` rounds, the low bit first. -/
def foldN (x : E2) : ℕ → List (Whir.Rnd E2) → (ℕ → E2) → ℕ → E2
  | 0, _, F => F
  | j + 1, rs, F => foldN x j rs.tail fun u ↦
      F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u)

theorem bitsToNat_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.cons b u : Fin (n + 1) → Bool) = 2 * bitsToNat u + b.toNat := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **W1's `foldRowE` on lanes read by index** is `foldN`. -/
theorem foldRowE_nat (x : E2) {m : ℕ} : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (u : Fin m → Bool),
    Whir.foldRowE x j rs (fun v : Fin (m + j) → Bool ↦ F (bitsToNat v)) u = foldN x j rs F (bitsToNat u)
  | 0, _, _, _ => rfl
  | j + 1, rs, F, u => by
    refine Eq.trans ?_ (foldRowE_nat x j rs.tail (fun n ↦
      F (2 * n + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * n)) u)
    show Whir.foldRowE x j rs.tail _ u = _
    congr 1
    funext v
    simp only [bitsToNat_cons, Bool.toNat_true, Bool.toNat_false, add_zero]

/-- A zero round. -/
def zR (z : C2) : RndC := ⟨z, z, z, z, z, z⟩

/-- **The lanes `ls` (`2^j` cells) folded by `j` rounds** of `rc` at `x` (a zero round past its end). -/
def foldG (z x : C2) : ℕ → List RndC → List C2 → BM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α >>= fun cc ↦
      mapB (fun u ↦ g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z)) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldG z x j rc.tail ls'

theorem rnds_head {z : C2} (hz : ev2 M z = 0) {rc : List RndC} {rs : List (Whir.Rnd E2)}
    (h : RndsRep M rc rs) :
    ev2 M (rc.headD (zR z)).α = (rs.headD default).α ∧ ev2 M (rc.headD (zR z)).β = (rs.headD default).β ∧
      RndsRep M rc.tail rs.tail := by
  unfold RndsRep at h
  cases h with
  | nil => exact ⟨hz, hz, List.Forall₂.nil⟩
  | cons h₁ h₂ =>
    obtain ⟨-, -, -, -, h5, h6⟩ := h₁
    exact ⟨h5, h6, h₂⟩

theorem hs_foldG {z : C2} (hz : ev2 M z = 0) (x : C2) : ∀ (j : ℕ) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs → ∀ (ls : List C2) (F : ℕ → E2),
    (∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n) →
    Hs c M (foldG z x j rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) j rs F 0
  | 0, _, _, _, ls, F, hF => hs_pure (hF 0 (by norm_num))
  | j + 1, rc, rs, hrep, ls, F, hF => by
    obtain ⟨ha, hb, ht⟩ := rnds_head hz hrep
    refine hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_bind (hs2_mapB _
      (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) _ fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
      fun ls' hls' ↦ hs_mono (hs_foldG hz x j rc.tail rs.tail ht ls'
        (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) fun n hn ↦ ?_) fun r hr ↦ ?_
    · have hu' := List.mem_range.mp hu
      rw [hr, hF (2 * u) (by rw [pow_succ]; omega), hF (2 * u + 1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hls' hz, getD_range_map _ _ hn]
    · rw [hr]
      exact congrArg (fun G ↦ foldN (ev2 M x) j rs.tail G 0) (funext fun u ↦ by rw [hcc, ha, hb]; ring)

/-! ## Lanes of an opened row -/

/-- A row entry's cell: the lane's word, or the zero cell. -/
def entC (zk : Cell) : Option ℕ → Cell
  | none => zk
  | some a => kc a

/-- **Lane `s` of an opened row** (level 0: `⟨word (Whir.rowIdx s), 0⟩`; else `⟨word 2s, word 2s + 1⟩`). -/
def laneC (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (Whir.rowIdx s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩

/-- The `2^ℓ` lanes of an opened row. -/
def lanesC (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC zz zk r)

theorem kv_entC {zk : Cell} (hzk : kv M zk = 0) : ∀ o, kv M (entC zk o) = lw M o
  | none => hzk
  | some _ => rfl

theorem getD_rowsOf (r : List (Option ℕ)) (j : ℕ) : (r.map (lw M)).getD j 0 = lw M (r.getD j none) := by
  rw [show (0 : K) = lw M none from rfl, List.getD_map]

theorem ev2_laneC {zk : Cell} (hzk : kv M zk = 0) (zz : Bool) (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneC zz zk r s) = Whir.laneVal zz (r.map (lw M)) s := by
  cases zz
  · simp only [laneC, Whir.laneVal, Bool.false_eq_true, ite_false, ev2_mk, kv_entC hzk, getD_rowsOf]
  · simp only [laneC, Whir.laneVal, ite_true, ev2_mk, kv_entC hzk, getD_rowsOf, hzk, algebraMap_E2]

/-! ## One position (the instance), every position (the class) -/

/-- **The value at one position**, one instance of the class: `pc` a `K` cell holding `a = K(p)`, `r`
its opened row; `z`, `one`, the constants' cells `cs`, `ci` and the cells `rc`, `hi` are the class's
inputs (no constant inside). The row's lanes folded at `a` by `rc`, plus (characteristic 2) the high
part `Ŵ_κ(a)·Σ_{s<ℓ} hi_s X_s(a)`. -/
def valAt (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC) (hi : List C2)
    (pc : Cell) (r : List (Option ℕ)) : BM C2 :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv

/-- **The class prelude**: a zero and a one (from the gate's cell), the constants `W_i(e_i)^{±1}`,
`i < max (κ + 1) ℓ`. -/
def valsPre (κ ℓ : ℕ) (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z, one, k)

/-- **The deployed value gadget**: the prelude, then one `valAt` instance per position cell `ps[k]`
with the row `rows[k]` (`[]` past the end). No assertions, no free cells. -/
def valsGen (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAt e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)

/-- The value `valAt` computes. -/
noncomputable def valOf (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K)
    (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (Whir.laneVal zz row) 0 +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum

theorem hs_valsPre (κ ℓ : ℕ) (gate : Cell) :
    Hs c M (valsPre κ ℓ gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 (max (κ + 1) ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

/-- **One instance computes `valOf`.** -/
theorem hs_valAt {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAt z one k zz ℓ κ rc hi pc r) fun o ↦
      ev2 M o = valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (Whir.laneVal zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_mono (hs2_add fv hv) fun o ho ↦ ?_
  · rw [lanesC, getD_range_map _ _ hs, ev2_laneC hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

/-! ## The verifier's values -/

theorem ofBits_kToNat (a : K) : K.ofBits (kToNat a) = a := by
  apply BF64.toBitVec_injective
  apply BitVec.eq_of_toNat_eq
  exact kToNat_ofBits a.toBitVec.isLt

theorem domE_apply (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) :
    Whir.domE h hh p = algebraMap K E2 (K.ofBits p) := rfl

theorem bitsToNat_lane0 : bitsToNat Whir.lane0 = 0 := by simp [bitsToNat]

theorem eval_highF (κ ℓ : ℕ) (hi : List E2) (a : K) :
    (Whir.highF κ ℓ hi).eval (algebraMap K E2 a) = algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum := by
  rw [Whir.highF, Whir.vanNF, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_normVanishing, Polynomial.eval_finsetSum, sum_range_list]
  congr 1
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_novel]

/-- **W1's `valsE` at one position** is `valOf` at its point. -/
theorem valsE_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    Whir.valsE zz h ℓ κ hh rs hi ps rows k =
      valOf rs zz ℓ κ hi (K.ofBits (ps k)) (Whir.rowAt rows k) := by
  rw [Whir.valsE, valOf, CharTwo.sub_eq_add, domE_apply,
    foldRowE_nat _ ℓ rs (Whir.laneVal zz (Whir.rowAt rows k)), bitsToNat_lane0, eval_highF]

/-- **CC-3b proved**: the gadget computes W1's deployed mid-level values. -/
theorem valsEHar : ValsEStmt valsGen := by
  intro zz h ℓ κ hh t c M rc rs hrep hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
    ((rows.getD k []).map (lw M))) _ fun k _ ↦ hs_valAt hz hone e.2.2 zz ℓ κ hk hrep hi _ _)
    fun cs hcs p hp ↦ ?_
  have hlen : ps.length = t := by simpa [posOf] using congrArg List.length hp
  rw [hcs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [valsE_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
  congr 1
  show _ = (rows.map (·.map (lw M))).getD k []
  rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]

end Lvm6.QC

end

-- New for lvm6 (WP CC8). The deployed final level's gadgets for CC-8: the row fold `fvE` by CCV's
-- value gadget with no high part (`valsGen … []`), the final polynomial `fpolyE` at the positions'
-- points (`fpGen`, from CCV's `W_i`/`Ŵ_i`/`X_s` chain), CC-3a's positions, and CC-8 at W1's
-- deployed final level (`finE2`, `fvE`, `chkE`) with only the weight cell left as a hypothesis.

/-!
# The deployed final level (CC-8 at `finE2`)

* `highF_nil`, `fvE_eq_valsE`, `fvGen`, **`fvGen_ok`**: `ValsAt` for `fvE` (CCV's `valsEHar` at `hi = []`).
* `fpV`, `eval_fpolyE`: `fpolyE κ ℓ s` at `K(p)` is `Σ_{j<2^κ} s_j X_j(a) + Ŵ_κ(a)·Σ_{j<ℓ} s_{2^κ+j} X_j(a)`.
* `fpPre` (the class prelude: zero, one, constants `W_i(e_i)^{±1}` for `i < fpN`), `fpAt` (one
  instance per position, no constant inside), `fpGen`, **`fpGen_ok : FpAt (finE2 …) (fpGen κ ℓ)`**.
* **`finHarE`**: CC-8 at `finE2 κ ℓ h kq t c` with `posGen B`, `fvGen`, `fpGen`: for any weight
  gadget meeting `WAt Pre w`, `finGen` re-executes `finP … (fvE false h ℓ hh) (chkE gT κ) w σ`.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## The row fold -/

theorem highF_nil (κ ℓ : ℕ) : Whir.highF κ ℓ [] = 0 := by
  simp [Whir.highF]

theorem fvE_eq_valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2)) :
    Whir.fvE z h ℓ hh (t := t) rs = Whir.valsE z h ℓ κ hh rs [] := by
  funext ps rows k
  simp [Whir.fvE, Whir.valsE, highF_nil]

/-- **The final level's row fold**: CCV's value gadget with no high part. -/
def fvGen (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ)))
    (gate : Cell) : BM (List C2) :=
  valsGen false h ℓ κ rc [] ps rows gate

theorem fvGen_ok (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} : ∀ (c : Ctx) (M : Mem) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
      ValsAt (t := t) c M (fun _ ↦ Whir.fvE false h ℓ hh rs) (fun _ ↦ fvGen h ℓ κ rc) := by
  intro c M rc rs hr hi ps rows gate hg
  refine hsA_mono (valsEHar false h ℓ κ hh t c M rc rs hr [] ps rows gate hg) fun cs hcs p hp ↦ ?_
  rw [hcs p hp, fvE_eq_valsE false h ℓ κ hh rs]
  rfl

/-! ## The final polynomial at a point -/

/-- The value of `fpolyE κ ℓ s` at `a`. -/
noncomputable def fpV (κ ℓ : ℕ) (s : List E2) (a : K) : E2 :=
  ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun j ↦ s.getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j a)).sum

theorem eval_novelF (j : ℕ) (a : K) :
    (Whir.novelF (F := E2) j).eval (algebraMap K E2 a) = algebraMap K E2 (novelAt j a) := by
  show ((novel j).map (algebraMap K E2)).eval _ = _
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, eval_novel]

theorem eval_fpolyE (κ ℓ : ℕ) (s : List E2) (a : K) :
    (Whir.fpolyE κ ℓ s Whir.lane0).eval (algebraMap K E2 a) = fpV κ ℓ s a := by
  have hm : (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0)).eval (algebraMap K E2 a) =
      ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum := by
    simp only [Whir.msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul]
    rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range, ← (bitsEquiv κ).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsEquiv_val, eval_novelF]
  have hd : ∀ j, (s.drop (2 ^ κ)).getD j 0 = s.getD (2 ^ κ + j) 0 := fun j ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  show (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + Whir.highF κ ℓ (s.drop (2 ^ κ))).eval
    (algebraMap K E2 a) = _
  rw [Polynomial.eval_add, eval_highF, hm, fpV]
  simp only [hd]

/-! ## The final-polynomial gadget -/

/-- The number of `Ŵ_i`, `X_j` a position needs: `κ + 1`, `ℓ`, `2^κ`. -/
def fpN (κ ℓ : ℕ) : ℕ := max (max (κ + 1) ℓ) (2 ^ κ)

/-- **The class prelude**: a zero and a one (from the gate's cell), the constants `W_i(e_i)^{±1}`. -/
def fpPre (κ ℓ : ℕ) (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (fpN κ ℓ) >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre (κ ℓ : ℕ) (gate : Cell) :
    Hs c M (fpPre κ ℓ gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 (fpN κ ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

/-- **The final polynomial at one position**, one instance (`pc` a `K` cell holding `a = K(p)`,
`sc` the scalars' cells): `Ŵ_κ(a)·Σ_{j<ℓ} s_{2^κ+j} X_j(a) + Σ_{j<2^κ} s_j X_j(a)`. -/
def fpAt (z one : C2) (k : List C2 × List C2) (ℓ κ : ℕ) (sc : List C2) (pc : Cell) : BM C2 :=
  vChain z k.1 (fpN κ ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (fpN κ ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range (fpN κ ℓ)) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z, novs.getD j z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  g2Dot hv ((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z, novs.getD j z))

theorem hs_fpAt {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (ℓ κ : ℕ) (hk : ConstsOK M z (fpN κ ℓ) k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAt z one k ℓ κ sc pc) fun o ↦ ev2 M o = fpV κ ℓ (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  have hN : κ + 1 ≤ fpN κ ℓ ∧ ℓ ≤ fpN κ ℓ ∧ 2 ^ κ ≤ fpN κ ℓ := by
    unfold fpN
    omega
  have hn1 : 0 + (fpN κ ℓ - 1) ≤ fpN κ ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < fpN κ ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (List.mem_range.mp hs)) fun novs hnovs ↦
    hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_mono (hs2_dot hv _) fun o ho ↦ ?_
  have hnv : ∀ j < fpN κ ℓ, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) :=
    fun j hj ↦ by rw [ev2_getDz hnovs hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have e1 : (((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun j ↦
        (sc.map (ev2 M)).getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  have e2 : (((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range (2 ^ κ)).map fun j ↦
        (sc.map (ev2 M)).getD j 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  rw [ho, hhv, hd, e1, e2, hz, zero_add, add_zero, hn κ (by omega), fpV]
  ring

/-- **The deployed final-polynomial gadget**: the prelude, then one `fpAt` instance per position. -/
def fpGen (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ fpAt e.1 e.2.1 e.2.2 ℓ κ sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGen_ok (κ ℓ h kq t cc : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (fpGen κ ℓ) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV κ ℓ (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAt hz hone e.2.2 ℓ κ hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV κ ℓ _ (kv M ps[k]) =
    (Whir.fpolyE κ ℓ (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

/-! ## The `Ŵ` gadget of the glue's query terms -/

/-- **`Ŵ_i(K(x))`, `i < n`**, at a position cell `x` (one instance per position): a zero from the
gate's cell, the class constants `W_i(e_i)^{±1}`, CCV's chain `W_i(a)` and `Ŵ_i(a)`. -/
def whGen (n : ℕ) (x gate : Cell) : BM (List C2) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ wConsts z n >>= fun k ↦
    vChain z k.1 (n - 1) 0 ⟨x, z.re⟩ >>= fun ws ↦
      mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range n)

/-- **`WhAt` for the deployed `Ŵ` gadget.** -/
theorem whGen_ok (n : ℕ) : WhAt n (whGen n) := by
  intro c M x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_wConsts (ev2_zero hz0) n)
    fun k hk ↦ ?_)
  have hz := ev2_zero (M := M) hz0
  have hx0 : ev2 M ⟨x, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M x)) := by
    rw [ev2_mk, kv_re_zero hz, vanishingAt_zero_idx]
    rfl
  refine hs_bind (hs_vChain hz k.1 n (fun i hi ↦ (hk i hi).1) (kv M x) (n - 1) 0 _ (by omega) hx0)
    fun ws hws ↦ hs_mono (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M x))) _
      fun i hi ↦ hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun r hr ↦ ?_
  rw [hr, ofBits_kToNat]

/-- **CC-8g at the deployed `Ŵ` gadget.** -/
theorem glueHarE (κ' ℓ' ko t h ℓ : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (w : Whir.WtE.Wt (0 + ℓ))
    (Pre : Mem → Prop) (wGp : List RndC → List C2 → Cell → BM C2) (hwok : Whir.wokE (ko + 1) ℓ w)
    (hwp : WAt Pre w wGp) (rcP : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC)
    (o : Whir.TailOut E2 ko t (2 ^ h)) (hl : rs.length = ℓ) :
    WAt (ℓ := ℓ') (fun M ↦ Pre M ∧ RndsRep M rcP rs ∧ TailRep M oc o)
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o)
      (glueG wGp (whGen (ko + 1)) rcP oc) :=
  glueHar κ' ℓ' ko t h ℓ hκ w Pre wGp _ hwok hwp (whGen_ok (ko + 1)) rcP rs oc o hl

/-! ## CC-8 at the deployed final level -/

/-- **CC-8 at `finE2`**: with CC-3a's position gadget, the row fold `fvGen` and `fpGen`, for any
weight gadget meeting `WAt Pre w` (the glue chain `glueG` over the levels, `Lvm6QCFinW`) with `w.1 = κ`, the final
level's generator re-executes `finP WtE chalE2 (finE2 …) g gq i ℓ (fvE false h ℓ hh) (chkE gT κ) w σ`
and on memories with `Pre` where `σc` holds `σ` the program returns `true`. -/
theorem finHarE (B κ ℓ h kq t cc : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc)
    (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) (wG : List RndC → List C2 → Cell → BM C2)
    (hw : WAt Pre w wG) (hwκ : w.1 = κ) (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64)
    (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2) (gate : Cell) :
    HarO gate (finGen (2 ^ κ + ℓ) t (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) wG
        g gT κ ℓ lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) g gq i ℓ
        (Whir.fvE false h ℓ hh) (Whir.chkE gT κ) w σ)
      (layFin (2 ^ κ + ℓ) kq t κ lev wdI g gq gT ℓ a)
      fun M _ out ↦ Pre M → ev2 M σc = σ → out = true :=
  finHar (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (Whir.fvE false h ℓ hh)
    (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) ℓ w Pre wG
    (posE2Har B h cc kq t hc ht hch hh) (fvGen_ok h ℓ κ hh) (fpGen_ok κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht)
    hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate

end Lvm6.QC
