-- New for lvm6 (WP NODE3, item 1, last part). The weight cell of the final WHIR level composed (NODE §6a, CC8
-- second slice): `wBatchG` (level 0's batched stack claim), then `glueGW` for levels 0–3 at `P17`'s parameters,
-- then CC-8 at `finD` (`finHarE`) with that weight gadget.
import Lvm6QCFinB
import Lvm6QCFinE

/-!
# `wFinG` at `P17` (WP NODE3)

* **`wFinG_at`**: given one `ClaimAt Pre` gadget per stack claim, a cell holding `λ₀` and `MA 24` of the
  rotated batch (`wBatchHar`), the two glue steps use `(ko, ℓ, t, h)` equal to `(17, 6, 120, 20)` and
  `(11, 6, 80, 15)`. The `Ŵ` cells, `ko + 2` per position,
  from `valsGenW`) meet `WAt` of the glued weight on the memories where every level's rounds, interface and `Ŵ`
  cells are represented. The admissibility `wokE` of each level's weight is W1's `hglue_E`, from level 0's
  `⟨rfl, MA⟩`.
* **`finG_har`**: CC-8 at `finD` (`κ ℓ h kq t c = 7 5 13 4 43 9`) with that weight gadget: on those memories,
  where `σc` holds the claim, the final level returns `true`.

INT3 (padded `w₀`, `WAt` at `τ.length = w.1`): level 0's `wokE` is `MA_ofFn_getD` of `hma` (W1's `w₀` reads
`padD` of the point); `finHarE`'s `w.1 = κ` is `rfl` (the last glue's `κ' = 2`). Statements unchanged.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

/-- The glued weight gadget of `P17` (levels 0–3 over `wBatchG`). -/
def wFinG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc0 rc1 : List RndC)
    (oc0 oc1 : TailOutC) (wss0 wss1 : List (List C2)) : List RndC → List C2 → Cell → BM C2 :=
  glueGW (glueGW (wBatchG Gs lc) rc0 oc0 wss0) rc1 oc1 wss1

/-- The glued weight of `P17` (W1's ladder: `wGlueE` per level over `w₀`). -/
noncomputable def wFin (lam : E2) (cs : List Ring.Claim) (rs0 rs1 : List (Whir.Rnd E2))
    (o0 : Whir.TailOut E2 17 120 (2 ^ 20)) (o1 : Whir.TailOut E2 11 80 (2 ^ 15))
     : Whir.WtE.Wt (0 + 5) :=

  Whir.wGlueE 7 5 11 80 15 (Whir.wFolds Whir.WtE 6 rs1
    (Whir.wGlueE 12 6 17 120 20 (Whir.wFolds Whir.WtE 6 rs0 (Whir.w₀ (Ring.batch lam cs))) o0)) o1

/-- What the two intermediate levels' cells represent. -/
def LevRep (M : Mem) (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2))
    (oc0 oc1 : TailOutC) (o0 : Whir.TailOut E2 17 120 (2 ^ 20)) (o1 : Whir.TailOut E2 11 80 (2 ^ 15))

    (wss0 wss1 : List (List C2)) : Prop :=
  (RndsRep M rc0 rs0 ∧ TailRep M oc0 o0 ∧ WsRep M oc0.ps wss0 19) ∧
    (RndsRep M rc1 rs1 ∧ TailRep M oc1 o1 ∧ WsRep M oc1.ps wss1 13)

/-- **The final level's weight cell at `P17`**: `WAt` of the glued weight. -/
theorem wFinG_at (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 17 120 (2 ^ 20)) (o1 : Whir.TailOut E2 11 80 (2 ^ 15))

    (wss0 wss1 : List (List C2))
    (hl0 : rs0.length = 6) (hl1 : rs1.length = 6) :
    WAt (fun M ↦ Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1)
      (wFin lam cs rs0 rs1 o0 o1)
      (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) := by
  have h0 := wBatchHar cs Gs lam lc Pre hGs hlc hma
  have hw0 : Whir.wokE 18 6 (Whir.w₀ (Ring.batch lam cs)) := ⟨rfl, MA_ofFn_getD 24 _ hma⟩
  have g0 := glueHarW 12 6 17 120 20 6 19 (by norm_num) (by norm_num) _ Pre _ hw0 h0 rc0 rs0 oc0 o0 wss0 hl0
  have hw1 := Whir.hglue_E (κ' := 12) (ℓ' := 6) (by norm_num) _ hw0 rs0 o0
  have g1 := glueHarW 7 5 11 80 15 6 13 (by norm_num) (by norm_num) _ _ _ hw1 g0 rc1 rs1 oc1 o1 wss1 hl1

  intro c M hP
  exact g1 c M ⟨⟨hP.1, hP.2.1⟩, hP.2.2⟩

/-- **CC-8 at `finD` with the glued weight cell**: the final level's generator re-executes `finP` at
`finE2 7 5 13 4 43 9`, and on memories with `Pre` and the levels' representations where `σc` holds `σ`, it
returns `true`. -/
theorem finG_har (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 17 120 (2 ^ 20)) (o1 : Whir.TailOut E2 11 80 (2 ^ 15))

    (wss0 wss1 : List (List C2))
    (hl0 : rs0.length = 6) (hl1 : rs1.length = 6)
    (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64) (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2)
    (gate : Cell) :
    HarO gate (finGen (2 ^ 7 + 5) 43 (posGen B 13 9 4 43) (fun rc ↦ fvGen 13 5 7 rc) (fpGen 7 5)
        (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) g gT 7 5 lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 7 5 13 4 43 9 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g gq i 5
        (Whir.fvE false 13 5 (by norm_num)) (Whir.chkE gT 7) (wFin lam cs rs0 rs1 o0 o1) σ)
      (layFin (2 ^ 7 + 5) 4 43 7 lev wdI g gq gT 5 a)
      fun M _ out ↦ (Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1
        ) → ev2 M σc = σ → out = true :=
  finHarE B 7 5 13 4 43 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ _ (wFinG_at cs Gs lam lc Pre hGs hlc hma rc0 rc1 rs0 rs1 oc0 oc1
      o0 o1 wss0 wss1 hl0 hl1) rfl g gq gT i hg hgq hgT lev wdI a σ σc gate

end Lvm6.QC
