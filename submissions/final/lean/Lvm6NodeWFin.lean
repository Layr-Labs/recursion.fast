import TerminalHorner10
-- New for lvm6 (WP NODE3, item 1, last part). The weight cell of the final WHIR level composed (NODE §6a, CC8
-- second slice): `wBatchG` (level 0's batched stack claim), then `glueGW` for levels 0–3 at `P17`'s parameters,
-- then CC-8 at `finD` (`finHarE`) with that weight gadget.
import Lvm6QCFinB
import Lvm6QCFinE
import TerminalHorner

/-!
# `wFinG` at `P17` (WP NODE3)

* **`wFinG_at`**: given one `ClaimAt Pre` gadget per stack claim, a cell holding `λ₀` and `MA 24` of the
  rotated batch (`wBatchHar`'s inputs), the four glue steps (`glueHarW`, levels `(ko, ℓ, t, h)` = `(17, 6, 110,
  20)`, `(13, 4, 45, 19)`, `(9, 4, 28, 18)`, `(5, 4, 21, 17)` of `ladD` at `P17`, `Ŵ` cells `ko + 2` per position
  from `valsGenW`) meet `WAt` of the glued weight on the memories where every level's rounds, interface and `Ŵ`
  cells are represented. The admissibility `wokE` of each level's weight is W1's `hglue_E`, from level 0's
  `⟨rfl, MA⟩`.
* **`finG_har`**: CC-8 at `finD` (`κ ℓ h kq t c = 2 4 16 2 18 8`) with that weight gadget: on those memories,
  where `σc` holds the claim, the final level returns `true`.

INT3 (padded `w₀`, `WAt` at `τ.length = w.1`): level 0's `wokE` is `MA_ofFn_getD` of `hma` (W1's `w₀` reads
`padD` of the point); `finHarE`'s `w.1 = κ` is `rfl` (the last glue's `κ' = 2`). Statements unchanged.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

/-- The compiled final weight, after gluing the two intermediate levels. -/
def wFinG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc0 rc1 : List RndC)
    (oc0 oc1 : TailOutC) (wss0 wss1 : List (List C2)) : List RndC → List C2 → Cell → BM C2 :=
  glueGW (glueGW (wBatchG Gs lc) rc0 oc0 wss0) rc1 oc1 wss1

noncomputable def wFin (lam : E2) (cs : List Ring.Claim) (rs0 rs1 : List (Whir.Rnd E2))
    (o0 : Whir.TailOut E2 15 78 (2 ^ 19)) (o1 : Whir.TailOut E2 10 47 (2 ^ 16)) :
    Whir.WtE.Wt (0 + 4) :=
  Whir.wGlueE 7 4 10 47 16 (Whir.wFolds Whir.WtE 5 rs1
    (Whir.wGlueE 11 5 15 78 19 (Whir.wFolds Whir.WtE 6 rs0 (Whir.w₀ (Ring.batch lam cs))) o0)) o1

def LevRep (M : Mem) (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2))
    (oc0 oc1 : TailOutC) (o0 : Whir.TailOut E2 15 78 (2 ^ 19)) (o1 : Whir.TailOut E2 10 47 (2 ^ 16))
    (wss0 wss1 : List (List C2)) : Prop :=
  (RndsRep M rc0 rs0 ∧ TailRep M oc0 o0 ∧ WsRep M oc0.ps wss0 17) ∧
    (RndsRep M rc1 rs1 ∧ TailRep M oc1 o1 ∧ WsRep M oc1.ps wss1 12)

theorem wFinG_at (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 15 78 (2 ^ 19)) (o1 : Whir.TailOut E2 10 47 (2 ^ 16))
    (wss0 wss1 : List (List C2))
    (hl0 : rs0.length = 6) (hl1 : rs1.length = 5) :
    WAt (fun M ↦ Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1)
      (wFin lam cs rs0 rs1 o0 o1) (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) := by
  have h0 := wBatchHar cs Gs lam lc Pre hGs hlc hma
  have hw0 : Whir.wokE 16 6 (Whir.w₀ (Ring.batch lam cs)) := ⟨rfl, MA_ofFn_getD 22 _ hma⟩
  have g0 := glueHarW 11 5 15 78 19 6 17 (by norm_num) (by norm_num) _ Pre _ hw0 h0 rc0 rs0 oc0 o0 wss0 hl0
  have hw1 := Whir.hglue_E (κ' := 11) (ℓ' := 5) (by norm_num) _ hw0 rs0 o0
  have g1 := glueHarW 7 4 10 47 16 5 12 (by norm_num) (by norm_num) _ _ _ hw1 g0 rc1 rs1 oc1 o1 wss1 hl1
  intro c M hP
  exact g1 c M ⟨⟨hP.1, hP.2.1⟩, hP.2.2⟩

/-- The final gadget replays the terminal polynomial, openings and sumcheck. -/
theorem finG_har (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)))
    (rc0 rc1 : List RndC) (rs0 rs1 : List (Whir.Rnd E2)) (oc0 oc1 : TailOutC)
    (o0 : Whir.TailOut E2 15 78 (2 ^ 19)) (o1 : Whir.TailOut E2 10 47 (2 ^ 16))
    (wss0 wss1 : List (List C2)) (hl0 : rs0.length = 6) (hl1 : rs1.length = 5)
    (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64) (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2)
    (gate : Cell) :
    HarO gate (finGen 132 30 (posGen B 15 8 3 30) (fun rc ↦ fvGen 15 4 7 rc) fpGenHorner10
        (wFinG Gs lc rc0 rc1 oc0 oc1 wss0 wss1) g gT 7 4 lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 7 4 15 3 30 8 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g gq i 4
        (Whir.fvE false 15 4 (by norm_num)) (Whir.chkE gT 7) (wFin lam cs rs0 rs1 o0 o1) σ)
      (layFin 132 3 30 7 lev wdI g gq gT 4 a)
      fun M _ out ↦ (Pre M ∧ LevRep M rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1
      ) → ev2 M σc = σ → out = true :=
  finHar (Whir.finE2 7 4 15 3 30 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (Whir.fvE false 15 4 (by norm_num))
    (posGen B 15 8 3 30) (fun rc ↦ fvGen 15 4 7 rc) fpGenHorner10 4 _ _ _
    (posE2Har B 15 8 3 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fvGen_ok 15 4 7 (by norm_num))
    (fpGenHorner10_ok 15 3 30 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (wFinG_at cs Gs lam lc Pre hGs hlc hma rc0 rc1 rs0 rs1 oc0 oc1 o0 o1 wss0 wss1 hl0 hl1)
    g gq gT i 7 hg hgq hgT rfl lev wdI a σ σc gate

end Lvm6.QC
