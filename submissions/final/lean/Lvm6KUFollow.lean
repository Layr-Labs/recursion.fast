-- New for lvm6 C11 (U5): the unpacked `2^k`-segment sponge programs (`kHeadU`, `spongeEndU`, `spCallerU`)
-- against their schedule items (`layerItemsU`, `keccakCoreU`), and their making no commitment.
import Lvm6KUSponge
import Lvm6QKFollow
import Lvm6KNoCommit
import Lvm6SpShapeB

/-!
# The unpacked sponge programs: schedule and no commitment

Every item fact here holds at any format shape `sh` whose layer has 11 plain position rounds: the grinds
of `sh` do not change the operations (`G g` is one read and one draw for every `g`). The unpacked layer
has no product, so `sh.prodLen` plays no part.

* `layerItemsU_items`, `fq_layerU`, **`fq_layersU`**: `layerU` follows `layerItemsU sh κ k` on a claim
  whose point has `κ + k` coordinates (kept).
* `headItemsU`, `keccakCoreU_split`; **`fq_kHeadU`**, **`fq_spongeEndU`**.
* **`spCallerU_follows`**: `Follows (spCallerU g sb h) (opsOf L (rep h [.G 1] ++ [.E 25] ++ keccakCoreU sh g sb h))`
  (`4 ≤ h`).
* **`nc_kHeadU`**, **`nc_spongeEndU`**, **`nc_spCallerU`** (`VerifierProgram.NoCommit`), `spCallerU_noCommit`
  (`Stmt.noCommit`).
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd Follows opsOf opsOf_append layerItemsU keccakCoreU gStartK)
open Lvm6.QK (FollowsQ fq_e2Read fq_e2Reads fq_e2Sample fq_e2Samples fq_gPoint fq_sumcheck fq_pack fq_require
  fq_req_ret ops_E)

variable (L : List V.Lev)

/-! ## The layers -/

/-- `layerItemsU` in the order of `layerU`'s operations. -/
theorem layerItemsU_items (sh : Lvm6.Shape) (hr : sh.posRounds = 11) (κ k : ℕ) :
    layerItemsU sh κ k = rep (κ + k) (rnd 2 sh.gr.eqR) ++ (rep 11 (rnd 3 sh.gr.posR) ++
      (([.E 3] : List Item) ++ ([.G sh.gr.beta] : List Item))) := by
  simp only [layerItemsU, hr, List.append_assoc, List.cons_append, List.nil_append]

/-- **One unpacked layer** follows `layerItemsU sh κ k` on a claim whose point has `κ + k` coordinates; the
claim it returns keeps that length. -/
theorem fq_layerU (sh : Lvm6.Shape) (hr : sh.posRounds = 11) (g : SegShape) (P step κ : ℕ) (cl : KClaim E2)
    (hpt : cl.point.length = κ + g.k) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ + g.k) (layerU g P step cl)
      (opsOf L (layerItemsU sh κ g.k)) := by
  simp only [layerItemsU_items sh hr, opsOf_append]
  unfold layerU layerTailU
  refine FollowsQ.bind ((fq_pack L _ _ cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ _ 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ _).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

/-- **The unpacked layers** follow `rep steps.length (layerItemsU sh κ k)`. -/
theorem fq_layersU (sh : Lvm6.Shape) (hr : sh.posRounds = 11) (g : SegShape) (P κ : ℕ) :
    ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = κ + g.k →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ + g.k) (layersU g P steps cl)
      (opsOf L (rep steps.length (layerItemsU sh κ g.k)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerItemsU sh κ g.k) =
      layerItemsU sh κ g.k ++ rep steps.length (layerItemsU sh κ g.k) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layerU L sh hr g P s κ cl hpt) fun c hc ↦ fq_layersU sh hr g P κ steps c hc

/-! ## The head, the input end, the caller -/

/-- The items of `kHeadU` (the start, `c_st`, the `d` unpacked layers, the `sb` slot rounds, `c_out`). -/
def headItemsU (sh : Lvm6.Shape) (g : SegShape) (sb κ : ℕ) : List Item :=
  ([.G (gStartK g), .D (g.k + 4)] : List Item) ++ (([.E 1] : List Item) ++ (rep g.d (layerItemsU sh κ g.k) ++
    (rep sb (rnd 2 sh.gr.outR) ++ ([.E 1] : List Item))))

/-- `keccakCoreU` is the unpacked head's items, then the input end's (`sb` slot rounds, the 64 slices). -/
theorem keccakCoreU_split (sh : Lvm6.Shape) (g : SegShape) (sb κ : ℕ) :
    keccakCoreU sh g sb κ = headItemsU sh g sb κ ++ (rep sb (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item)) := by
  simp only [keccakCoreU, headItemsU, List.append_assoc, List.cons_append, List.nil_append]

/-- **The unpacked head with `2^k` segments** follows its items (`inst` of `P + 4` coordinates); the claim it
returns has `P + 4 + k` coordinates. -/
theorem fq_kHeadU (sh : Lvm6.Shape) (hr : sh.posRounds = 11) (g : SegShape) (sb P : ℕ)
    (inst output : List E2) (hi : inst.length = P + 4) :
    FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = P + 4 + g.k) (kHeadU g sb P inst output)
      (opsOf L (headItemsU sh g sb (P + 4))) := by
  unfold kHeadU headItemsU
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_gPoint L _ _ _) fun sl hsl ↦
    FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun cst _ ↦ ?_
  have hpt : (firstClaimU g.sh inst (sl.take g.k) (sl.drop g.k) output cst).point.length = P + 4 + g.k := by
    simp only [firstClaimU, List.length_append, List.length_take, hi, hsl]
    omega
  refine FollowsQ.bind ((fq_layersU L sh hr g P (P + 4) (List.range g.d) _ hpt).congr
    (by rw [List.length_range])) fun c hc ↦ ?_
  exact FollowsQ.bind (fq_sumcheck L _ _ 3 (by norm_num) sb _) fun _ _ ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_nil fun _ _ ↦ fq_req_ret _ hc

/-- **The unpacked sponge's input end** follows `sb` slot rounds and the 64 slices. -/
theorem fq_spongeEndU (g' : ℕ) (g : SegShape) (sb P : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEndU g sb P claim)
      (opsOf L (rep sb (rnd 2 g')) ++ opsOf L ([.E 64] : List Item)) := by
  unfold spongeEndU
  exact FollowsQ.bind (fq_sumcheck L _ g' 3 (by norm_num) sb _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- **The unpacked `2^k`-segment sponge caller and its core follow the caller's items and `keccakCoreU`**
(`h ≥ 4`). -/
theorem spCallerU_follows (sh : Lvm6.Shape) (hr : sh.posRounds = 11) (g : SegShape) (sb h : ℕ) (hh : 4 ≤ h) :
    Follows (spCallerU g sb h) (opsOf L (rep h [.G 1] ++ ([.E 25] : List Item) ++ keccakCoreU sh g sb h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [keccakCoreU_split, show headItemsU sh g sb h = headItemsU sh g sb (h - 4 + 4) by rw [Nat.sub_add_cancel hh]]
  simp only [opsOf_append, List.append_assoc]
  unfold spCallerU spongeCoreU
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr' ↦ FollowsQ.bind (fq_e2Reads L 25) fun _ _ ↦ ?_
  exact (FollowsQ.bind (Q := fun _ ↦ True) (fq_kHeadU L sh hr g sb (h - 4) r _ (by omega)) fun _ _ ↦
    (fq_spongeEndU L _ g sb _ _).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial

/-! ## No commitment -/

/-- **The unpacked layers commit nothing.** -/
theorem nc_layersU (g : SegShape) (P : ℕ) (steps : List ℕ) :
    ∀ claim : KClaim E2, (layersU g P steps claim).NoCommit := by
  induction steps with
  | nil => exact fun _ ↦ nc_ret _
  | cons step steps ih =>
    intro claim
    rw [layersU.eq_2]
    unfold layerU layerTailU
    refine nc_bind' ?_ ih
    exact nc_bind' (nc_packRoundsN _ _ _) fun _ ↦ nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦
      nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_require _) fun _ ↦ nc_bind' (nc_e2Sample _) fun _ ↦ nc_ret _

/-- **The unpacked head with `2^k` segments commits nothing.** -/
theorem nc_kHeadU (g : SegShape) (sb P : ℕ) (inst output : List E2) : (kHeadU g sb P inst output).NoCommit := by
  unfold kHeadU
  exact nc_bind' (nc_gPoint _ _) fun _ ↦ nc_bind' nc_e2Read fun _ ↦
    nc_bind' (nc_layersU _ _ _ _) fun _ ↦ nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦
      nc_bind' nc_e2Read fun _ ↦ nc_bind' (nc_require _) fun _ ↦ nc_ret _

/-- **The unpacked input end commits nothing.** -/
theorem nc_spongeEndU (g : SegShape) (sb P : ℕ) (claim : KClaim E2) : (spongeEndU g sb P claim).NoCommit := by
  unfold spongeEndU
  generalize (64 : ℕ) = a
  exact nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
    nc_bind' (nc_require _) fun _ ↦ nc_ret _

/-- **The unpacked sponge core commits nothing.** -/
theorem nc_spongeCoreU (g : SegShape) (sb P : ℕ) (inst output : List E2) :
    (spongeCoreU g sb P inst output).NoCommit := by
  unfold spongeCoreU
  exact nc_bind' (nc_kHeadU _ _ _ _ _) fun _ ↦ nc_bind' (nc_spongeEndU _ _ _ _) fun _ ↦ nc_ret _

/-- **The unpacked `2^k`-segment sponge caller commits nothing.** -/
theorem nc_spCallerU (g : SegShape) (sb h : ℕ) : (spCallerU g sb h).NoCommit := by
  unfold spCallerU
  generalize (25 : ℕ) = a
  exact nc_bind' (nc_e2Samples _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
    nc_bind' (nc_spongeCoreU _ _ _ _ _) fun _ ↦ nc_ret _

/-- **The unpacked `2^k`-segment sponge caller commits nothing** (run form). -/
theorem spCallerU_noCommit (g : SegShape) (sb h : ℕ) : Stmt.noCommit (spCallerU g sb h) :=
  fun _ _ hl ↦ (nc_spCallerU g sb h).reach_commits hl

end Lvm6.KG
