-- New for lvm6 shallow sponge GKR (G5): the `2^k`-segment sponge programs (`kHeadK`, `spongeEndK`, `spCallerK`)
-- against their schedule items (`layerK`, `keccakCoreK`), and their making no commitment.
import Lvm6KSpongeG
import Lvm6QKFollow
import Lvm6KNoCommit
import Lvm6SpShapeB

/-!
# The `2^k`-segment sponge programs: schedule and no commitment

Every item fact here holds at any format shape `sh` whose layer product has 47 scalars and whose layer has 11
plain position rounds (`P18`, `P17`, `P17H`, `P17B`): the grinds of `sh` do not change the operations (`G g` is
one read and one draw for every `g`).

* `gStartK_eq_gSegK`: B1's `gStartK` is G3's `gSegK`.
* `fq_layer6Sh`, **`fq_layers6Sh`**: `layer6Sh` at any GKR shape follows `layerK` (its point length `κ - 4 + k` is
  kept).
* `headItemsK`; **`fq_kHeadK`**, **`fq_spongeEndK`**; `keccakCoreK_split`.
* **`spCallerK_follows`**: `Follows (spCallerK g sb h) (opsOf L (rep h [.G 1] ++ [.E 25] ++ keccakCoreK sh g sb h))`
  (`4 ≤ h`).
* **`nc_kHeadK`**, **`nc_spongeEndK`**, **`nc_spCallerK`** (`VerifierProgram.NoCommit`), `spCallerK_noCommit`
  (`Stmt.noCommit`).
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append layerK keccakCoreK gStartK)
open Lvm6.QK (FollowsQ fq_e2Read fq_e2Reads fq_e2Sample fq_e2Samples fq_gPoint fq_sumcheck fq_pack fq_require
  fq_req_ret ops_E)

/-- **B1's start grind is G3's** (the same body). -/
theorem gStartK_eq_gSegK : gStartK = gSegK := rfl

variable (L : List V.Lev)

/-! ## The layers -/

/-- `layerK` in the order of `layer6Sh`'s operations. -/
theorem layerK_items (sh : Lvm6.Shape) (hp : sh.prodLen = 47) (hr : sh.posRounds = 11) (κ k : ℕ) :
    layerK sh κ k = ([.E 47] : List Item) ++ (([.G sh.gr.layer] : List Item) ++
      (rep (κ - 4 + k) (rnd 2 sh.gr.eqR) ++ (rep 11 (rnd 3 sh.gr.posR) ++
        (([.E 3] : List Item) ++ ([.G sh.gr.beta] : List Item))))) := by
  simp only [layerK, hp, hr, List.append_assoc, List.cons_append, List.nil_append]

/-- **One layer at a GKR shape** follows `layerK sh κ k` on a claim whose point has `κ - 4 + k` coordinates. -/
theorem fq_layer6Sh (shG : LeanVM.Protocol.KeccakGkr.Shape) (sh : Lvm6.Shape) (hp : sh.prodLen = 47)
    (hr : sh.posRounds = 11) (κ k logSteps step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = κ - 4 + k) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 4 + k) (layer6Sh shG logSteps step cl)
      (opsOf L (layerK sh κ k)) := by
  rw [layerK_items sh hp hr]
  simp only [opsOf_append]
  unfold layer6Sh layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ _) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ _ cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ _ 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ _).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

/-- **The layers at a GKR shape** follow `rep steps.length (layerK sh κ k)`. -/
theorem fq_layers6Sh (shG : LeanVM.Protocol.KeccakGkr.Shape) (sh : Lvm6.Shape) (hp : sh.prodLen = 47)
    (hr : sh.posRounds = 11) (κ k logSteps : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2),
    cl.point.length = κ - 4 + k →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 4 + k) (layers6Sh shG logSteps steps cl)
      (opsOf L (rep steps.length (layerK sh κ k)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerK sh κ k) =
      layerK sh κ k ++ rep steps.length (layerK sh κ k) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layer6Sh L shG sh hp hr κ k logSteps s cl hpt) fun c hc ↦
      fq_layers6Sh shG sh hp hr κ k logSteps steps c hc

/-! ## The head, the input end, the caller -/

/-- The items of `kHeadK` (the start, `c_st`, the `d` layers, the `sb` slot rounds, `c_out`). -/
def headItemsK (sh : Lvm6.Shape) (g : SegShape) (sb κ : ℕ) : List Item :=
  ([.G (gStartK g), .D (g.k + 4)] : List Item) ++ (([.E 1] : List Item) ++ (rep g.d (layerK sh κ g.k) ++
    (rep sb (rnd 2 sh.gr.outR) ++ ([.E 1] : List Item))))

/-- `keccakCoreK` is the head's items, then the input end's. -/
theorem keccakCoreK_split (sh : Lvm6.Shape) (g : SegShape) (sb κ : ℕ) :
    keccakCoreK sh g sb κ =
      headItemsK sh g sb κ ++ (rep (4 + sb) (rnd 2 sh.gr.inR) ++ ([.E 64] : List Item)) := by
  simp only [keccakCoreK, headItemsK, List.append_assoc, List.cons_append, List.nil_append]

/-- **The head with `2^k` segments** follows its items (`inst` of `P + 4` coordinates); the claim it returns has
`P + k` coordinates. -/
theorem fq_kHeadK (sh : Lvm6.Shape) (hp : sh.prodLen = 47) (hr : sh.posRounds = 11) (g : SegShape)
    (sb P : ℕ) (inst output : List E2) (hi : inst.length = P + 4) :
    FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = P + g.k) (kHeadK g sb P inst output)
      (opsOf L (headItemsK sh g sb (P + 4))) := by
  unfold kHeadK headItemsK
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_gPoint L _ _ _) fun sl hsl ↦
    FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun cst _ ↦ ?_
  have hpt : (firstClaimSF g.sh inst (sl.take g.k) (sl.drop g.k) output cst).point.length = P + 4 - 4 + g.k := by
    simp only [firstClaimSF, List.length_append, List.length_drop, List.length_take, hi, hsl]
    omega
  refine FollowsQ.bind ((fq_layers6Sh L g.sh sh hp hr (P + 4) g.k (P + 4) (List.range g.d) _ hpt).congr
    (by rw [List.length_range])) fun c hc ↦ ?_
  exact FollowsQ.bind (fq_sumcheck L _ _ 3 (by norm_num) sb _) fun _ _ ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_nil fun _ _ ↦
      fq_req_ret _ (by show c.point.length = P + g.k; omega)

/-- **The sponge's input end with `2^k` segments** follows `4 + sb` rounds and the 64 slices. -/
theorem fq_spongeEndK (g' : ℕ) (g : SegShape) (sb P : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEndK g sb P claim)
      (opsOf L (rep (4 + sb) (rnd 2 g')) ++ opsOf L ([.E 64] : List Item)) := by
  unfold spongeEndK
  exact FollowsQ.bind (fq_sumcheck L _ g' 3 (by norm_num) (4 + sb) _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- **The `2^k`-segment sponge caller and its core follow the caller's items and `keccakCoreK`** (`h ≥ 4`). -/
theorem spCallerK_follows (sh : Lvm6.Shape) (hp : sh.prodLen = 47) (hr : sh.posRounds = 11) (g : SegShape)
    (sb h : ℕ) (hh : 4 ≤ h) :
    Follows (spCallerK g sb h) (opsOf L (rep h [.G 1] ++ ([.E 25] : List Item) ++ keccakCoreK sh g sb h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [keccakCoreK_split, show headItemsK sh g sb h = headItemsK sh g sb (h - 4 + 4) by rw [Nat.sub_add_cancel hh]]
  simp only [opsOf_append, List.append_assoc]
  unfold spCallerK spongeCoreK
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr' ↦ FollowsQ.bind (fq_e2Reads L 25) fun _ _ ↦ ?_
  exact (FollowsQ.bind (Q := fun _ ↦ True) (fq_kHeadK L sh hp hr g sb (h - 4) r _ (by omega)) fun _ _ ↦
    (fq_spongeEndK L _ g sb _ _).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial

/-! ## No commitment -/

theorem nc_layers6Sh (shG : LeanVM.Protocol.KeccakGkr.Shape) (logSteps : ℕ) (steps : List ℕ) :
    ∀ claim : KClaim E2, (layers6Sh shG logSteps steps claim).NoCommit := by
  induction steps with
  | nil => intro claim; exact nc_ret _
  | cons step steps ih =>
    intro claim
    rw [layers6Sh.eq_2]
    unfold layer6Sh layerTailE2N
    generalize productBits = a
    generalize keccakLocalBits = b
    generalize (3 : ℕ) = c
    refine nc_bind' ?_ ih
    exact nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_require _) fun _ ↦
      nc_bind' (nc_e2Sample _) fun _ ↦ nc_bind' (nc_packRoundsN _ _ _) fun _ ↦
        nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
          nc_bind' (nc_require _) fun _ ↦ nc_bind' (nc_e2Sample _) fun _ ↦ nc_ret _

/-- **The head with `2^k` segments commits nothing.** -/
theorem nc_kHeadK (g : SegShape) (sb P : ℕ) (inst output : List E2) : (kHeadK g sb P inst output).NoCommit := by
  unfold kHeadK
  exact nc_bind' (nc_gPoint _ _) fun _ ↦ nc_bind' nc_e2Read fun _ ↦
    nc_bind' (nc_layers6Sh _ _ _ _) fun _ ↦ nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦
      nc_bind' nc_e2Read fun _ ↦ nc_bind' (nc_require _) fun _ ↦ nc_ret _

/-- **The input end with `2^k` segments commits nothing.** -/
theorem nc_spongeEndK (g : SegShape) (sb P : ℕ) (claim : KClaim E2) : (spongeEndK g sb P claim).NoCommit := by
  unfold spongeEndK
  generalize (64 : ℕ) = a
  exact nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
    nc_bind' (nc_require _) fun _ ↦ nc_ret _

theorem nc_spongeCoreK (g : SegShape) (sb P : ℕ) (inst output : List E2) :
    (spongeCoreK g sb P inst output).NoCommit := by
  unfold spongeCoreK
  exact nc_bind' (nc_kHeadK _ _ _ _ _) fun _ ↦ nc_bind' (nc_spongeEndK _ _ _ _) fun _ ↦ nc_ret _

/-- **The `2^k`-segment sponge caller commits nothing.** -/
theorem nc_spCallerK (g : SegShape) (sb h : ℕ) : (spCallerK g sb h).NoCommit := by
  unfold spCallerK
  generalize (25 : ℕ) = a
  exact nc_bind' (nc_e2Samples _ _) fun _ ↦ nc_bind' (nc_e2Reads _) fun _ ↦
    nc_bind' (nc_spongeCoreK _ _ _ _ _) fun _ ↦ nc_ret _

/-- **The `2^k`-segment sponge caller commits nothing** (run form). -/
theorem spCallerK_noCommit (g : SegShape) (sb h : ℕ) : Stmt.noCommit (spCallerK g sb h) :=
  fun _ _ hl ↦ (nc_spCallerK g sb h).reach_commits hl

end Lvm6.KG
