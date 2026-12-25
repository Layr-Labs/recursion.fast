import Lvm6QKHead
import LvmE2VKec
import LvmQKeccakSpec

section
-- Lvm6QKClaim
section
-- Lvm6QKMid
-- New for lvm6 (WP CB). The middle-state opening of a Keccak batch in the node circuit (FORMAT6 §6.2
-- row 9, §6.3): 6 plain rounds over the slot bits, `c_out`, and the check `midWt·c_out = final`,
-- with its HAR (gated assertion).

/-!
# The middle-state opening (generator and HAR)

* **`midProg base rseg rlane cst`**: row 9 of `kHead6` (`base = 8` for the tree, `25` for the
  sponge): `sumcheckE2 gC2 cst 3` over 6 slot bits, `E(1)` = `c_out`, `require (midWt …·c_out =
  final)`.
* **`treeMidG base q cst seg lanes gate`**: the gadget. `sc2 6` from lane `q`, `c_out` at `q + 84`,
  the `eq` table of the slot point (126 products), `Σ_{ℓ<25} eq(ϱ, base+ℓ)·eq(r_lane, ℓ)` from the
  head's lane table (25), then `(1 + r_seg)·Σ·c_out + final` asserted zero under the gate.
* **`treeMid_har`**: with the lane table representing `eqKernelF r_lane`, the gadget re-executes
  `midProg` (its check included) and hands on the slot point and `c_out`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

theorem hs_and {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩

theorem lsum_range' (f : ℕ → E2) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem ev2_getD {l : List C2} {L : List E2} (h : l.map (ev2 M) = L) {i : ℕ} (hi : i < L.length) :
    ev2 M (l.getD i default) = L.getD i 0 := by
  have hl : i < l.length := by rw [← h, List.length_map] at hi; exact hi
  rw [← h, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_map]

/-! ## Multi-segment (`D = 3, S = 8`, 8 slot bits) middle-state opening -/

/-- Multi-segment row 9: 8-round middle-state opening and check with `KB.midWtB`. -/
def midProgMulti (rseg rlane : List E2) (cst : E2) : VerifierProgram (List E2 × E2) :=
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦ e2Read >>= fun cout ↦
  VerifierProgram.require (Lvm6.KB.midWtB rseg rlane om.1 * cout = om.2) >>= fun _ ↦ pure (om.1, cout)

/-- Its items (`8` plain rounds + `c_out`). -/
def midItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 1]

theorem layEnd_rep8 (q : ℕ) : layEnd (rep 8 (rnd 2 2)) q = q + 112 := by
  simp only [rep, rnd, List.replicate, List.flatten, List.append_eq, List.cons_append,
    List.nil_append, List.append_nil, layEnd]

/-- **The multi-segment middle-state opening gadget** (`25 * (m + 1) + l`, `m < 7`). -/
def spMidGMulti (q : ℕ) (cst : C2) (rseg lanes : List C2) (gate : Cell) : BM (List C2 × C2) :=
  sc2 8 q cst >>= fun om ↦
  let cout := ld2 (q + 112)
  g2Zero cout >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] om.1 >>= fun tab ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 7) >>= fun ms ↦
  g2Dot z ((List.range 7).map fun m ↦ (segs.getD m default, ms.getD m default)) >>= fun w ↦
  g2Mul w cout om.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦ pure (om.1, cout)

theorem hsM_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) fun r ↦ ev2 M r = g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
    hs_bind (hsM_mapB f g l fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) fun rs hrs ↦
      hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

/-- **The multi-segment middle-state gadget re-executes `midProgMulti`**, its check included. -/
theorem spMidMulti_har (q : ℕ) (cst : C2) (rseg lanes : List C2) (rsegV rlane : List E2)
    (hrs : rsegV.length = 3) (hrseg : rseg.map (ev2 M) = rsegV)
    (hrl : rlane.length = 5) (hlan : lanes.map (ev2 M) = eqKernelF rlane)
    (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (spMidGMulti q cst rseg lanes gate) fun o ↦
      Runs M (layItems midItemsMulti q) (midProgMulti rsegV rlane (ev2 M cst))
        (fun r ↦ r.1 = o.1.map (ev2 M) ∧ r.2 = ev2 M o.2) := by
  unfold spMidGMulti
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q cst) (hs_sc2 8 q cst)))
    fun om hh ↦ ?_
  obtain ⟨hom, homs, -⟩ := hh
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] om.1)) fun tab htab ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] rseg)) fun segs hsegs ↦ ?_
  rw [hz, add_zero] at hone
  have htab' := eqTab_ev2 hone _ htab
  have hsegs' := eqTab_ev2 hone _ hsegs
  rw [hrseg] at hsegs'
  have hms : Hs c M (mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 7))
      (fun ms ↦ ms.map (ev2 M) = (List.range 7).map fun m ↦
        ∑ l ∈ range 25, ev2 M (tab.getD (25 * (m + 1) + l) default) * ev2 M (lanes.getD l default)) :=
    hsM_mapB _ _ _ fun m _ ↦ hs_mono (hs_g2Dot z _) fun r hr ↦ by
      rw [ev2, hr, hz, zero_add, ev2_sum, List.map_map, List.map_map, ← lsum_range']
      congr 1
      exact List.map_congr_left fun l _ ↦ by simp [ev2, FE2.fe2_mul_eq]
  refine hsA_bind (hsA_of_hs hms) fun ms hms' ↦
    hsA_bind (hsA_of_hs (hs_g2Dot _ _)) fun w hw ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk : ev2 M w * ev2 M (ld2 (q + 112)) = ev2 M om.2 := by
    have h0 : w.val M * (ld2 (q + 112)).val M = om.2.val M := by
      rw [he] at hE
      linear_combination hE - om.2.val M * CharTwo.two_eq_zero (R := FE2)
    simp only [ev2, ← FE2.fe2_mul_eq, h0]
  have hlen : (om.1.map (ev2 M)).length = 8 := by
    rw [homs, List.map_map, List.length_map, sc2Ans_length]
  have hw' : ev2 M w = Lvm6.KB.midWtB rsegV rlane (om.1.map (ev2 M)) := by
    rw [ev2, hw, hz, zero_add, ev2_sum, List.map_map, List.map_map, lsum_range', Lvm6.KB.midWtB]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 7 := mem_range.mp hm
    have h1 : ev2 M (segs.getD m default) = eqAtF rsegV m := by
      rw [ev2_getD hsegs' (by rw [eqKernelF_length, hrs]; norm_num; omega), eqKernelF_getD,
        if_pos (by rw [hrs]; norm_num; omega)]
    have h2 : ev2 M (ms.getD m default) =
        ∑ l ∈ range 25, eqAtF (om.1.map (ev2 M)) (25 * (m + 1) + l) * eqAtF rlane l := by
      rw [ev2_getD hms' (by simp [hm']), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hm']
      simp only [Option.map_some, Option.getD_some]
      refine sum_congr rfl fun l hl ↦ ?_
      have hl' : l < 25 := mem_range.mp hl
      rw [ev2_getD htab' (by rw [eqKernelF_length, hlen]; norm_num; omega),
        ev2_getD hlan (by rw [eqKernelF_length, hrl]; norm_num; omega),
        eqKernelF_getD, eqKernelF_getD, if_pos (by rw [hlen]; norm_num; omega),
        if_pos (by rw [hrl]; norm_num; omega)]
    simp only [Function.comp_apply, FE2.fe2_mul_eq]
    exact congrArg₂ (· * ·) h1 h2
  intro hpw evs hev
  rw [show layItems midItemsMulti q = layItems (rep 8 (rnd 2 2)) q ++ (layItems [.E 1] (q + 112) ++ []) by
    rw [midItemsMulti, layItems_append, layEnd_rep8, List.append_nil]] at hpw hev
  refine runs_bind (hom) (fun omv homv ↦ runs_bind (runs_e2Read' M (q + 112)) fun cout hcout ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨homv.1, hcout⟩)
    hpw evs hev
  rw [homv.1, homv.2, hcout, ← hw', hchk]

end Lvm6.QK

end

-- New for lvm6 (WP CB). The interface between CB's layer gadget and its neighbours: how the node
-- circuit carries a Keccak GKR claim (value, `μ`, point, and its 1600 weights kept structured), and
-- the frozen HAR statements of one layer and of the two input ends (`docs/lvm6/stages/CB-circuit.md`).

/-!
# A Keccak claim in the circuit (CB, frozen interface)

The circuit never writes a claim's `1600` weights (season 1's WP-0: ≈ 9 k rows a layer). It keeps
what they are made of (`WRep`):

* `first rl`: leanVM's first claim, `firstWeightsF r_lane` (`weights_{64ℓ+z} = eq(r_lane, ℓ)·x^z`),
  carried by the cells of `r_lane` (the head's lane table is the gadget's business);
* `lt pos β`: the claim after a layer, `linearTransposeF (batchWF pos β)` (K0's `layerTailE2N`),
  carried by the cells of the 11 position challenges and `β`.

**`ClaimRep M o cl`**: the cells `o` represent the claim `cl` (value, `μ`, point, weights).

Frozen statements (generators as arguments, as `Lvm6QKStmt`):
* **`LayerHarStmt G`**: `G κ step q claim gate` re-executes K0's `layer6 κ step` (FORMAT6 §6.2 row 8,
  items `P18.layer κ`, lanes from `q`) on a represented claim and hands on a represented claim.
* **`TreeEndHarStmt G`**: `G κ q claim gate` re-executes `treeEnd6 (κ−4)` (row 10, `treeEndItems`) on
  a represented claim (`lt` weights, point of `κ − 3` coordinates) and hands on the end's cells.
* **`SpEndHarStmt G`**: the same for the sponge's `spongeEnd6 (h−4)` (§6.3).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-- How a claim's weights are carried. -/
inductive WRep where
  /-- leanVM's first claim, from the lane point's cells. -/
  | first (rl : List C2)
  /-- After a layer: `linearTransposeF (batchWF pos β)`. -/
  | lt (pos : List C2) (β : C2)

/-- The weights the cells stand for. -/
def wOf (M : Mem) : WRep → List E2
  | .first rl => firstWeightsF (rl.map (ev2 M))
  | .lt pos β => linearTransposeF (batchWF (pos.map (ev2 M)) (ev2 M β))

/-- **A claim in the circuit.** -/
structure ClaimC where
  value : C2
  mu : List C2
  point : List C2
  w : WRep

/-- **The cells represent the claim.** -/
def ClaimRep (M : Mem) (o : ClaimC) (cl : KClaim E2) : Prop :=
  ev2 M o.value = cl.value ∧ o.mu.map (ev2 M) = cl.mu ∧ o.point.map (ev2 M) = cl.point ∧
    wOf M o.w = cl.weights

/-- The items of the tree's input end (`16:1` RMFE zero-midstate: 4 low + top bit + 3 slot bits + 64 slices). -/
def treeEndItems : List Item := rep 8 (rnd 2 2) ++ [.E 64]

/-- **One layer** (statement): for `κ ≥ 5`, `step < 24`, with the gate on and the claim represented
(point of `κ − 4` coordinates), the gadget re-executes `layer6 κ step` and represents the next claim
(with `lt` weights). -/
def LayerHarStmt (G : ℕ → ℕ → ℕ → ClaimC → Cell → BM ClaimC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ step, step < 24 → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
          (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ ∃ pos β, o.w = .lt pos β)

/-- **The tree's input end** (statement). -/
def TreeEndHarStmt (G : ℕ → ℕ → ClaimC → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → (∃ pos β, claim.w = .lt pos β ∧ pos.length = 11) →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (G κ q claim gate) fun o ↦
          Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)

/-- The items of the multi-segment sponge's input end (zero-RMFE: 8 slot rounds + 64 slices). -/
def spEndItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 64]

/-- **One multi-segment layer** (`D = 3, S = 8`, zero-RMFE, statement): `step < 3`, `point.length = κ + 3`. -/
def LayerMultiHarStmt (G : ℕ → ℕ → ℕ → ClaimC → Cell → BM ClaimC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ step, step < 3 → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ + 3 → ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
          (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ ∃ pos β, o.w = .lt pos β)

/-- **The multi-segment sponge's input end** (statement). -/
def SpEndMultiHarStmt (G : ℕ → ℕ → ClaimC → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ h, 5 ≤ h → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = h + 3 → (∃ pos β, claim.w = .lt pos β ∧ pos.length = 11) →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (G h q claim gate) fun o ↦
          Runs M (layItems spEndItemsMulti q) (Lvm6.KB.spongeEnd6Multi h cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)

end Lvm6.QK

end

section
-- LvmQEqKeccakAlgG
-- New for lvm2 E2F (E2F-QH4): the Keccak GKR verifier's weight algebra (`LvmQEqKeccakAlg`…`Alg4`) over a field
-- parameter `F`, on `V`'s generic definitions (`LvmE2VBase`, `LvmE2VProg`), for the circuit at `E2` and `E3`.

/-!
# The Keccak weight algebra over a field

The circuit never writes a claim's `1600` position weights: it keeps the slice challenges `a` and the lane
weights `B` of the product weights `w(64ℓ + z) = eq(a, z)·B(ℓ)` and evaluates `Lᵀ(w)` (`linearTransposeF`)
through the guest's structured forms (`LvmQKeccakSpec`). Here the forms and their equalities with `V`'s
materialised weights hold over any field `F` (the `E3` statements of `LvmQEqKeccakAlg*` are their instances at
`FE`, the `E2` circuit's at `FE2`):

* forms: `eqAtG`, `prodWG`, `rotSumG`, `laneFormF` (**`lt_posF`**: entry `j` of `Lᵀ(prodW A B)` is a lane form),
  `weightedFG`, `lowTabG`/`highTabG`/`shiftLHG`, `flipFormG`,
  `rcBitG`, `iotaFG`, `firstWG` (`lanes ⊗ g^z`), `indexProdG`;
* **`lane_dotG`**: `Σ_z u(z)·Lᵀ(prodW A B)(64ℓ + z) = laneForm B (rotSum u A) ℓ`;
* `eqAtG_prod`, `eqAtG_split`, **`shift_LHG`** (the rotated `eq` sum through two 8-entry tables);
* **`iota_flipsG`**, **`iota_firstG`** (round constants use bits `2^i − 1`);
* **`weighted_firstG`** (`Σ_ℓ f(ℓ)·lanes(ℓ)·indexProd b`);
* the openings' fold (`slotWeightsF`, `foldRowsF`): **`open_committedG`**, **`open_inputG`**,
  `open_input_ltG`, `open_committed_firstG`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.E2V Finset

/-! ## Constants -/

theorem keccakPi_ltG {i : ℕ} (hi : i < 25) : keccakPi i < 25 := by
  unfold keccakPi; (clear * - i hi; omega)

theorem iotaPos_ltG {i : ℕ} (hi : i < 7) : iotaPos i < 64 := by
  unfold iotaPos
  interval_cases i <;> decide

/-- Round constants use the bits `2^i − 1` only (a submask of `Σ_i 2^(2^i − 1)`). -/
theorem rc_bitsG : ∀ rc ∈ keccakRC, ∀ z < 64, rc.toNat.testBit z = true →
    z ∈ (List.range 7).map iotaPos := by
  have hA : ∀ z < 64, (9223372039002292363 : Nat).testBit z = true → z ∈ (List.range 7).map iotaPos := by
    decide
  have hall : (keccakRC.all fun rc => rc.toNat &&& 9223372039002292363 == rc.toNat) = true := by decide
  intro rc hrc z hz ht
  have h1 := List.all_eq_true.mp hall rc hrc
  rw [beq_iff_eq] at h1
  apply hA z hz
  rw [← h1, Nat.testBit_land] at ht
  exact ((Bool.and_eq_true _ _).mp ht).2

section

variable {F : Type} [Field F]

/-! ## The forms -/

/-- `eq(a, z)`: entry `z` of `eqKernelF a`. -/
def eqAtG (a : List F) (z : ℕ) : F := (eqKernelF a).getD z 0

/-- The product weights `w(64ℓ + z) = A(z)·B(ℓ)`. -/
def prodWG (A : ℕ → F) (B : List F) : List F :=
  (List.range keccakBits).map fun j => A (j % 64) * B.getD (j / 64) 0

/-- `Σ_{z<64} u(z)·A((z + s) mod 64)`. -/
def rotSumG (u A : ℕ → F) (s : ℕ) : F := sumF ((List.range 64).map fun z => u z * A ((z + s) % 64))

/-- **Lane `ℓ`'s form** from `R = rotSum u A` (`laneForm`). -/
def laneFormF (B : List F) (R : ℕ → F) (l : ℕ) : F :=
  B.getD (keccakPi l) 0 * R (rho l) +
  sumF ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 1) % 5 + 5 * y)) 0 * R (rho ((l % 5 + 1) % 5 + 5 * y))) +
  sumF ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 4) % 5 + 5 * y)) 0 * R ((rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64))

/-- `Σ_{ℓ<25} f(ℓ) Σ_{z<64} e(z)·W(64ℓ + z)`. -/
def weightedFG (f e W : List F) : F :=
  sumF ((List.range 25).map fun l => f.getD l 0 * sumF ((List.range 64).map fun z => e.getD z 0 * W.getD (64 * l + z) 0))

/-- `L_c(r_l)` (`lowTab`). -/
def lowTabG (a b : List F) (c rl : ℕ) : F :=
  sumF ((List.range 8).map fun z =>
    if (z + rl) / 8 = c then eqAtG (b.take 3) z * eqAtG (a.take 3) ((z + rl) % 8) else 0)

/-- `H(k)` (`highTab`). -/
def highTabG (a b : List F) (k : ℕ) : F :=
  sumF ((List.range 8).map fun z => eqAtG (b.drop 3) z * eqAtG (a.drop 3) ((z + k) % 8))

/-- `shift(r)` from the tables (`shiftLH`). -/
def shiftLHG (a b : List F) (r : ℕ) : F :=
  lowTabG a b 0 (r % 8) * highTabG a b (r / 8) + lowTabG a b 1 (r % 8) * highTabG a b ((r / 8 + 1) % 8)

/-- `flip_i`, the weight of slice `2^i − 1` of lane `0` as a lane form (`flipForm`). -/
def flipFormG (B : List F) (A : ℕ → F) (i : ℕ) : F :=
  laneFormF B (fun s => A ((iotaPos i + s) % 64)) 0

/-- Bit `2^i − 1` of a round constant (`rcBit`). -/
def rcBitG (rc : UInt64) (i : ℕ) : F := if rc.toNat.testBit (iotaPos i) then 1 else 0

/-- The iota sum on weights `W`: `Σ_{z ∈ bits(rc)} W(z)` (`iotaF`). -/
def iotaFG (rc : UInt64) (W : List F) : F :=
  sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (W.getD z 0) else none)

/-- The first claim's weights: lane `ℓ`'s weight times `g^z` (`firstW` at `g = x`). -/
def firstWG (g : F) (lanes : List F) : List F :=
  (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * g ^ (j % 64)

/-- `Π_t (1 + b_t·(1 + g^(2^t)))` (`indexMle` at `g = x`). -/
def indexProdG (g : F) (b : List F) : F := ∏ t ∈ range b.length, (1 + b.getD t 0 * (1 + g ^ (2 ^ t)))

/-! ## Product weights through the transpose: `lane_dotG` -/

theorem prodWG_getD (A : ℕ → F) (B : List F) {j : ℕ} (hj : j < 1600) :
    (prodWG A B).getD j 0 = A (j % 64) * B.getD (j / 64) 0 := by
  simp [prodWG, keccakBits, List.getD_eq_getElem?_getD, hj]

theorem prodWG_length (A : ℕ → F) (B : List F) : (prodWG A B).length = 1600 := by
  simp [prodWG, keccakBits]

theorem gOf_prodWG (A : ℕ → F) (B : List F) {p : ℕ} (hp : p < 1600) :
    gOfF (prodWG A B) p = A ((p % 64 + rho (p / 64)) % 64) * B.getD (keccakPi (p / 64)) 0 := by
  have hpi := keccakPi_ltG (i := p / 64) (by (clear * - p hp; omega))
  have hd : LeanVM.Protocol.KeccakGkr.rhoPiDst p =
      64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64 := by
    unfold LeanVM.Protocol.KeccakGkr.rhoPiDst; rw [keccakPi_eqV, keccakRho_eqV]
  rw [gOfF, hd, prodWG_getD A B (by (clear * - p hpi hd; omega))]
  have e1 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) % 64 =
      (p % 64 + keccakRho.getD (p / 64) 0) % 64 := by (clear * - p hd; omega)
  have e2 : (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) / 64 =
      keccakPi (p / 64) := by (clear * - p e1; omega)
  rw [e1, e2]
  rfl

theorem col_dotG (A u : ℕ → F) (B : List F) {x : ℕ} (hx : x < 5) (c : ℕ) :
    ∑ z ∈ range 64, u z * colLF (gOfF (prodWG A B)) x ((z + c) % 64) =
      ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + c) % 64 + rho (x + 5 * y)) % 64) := by
  simp only [colLF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_range] at hy hz
  rw [gOf_prodWG A B (by (clear * - x y z c hx hy; omega))]
  have e1 : (64 * (x + 5 * y) + (z + c) % 64) % 64 = (z + c) % 64 := by (clear * - x y z c; omega)
  have e2 : (64 * (x + 5 * y) + (z + c) % 64) / 64 = x + 5 * y := by (clear * - x y z c e1; omega)
  rw [e1, e2]
  ring

/-- **A lane of the transposed product weights against a slice vector `u`.** -/
theorem lane_dotG (A u : ℕ → F) (B : List F) {l : ℕ} (hl : l < 25) :
    sumF ((List.range 64).map fun z => u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0) =
      laneFormF B (rotSumG u A) l := by
  rw [sumF_map_range]
  have hz : ∀ z ∈ range 64, u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0 =
      u z * gOfF (prodWG A B) (64 * l + z) +
        u z * colLF (gOfF (prodWG A B)) ((l % 5 + 1) % 5) ((z + 0) % 64) +
        u z * colLF (gOfF (prodWG A B)) ((l % 5 + 4) % 5) ((z + 1) % 64) := by
    intro z hz
    simp only [Finset.mem_range] at hz
    rw [linearTransposeF_getD _ (by (clear * - l z hl hz; omega)), thetaTF]
    have e1 : (64 * l + z) / 64 % 5 = l % 5 := by (clear * - l z hz; omega)
    have e2 : (64 * l + z) % 64 = z := by (clear * - l z hz e1; omega)
    have e3 : (z + 0) % 64 = z := by (clear * - z l e1 e2; omega)
    rw [e1, e2, e3, mul_add, mul_add]
  rw [Finset.sum_congr rfl hz, Finset.sum_add_distrib, Finset.sum_add_distrib,
    col_dotG A u B (by (clear * - l; omega)), col_dotG A u B (by (clear * - l; omega))]
  have h1 : ∑ z ∈ range 64, u z * gOfF (prodWG A B) (64 * l + z) =
      B.getD (keccakPi l) 0 * rotSumG u A (rho l) := by
    rw [rotSumG, sumF_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hz
    rw [gOf_prodWG A B (by (clear * - l z hl hz; omega))]
    have e1 : (64 * l + z) % 64 = z := by (clear * - l z hz; omega)
    have e2 : (64 * l + z) / 64 = l := by (clear * - l z e1; omega)
    rw [e1, e2]
    ring
  have h2 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 0) % 64 + rho (x + 5 * y)) % 64) =
      sumF ((List.range 5).map fun y => B.getD (keccakPi (x + 5 * y)) 0 * rotSumG u A (rho (x + 5 * y))) := by
    intro x
    rw [sumF_map_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSumG, sumF_map_range]
    simp only [Nat.add_zero, Nat.mod_add_mod]
  have h3 : ∀ x, ∑ y ∈ range 5, B.getD (keccakPi (x + 5 * y)) 0 *
        ∑ z ∈ range 64, u z * A (((z + 1) % 64 + rho (x + 5 * y)) % 64) =
      sumF ((List.range 5).map fun y =>
        B.getD (keccakPi (x + 5 * y)) 0 * rotSumG u A ((rho (x + 5 * y) + 1) % 64)) := by
    intro x
    rw [sumF_map_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rotSumG, sumF_map_range]
    rw [Finset.sum_congr rfl (fun z _ => by
      rw [show ((z + 1) % 64 + rho (x + 5 * y)) % 64 = (z + (rho (x + 5 * y) + 1) % 64) % 64 by (clear * - z x y l; omega)])]
  rw [h1, h2, h3]
  rfl

/-- **Entry `j` of the transposed product weights** is a lane form at slice `j mod 64` (`lt_pos` over `F`). -/
theorem lt_posF (A : ℕ → F) (B : List F) {j : ℕ} (hj : j < 1600) :
    (linearTransposeF (prodWG A B)).getD j 0 = laneFormF B (fun s => A ((j % 64 + s) % 64)) (j / 64) := by
  have h := lane_dotG A (fun z => if z = j % 64 then 1 else 0) B (l := j / 64) (by (clear * - j hj; omega))
  rw [sumF_map_range] at h
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    show j % 64 < 64 from Nat.mod_lt _ (by (clear * - j; omega)), if_true] at h
  rw [show 64 * (j / 64) + j % 64 = j by (clear * - j; omega)] at h
  rw [h]
  congr 1
  funext s
  unfold rotSumG
  rw [sumF_map_range]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    show j % 64 < 64 from Nat.mod_lt _ (by (clear * - j; omega)), if_true]

/-! ## `eqKernelF` entries: the product formula, the split, the rotated sum -/

theorem getD_map_mulG (l : List F) (c : F) (z : ℕ) : (l.map (· * c)).getD z 0 = l.getD z 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[z]? <;> simp

/-- The product formula's factors. -/
def eqProdG (p : List F) (z : ℕ) : F :=
  ∏ t ∈ range p.length, (if z.testBit t then p.getD t 0 else 1 + p.getD t 0)

/-- **`eq(p, z) = Π_t (bit t of z ? p_t : 1 + p_t)`** below `2^|p|`. -/
theorem eqAtG_prod : ∀ (p : List F) {z : ℕ}, z < 2 ^ p.length → eqAtG p z = eqProdG p z := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro z hz; simp at hz; subst hz; simp [eqAtG, eqKernelF, eqProdG]
  | append_singleton p r ih =>
    intro z hz
    have hl := eqKernelF_length p
    rw [List.length_append, List.length_singleton, pow_succ] at hz
    have hget : ∀ t < p.length, (p ++ [r]).getD t 0 = p.getD t 0 := by
      intro t ht; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]
    have hlast : (p ++ [r]).getD p.length 0 = r := by simp [List.getD_eq_getElem?_getD]
    unfold eqProdG
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, hlast]
    rw [Finset.prod_congr rfl (fun t ht => by rw [hget t (Finset.mem_range.mp ht)])]
    unfold eqAtG
    rw [eqKernelF_append]
    by_cases hz' : z < 2 ^ p.length
    · rw [List.getD_append _ _ _ _ (by simp [hl, hz']), getD_map_mulG]
      have := ih hz'
      unfold eqAtG eqProdG at this
      rw [this, Nat.testBit_lt_two_pow hz']
      simp
    · obtain ⟨z', rfl⟩ : ∃ z', z = 2 ^ p.length + z' := ⟨z - 2 ^ p.length, by omega⟩
      have hz'' : z' < 2 ^ p.length := by omega
      rw [List.getD_append_right _ _ _ _ (by simp [hl]), List.length_map, hl,
        show 2 ^ p.length + z' - 2 ^ p.length = z' by omega, getD_map_mulG]
      have := ih hz''
      unfold eqAtG eqProdG at this
      rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz'']
      simp only [Bool.not_false, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)]

/-- **`eq` of a 6-point splits** into its low and high three coordinates. -/
theorem eqAtG_split {a : List F} (ha : a.length = 6) {z : ℕ} (hz : z < 64) :
    eqAtG a z = eqAtG (a.take 3) (z % 8) * eqAtG (a.drop 3) (z / 8) := by
  rw [eqAtG_prod a (by rw [ha]; (clear * - hz; omega)), eqAtG_prod _ (by simp [ha]; (clear * - z F a; omega)),
    eqAtG_prod _ (by simp [ha]; (clear * - z F a hz; omega))]
  unfold eqProdG
  rw [ha, show (6 : ℕ) = 3 + 3 from rfl, Finset.prod_range_add]
  simp only [List.length_take, List.length_drop, ha, show min 3 6 = 3 from rfl,
    show 6 - 3 = 3 from rfl]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hb : (z % 8).testBit t = z.testBit t := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp [ht']
    have hg : (a.take 3).getD t 0 = a.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, ht']
    rw [hb, hg]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hb : (z / 8).testBit t = z.testBit (3 + t) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    have hg : (a.drop 3).getD t 0 = a.getD (3 + t) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hb, hg]

/-- **The rotated `eq` sum through the guest's tables** (`keccak_shifts_eq`). -/
theorem shift_LHG {a b : List F} (ha : a.length = 6) (hb : b.length = 6) {r : ℕ} (hr : r < 64) :
    rotSumG (eqAtG b) (eqAtG a) r = shiftLHG a b r := by
  have hterm : ∀ zh < 8, ∀ zl < 8, eqAtG b (8 * zh + zl) * eqAtG a ((8 * zh + zl + r) % 64) =
      (eqAtG (b.take 3) zl * eqAtG (a.take 3) ((zl + r % 8) % 8)) *
        (eqAtG (b.drop 3) zh * eqAtG (a.drop 3) ((zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8)) := by
    intro zh hzh zl hzl
    rw [eqAtG_split hb (by (clear * - zh zl F a b r hzh hzl; omega)), eqAtG_split ha (by (clear * - zh zl r F a b; omega))]
    have e1 : (8 * zh + zl) % 8 = zl := by (clear * - zh zl F a b r hzl; omega)
    have e2 : (8 * zh + zl) / 8 = zh := by (clear * - zh zl F a b r e1; omega)
    have e3 : (8 * zh + zl + r) % 64 % 8 = (zl + r % 8) % 8 := by (clear * - zh zl r F a b e1; omega)
    have e4 : (8 * zh + zl + r) % 64 / 8 = (zh + (r / 8 + (zl + r % 8) / 8) % 8) % 8 := by (clear * - zh zl r F a b e1 e3; omega)
    rw [e1, e2, e3, e4]
    ring
  unfold rotSumG
  rw [sumF_map_range, show (64 : ℕ) = 8 * 8 from rfl, sum_range_mulB,
    Finset.sum_congr rfl (fun zh hzh => Finset.sum_congr rfl (fun zl hzl =>
      hterm zh (Finset.mem_range.mp hzh) zl (Finset.mem_range.mp hzl))), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold shiftLHG lowTabG highTabG
  simp only [sumF_map_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zl hzl => ?_
  have hzl' := Finset.mem_range.mp hzl
  rcases (show (zl + r % 8) / 8 = 0 ∨ (zl + r % 8) / 8 = 1 by (clear * - zl r F a b hzl'; omega)) with hc | hc
  · rw [hc, if_pos rfl, if_neg (by decide), zero_mul, Nat.add_zero, add_zero,
      Nat.mod_eq_of_lt (show r / 8 < 8 by (clear * - r F a b hr zl; omega))]
  · rw [hc, if_neg (by decide), if_pos rfl, zero_mul, zero_add]

/-! ## The iota term -/

theorem sumF_filterMapG (P : ℕ → Bool) (g : ℕ → F) (n : ℕ) :
    sumF ((List.range n).filterMap fun z => if P z then some (g z) else none) =
      ∑ z ∈ range n, if P z then g z else 0 := by
  rw [sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : P n <;> simp [h]

/-- **The iota sum for a round constant** reads the weights at `2^i − 1` only. -/
theorem iotaF_reduceG {rc : UInt64} (hrc : rc ∈ keccakRC) (W : List F) :
    iotaFG rc W = sumF ((List.range 7).map fun i => rcBitG rc i * W.getD (iotaPos i) 0) := by
  unfold iotaFG
  rw [sumF_filterMapG (fun z => rc.toNat.testBit z) (fun z => W.getD z 0), sumF_map_range]
  have hsub : (range 7).image iotaPos ⊆ range 64 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (iotaPos_ltG (Finset.mem_range.mp hi))
  rw [← Finset.sum_subset hsub (fun z hz hz' => by
    have hz64 := Finset.mem_range.mp hz
    by_cases hb : rc.toNat.testBit z = true
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (rc_bitsG rc hrc z hz64 hb)
      exact hz' (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), rfl⟩)
    · simp [hb])]
  rw [Finset.sum_image (fun i hi j hj hij => by
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    unfold iotaPos at hij
    interval_cases i <;> interval_cases j <;> simp_all)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rcBitG
  by_cases hb : rc.toNat.testBit (iotaPos i) = true <;> simp [hb]

/-- The weight at slice `2^i − 1` of lane `0` of the transposed product weights is `flipFormG`. -/
theorem lt_flipG (A : ℕ → F) (B : List F) {i : ℕ} (hi : i < 7) :
    (linearTransposeF (prodWG A B)).getD (iotaPos i) 0 = flipFormG B A i := by
  have h := lane_dotG A (fun z => if z = iotaPos i then 1 else 0) B (l := 0) (by decide)
  rw [sumF_map_range] at h
  simp only [Nat.mul_zero, Nat.zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, iotaPos_ltG hi, if_true] at h
  rw [h]
  unfold flipFormG
  congr 1
  funext s
  unfold rotSumG
  rw [sumF_map_range]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, iotaPos_ltG hi, if_true]

/-- **The iota term on transposed product weights**, for every round constant. -/
theorem iota_flipsG {rc : UInt64} (hrc : rc ∈ keccakRC) (A : ℕ → F) (B : List F) :
    iotaFG rc (linearTransposeF (prodWG A B)) =
      sumF ((List.range 7).map fun i => rcBitG rc i * flipFormG B A i) := by
  rw [iotaF_reduceG hrc, List.map_congr_left (fun i hi => by rw [lt_flipG A B (List.mem_range.mp hi)])]

/-! ## The first claim: weights `lanes ⊗ g^z` -/

theorem firstWG_getD (g : F) (lanes : List F) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    (firstWG g lanes).getD (64 * l + z) 0 = lanes.getD l 0 * g ^ z := by
  have h : 64 * l + z < 1600 := by (clear * - l z hl hz; omega)
  simp only [firstWG, keccakBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range h, Option.map_some, Option.getD_some]
  rw [show (64 * l + z) / 64 = l by (clear * - l z hz; omega), show (64 * l + z) % 64 = z by (clear * - l z hz; omega)]

theorem firstWG_length (g : F) (lanes : List F) : (firstWG g lanes).length = 1600 := by
  simp [firstWG, keccakBits]

/-- `Σ_{z<2^n} eq(β, z)·g^z = Π_t ((1 + β_t) + β_t·g^(2^t))` (product formula). -/
theorem sum_eqProd_powG (β : ℕ → F) (g : F) : ∀ n : ℕ,
    ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z =
      ∏ t ∈ range n, ((1 + β t) + β t * g ^ (2 ^ t))
  | 0 => by simp
  | n + 1 => by
    have h1 : ∑ z ∈ range (2 ^ n), (∏ t ∈ range (n + 1), (if z.testBit t then β t else 1 + β t)) * g ^ z =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z * (1 + β n) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hz']
      simp only [Bool.false_eq_true, ite_false]
      ring
    have h2 : ∑ z ∈ range (2 ^ n),
        (∏ t ∈ range (n + 1), (if (2 ^ n + z).testBit t then β t else 1 + β t)) * g ^ (2 ^ n + z) =
        ∑ z ∈ range (2 ^ n), (∏ t ∈ range n, (if z.testBit t then β t else 1 + β t)) * g ^ z *
          (β n * g ^ (2 ^ n)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hz', pow_add]
      simp only [Bool.not_false, ite_true]
      rw [Finset.prod_congr rfl (fun t ht => by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)])]
      ring
    rw [pow_succ, show 2 ^ n * 2 = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add, h1, h2,
      Finset.prod_range_succ, ← sum_eqProd_powG β g n, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_add]

/-- `Σ_z eq(b, z)·g^z = indexProd g b` for a six-point. -/
theorem sum_eq_gen_powG (g : F) {b : List F} (hb : b.length = 6) :
    ∑ z ∈ range 64, eqAtG b z * g ^ z = indexProdG g b := by
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [eqAtG_prod b (by rw [hb]; exact Finset.mem_range.mp hz)])]
  unfold eqProdG indexProdG
  rw [hb, show (64 : ℕ) = 2 ^ 6 from rfl, sum_eqProd_powG (fun t => b.getD t 0) g 6]
  refine Finset.prod_congr rfl fun t _ => by ring

/-- **The first claim's final-check weight**: `(Σ_ℓ f(ℓ)·lanes(ℓ))·indexProd g b`. -/
theorem weighted_firstG (g : F) (f lanes b : List F) (hb : b.length = 6) :
    weightedFG f (eqKernelF b) (firstWG g lanes) =
      sumF ((List.range 25).map fun l => f.getD l 0 * lanes.getD l 0) * indexProdG g b := by
  unfold weightedFG
  rw [sumF_map_range, sumF_map_range, Finset.sum_mul, ← sum_eq_gen_powG g hb]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [sumF_map_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [firstWG_getD g lanes (Finset.mem_range.mp hl) (Finset.mem_range.mp hz)]
  unfold eqAtG
  ring

/-- **The first claim's iota term**, per bit: `Σ_i rcBit_i · lanes(0)·g^(2^i−1)`. -/
theorem iota_firstG (g : F) {rc : UInt64} (hrc : rc ∈ keccakRC) (lanes : List F) :
    iotaFG rc (firstWG g lanes) =
      sumF ((List.range 7).map fun i => rcBitG rc i * (lanes.getD 0 0 * g ^ iotaPos i)) := by
  rw [iotaF_reduceG hrc]
  refine congrArg sumF (List.map_congr_left (fun i hi => ?_))
  have h := firstWG_getD g lanes (l := 0) (by decide) (iotaPos_ltG (List.mem_range.mp hi))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]

/-! ## The openings (`slotWeightsF` folded by `foldRowsF`) -/

/-- The folded slot weights at column `z`. -/
theorem open_fold_getDG (logSteps : ℕ) (claim : KClaim F) (first count : ℕ) (hfc : first + count ≤ 2)
    {slot : List F} (hs : slot.length = 6) {z : ℕ} (hz : z < 64) :
    (foldRowsF slot (slotWeightsF logSteps claim first count)).getD z 0 =
      ∑ o ∈ range 64, eqAtG slot o *
        slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights first count o z := by
  obtain ⟨-, -, h3⟩ := foldAllF_eq slot (slotWeightsF logSteps claim first count)
    (by rw [slotWeightsF_length _ _ _ _ hfc, hs]; rfl)
    (fun o ho => slotWeightsF_row_length _ _ _ _ hfc (by rwa [slotWeightsF_length _ _ _ _ hfc] at ho))
  rw [foldRowsF_eq, h3 z hz, hs, show (2 : ℕ) ^ 6 = 64 from rfl]
  refine Finset.sum_congr rfl fun o ho => ?_
  have ho' := Finset.mem_range.mp ho
  rw [slotWeightsF_getD _ _ _ _ hfc ho', eqAtG, eqKernelF_getD, ite_eq_left (by rw [hs]; exact ho')]

theorem fold_lengthG (logSteps : ℕ) (claim : KClaim F) (first count : ℕ) (hfc : first + count ≤ 2)
    {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim first count)).length = 64 :=
  (foldAllF_eq slot (slotWeightsF logSteps claim first count)
    (by rw [slotWeightsF_length _ _ _ _ hfc, hs]; rfl)
    (fun o ho => slotWeightsF_row_length _ _ _ _ hfc (by rwa [slotWeightsF_length _ _ _ _ hfc] at ho))).2.1

/-- **The committed outputs' opening** (`first = 1`, `count = 1`): column `0` of the fold. -/
theorem open_committedG (logSteps : ℕ) (claim : KClaim F) {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim 1 1)).getD 0 0 =
      sumF ((List.range 25).map fun l => eqAtG slot (25 + l) *
        (eqKernelF (claim.point.drop (logSteps - 4))).getD 0 0 * claim.weights.getD (64 * l) 0) := by
  rw [open_fold_getDG _ _ _ _ (by decide) hs (by decide), sumF_map_range,
    show (64 : ℕ) = 25 + (25 + 14) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ o ∈ range 25, eqAtG slot o *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 1 1 o 0 = 0 :=
    Finset.sum_eq_zero fun o ho => by
      rw [slotWtF, if_neg (by have := Finset.mem_range.mp ho; (clear * - o F slot this; omega)), mul_zero]
  have h2 : ∑ k ∈ range 14, eqAtG slot (25 + (25 + k)) *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 1 1 (25 + (25 + k)) 0 = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [slotWtF, if_neg (by (clear * - k F slot; omega)), mul_zero]
  rw [h0, h2, zero_add, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [slotWtF, if_pos (by (clear * - l F slot hl'; omega)), show (25 + l) / 25 - 1 = 0 by (clear * - l F slot hl'; omega), show (25 + l) % 25 = l by (clear * - l F slot hl'; omega),
    Nat.add_zero, mul_assoc]

theorem dotF_eq_sumG {l r : List F} (hl : l.length = 64) (hr : r.length = 64) :
    dotF l r = ∑ z ∈ range 64, l.getD z 0 * r.getD z 0 := by
  rw [dotF_eq _ _ (by rw [hl, hr]), hl]

/-- **The inputs' opening** (`first = 0`, `count = 2`): the fold against the 64 slices. -/
theorem open_inputG (logSteps : ℕ) (claim : KClaim F) {slot slices : List F} (hs : slot.length = 6)
    (hsl : slices.length = 64) :
    dotF (foldRowsF slot (slotWeightsF logSteps claim 0 2)) slices =
      sumF ((List.range 2).map fun s => sumF ((List.range 25).map fun l =>
        eqAtG slot (25 * s + l) * (eqKernelF (claim.point.drop (logSteps - 4))).getD s 0 *
          sumF ((List.range 64).map fun z => slices.getD z 0 * claim.weights.getD (64 * l + z) 0))) := by
  rw [dotF_eq_sumG (fold_lengthG _ _ _ _ (by decide) hs) hsl]
  rw [Finset.sum_congr rfl (fun z hz => by
    rw [open_fold_getDG _ _ _ _ (by decide) hs (Finset.mem_range.mp hz), Finset.sum_mul]),
    Finset.sum_comm, show (64 : ℕ) = 2 * 25 + 14 from rfl, Finset.sum_range_add]
  have h2 : ∑ k ∈ range 14, ∑ z ∈ range 64, eqAtG slot (2 * 25 + k) *
      slotWtF (eqKernelF (claim.point.drop (logSteps - 4))) claim.weights 0 2 (2 * 25 + k) z *
        slices.getD z 0 = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => by
      rw [slotWtF, if_neg (by (clear * - k z F slot slices; omega)), mul_zero, zero_mul]
  rw [h2, add_zero, sum_range_mulB, sumF_map_range]
  refine Finset.sum_congr rfl fun s hs' => ?_
  rw [sumF_map_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hs2 := Finset.mem_range.mp hs'
  have hl' := Finset.mem_range.mp hl
  rw [sumF_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_range.mp hz
  rw [slotWtF, if_pos (by (clear * - s l z F slot slices hs2 hl' hz'; omega)), show (25 * s + l) / 25 - 0 = s by (clear * - s l F slot slices hs2 hl' z; omega),
    show (25 * s + l) % 25 = l by (clear * - s l F slot slices hl' z; omega)]
  ring

/-- The inputs' opening on transposed product weights: lane forms against the slices. -/
theorem open_input_ltG (logSteps : ℕ) (claim : KClaim F) (A : ℕ → F) (B : List F)
    (hw : claim.weights = linearTransposeF (prodWG A B)) {slot slices : List F}
    (hs : slot.length = 6) (hsl : slices.length = 64) :
    dotF (foldRowsF slot (slotWeightsF logSteps claim 0 2)) slices =
      sumF ((List.range 2).map fun s => sumF ((List.range 25).map fun l =>
        eqAtG slot (25 * s + l) * (eqKernelF (claim.point.drop (logSteps - 4))).getD s 0 *
          laneFormF B (rotSumG (fun z => slices.getD z 0) A) l)) := by
  rw [open_inputG logSteps claim hs hsl, hw]
  refine congrArg sumF (List.map_congr_left fun s _ => congrArg sumF (List.map_congr_left fun l hl => ?_))
  rw [lane_dotG A (fun z => slices.getD z 0) B (List.mem_range.mp hl)]

/-- The committed outputs' opening on the first claim's weights (`lanes ⊗ g^z`, slice `0`). -/
theorem open_committed_firstG (g : F) (logSteps : ℕ) (claim : KClaim F) (lanes : List F)
    (hw : claim.weights = firstWG g lanes) {slot : List F} (hs : slot.length = 6) :
    (foldRowsF slot (slotWeightsF logSteps claim 1 1)).getD 0 0 =
      sumF ((List.range 25).map fun l => eqAtG slot (25 + l) *
        (eqKernelF (claim.point.drop (logSteps - 4))).getD 0 0 * lanes.getD l 0) := by
  rw [open_committedG logSteps claim hs, hw]
  refine congrArg sumF (List.map_congr_left fun l hl => ?_)
  have h := firstWG_getD g lanes (List.mem_range.mp hl) (z := 0) (by decide)
  rw [Nat.add_zero] at h
  rw [h, pow_zero, mul_one]

end

end Lvm.Q1

end

-- New for lvm6 (WP CB-L). The weight algebra of one normalized Keccak layer in CB's circuit form,
-- over a field: the next claim's weights as product weights, the final check's weight and the iota
-- term on the two kinds of carried weights (`WRep`). Season 1's `LvmQEqKeccakAlgG` and the
-- algebra part of the parked `LvmE2QKLayerEq` (`dot_take_weighted`, `next_weights`), restated
-- over a field parameter.

/-!
# The layer's weight algebra (CB-L)

* **`batchW_eq`**: the next claim's batched weights `batchWF p β` (`p` the 11 position
  challenges) are the product weights `eq(p₀…₅, ·) ⊗ B`, `B` the 25 lane weights from `p₆…₁₀` and
  `β` (`laneWB`).
* **`firstW_eq`**: leanVM's first weights are the product weights `x^z ⊗ eq(r_lane, ·)`.
* **`dot_prod`**, **`dot_lt`**: the final check's weight `dot(eq(lp)[:1600], W)` for product
  weights (two sums) and for transposed product weights (25 lane forms of the rotated sum).
* **`iotaSF_two`**: the iota correction at `Shape.v1` is `(1 + r)·ι(rc₀, W) + r·ι(rc₁, W)`, `r`
  the segment coordinate; `prodWG_iota`: a product weight at slice `2^i − 1` of lane `0`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open Lvm Lvm.E2V Lvm.Q1 Finset
open LeanVM.Protocol.KeccakGkr (Shape)
open LeanVM.Parameters (E2)

section

variable {F : Type} [Field F]

/-! ## `eq` of an 11-point, the final check's weight -/

/-- `eq` of an 11-point at `j < 2^11` splits into the low six and high five coordinates. -/
theorem eqKernelF_split11 {lp : List F} (hl : lp.length = 11) {j : ℕ} (hj : j < 2048) :
    (eqKernelF lp).getD j 0 = eqAtG (lp.take 6) (j % 64) * (eqKernelF (lp.drop 6)).getD (j / 64) 0 := by
  have ht : (lp.take 6).length = 6 := by simp [hl]
  have hd : (lp.drop 6).length = 5 := by simp [hl]
  rw [eqKernelF_getD, ite_eq_left (by rw [hl]; exact hj), eqAtG, eqKernelF_getD, eqKernelF_getD,
    ite_eq_left (by rw [ht]; exact Nat.mod_lt _ (by omega)), ite_eq_left (by rw [hd]; omega),
    ← List.take_append_drop 6 lp, eqAtF_append, List.take_append_drop, ht, eqAtF_mod (lp.take 6) j, ht]
  rfl

/-- **`V`'s `dot(eq[:1600], W)`** on an 11-point is the lane-then-slice weighted sum. -/
theorem dot_take_weighted {lp W : List F} (hl : lp.length = 11) (hW : W.length = 1600) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) W =
      weightedFG (eqKernelF (lp.drop 6)) (eqKernelF (lp.take 6)) W := by
  rw [show LeanVM.Protocol.Verifier.keccakBits = W.length by rw [hW]; rfl,
    dotF_eq _ _ (by simp [eqKernelF_length, hl, hW]), List.length_take, eqKernelF_length, hl, hW]
  rw [show min 1600 (2 ^ 11) = 25 * 64 from rfl, sum_range_mulB, weightedFG, sumF_map_range]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25 := Finset.mem_range.mp hl'
  rw [sumF_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64 := Finset.mem_range.mp hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD,
    eqKernelF_split11 hl (by omega), show (64 * l + z) % 64 = z by omega,
    show (64 * l + z) / 64 = l by omega]
  unfold eqAtG
  ring

/-- **The final check's weight on product weights** `C ⊗ B`: two sums. -/
theorem dot_prod {lp : List F} (hl : lp.length = 11) (C : ℕ → F) (B : List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (prodWG C B) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 * B.getD l 0) *
        sumF ((List.range 64).map fun z ↦ (eqKernelF (lp.take 6)).getD z 0 * C z) := by
  rw [dot_take_weighted hl (prodWG_length _ _), weightedFG, sumF_map_range, sumF_map_range,
    sumF_map_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25 := Finset.mem_range.mp hl'
  rw [sumF_map_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64 := Finset.mem_range.mp hz
  rw [prodWG_getD C B (by omega), show (64 * l + z) % 64 = z by omega,
    show (64 * l + z) / 64 = l by omega]
  ring

/-- **The final check's weight on transposed product weights**: 25 lane forms of the rotated sum. -/
theorem dot_lt {lp : List F} (hl : lp.length = 11) (a B : List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (linearTransposeF (prodWG (eqAtG a) B)) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 *
        laneFormF B (rotSumG (eqAtG (lp.take 6)) (eqAtG a)) l) := by
  rw [dot_take_weighted hl (linearTransposeF_length _), weightedFG]
  refine congrArg sumF (List.map_congr_left fun l hl' ↦ ?_)
  rw [lane_dotG _ _ _ (List.mem_range.mp hl')]
  rfl

/-- The rotated sum reads its shift modulo 64. -/
theorem rotSum_mod (u A : ℕ → F) (s : ℕ) : rotSumG u A (s % 64) = rotSumG u A s := by
  unfold rotSumG
  refine congrArg sumF (List.map_congr_left fun z _ ↦ ?_)
  rw [Nat.add_mod_mod]

/-! ## The next claim's weights -/

theorem along_split (j k : ℕ) :
    LeanVM.Protocol.Verifier.keccakAlong j k = 64 * (keccakAlong (64 * (j / 64)) k / 64) + j % 64 := by
  rw [← keccakAlong_eqV]
  unfold keccakAlong
  simp only []
  omega

/-- The 25 lane weights of the next claim: `eq_L(ℓ) + β·(eq_L(x+4) + β·eq_L(x+3))`. -/
def laneWB (p : List F) (beta : F) : List F :=
  (List.range 25).map fun l ↦ (eqKernelF (p.drop 6)).getD l 0 + beta *
    ((eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 4 / 64) 0 + beta *
      (eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 3 / 64) 0)

theorem next_weights {lp : List F} (hl : lp.length = 11) (beta : F) :
    (List.range LeanVM.Protocol.Verifier.keccakBits).map (fun j ↦
      (eqKernelF lp).getD j 0 + beta * ((eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 4) 0 +
        beta * (eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 3) 0)) =
    prodWG (eqAtG (lp.take 6)) (laneWB lp beta) := by
  unfold prodWG laneWB
  rw [show LeanVM.Protocol.Verifier.keccakBits = keccakBits from rfl]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < 1600 := List.mem_range.mp hj
  have ha : ∀ k, k < 5 → keccakAlong (64 * (j / 64)) k / 64 < 25 := by
    intro k _; unfold keccakAlong; simp only []; omega
  rw [along_split j 4, along_split j 3, eqKernelF_split11 hl (by omega),
    eqKernelF_split11 hl (by have := ha 4 (by omega); omega),
    eqKernelF_split11 hl (by have := ha 3 (by omega); omega),
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) % 64 = j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) % 64 = j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) / 64 = keccakAlong (64 * (j / 64)) 4 / 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) / 64 = keccakAlong (64 * (j / 64)) 3 / 64 by omega,
    List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  ring

/-- **The next claim's weights are product weights** `eq(p₀…₅, ·) ⊗ laneWB p β`. -/
theorem batchW_eq {p : List F} (hp : p.length = 11) (beta : F) :
    batchWF p beta = prodWG (eqAtG (p.take 6)) (laneWB p beta) :=
  next_weights hp beta

/-! ## The iota term -/

/-- The round constant of segment `seg` at layer `step` (`Shape.v1`: 12 layers a segment). -/
def rcAt (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (12 * (seg + 1) - step - 1) 0

theorem rcAt_mem {step seg : ℕ} (hs : step < 12) (hg : seg < 2) : rcAt step seg ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAt
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- The round constant of segment `seg` at layer `step` (`D = 3, S = 8`: 3 layers a segment). -/
def rcAtB (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (3 * (seg + 1) - step - 1) 0

theorem rcAtB_mem {step seg : ℕ} (hs : step < 3) (hg : seg < 8) : rcAtB step seg ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAtB
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- **The multi-segment iota correction (`D = 3, S = 8`)**: the 8 segments' round constants,
weighted by `eqKernelF (cl.point.drop P)`. -/
theorem iotaSB_eq (P step : ℕ) (cl : KClaim F) :
    Lvm6.KB.iotaSB P step cl =
      sumF ((List.range 8).map fun seg ↦
        (eqKernelF (cl.point.drop P)).getD seg 0 * iotaFG (rcAtB step seg) cl.weights) := rfl

/-- **The iota correction at `Shape.v1`**: the two segments' round constants, weighted by the
segment coordinate `r = point[κ − 4]`. -/
theorem iotaSF_two (κ step : ℕ) (cl : KClaim F) (hκ : 5 ≤ κ) (hpt : cl.point.length = κ - 3) :
    iotaSF Shape.v1 κ step cl = (1 + cl.point.getD (κ - 4) 0) * iotaFG (rcAt step 0) cl.weights +
      cl.point.getD (κ - 4) 0 * iotaFG (rcAt step 1) cl.weights := by
  have hd : cl.point.drop (κ - 4) = [cl.point.getD (κ - 4) 0] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    apply List.ext_getElem (by simp [hpt]; omega)
    intro n h1 h2
    have hn : n = 0 := by simp at h2; omega
    subst hn
    simp
  have e0 : (eqKernelF [cl.point.getD (κ - 4) 0]).getD 0 0 = 1 + cl.point.getD (κ - 4) 0 := by
    simp [eqKernelF]
  have e1 : (eqKernelF [cl.point.getD (κ - 4) 0]).getD 1 0 = cl.point.getD (κ - 4) 0 := by
    simp [eqKernelF, List.getD_eq_getElem?_getD]
  show sumF ((List.range 2).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (12 * (segment + 1) - step - 1) 0) cl.weights) = _
  rw [hd, sumF_map_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [e0, e1, rcAt]

/-- The round constant at layer `step` (zero-midstate `D = 24, S = 1`: round `23 - step`). -/
def rcAtT (step : ℕ) : UInt64 := Lvm.keccakRC.getD (23 - step) 0

theorem rcAtT_mem {step : ℕ} (hs : step < 24) : rcAtT step ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAtT
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- **The iota correction for zero-midstate `D = 24, S = 1`**. -/
theorem iotaST_eq (step : ℕ) (cl : KClaim F) :
    Lvm6.K.iotaST step cl = iotaFG (rcAtT step) cl.weights := rfl

/-- **The iota correction at `Shape.tape`** (`cl.point.length = κ − 4`): single segment round `23 − step`. -/
theorem iotaSF_tape (κ step : ℕ) (cl : KClaim F) (hpt : cl.point.length = κ - 4) :
    iotaSF Shape.tape κ step cl = iotaFG (rcAtT step) cl.weights := by
  have hd : cl.point.drop (κ - 4) = [] := List.drop_eq_nil_of_le (by omega)
  have e0 : (eqKernelF ([] : List F)).getD 0 0 = 1 := rfl
  show sumF ((List.range 1).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (24 * (segment + 1) - step - 1) 0) cl.weights) = _
  rw [hd, sumF_map_range, Finset.sum_range_one]
  simp only [e0, one_mul, rcAtT, Nat.zero_add, Nat.mul_one, show 24 - step - 1 = 23 - step by omega]

theorem iotaPos_lt64 {i : ℕ} (hi : i < 7) : iotaPos i < 64 := iotaPos_ltG hi

/-- A product weight at slice `2^i − 1` of lane `0`. -/
theorem prodWG_iota (C : ℕ → F) (B : List F) {i : ℕ} (hi : i < 7) :
    (prodWG C B).getD (iotaPos i) 0 = C (iotaPos i) * B.getD 0 0 := by
  have h := iotaPos_ltG hi
  rw [prodWG_getD C B (by omega), Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

end

/-! ## The first claim -/

/-- **leanVM's first weights are product weights** `x^z ⊗ eq(r_lane, ·)`. -/
theorem firstW_eq (rl : List E2) :
    firstWeightsF rl = prodWG (fun z ↦ (nF (2 ^ z) : E2)) (eqKernelF rl) := by
  unfold firstWeightsF prodWG
  exact List.map_congr_left fun j _ ↦ mul_comm _ _

end Lvm6.QK
