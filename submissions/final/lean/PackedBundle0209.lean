import PackedBundle0205
import PackedBundle0204
import Lvm6VHdr
import Lvm6PhBTyCheck
import PackedBundle0187Part1
import PackedBundle0144Part1
import PackedBundle0208
import PackedBundle0116

section ScopeLvm6QKMid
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

/-- Its items (`8` plain rounds + `c_out`). -/
def midItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 1]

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

end Lvm6.QK

end ScopeLvm6QKMid

section ScopeLvm6QCWhir
-- New for lvm6 (WP CC). Generators and HARs of the opening family's transcript part: a fold round,
-- a level's fold rounds, the level interface (with position and value gadgets as parameters), one
-- level, and the ring group (CC-1 … CC-5 of `Lvm6QCStmt`).

/-!
# The opening's rounds, interface, level and ring group (generator and HAR)

The transcript part of the opening asserts nothing: its values are stream lanes (`ld2`), its
grinds are `PowLayO` (CD's PoW rows), its positions and opened values come from the gadgets the
statements take (`posG`, `valsG`). So the generators place no rows of their own:

* `roundGen g a`: `u₀, w, c₀, c₁` at `a, a + 2, a + 4, a + 6`, `α` at `a + 9`, `β` at `a + 18`;
  **`roundHar : RoundHarStmt roundGen`**. `roundsGen`, **`roundsHar`** (27 lanes a round).
* `tailGen`: the high part from `a`, the OOD point's answers (`ansAt`), `y`, the positions from
  `posG` on the query group's first `kq + 1` answers, `λ` its answer `kq + 1`, the values from
  `valsG` on the opened rows (`openRows`); **`tailHar L : TailHarStmt L (tailGen …)`** via
  `runsO_tailP` (the `RunsO` fact for any cells meeting the gadgets' conclusions).
* `levelGen`, **`levelHar L : LevelHarStmt L (levelGen …)`**: rounds, then the interface at
  `a + 27ℓ`, whose value gadget reads the rounds' cells.
* `ringGen g a`: `f`, `g`, `λ₀` = answers `0–7`, `8–15`, `16` of the group; **`ringHar`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

theorem runsO_of_eq {β : Type} {M : Mem} {l l' : List OEv} {p : VerifierProgram β} {P : β → Prop}
    (hl : l' = l) (h : RunsO M l p P) : RunsO M l' p P := hl ▸ h

/-- Answers `s … s + m − 1` of a ground group are the lanes `ansAt`. -/
theorem ans_slice {M : Mem} {a k : ℕ} {v : List E}
    (hv : v.map e2OfE = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) (s m : ℕ) (hsm : s + m ≤ k + 1) :
    ((v.drop s).take m).map e2OfE = (List.range m).map fun j ↦ ev2 M (ansAt a (s + j)) := by
  have hlen : v.length = k + 1 := by
    have := congrArg List.length hv
    simpa [draws] using this
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, List.length_range, hlen]
    omega
  · intro j h1 h2
    have hj : s + j < v.length := by
      simp only [List.length_map, List.length_take, List.length_drop, hlen] at h1
      omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [← ground_ansE hv (j := s + j) (by omega), List.getD_eq_getElem _ _ hj]

/-! ## Fold rounds -/

/-- **A fold round's cells**: the four scalars, `α`, `β`. -/
def roundCells (a : ℕ) : RndC :=
  ⟨ld2 a, ld2 (a + 2), ld2 (a + 4), ld2 (a + 6), ld2 (a + 9), ld2 (a + 18)⟩

theorem runsO_roundP (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    RunsO M (layRound g a) (Whir.roundP Whir.chalE2 g) (RndRep M (roundCells a)) := by
  refine runsO_of_eq ?_ (runsO_bind (runsO_readF M a) fun u hu ↦ runsO_bind (runsO_readF M (a + 2))
    fun w hw ↦ runsO_bind (runsO_readF M (a + 4)) fun c0 hc0 ↦ runsO_bind (runsO_readF M (a + 6))
    fun c1 hc1 ↦ runsO_bind (runsO_ground M hg 1 (a + 8)) fun v hv ↦
      runsO_pure (P := RndRep M (roundCells a)) ?_)
  · simp [layRound, layItems, bl, List.range_succ]
  · have h0 := ground_ans hv (j := 0) (by omega)
    have h1 := ground_ans hv (j := 1) le_rfl
    simp only [ansAt] at h0 h1
    refine ⟨hu.symm, hw.symm, hc0.symm, hc1.symm, ?_, ?_⟩
    · exact h0.symm
    · exact h1.symm

/-- The cells of `ℓ` rounds from lane `a`, 27 lanes apart. -/
def roundsCells (ℓ a : ℕ) : List RndC := (List.range ℓ).map fun j ↦ roundCells (a + 27 * j)

/-- **`ℓ` fold rounds' generator** (no rows). -/
def roundsGen (_g ℓ a : ℕ) (_gate : Cell) : BM (List RndC) := pure (roundsCells ℓ a)

theorem roundsGen_eq (g ℓ a : ℕ) (gate : Cell) : roundsGen g ℓ a gate = pure (roundsCells ℓ a) := rfl

theorem runsO_roundsP (M : Mem) {g : ℕ} (hg : g ≤ 64) : ∀ (ℓ a : ℕ),
    RunsO M (layRounds g ℓ a) (Whir.roundsP Whir.chalE2 g ℓ) (RndsRep M (roundsCells ℓ a))
  | 0, a => runsO_pure List.Forall₂.nil
  | ℓ + 1, a => by
    have e : roundsCells (ℓ + 1) a = roundCells a :: roundsCells ℓ (a + 27) := by
      simp only [roundsCells, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; ring
    rw [e]
    exact runsO_of_eq (List.append_nil _ ▸ rfl) (runsO_bind (runsO_roundP M hg a) fun r hr ↦
      runsO_bind (runsO_roundsP M hg ℓ (a + 27)) fun rs hrs ↦
        runsO_pure (P := RndsRep M _) (List.Forall₂.cons hr hrs))

variable {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m')

/-! ## The ring group -/

theorem runsO_readScalar (M : Mem) (a : ℕ) :
    RunsO M [.b (.k a)] VerifierProgram.readScalar fun _ ↦ True := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨x, rfl, trivial⟩
    | _ => exact absurd hx (by simp [OEvM, EvM])

end Lvm6.QC

end ScopeLvm6QCWhir

section ScopeSubfield32Ladder
-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`, `εIB = 2047·2^-139`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [26, 25, 23]`, `R = [10, 13, 15]`, `queries = [21, 16, 14]`, `Aends = [2111257, 376494, 49075]`).

/-!
# The slack ladder of shape B (`25x24x24-TIGHT-b228`, `M = 22`)

* `wGlueE2`, `den_wGlueE2`, `hglue_E2`: the two-OOD glue (`λ eq(z, ·) + λ² eq(z', ·) + Σ_k λ^(k+3) col_k`).
* `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS` (at `εIB = 1663·2^-139`).
* **`ladB`** (`midB0L`, `midB1`, `finB`), **`ladB_params`**, **`ladB_ok`** (from `1,490,966 − 6`).
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal

end Lvm6.Subfield32.Deployed

namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Ladder

section ScopeLvm6XDescBack
-- lvm6 DP6 (F-X8b-2): the opening read backwards, per level and per round, against the descent's decoder. Per
-- round, the decoded tuple *is* the backward chain's (FD1 on the first `d + 3` agreement positions recovers every
-- near tuple of that set: `descend6_near`), so the descent needs no MCA condition (`GoodL`), only W1's `ClaimBack`;
-- per level, `LvBack` exposes the start tuple's facts at every level of the ladder (`lvBack_of_open`, openBack's
-- proof). New.

/-!
# The backward chain, exposed per level and per round

* **`descend6_near`** (one round): if `T` is a near tuple of `Q` on `agree P (fold Q)` (W1's `NearT`: degree `≤ d`,
  at most one column lost) and `Tc` holds `P`'s coefficients, the descent's step `stepD` holds `T`'s coefficients.
  Uniqueness per round: the decoded tuple is every such `T`, so two near tuples of one agreement set coincide
  (`nearT_unique`, by `card_agree_inter_le` through the decoder).
* **`roundsBackD`** (a level's rounds): W1's `roundsBack` with the descent: from `GoodRs` (one `ClaimBack` a round),
  a start tuple `P` held as coefficients `Tc` with the start facts, the level's decoded coefficients
  `descD … (rs.map (α, β)) Q Tc` hold a tuple `T` of degree `≤ d` with `a ≤ |agree T Q|` and `W T = σ`.
* **`StartOK`**, **`LvBack`**: per level of a ladder, the rounds' `GoodRs` and the start tuple's facts (final level:
  the final polynomial; mid level: `cand hi U` for **every** tuple `U` of the next level's list satisfying the next
  claim). **`lvBack_of_open`**: `OpenSem` gives `LvBack` (openBack's proof, per level). **`openBack_of_lvBack`**:
  `LvBack` gives openBack's first-level tuple (so `LvBack` keeps all of openBack's content).
-/

set_option autoImplicit false

namespace Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

/-- **One round, against a near tuple**: FD1 on the first `d + 3` positions where the decoded folded tuple `P`
agrees with the fold returns the coefficients of any near tuple `T` of `Q` on that agreement set. -/
theorem descend6_near {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    {Tc : CT F m} (hR : RepT d Tc P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T) : RepT d (stepD b N d dom Q (α, β) Tc) T := by
  classical
  obtain ⟨hnd, hlen, hS⟩ := agreeS_spec (k := d + 1) (good := goodAt d Tc (foldQ dom α β Q)) (dom := dom)
    (w := foldQ dom α β Q) (T := P) (fun i h ↦ by
      have hR' : ∀ u, P u = _ := hR
      simp only [goodAt, mem_agree, hR', eval_dom hdom, wAtN, h, ↓reduceDIte]) (by omega)
  intro v
  obtain ⟨c, hc⟩ := exists_novel (by omega) hd (T v) (hT.1 v)
  have hone : ∃ e, ∀ j ∈ agreeS ℓ (d + 1) (goodAt d Tc (foldQ dom α β Q)), j ≠ e →
      wAtN (Q v) j = encN ptK c j := by
    have hl : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1 := hT.2
    have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
        (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ ((agree dom P (foldQ dom α β Q)).filter fun x ↦
          ∃ v, (T v).eval (dom x) ≠ Q v x) → wAtN (Q v) j = encN ptK c j := by
      intro j h hA hb
      have hv : (T v).eval (dom ⟨j, h⟩) = Q v ⟨j, h⟩ := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨hA, v, hne⟩)
      rw [wAtN, dite_cond_eq_true (eq_true h), ← hv, hc, eval_dom hdom]
    by_cases hne : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hne ⟨_, hm⟩
  have hdec := fd1F_correct b hN hN64 hnd hlen (fun j hj ↦ (hS j hj).1) hone
  rw [hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := hdec x (by omega)
  simp only [x.2, ↓reduceDIte] at hx
  simp only [stepD, hx]

theorem descD_succ_map {m N d j : ℕ} (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + (j + 1))) (Tc : CT F m) :
    descD b N d dom (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q Tc =
      stepD b N d dom Q ((rs.headD default).α, (rs.headD default).β)
        (descD b N d dom j (rs.tail.map fun r ↦ (r.α, r.β))
          (foldQ dom (rs.headD default).α (rs.headD default).β Q) Tc) := by
  cases rs <;> rfl

/-- **A level's rounds, backwards, on the descent's decoder**: from `GoodRs` (one `ClaimBack` a round, thresholds
`≥ d + 3`) and a start tuple `P` held as coefficients `Tc` with W1's start facts, the level's decoded coefficients
hold a tuple `T` of degree `≤ d` agreeing with the level's word on `a` columns and satisfying the level's claim. -/
theorem roundsBackD [Fintype F] [DecidableEq F] {Ar : ℕ → ℕ} {N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + j)) (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
    ∀ (Tc : CT F m) (P : Tup F m), RepT d Tc P → DegLE d P →
      aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), RepT d (descD b N d dom j (rs.map fun r ↦ (r.α, r.β)) Q Tc) T ∧ DegLE d T ∧
        a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, _, Tc, P, hR, hP, hA, hW => ⟨P, hR, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hR₁, hT₁, hA₁, hW₁⟩ := roundsBackD hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
      (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
    obtain ⟨T, hN', hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    have h3t := h3 t le_rfl (by omega)
    refine ⟨T, ?_, hN'.1, ?_, hWT⟩
    · rw [descD_succ_map]
      exact descend6_near b hN hN64 hd hdom hR₁ (by omega) hN'
    · have h1 := card_le_agree_of_nearT dom hN'
      have h2 := ha (Nat.succ_pos j)
      omega

end

end Lvm6.X

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

end Ladder

end Lvm6.Whir

end ScopeLvm6XDescBack
