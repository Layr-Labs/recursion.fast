import PackedBundle0237
import PackedBundle0209
import Lvm6XBExp
import PackedBundle0216Part1
import PackedBundle0231
import PackedBundle0063Part2
import Lvm6Chk
import PackedBundle0128Part1
import PackedBundle0224
import PackedBundle0232Part1
import PackedBundle0138Part1
import PackedBundle0181

section ScopeLvm6XInd
-- lvm6 EXI (DP6 §2 item 4): the round induction of a level. The machine's columns are, exactly, the `K`-coordinates
-- of the descent's decoded tuples (`colsL_descD`: FD1 reads only the listed positions, the builder's list is the
-- extractor's `S`); the backward chain (`roundsBackD`) gives every round's list its `d + 3` positions
-- (`lens_back`); hence a level run on the machine ends with columns representing the backward chain's tuple
-- (`levelX_back`). New.

/-!
# A level's rounds, by induction

* **`fd1_congr`**: FD1 reads its lane only on `S`. **`coord_fd1F`**: a `K`-coordinate of `fd1F` is FD1 on that
  coordinate of the lane.
* **`ColsRep d C Tc`**: column `2⟨u⟩ + i` of `C` holds coordinate `i` of `Tc u` (first `d + 1` coefficients).
* **`sbList_eq_agreeS`**: the builder's list on columns representing `Tc` is `agreeS (goodAt Tc W)` for the round's
  folded word `W` (held position-major at the `tS` entry).
* **`TblOK`**: the round tables of a level of `j` rounds (round `j − 1` the least folded), top-down like `descD`;
  **`tblOK_of_chain`**: from the transition's `ChainW` and table entries (`TabW.entries`).
* **`colsL_descD`**: `colsL j` represents `descD j ch Q Tc` when `C₀` represents `Tc` (no agreement needed).
* **`lens_back`**: from W1's per-round facts (`GoodRs`) and a start tuple with its start facts, every round's
  list has `d + 3` positions.
* **`GrpLay`/`GrpsLay`**: X9's group layout facts without the agreement conjunct; `grpsOK_of_lay`.
* **`levelX_back`** (the level theorem): a level run from a transition whose tables are `TblOK` for the rounds `rs`
  and whose columns represent a start tuple `P` with W1's start facts ends with columns representing a tuple `T` of
  degree `≤ d` agreeing with the level's word on `a` columns and satisfying the level's claim (`roundsBackD`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

/-! ## FD1 on the listed positions -/

/-- **FD1 reads its lane only on `S`.** -/
theorem fd1_congr {N ℓ : ℕ} {S : List ℕ} {y y' : ℕ → BF64} (h : ∀ j ∈ S, y j = y' j) (x : ℕ) :
    fd1 N ℓ S y x = fd1 N ℓ S y' x := by
  have h0 : syn0 N ℓ S y = syn0 N ℓ S y' := by
    unfold syn0; exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [h j hj])
  have h1 : syn1 N ℓ S y = syn1 N ℓ S y' := by
    unfold syn1; exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [h j hj])
  have hc : ∀ j, corrAt N ℓ S y j ↔ corrAt N ℓ S y' j := fun j ↦ by
    simp only [corrAt, errIdx, h0, h1]
  have hg : gIn N ℓ S y = gIn N ℓ S y' := by
    funext j
    have e1 : (if j ∈ S then y j * lam N S ℓ j else 0) = (if j ∈ S then y' j * lam N S ℓ j else 0) := by
      by_cases hj : j ∈ S
      · rw [if_pos hj, if_pos hj, h j hj]
      · rw [if_neg hj, if_neg hj]
    have e2 : (if corrAt N ℓ S y j then syn0 N ℓ S y else 0) =
        (if corrAt N ℓ S y' j then syn0 N ℓ S y' else 0) := by
      by_cases hk : corrAt N ℓ S y j
      · rw [if_pos hk, if_pos ((hc j).1 hk), h0]
      · rw [if_neg hk, if_neg (mt (hc j).2 hk)]
    unfold gIn
    rw [e1, e2]
  unfold fd1 fCos gEval
  rw [hg]

/-- **A `K`-coordinate of `fd1F`** is FD1 on that coordinate of the lane. -/
theorem coord_fd1F {N ℓ : ℕ} (S : List ℕ) (v : ℕ → E2) (x : ℕ) (i : Fin 2) :
    basisE2.coord i (fd1F basisE2 N ℓ S v x) = fd1 N ℓ S (fun j ↦ basisE2.coord i (v j)) x := by
  rw [fd1F, Module.Basis.coord_apply]
  exact congrFun (basisE2.repr_sum_self _) i

/-! ## Columns representing coefficient tuples -/

/-- **`C` represents `Tc`**: column `2⟨u⟩ + i` holds coordinate `i` of `Tc u` (first `d + 1` coefficients). -/
def ColsRep {m : ℕ} (d : ℕ) (C : ℕ → ℕ → BF64) (Tc : CT E2 m) : Prop :=
  ∀ (u : Fin m → Bool) (i : Fin 2), ∀ x < d + 1, C (2 * bitsToNat u + i) x = basisE2.coord i (Tc u x)

/-- **The first `n` columns of `C` represent `Tc`** (a level may decode only some lanes in its last round). -/
def ColsRepN {m : ℕ} (d n : ℕ) (C : ℕ → ℕ → BF64) (Tc : CT E2 m) : Prop :=
  ∀ (u : Fin m → Bool) (i : Fin 2), 2 * bitsToNat u + i < n → ∀ x < d + 1,
    C (2 * bitsToNat u + i) x = basisE2.coord i (Tc u x)

theorem ColsRepN.mono {m d n n' : ℕ} {C : ℕ → ℕ → BF64} {Tc : CT E2 m} (hn : n ≤ n')
    (h : ColsRepN d n' C Tc) : ColsRepN d n C Tc := fun u i hq ↦ h u i (by omega)

/-- The zero-padded forward NTT of a column is `encN` of its first `d + 1` entries. -/
theorem fwdRun_cols {N ℓ d : ℕ} (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ) (f : ℕ → BF64) {j : ℕ}
    (hj : j < 2 ^ ℓ) :
    fwdRun ptK N ℓ (fun x ↦ if x < d + 1 then f x else 0) j = encN ptK (fun x : Fin (d + 1) ↦ f x) j := by
  let g : ℕ → BF64 := fun x ↦ if x < d + 1 then f x else 0
  have e1 : fwdRun ptK N ℓ g j = encN ptK (fun x : Fin (2 ^ ℓ) ↦ g x) j := by
    refine fwdRun_enc ptK_xor (ptK_injOn hN64) le_rfl hN (fun x : Fin (2 ^ ℓ) ↦ g x) g (fun x ↦ ?_) hj
    by_cases h : x < 2 ^ ℓ
    · rw [dif_pos h]
    · rw [dif_neg h]; exact if_neg (by omega)
  show fwdRun ptK N ℓ g j = _
  rw [e1, encN_pad g hd (fun x hx ↦ if_neg (by omega))]
  exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN ptK c j) (funext fun x ↦ if_pos x.2)

open Classical in
/-- **The builder's list is the extractor's `S`** on columns representing `Tc`, for the round's folded word `W`
held position-major at the `tS` entry. -/
theorem sbList_eq_agreeS {M₀ : Mem} {N ℓ d tS r m buf : ℕ} {W : Wd E2 (2 ^ ℓ) m} {Tc : CT E2 m}
    {C : ℕ → ℕ → BF64} (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : HoldsW M₀ buf ℓ m W) (hb : tbBase M₀ tS r = buf) (ho : tbOcc M₀ tS r = 2 * 2 ^ m)
    (hC : ColsRep d C Tc) :
    sbList M₀ N ℓ d tS r C = agreeS ℓ (d + 1) (goodAt d Tc W) := by
  rw [sbList, agreeS]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj : j < 2 ^ ℓ := List.mem_range.1 hj
  have hE : ∀ (u : Fin m → Bool) (i : Fin 2),
      fwdRun ptK N ℓ (fun x ↦ if x < d + 1 then C (2 * bitsToNat u + i) x else 0) j =
        basisE2.coord i (encN ptK (fun x : Fin (d + 1) ↦ Tc u x) j) := fun u i ↦ by
    rw [fwdRun_cols hN hN64 hd _ hj, encN_coord basisE2]
    exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN ptK c j) (funext fun x ↦ hC u i x x.2)
  have hV : ∀ (u : Fin m → Bool) (i : Fin 2),
      rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + i) + tbOcc M₀ tS r * j) = basisE2.coord i (wAtN (W u) j) :=
    fun u i ↦ by
      have h2 := ysF_coord hW hb ho u ⟨j, hj⟩
      rw [show wAtN (W u) j = W u ⟨j, hj⟩ from dif_pos hj]
      fin_cases i
      · show rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + 0) + tbOcc M₀ tS r * j) = basisE2.coord 0 _
        rw [Nat.add_zero]; exact h2.1
      · show rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + 1) + tbOcc M₀ tS r * j) = basisE2.coord 1 _
        exact h2.2
  constructor
  · intro hg u
    refine coord_ext fun i ↦ ?_
    have hq : 2 * bitsToNat u + (i : ℕ) < tbOcc M₀ tS r := by
      have := bitsToNat_lt u; have := i.2; rw [ho]; omega
    rw [← hE, ← hV]
    exact hg _ hq
  · intro hg q hq
    rw [ho] at hq
    have hq2 : q / 2 < 2 ^ m := by omega
    let u : Fin m → Bool := fun i ↦ (q / 2).testBit i
    have hu : bitsToNat u = q / 2 := bitsToNat_testBit hq2
    have eq : q = 2 * bitsToNat u + ((⟨q % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) : ℕ) := by
      simp only [hu]; omega
    rw [eq, hE, hV, hg u]

/-! ## The round tables of a level -/

/-- **The round tables of a level of `j` rounds** (top-down, like `descD`): round `j − 1` reads the unfolded word
`Q` at the `tb` entry (`2·2^(m+j)` words a row) and its fold by the first pair of `ch` at the `tS` entry. -/
def TblOK (M₀ : Mem) (ℓ tb tS : ℕ) (dom : Fin (2 ^ ℓ) ↪ E2) (m : ℕ) :
    (j : ℕ) → List (E2 × E2) → Wd E2 (2 ^ ℓ) (m + j) → Prop
  | 0, _, _ => True
  | j + 1, ch, Q => (HoldsW M₀ (tbBase M₀ tb j) ℓ (m + j + 1) Q ∧ tbOcc M₀ tb j = 2 * 2 ^ (m + j + 1) ∧
      HoldsW M₀ (tbBase M₀ tS j) ℓ (m + j) (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) ∧
      tbOcc M₀ tS j = 2 * 2 ^ (m + j)) ∧
    TblOK M₀ ℓ tb tS dom m j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q)

theorem chainW_head {M : Mem} {h : ℕ} {hh : h ≤ 64} {m : ℕ} :
    ∀ {j : ℕ} {bf : ℕ → ℕ} {l : List (E2 × E2)} {W : Wd E2 (2 ^ h) (m + j)},
      ChainW M h hh m j bf l W → HoldsW M (bf 0) h (m + j) W
  | 0, _, _, _, hc => hc
  | _ + 1, _, _, _, hc => hc.1

/-- **The tables from the transition**: the fold chain's buffers and the table entries (`TabW.entries`). -/
theorem tblOK_of_chain {M : Mem} {ℓ : ℕ} (hh : ℓ ≤ 64) {tb tS m : ℕ} :
    ∀ (j : ℕ) (bf : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ ℓ) (m + j)), ChainW M ℓ hh m j bf l W →
      (∀ r < j, tbBase M tb r = bf (j - 1 - r) ∧ tbOcc M tb r = 2 * 2 ^ (m + 1 + r) ∧
        tbBase M tS r = bf (j - r) ∧ tbOcc M tS r = 2 * 2 ^ (m + r)) →
      TblOK M ℓ tb tS (domE ℓ hh) m j l W
  | 0, _, _, _, _, _ => trivial
  | j + 1, bf, l, W, hc, ht => by
    obtain ⟨h0, hc'⟩ := hc
    obtain ⟨e1, e2, e3, e4⟩ := ht j (by omega)
    refine ⟨⟨?_, ?_, ?_, e4⟩, tblOK_of_chain hh j (fun k ↦ bf (k + 1)) l.tail _ hc' fun r hr ↦ ?_⟩
    · rw [e1, show j + 1 - 1 - j = 0 by omega]; exact h0
    · rw [e2, show m + 1 + j = m + j + 1 by omega]
    · rw [e3, show j + 1 - j = 0 + 1 by omega]; exact chainW_head hc'
    · obtain ⟨f1, f2, f3, f4⟩ := ht r (by omega)
      refine ⟨?_, f2, ?_, f4⟩
      · rw [f1, show j + 1 - 1 - r = (j - 1 - r) + 1 by omega]
      · rw [f3, show j + 1 - r = (j - r) + 1 by omega]

theorem tblOK_succ_map {M₀ : Mem} {ℓ tb tS : ℕ} {dom : Fin (2 ^ ℓ) ↪ E2} {m j : ℕ} {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ ℓ) (m + (j + 1))} (h : TblOK M₀ ℓ tb tS dom m (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q) :
    (HoldsW M₀ (tbBase M₀ tb j) ℓ (m + j + 1) Q ∧ tbOcc M₀ tb j = 2 * 2 ^ (m + j + 1) ∧
      HoldsW M₀ (tbBase M₀ tS j) ℓ (m + j) (foldQ dom (rs.headD default).α (rs.headD default).β Q) ∧
      tbOcc M₀ tS j = 2 * 2 ^ (m + j)) ∧
    TblOK M₀ ℓ tb tS dom m j (rs.tail.map fun r ↦ (r.α, r.β))
      (foldQ dom (rs.headD default).α (rs.headD default).β Q) := by
  cases rs <;> exact h

/-! ## The machine's columns are the descent's coefficients -/

/-- **`colsL j` represents the descent's output**: with the round tables `TblOK` and start columns representing
`Tc`, the machine's columns after `j` rounds represent `descD j ch Q Tc` (exactly: FD1 reads the unfolded word only
on the builder's list, which is the extractor's `S`). -/
theorem colsL_descD {M₀ : Mem} {N ℓ d tb tS : ℕ} {dom : Fin (2 ^ ℓ) ↪ E2} (hN : ℓ ≤ N) (hN64 : N ≤ 64)
    (hd : d + 1 ≤ 2 ^ ℓ) (C₀ : ℕ → ℕ → BF64) {m : ℕ} :
    ∀ (j : ℕ) (ch : List (E2 × E2)) (Q : Wd E2 (2 ^ ℓ) (m + j)) (Tc : CT E2 m),
      TblOK M₀ ℓ tb tS dom m j ch Q → ColsRep d C₀ Tc →
      ColsRep d (colsL M₀ N ℓ d tb tS C₀ j) (descD basisE2 N d dom j ch Q Tc)
  | 0, _, _, _, _, hC => hC
  | j + 1, ch, Q, Tc, hT, hC => by
    obtain ⟨⟨hWu, hou, hWf, hof⟩, hT'⟩ := hT
    have ih := colsL_descD hN hN64 hd C₀ j ch.tail _ Tc hT' hC
    have hS := sbList_eq_agreeS hN hN64 hd hWf rfl hof ih
    intro v i x _
    simp only [colsL, descD, stepD]
    rw [hS, coord_fd1F]
    refine fd1_congr (fun p hp ↦ ?_) x
    have hp' : p < 2 ^ ℓ := List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hp)).1
    rw [show wAtN (Q v) p = Q v ⟨p, hp'⟩ from dif_pos hp']
    have h2 := ysF_coord hWu rfl hou v ⟨p, hp'⟩
    fin_cases i
    · show ysF M₀ tb j (2 * bitsToNat v + 0) p = basisE2.coord 0 (Q v ⟨p, hp'⟩)
      rw [Nat.add_zero]; exact h2.1
    · show ysF M₀ tb j (2 * bitsToNat v + 1) p = basisE2.coord 1 (Q v ⟨p, hp'⟩)
      exact h2.2

/-! ## Every round's list has `d + 3` positions -/

/-- **The lists' lengths from the backward chain**: under W1's per-round facts and a start tuple with its start
facts (`roundsBackD`'s hypotheses), the builder's list of every round has `d + 3` positions. -/
theorem lens_back {M₀ : Mem} {N ℓ d tb tS : ℕ} {dom : Fin (2 ^ ℓ) ↪ E2} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64)
    (hd : d + 1 ≤ 2 ^ ℓ) (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j)) (C₀ : ℕ → ℕ → BF64)
    {Ar : ℕ → ℕ} {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ ℓ) (m + j)) (W : Tup E2 (m + j) →ₗ[E2] E2) (σ : E2)
      (a : ℕ), GoodRs dom Ar d j t rs Q W σ →
      (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
      (0 < j → a ≤ Ar t - 1) →
      (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
      ∀ (Tc : CT E2 m) (P : Tup E2 m), RepT d Tc P → DegLE d P →
        aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
        foldsW j rs W P = foldsC j rs σ →
        TblOK M₀ ℓ tb tS dom m j (rs.map fun r ↦ (r.α, r.β)) Q → ColsRep d C₀ Tc →
        ∀ r < j, (sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r)).length = d + 3
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, hr => absurd hr (Nat.not_lt_zero _)
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW, hT, hC, r, hr => by
    obtain ⟨-, hG'⟩ := hG
    obtain ⟨⟨-, -, hWf, hof⟩, hT'⟩ := tblOK_succ_map hT
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
    · exact lens_back hN hN64 hd hdom C₀ j (t + 1) rs.tail _ _ _ (Ar t) hG'
        (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
        (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW hT' hC r hr
    · rw [hr]
      obtain ⟨T₁, hR₁, -, hA₁, -⟩ := roundsBackD basisE2 hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
        (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
        (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
      have hcols := colsL_descD (N := N) (by omega) hN64 hd C₀ j _ _ Tc hT' hC
      rw [sbList_eq_agreeS (by omega) hN64 hd hWf rfl hof hcols]
      have h3t := h3 t le_rfl (by omega)
      exact (agreeS_spec (k := d + 1) (dom := dom) (T := T₁)
        (w := foldQ dom (rs.headD default).α (rs.headD default).β Q) (fun i h ↦ by
        have hR' : ∀ u, T₁ u = _ := hR₁
        simp only [goodAt, mem_agree, hR', eval_dom hdom, wAtN, h, ↓reduceDIte]) (by omega)).2.1

end Lvm6.X

end ScopeLvm6XInd

section ScopeLvm6XGlue
-- lvm6 EXG (DP6 §2 item 2, the program): the level glue. A mid level's descent starts from the coefficients of
-- `cand hi U` (`Lvm6XGlueRep.candC`): `glueIR` scatters the previous (next-in-the-ladder) level's decoded columns
-- into the interleaved order (`scpIR`, one copy per source column) and copies the high part `hi`; the final level
-- starts from `fpolyE κ ℓ s`, whose coefficients are `s` (`startIR`). Semantics, exact cost, size; the glue is the
-- first part of the level's transition (`trM`, `tr0M`, `trF`), within `trCap` and `trSz`. New.

/-!
# The level glue

* **`lanesG κ' ℓ' colB' str' colB str k`**: source column `p < k` (lane `p / 2`, coordinate `p % 2`), its `2^κ'`
  low coefficients to `colB + str·(p % 2) + p / 2 + 2^ℓ'·y` (`scpIR`). **`pairG n src colB str`**: `n` `E2` scalars
  at `src + 2k` to the coordinate rows `colB + k`, `colB + str + k` (two `mcpIR`).
* **`glueIR`** `= lanesG … (2·2^ℓ') ; pairG ℓ hA (colB + 2^κ) str` (`κ = ℓ' + κ'`); **`startIR`** `= pairG (2^κ + ℓ)`.
* **`glueIR_cols`**: from the decoded columns of `Tc` (as `goodB_iff_goodAt` reads them) and `hi` at `hA`, the
  start columns hold `candC κ Tc hi` (both coordinates, `x < 2^κ + ℓ`); the heap outside `[colB, colB + 2 str)` is
  kept. **`startIR_cols`**: the start columns hold `s`.
* Costs (exact): `cost_glueIR = 35 + 26 ℓ + 2·2^ℓ'·(17 + 13·2^κ')`, `cost_startIR = 33 + 26 (2^κ + ℓ)`; sizes
  `sizeIR_glueIR = 63 + 62·2^ℓ'`, `sizeIR_startIR = 61`.
* **`trM`/`tr0M`/`trF`**: glue then X9's transition (`trIR`; level 0 `tr0IR`; the final level `startIR ; trIR`);
  `PartOk … trCap` (`trM_part`, `tr0M_part`, `trF_part`) and `≤ trSz` statements.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

/-! ## The programs -/

/-- Source columns `p < k` scattered into the interleaved start columns. -/
def lanesG (κ' ℓ' colB' str' colB str : ℕ) : ℕ → XIR
  | 0 => .blk []
  | p + 1 => .seq (lanesG κ' ℓ' colB' str' colB str p)
      (scpIR (2 ^ κ') (colB' + str' * p) (2 ^ ℓ') (colB + str * (p % 2) + p / 2))

/-- `n` `E2` scalars at `src + 2k` into the coordinate rows `colB + k` and `colB + str + k`. -/
def pairG (n src colB str : ℕ) : XIR := .seq (mcpIR n src 2 colB) (mcpIR n (src + 1) 2 (colB + str))

/-- **The glue of a mid level**: the previous level's `2·2^ℓ'` decoded columns (from `colB'`, stride `str'`),
interleaved, then the high part `hi` (`ℓ` scalars at `hA`) above `2^κ`, `κ = ℓ' + κ'`. -/
def glueIR (κ' ℓ' ℓ colB' str' hA colB str : ℕ) : XIR :=
  .seq (lanesG κ' ℓ' colB' str' colB str (2 * 2 ^ ℓ')) (pairG ℓ hA (colB + 2 ^ (ℓ' + κ')) str)

/-- **The final level's start**: the `2^κ + ℓ` scalars `s` at `sA`. -/
def startIR (κ ℓ sA colB str : ℕ) : XIR := pairG (2 ^ κ + ℓ) sA colB str

/-! ## Structure, cost, size -/

theorem partOk_seq {P Q : XIR} {a b : ℕ} (hP : PartOk P a) (hQ : PartOk Q b) : PartOk (.seq P Q) (a + b + 1) :=
  ⟨⟨hP.wf, hQ.wf⟩, ⟨hP.noLoopT, hQ.noLoopT⟩, fun t ↦ by simp only [outs, hP.outs, hQ.outs, Nat.add_zero],
    fun t ↦ by have := hP.cost t; have := hQ.cost t; simp only [cost]; omega⟩

theorem lanesG_part (κ' ℓ' colB' str' colB str : ℕ) (hn : 2 ^ κ' < 2 ^ 64) :
    ∀ k, PartOk (lanesG κ' ℓ' colB' str' colB str k) (1 + k * (17 + 13 * 2 ^ κ')) ∧
      ∀ t, cost (lanesG κ' ℓ' colB' str' colB str k) t = 1 + k * (17 + 13 * 2 ^ κ')
  | 0 => ⟨⟨by simp [lanesG, WF], by simp [lanesG, NoLoopT], fun _ ↦ by simp [lanesG, outs],
      fun _ ↦ by simp [lanesG, cost, blkSteps]⟩, fun _ ↦ by simp [lanesG, cost, blkSteps]⟩
  | k + 1 => by
    obtain ⟨ih, ihc⟩ := lanesG_part κ' ℓ' colB' str' colB str hn k
    have hc : ∀ t, cost (lanesG κ' ℓ' colB' str' colB str (k + 1)) t = 1 + (k + 1) * (17 + 13 * 2 ^ κ') := by
      intro t
      simp only [lanesG, cost, ihc t, cost_scpIR _ _ _ _ t hn]
      ring
    exact ⟨⟨⟨ih.wf, wf_scpIR ..⟩, ⟨ih.noLoopT, noLoopT_scpIR ..⟩,
      fun t ↦ by simp only [lanesG, outs, ih.outs, outs_scpIR, Nat.add_zero], fun t ↦ (hc t).le⟩, hc⟩

theorem pairG_cost (n src colB str t : ℕ) (hn : n < 2 ^ 64) : cost (pairG n src colB str) t = 33 + 26 * n := by
  simp only [pairG, cost, cost_mcpIR _ _ _ _ t hn]
  ring

theorem pairG_part (n src colB str : ℕ) (hn : n < 2 ^ 64) : PartOk (pairG n src colB str) (33 + 26 * n) :=
  ⟨⟨wf_mcpIR .., wf_mcpIR ..⟩, ⟨noLoopT_mcpIR .., noLoopT_mcpIR ..⟩,
    fun t ↦ by simp only [pairG, outs, outs_mcpIR, Nat.add_zero], fun t ↦ (pairG_cost n src colB str t hn).le⟩

/-- **The glue's exact cost.** -/
theorem cost_glueIR (κ' ℓ' ℓ colB' str' hA colB str t : ℕ) (hn : 2 ^ κ' < 2 ^ 64) (hℓ : ℓ < 2 ^ 64) :
    cost (glueIR κ' ℓ' ℓ colB' str' hA colB str) t = 35 + 26 * ℓ + 2 * 2 ^ ℓ' * (17 + 13 * 2 ^ κ') := by
  simp only [glueIR, cost, (lanesG_part κ' ℓ' colB' str' colB str hn _).2 t, pairG_cost _ _ _ _ t hℓ]
  ring

theorem glueIR_part (κ' ℓ' ℓ colB' str' hA colB str : ℕ) (hn : 2 ^ κ' < 2 ^ 64) (hℓ : ℓ < 2 ^ 64) :
    PartOk (glueIR κ' ℓ' ℓ colB' str' hA colB str) (35 + 26 * ℓ + 2 * 2 ^ ℓ' * (17 + 13 * 2 ^ κ')) := by
  have h := partOk_seq ((lanesG_part κ' ℓ' colB' str' colB str hn (2 * 2 ^ ℓ')).1)
    (pairG_part ℓ hA (colB + 2 ^ (ℓ' + κ')) str hℓ)
  refine ⟨h.wf, h.noLoopT, h.outs, fun t ↦ (cost_glueIR κ' ℓ' ℓ colB' str' hA colB str t hn hℓ).le⟩

theorem sizeIR_lanesG (κ' ℓ' colB' str' colB str : ℕ) :
    ∀ k, sizeIR (lanesG κ' ℓ' colB' str' colB str k) = 1 + 31 * k
  | 0 => by simp [lanesG, sizeIR, blkSteps]
  | k + 1 => by
    simp only [lanesG, sizeIR, sizeIR_lanesG κ' ℓ' colB' str' colB str k, sizeIR_scpIR]
    ring

theorem sizeIR_pairG (n src colB str : ℕ) : sizeIR (pairG n src colB str) = 61 := rfl

theorem sizeIR_glueIR (κ' ℓ' ℓ colB' str' hA colB str : ℕ) :
    sizeIR (glueIR κ' ℓ' ℓ colB' str' hA colB str) = 63 + 62 * 2 ^ ℓ' := by
  simp only [glueIR, sizeIR, sizeIR_lanesG, sizeIR_pairG]
  ring

theorem sizeIR_startIR (κ ℓ sA colB str : ℕ) : sizeIR (startIR κ ℓ sA colB str) = 61 := rfl

/-! ## Semantics -/

theorem hasOut_scpIR (n src str dst : ℕ) : hasOut (scpIR n src str dst) = false := rfl

/-- Two interleaved target cells of distinct source columns differ. -/
theorem cellG_ne {S n str p p' y y' : ℕ} (hp : p < 2 * S) (hp' : p' < 2 * S) (hy : y < n) (hy' : y' < n)
    (hstr : S * n ≤ str) (hne : p ≠ p') :
    str * (p % 2) + p / 2 + S * y ≠ str * (p' % 2) + p' / 2 + S * y' := by
  intro h
  have b1 : S * y + S ≤ S * n := by
    have := Nat.mul_le_mul_left S (show y + 1 ≤ n by omega); rwa [Nat.mul_succ] at this
  have b2 : S * y' + S ≤ S * n := by
    have := Nat.mul_le_mul_left S (show y' + 1 ≤ n by omega); rwa [Nat.mul_succ] at this
  rcases Nat.mod_two_eq_zero_or_one p with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one p' with h2 | h2 <;>
    rw [h1, h2] at h <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at h
  · have e := congrArg (· % S) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show p / 2 < S by omega),
      Nat.mod_eq_of_lt (show p' / 2 < S by omega)] at e
    omega
  · omega
  · omega
  · have e := congrArg (· % S) (show p / 2 + S * y = p' / 2 + S * y' by omega)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show p / 2 < S by omega),
      Nat.mod_eq_of_lt (show p' / 2 < S by omega)] at e
    omega

/-- A target cell lies in the start columns' two rows. -/
theorem cellG_lt {S n str p y : ℕ} (hp : p < 2 * S) (hy : y < n) (hstr : S * n ≤ str) :
    str * (p % 2) + p / 2 + S * y < 2 * str := by
  have b1 : S * y + S ≤ S * n := by
    have := Nat.mul_le_mul_left S (show y + 1 ≤ n by omega); rwa [Nat.mul_succ] at this
  rcases Nat.mod_two_eq_zero_or_one p with h1 | h1 <;> rw [h1] <;> omega

/-- A source cell lies in the source columns. -/
theorem srcG_lt {str' p y n P : ℕ} (hp : p < P) (hy : y < n) (hn : n ≤ str') : str' * p + y < str' * P := by
  have := Nat.mul_le_mul_left str' (show p + 1 ≤ P by omega); rw [Nat.mul_succ] at this; omega

/-- **The scattered lanes**: source column `p < k` is at `colB + str·(p % 2) + p / 2 + S·y`, `y < 2^κ'`; the heap
outside the two target rows is kept. -/
theorem lanesG_sem (I : Array Word) {κ' ℓ' colB' str' colB str : ℕ}
    (hC : regs ≤ colB) (hC' : regs ≤ colB') (hstr : 2 ^ ℓ' * 2 ^ κ' ≤ str) (hstr' : 2 ^ κ' ≤ str')
    (h64 : colB + 3 * str < 2 ^ 64) (h64' : colB' + str' * (2 * 2 ^ ℓ') < 2 ^ 64)
    (hdis : colB + 2 * str ≤ colB' ∨ colB' + str' * (2 * 2 ^ ℓ') ≤ colB) :
    ∀ k ≤ 2 * 2 ^ ℓ', ∀ s : St, Inv s.M → colB + 2 * str ≤ s.M.size →
      let s' := semXIR I (lanesG κ' ℓ' colB' str' colB str k) s
      (∀ p < k, ∀ y < 2 ^ κ', rd s'.M (colB + str * (p % 2) + p / 2 + 2 ^ ℓ' * y) = rd s.M (colB' + str' * p + y)) ∧
      (∀ x, regs ≤ x → (∀ p < k, ∀ y < 2 ^ κ', x ≠ colB + str * (p % 2) + p / 2 + 2 ^ ℓ' * y) →
        rd s'.M x = rd s.M x) ∧ Inv s'.M ∧ s'.o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (lanesG κ' ℓ' colB' str' colB str 0) s = s := by simp [lanesG, semXIR, runPrims]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ by rw [e], by rw [e]; exact hM, by rw [e]⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := lanesG_sem I hC hC' hstr hstr' h64 h64' hdis k (by omega) s hM hsz
    have z1 := size_sem I (lanesG κ' ℓ' colB' str' colB str k) s
    intro s'
    simp only [s', lanesG, semXIR_seq]
    generalize semXIR I (lanesG κ' ℓ' colB' str' colB str k) s = s1 at a1 a2 a3 a4 z1
    have hS : 0 < 2 ^ ℓ' := Nat.two_pow_pos ℓ'
    have hsl := srcG_lt (p := k) (P := 2 * 2 ^ ℓ') (y := 2 ^ κ' - 1) (by omega)
      (by have := Nat.two_pow_pos κ'; omega) hstr'
    have hκ0 := Nat.two_pow_pos κ'
    have hSn : 2 ^ ℓ' ≤ 2 ^ ℓ' * 2 ^ κ' := Nat.le_mul_of_pos_right _ hκ0
    have htg : ∀ y < 2 ^ κ', str * (k % 2) + k / 2 + 2 ^ ℓ' * y < 2 * str := fun y hy ↦
      cellG_lt (by omega) hy hstr
    obtain ⟨b1, b2, b3⟩ := scpIR_sem I s1 a3 (n := 2 ^ κ') (src := colB' + str' * k) (str := 2 ^ ℓ')
      (dst := colB + str * (k % 2) + k / 2) hS (by omega) (by omega) (by omega) (by omega)
      (by
        have h1 : 2 ^ ℓ' * 2 ^ κ' ≤ str := hstr
        rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;> rw [h2] <;> omega)
      (fun i hi ↦ by have := htg i hi; rw [z1]; omega)
      (fun i hi i' hi' ↦ by
        have h1 := srcG_lt (p := k) (P := 2 * 2 ^ ℓ') (y := i) (by omega) hi hstr'
        have h2 := htg i' hi'
        omega)
    have c4 := sem_o I (scpIR (2 ^ κ') (colB' + str' * k) (2 ^ ℓ') (colB + str * (k % 2) + k / 2)) s1
      (hasOut_scpIR _ _ _ _)
    refine ⟨fun p hp y hy ↦ ?_, fun x hx hx' ↦ ?_, b3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · rw [b2 _ (by simp only [regs] at hC ⊢; omega) (fun i hi ↦ by
          have := cellG_ne (S := 2 ^ ℓ') (str := str) (p := p) (p' := k) (y := y) (y' := i) (by omega) (by omega)
            hy hi hstr (by omega)
          omega), a1 p hp y hy]
      · rw [show colB + str * (p % 2) + p / 2 + 2 ^ ℓ' * y = colB + str * (p % 2) + p / 2 + 2 ^ ℓ' * y from rfl,
          b1 y hy]
        have h1 := srcG_lt (p := p) (P := 2 * 2 ^ ℓ') (y := y) (by omega) hy hstr'
        exact a2 _ (by simp only [regs] at hC' ⊢; omega) fun p' _ y' hy' ↦ by
          have := htg y' hy'; have := cellG_lt (S := 2 ^ ℓ') (p := p') (by omega) hy' hstr; omega
    · rw [b2 x hx (fun i hi ↦ hx' k (by omega) i hi), a2 x hx fun p hp y hy ↦ hx' p (by omega) y hy]

/-- **The pairs**: `n` scalars at `src + 2k` into the rows `colB + k`, `colB + str + k`. -/
theorem pairG_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src colB str : ℕ} (hC : regs ≤ colB)
    (hsrc : regs ≤ src) (hn : n ≤ str) (h64 : colB + str + n < 2 ^ 64) (h64s : src + 2 * n + 1 < 2 ^ 64)
    (hsz : colB + str + n ≤ s.M.size) (hdis : colB + str + n ≤ src ∨ src + 2 * n + 1 ≤ colB) :
    let s' := semXIR I (pairG n src colB str) s
    (∀ k < n, rd s'.M (colB + k) = rd s.M (src + 2 * k) ∧ rd s'.M (colB + str + k) = rd s.M (src + 1 + 2 * k)) ∧
      (∀ x, regs ≤ x → (x < colB ∨ colB + n ≤ x) → (x < colB + str ∨ colB + str + n ≤ x) → rd s'.M x = rd s.M x) ∧
      Inv s'.M ∧ s'.o = s.o := by
  intro s'
  simp only [regs] at hC hsrc
  simp only [s', pairG, semXIR_seq]
  obtain ⟨a1, a2, a3⟩ := mcpIR_sem I s hM (n := n) (src := src) (str := 2) (dst := colB) (by omega) (by omega)
    (by norm_num) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ by omega)
    (fun i hi ↦ by simp only [regs]; omega)
  have z1 := size_sem I (mcpIR n src 2 colB) s
  have o1 := sem_o I (mcpIR n src 2 colB) s (hasOut_mcpIR _ _ _ _)
  generalize semXIR I (mcpIR n src 2 colB) s = s1 at a1 a2 a3 z1 o1
  obtain ⟨b1, b2, b3⟩ := mcpIR_sem I s1 a3 (n := n) (src := src + 1) (str := 2) (dst := colB + str) (by omega)
    (by omega) (by norm_num) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ by omega)
    (fun i hi ↦ by simp only [regs]; omega)
  have o2 := sem_o I (mcpIR n (src + 1) 2 (colB + str)) s1 (hasOut_mcpIR _ _ _ _)
  refine ⟨fun k hk ↦ ⟨?_, ?_⟩, fun x hx h1 h2 ↦ ?_, b3, o2.trans o1⟩
  · rw [b2 _ (by simp only [regs]; omega) (by omega), a1 k hk]
  · rw [b1 k hk, a2 _ (by simp only [regs]; omega) (by omega)]
  · rw [b2 x hx h2, a2 x hx h1]

theorem bitsToNat_fin0 (u : Fin 0 → Bool) : bitsToNat u = 0 := by simp [bitsToNat]

theorem coord_rdE2 (M : Mem) (a : ℕ) (i : Fin 2) : basisE2.coord i (rdE2 M a) = rdK M (a + i) := by
  match i with
  | 0 => show basisE2.coord 0 (rdE2 M a) = rdK M (a + 0); rw [coord0_E2]; rfl
  | 1 => show basisE2.coord 1 (rdE2 M a) = rdK M (a + 1); rw [coord1_E2]; rfl

/-- **The glue on the machine**: from the previous level's decoded columns (lane `u`, coordinate `i` at
`colB' + str'·(2⟨u⟩ + i)`, as `goodB_iff_goodAt` reads them) and the high part at `hA`, the start columns hold
`candC κ Tc hi`; the heap outside `[colB, colB + 2 str)` is kept. -/
theorem glueIR_cols (I : Array Word) (s : St) (hM : Inv s.M) {κ' ℓ' ℓ colB' str' hA colB str : ℕ}
    (hC : regs ≤ colB) (hC' : regs ≤ colB') (hA0 : regs ≤ hA) (hstr : 2 ^ (ℓ' + κ') + ℓ ≤ str)
    (hstr' : 2 ^ κ' ≤ str') (h64 : colB + 3 * str < 2 ^ 64) (h64' : colB' + str' * (2 * 2 ^ ℓ') < 2 ^ 64)
    (h64A : hA + 2 * ℓ + 1 < 2 ^ 64) (hsz : colB + 2 * str ≤ s.M.size)
    (hdis : colB + 2 * str ≤ colB' ∨ colB' + str' * (2 * 2 ^ ℓ') ≤ colB)
    (hdisA : colB + 2 * str ≤ hA ∨ hA + 2 * ℓ + 1 ≤ colB)
    {Tc : CT E2 ℓ'} {hi : List E2}
    (hsrc : ∀ (u : Fin ℓ' → Bool) (i : Fin 2), ∀ y < 2 ^ κ',
      rdK s.M (colB' + str' * (2 * bitsToNat u + i) + y) = basisE2.coord i (Tc u y))
    (hhi : ∀ k < ℓ, rdE2 s.M (hA + 2 * k) = hi.getD k 0) :
    let s' := semXIR I (glueIR κ' ℓ' ℓ colB' str' hA colB str) s
    (∀ (u : Fin 0 → Bool) (i : Fin 2), ∀ x < 2 ^ (ℓ' + κ') + ℓ,
      rdK s'.M (colB + str * (2 * bitsToNat u + i) + x) = basisE2.coord i (candC (ℓ' + κ') Tc hi u x)) ∧
      (∀ x, regs ≤ x → (x < colB ∨ colB + 2 * str ≤ x) → rd s'.M x = rd s.M x) ∧ Inv s'.M ∧ s'.o = s.o := by
  intro s'
  have hSn : 2 ^ (ℓ' + κ') = 2 ^ ℓ' * 2 ^ κ' := pow_add 2 ℓ' κ'
  obtain ⟨a1, a2, a3, a4⟩ := lanesG_sem I hC hC' (by omega) hstr' h64 h64' hdis (2 * 2 ^ ℓ') le_rfl s hM hsz
  have z1 := size_sem I (lanesG κ' ℓ' colB' str' colB str (2 * 2 ^ ℓ')) s
  have a2' : ∀ x, regs ≤ x → (x < colB ∨ colB + 2 * str ≤ x) →
      rd (semXIR I (lanesG κ' ℓ' colB' str' colB str (2 * 2 ^ ℓ')) s).M x = rd s.M x := fun x hx hx' ↦
    a2 x hx fun p hp y hy ↦ by have := cellG_lt (S := 2 ^ ℓ') hp hy (str := str) (by omega); omega
  simp only [s', glueIR, semXIR_seq]
  generalize semXIR I (lanesG κ' ℓ' colB' str' colB str (2 * 2 ^ ℓ')) s = s1 at a1 a2 a2' a3 a4 z1
  obtain ⟨b1, b2, b3, b4⟩ := pairG_sem I s1 a3 (n := ℓ) (src := hA) (colB := colB + 2 ^ (ℓ' + κ')) (str := str)
    (by simp only [regs] at hC ⊢; omega) hA0 (by omega) (by omega) (by omega) (by rw [z1]; omega) (by omega)
  refine ⟨fun u i x hx ↦ ?_, fun x hx hx' ↦ ?_, b3, b4.trans a4⟩
  · rw [bitsToNat_fin0, Nat.mul_zero, Nat.zero_add]
    have hi2 : (i : ℕ) < 2 := i.isLt
    by_cases hxk : x < 2 ^ (ℓ' + κ')
    · -- an interleaved coefficient
      have hcand : candC (ℓ' + κ') Tc hi u x = Tc (laneOf ℓ' x) (x / 2 ^ ℓ') := by simp only [candC, hxk, ↓reduceIte]
      have hy : x / 2 ^ ℓ' < 2 ^ κ' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ℓ')).2 (by rw [Nat.mul_comm]; omega)
      have hL : x % 2 ^ ℓ' < 2 ^ ℓ' := Nat.mod_lt _ (Nat.two_pow_pos ℓ')
      have hdm := Nat.mod_add_div x (2 ^ ℓ')
      have hp := a1 (2 * (x % 2 ^ ℓ') + i) (by omega) (x / 2 ^ ℓ') hy
      have e1 : (2 * (x % 2 ^ ℓ') + (i : ℕ)) % 2 = i := by omega
      have e2 : (2 * (x % 2 ^ ℓ') + (i : ℕ)) / 2 = x % 2 ^ ℓ' := by omega
      rw [e1, e2] at hp
      have hcell : colB + str * (i : ℕ) + x = colB + str * (i : ℕ) + x % 2 ^ ℓ' + 2 ^ ℓ' * (x / 2 ^ ℓ') := by omega
      have hstrx : str * (i : ℕ) + x < 2 * str := by
        rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h <;> rw [h] <;> omega
      rw [hcand, ← hsrc (laneOf ℓ' x) i _ hy, bitsToNat_laneOf, rdK, rdK, b2 _ (by simp only [regs] at hC ⊢; omega)
        (by rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h <;> rw [h] <;> omega)
        (by rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h <;> rw [h] <;> omega), hcell, hp]
    · -- the high part
      have hcand : candC (ℓ' + κ') Tc hi u x = hi.getD (x - 2 ^ (ℓ' + κ')) 0 := by
        simp only [candC, hxk, ↓reduceIte]
      have hk : x - 2 ^ (ℓ' + κ') < ℓ := by omega
      obtain ⟨c1, c2⟩ := b1 (x - 2 ^ (ℓ' + κ')) hk
      rw [hcand, ← hhi _ hk, coord_rdE2]
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
      · rw [h, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
        rw [rdK, rdK, show colB + x = colB + 2 ^ (ℓ' + κ') + (x - 2 ^ (ℓ' + κ')) by omega, c1]
        exact congrArg wK (a2' _ (by simp only [regs] at hA0 ⊢; omega) (by omega))
      · rw [h, Nat.mul_one]
        rw [rdK, rdK, show colB + str + x = colB + 2 ^ (ℓ' + κ') + str + (x - 2 ^ (ℓ' + κ')) by omega, c2,
          show hA + 1 + 2 * (x - 2 ^ (ℓ' + κ')) = hA + 2 * (x - 2 ^ (ℓ' + κ')) + 1 by omega]
        exact congrArg wK (a2' _ (by simp only [regs] at hA0 ⊢; omega) (by omega))
  · rw [b2 x hx (by omega) (by omega), a2' x hx hx']

/-- **The final start on the machine**: the start columns hold `s` (`2^κ + ℓ` scalars at `sA`). -/
theorem startIR_cols (I : Array Word) (st : St) (hM : Inv st.M) {κ ℓ sA colB str : ℕ} (hC : regs ≤ colB)
    (hsA : regs ≤ sA) (hstr : 2 ^ κ + ℓ ≤ str) (h64 : colB + 3 * str < 2 ^ 64)
    (h64A : sA + 2 * (2 ^ κ + ℓ) + 1 < 2 ^ 64) (hsz : colB + 2 * str ≤ st.M.size)
    (hdisA : colB + 2 * str ≤ sA ∨ sA + 2 * (2 ^ κ + ℓ) + 1 ≤ colB) {s : List E2}
    (hs : ∀ k < 2 ^ κ + ℓ, rdE2 st.M (sA + 2 * k) = s.getD k 0) :
    let st' := semXIR I (startIR κ ℓ sA colB str) st
    (∀ (u : Fin 0 → Bool) (i : Fin 2), ∀ x < 2 ^ κ + ℓ,
      rdK st'.M (colB + str * (2 * bitsToNat u + i) + x) = basisE2.coord i (s.getD x 0)) ∧
      (∀ x, regs ≤ x → (x < colB ∨ colB + 2 * str ≤ x) → rd st'.M x = rd st.M x) ∧ Inv st'.M ∧ st'.o = st.o := by
  intro st'
  obtain ⟨b1, b2, b3, b4⟩ := pairG_sem I st hM (n := 2 ^ κ + ℓ) (src := sA) (colB := colB) (str := str) hC hsA
    hstr (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun u i x hx ↦ ?_, fun x hx hx' ↦ b2 x hx (by omega) (by omega), b3, b4⟩
  rw [bitsToNat_fin0, Nat.mul_zero, Nat.zero_add, ← hs x hx, coord_rdE2]
  obtain ⟨c1, c2⟩ := b1 x hx
  have hi2 : (i : ℕ) < 2 := i.isLt
  rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
  · rw [h, Nat.mul_zero, Nat.add_zero, Nat.add_zero, rdK, rdK]
    exact congrArg wK c1
  · rw [h, Nat.mul_one, rdK, rdK, show sA + 2 * x + 1 = sA + 1 + 2 * x by omega]
    exact congrArg wK c2

/-! ## The transitions with the glue -/

/-- X9's transition within `2^37` (`h + (m + j) ≤ 27`, `j ≤ 6`). -/
theorem trIR_part37 (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hc : h + (m + j) ≤ 27) (hj : j ≤ 6) :
    PartOk (trIR h m j bf ch tb tS) (2 ^ 37) := by
  obtain ⟨w, n, o, -⟩ := trIR_part h m j bf ch tb tS hc hj
  refine ⟨w, n, o, fun t ↦ ?_⟩
  have c1 := cost_foldsIR_le h t m j bf ch (by omega)
  have c2 := (part_tabsIR j m tb tS bf t j).2.2.2
  have hp : 2 ^ (h + (m + j)) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hc
  have := Nat.mul_le_mul hj (show 43 + 152 * 2 ^ (h + (m + j)) ≤ 43 + 152 * 2 ^ 27 by omega)
  simp only [trIR, cost]
  have e : (2 : ℕ) ^ 37 = 137438953472 := by norm_num
  have e' : (2 : ℕ) ^ 27 = 134217728 := by norm_num
  rw [e]; rw [e'] at this
  omega

/-- **The final level's transition**: the start `s`, then `trIR`. -/
def trF (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (startIR κ ℓ sA colB str) (trIR h 0 ℓ bf ch tb tS)

theorem trF_part (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ ≤ 20) (hℓ : ℓ ≤ 6)
    (hc : h + ℓ ≤ 27) : PartOk (trF κ ℓ sA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have h1 := partOk_seq (pairG_part (2 ^ κ + ℓ) sA colB str (by omega))
    (trIR_part37 h 0 ℓ bf ch tb tS (by omega) hℓ)
  refine ⟨h1.wf, h1.noLoopT, h1.outs, fun t ↦ (h1.cost t).trans ?_⟩
  simp only [trCap]
  norm_num at hn ⊢
  omega

theorem sizeIR_trF_le (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hℓ : ℓ ≤ 6) :
    sizeIR (trF κ ℓ sA colB str h bf ch tb tS) ≤ trSz := by
  simp only [trF, sizeIR, sizeIR_startIR, trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  norm_num
  omega

end Lvm6.X

end ScopeLvm6XGlue

section ScopeLvm6NodeAsmChk
-- New for lvm6 (WP V1c3, moved from WP NODE5b's `Lvm6NodeAsmR`/`Lvm6NodeAsmG`, text unchanged): the run-time check of the
-- deployed node's `readd` instances (`readdChk6B`) and `AsmOk6`/`asmChk6`, below `Lvm6VGuard` so that the static guard
-- can carry `asmChk6` as a field (`StaticOk6.asm`). NODE3 (G0 item 1): `readdChk6F`, its run-time twin (`asmB6` calls it).

/-!
# The node's assembly check (`AsmOk6`, `asmChk6`, `readdChk6B`)

Moved from WP NODE5b (`Lvm6NodeAsmR`: `linOk6B`, `aliasInstB`, `capInstB`, `rdRowB`, `readdChk6B`; `Lvm6NodeAsmG`:
`AsmOk6`, `asmB6`, `asmB6_sound`, `asmChk6`), names, namespace and text unchanged.
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed LeanVM.Protocol
open Lvm6.Ty (TInst6)
open Lvm6.Node.Dep Lvm6.Node

/-! ## The check -/

/-- **QLT's address row** at iteration `jf` of block `b` (season 1's `linOkB` on the layout's constants): a `lin`
row of the block whose result cell is `a`, on one cell `α` twice, `k = g^l + 1`, `k' = 0`, `α` the constant
`g^(e − l)` (`l ≤ 4`, `l ≤ e`), so `a = g^e`. -/
def linOk6B (Q : Program) (lay : Lay) (b jf a e : ℕ) : Bool :=
  let B := Q.blk b
  let j := unflat B.dims jf
  B.tpl.zipIdx.any fun x ↦
    match x.1.op, x.1.args with
    | .lin k k', [α₀, α₁] =>
      x.1.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
        Q.start .K b + B.tw .K * jf + B.rank .K x.2 == a &&
        [1, 2, 3, 4].any fun l ↦ decide (l ≤ e) && k == Build.gpow l + 1 &&
          lay.cst? (α₀.at j) == some (Build.gpow (e - l))
    | _, _ => false

/-- **A static read** (address cell `a`, result cell `c`, target `e`): `e` an existing cell, neither `e` nor `c` a
constant, `c`'s word is `e`'s, the address is `g^e` (a constant, or QLT's address row). -/
def aliasInstB (Q : Program) (lay : Lay) (b jf a c e : ℕ) : Bool :=
  decide (e < Q.cells .K) && (lay.cst? e).isNone && (lay.cst? c).isNone && lay.wordK c == lay.wordK e &&
    (lay.cst? a == some (Build.gpow e) || linOk6B Q lay b jf a e)

/-- **A template row's `readd` instances** (block `B` = `Ti.Q`'s block `b`, row `r` = its template row `t`): a `K`
row on a `K` address; aliased by the layout: every iteration a static read of its target (no dynamic cap reads). -/
def rdRowB (Ti : TInst6) (B : Block) (b : ℕ) (r : Row) (t : ℕ) : Bool :=
  match r.op with
  | .readd _ _ =>
    r.ty == .K && (r.args.getD 0 default).ty == .K &&
      match (Ti.lay.blocks.getD b default).srcK.getD (B.rank .K t) default with
      | .alias tgt => decide (tgt.length = B.size) && tgt.zipIdx.all fun x ↦
          aliasInstB Ti.Q Ti.lay b x.2 ((r.args.getD 0 default).at (unflat B.dims x.2))
            (Ti.Q.start .K b + B.tw .K * x.2 + B.rank .K t) x.1
      | _ => false
  | _ => true

/-- **Every `readd` instance reads its cell** (run time): one pass over the blocks' template rows. -/
def readdChk6B (Ti : TInst6) : Bool :=
  Ti.Q.blocks.zipIdx.all fun bx ↦ bx.1.tpl.zipIdx.all fun tx ↦ rdRowB Ti bx.1 bx.2 tx.1 tx.2

/-! ## The run-time twin (NODE3, G0 item 1)

`readdChk6B` recomputed `Q.start .K b` (a pass over every earlier template row), `Q.cells .K` and `B.tw .K` per
`readd` instance and once more per template row in `linOk6B`; per instance `Lay.wordK` scans the blocks with
`List.getD` (`owner?`) and `Lay.cst?` indexes the QLT constants with `List.getD`. `readdChkP` is `readdChk6B` with
these as arguments (`readdChkP_orig`, `rfl`); `readdChk6F` passes prefix sums (`psumA`), the owners list
(`fl_ownL`, once), the constants as arrays, each proved equal (`stOf_eq`, `wordKO_eq`, `cstOfA_eq`), so
`readdChk6F_eq : readdChk6F = readdChk6B`; `asmB6` below (the guard) calls the twin (INT5: the core's source rule
bans the compiler-rewrite attribute). No statement changes. -/

/-- `linOk6B`, the constants `cs`, `B := Q.blk b`, `Q.start .K b` and `B.tw .K` given. -/
def linOkP (cs : ℕ → Option FK) (B : Block) (st tw jf a e : ℕ) : Bool :=
  let j := unflat B.dims jf
  B.tpl.zipIdx.any fun x ↦
    match x.1.op, x.1.args with
    | .lin k k', [α₀, α₁] =>
      x.1.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
        st + tw * jf + B.rank .K x.2 == a &&
        [1, 2, 3, 4].any fun l ↦ decide (l ≤ e) && k == Build.gpow l + 1 &&
          cs (α₀.at j) == some (Build.gpow (e - l))
    | _, _ => false

/-- `aliasInstB`, the constants `cs`, the words `wk`, `Q.cells .K` and `linOk6B`'s values given. -/
def aliasInstP (cs : ℕ → Option FK) (wk : ℕ → ℕ) (cK : ℕ) (Bq : Block) (st twq jf a c e : ℕ) : Bool :=
  decide (e < cK) && (cs e).isNone && (cs c).isNone && wk c == wk e &&
    (cs a == some (Build.gpow e) || linOkP cs Bq st twq jf a e)

/-- `rdRowB`'s `readd` case, the row's source and rank and the block's values given. -/
def rdReaddP (_Ti : TInst6) (cs : ℕ → Option FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block) (st tw twq rk : ℕ) (r : Row)
    (src : CSrc) : Bool :=
  r.ty == .K && (r.args.getD 0 default).ty == .K &&
    match src with
    | .alias tgt => decide (tgt.length = B.size) && tgt.zipIdx.all fun x ↦
        aliasInstP cs wk cK Bq st twq x.2 ((r.args.getD 0 default).at (unflat B.dims x.2)) (st + tw * x.2 + rk) x.1
    | _ => false

/-- `rdRowB`, the block's values given (rank and source only on `readd` rows). -/
def rdRowP (Ti : TInst6) (cs : ℕ → Option FK) (wk : ℕ → ℕ) (cK : ℕ) (B : Block) (b : ℕ) (Bq : Block)
    (st tw twq : ℕ) (r : Row) (t : ℕ) : Bool :=
  match r.op with
  | .readd _ _ =>
    rdReaddP Ti cs wk cK B Bq st tw twq (B.rank .K t) r
      ((Ti.lay.blocks.getD b default).srcK.getD (B.rank .K t) default)
  | _ => true

/-- One block of `readdChk6B`, its values given. -/
def rdBlkP (Ti : TInst6) (cs : ℕ → Option FK) (wk : ℕ → ℕ) (cK : ℕ) (B : Block) (b : ℕ) (Bq : Block)
    (st tw twq : ℕ) : Bool :=
  B.tpl.zipIdx.all fun tx ↦ rdRowP Ti cs wk cK B b Bq st tw twq tx.1 tx.2

/-- **`readdChk6B` with its sums, constants and words as arguments** (`twf b` = block `b`'s `tw .K`). -/
def readdChkP (Ti : TInst6) (cs : ℕ → Option FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) : Bool :=
  Ti.Q.blocks.zipIdx.all fun bx ↦ rdBlkP Ti cs wk cK bx.1 bx.2 (Ti.Q.blk bx.2) (stf bx.2) (twf bx.2) (twf bx.2)

theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

theorem readdChkP_orig (Ti : TInst6) :
    readdChk6B Ti = readdChkP Ti Ti.lay.cst? Ti.lay.wordK (Ti.Q.cells .K) (Ti.Q.start .K)
      (fun b ↦ (Ti.Q.blk b).tw .K) := by
  unfold readdChk6B readdChkP
  apply all_congr_mem
  intro bx hm
  have hb : Ti.Q.blk bx.2 = bx.1 := by
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp [Program.blk, List.getD_eq_getElem?_getD, hm]
  have e : rdBlkP Ti Ti.lay.cst? Ti.lay.wordK (Ti.Q.cells .K) bx.1 bx.2 (Ti.Q.blk bx.2) (Ti.Q.start .K bx.2)
      ((Ti.Q.blk bx.2).tw .K) ((Ti.Q.blk bx.2).tw .K) =
      rdBlkP Ti Ti.lay.cst? Ti.lay.wordK (Ti.Q.cells .K) bx.1 bx.2 (Ti.Q.blk bx.2) (Ti.Q.start .K bx.2)
      (bx.1.tw .K) ((Ti.Q.blk bx.2).tw .K) := by rw [hb]
  rw [e]
  rfl

/-- The constants from arrays. -/
def cstOfA (cA : List (ℕ × Array FK)) (n : ℕ) : Option FK :=
  (cA.find? fun r ↦ decide (r.1 ≤ n ∧ n < r.1 + r.2.size)).map fun r ↦ r.2.getD (n - r.1) 0

theorem cstOfA_eq (lay : Lay) : cstOfA (lay.cst.map fun r ↦ (r.1, r.2.toArray)) = lay.cst? := by
  funext n
  unfold cstOfA Lay.cst?
  rw [List.find?_map]
  simp only [Function.comp_def, List.size_toArray, Option.map_map]
  congr 1
  funext r
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `Lay.wordK` with the owners list given (`fl_ownL lay .K`, built once). -/
def wordKO (ol : List (ℕ × ℕ × ℕ)) (lay : Lay) (n : ℕ) : ℕ :=
  match (ol.find? fun x ↦ decide (x.1 ≤ n ∧ n < x.2.1)).map (·.2.2) with
  | some b =>
    let B := lay.blocks.getD b default
    let off := n - B.stK
    match B.srcK.getD (off % B.twK) default with
    | .slot s => lay.wordC B .K n s (off / B.twK) 0
    | .alias tgt => lay.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => lay.wordD .K n 0

theorem wordKO_eq (lay : Lay) : wordKO (Lvm.Typed.K.fl_ownL lay .K) lay = lay.wordK := by
  funext n
  unfold wordKO Lay.wordK
  rw [Lvm.Typed.K.fl_owner?_ownL]
  rfl

/-- `Q.start .K b` from the prefix sums (`Q.start` itself past the blocks, never reached). -/
def stOf (Q : Program) (ps : Array ℕ) (b : ℕ) : ℕ := if b ≤ Q.blocks.length then ps.getD b 0 else Q.start .K b

/-- The prefix sums of the blocks' `K` cell counts, from their `tw .K`s `tws`. -/
def stPsW (Q : Program) (tws : List ℕ) : Array ℕ :=
  Lvm.Typed.K.psumA (List.zipWith (· * ·) tws (Q.blocks.map (·.size))).toArray (Q.nIn .K)

/-- The prefix sums of the blocks' `K` cell counts. -/
def stPs (Q : Program) : Array ℕ := stPsW Q (Q.blocks.map (·.tw .K))

theorem stOf_eq (Q : Program) : stOf Q (stPs Q) = Q.start .K := by
  funext b
  unfold stOf
  split
  · rename_i hb
    rw [stPs, stPsW, Lvm.Typed.K.fl_psumA_getD _ _ _ (by simpa [List.length_zipWith] using hb), Program.start]
    simp [List.map_take, List.zipWith_map, List.zipWith_self]
  · rfl

theorem cells_stOf (Q : Program) : (stPs Q).getD Q.blocks.length 0 = Q.cells .K := by
  have := congrFun (stOf_eq Q) Q.blocks.length
  simpa [stOf, Program.cells] using this

/-- `(Q.blk b).tw .K` from the array of the blocks' `tw .K` (`0` past them, as the default block's). -/
theorem twA_eq (Q : Program) :
    (fun b ↦ (Q.blocks.map (·.tw .K)).toArray.getD b 0) = fun b ↦ (Q.blk b).tw .K := by
  funext b
  simp only [Program.blk, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases h : Q.blocks[b]? with
  | none => simp only [Option.map_none, Option.getD_none]; rfl
  | some B => simp [h]

/-- **`readdChk6B`, each sum once, the constants and the owners as arrays.** -/
def readdChk6F (Ti : TInst6) : Bool :=
  readdGo Ti (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray)) (Lvm.Typed.K.fl_ownL Ti.lay .K) (Ti.Q.blocks.map (·.tw .K))
where
  readdGo (Ti : TInst6) (cA : List (ℕ × Array FK)) (ol : List (ℕ × ℕ × ℕ)) (tws : List ℕ) : Bool :=
    readdGo2 Ti cA ol tws.toArray (stPsW Ti.Q tws)
  readdGo2 (Ti : TInst6) (cA : List (ℕ × Array FK)) (ol : List (ℕ × ℕ × ℕ)) (twA ps : Array ℕ) : Bool :=
    readdChkP Ti (cstOfA cA) (wordKO ol Ti.lay) (ps.getD Ti.Q.blocks.length 0) (stOf Ti.Q ps) (fun b ↦ twA.getD b 0)

theorem readdChk6F_eq : @readdChk6F = @readdChk6B := by
  funext Ti
  rw [readdChkP_orig, readdChk6F, readdChk6F.readdGo, readdChk6F.readdGo2, ← stPs, cstOfA_eq, wordKO_eq, cells_stOf,
    stOf_eq, twA_eq]

/-! ## The run-time facts this module adds (`asmChk6`) -/

/-- **The node's further run-time facts**: the `K` cell count below `g`'s order, the stream cells exist, every
`readd` instance checked (`readdChk6B`). -/
structure AsmOk6 (Ti : TInst6) : Prop where
  cellsLt : Ti.Q.cells .K < 2 ^ 64 - 1
  streamIn : sbC + 2 ^ 16 ≤ Ti.Q.cells .K
  readd : readdChk6B Ti = true

/-- The Bool of `AsmOk6` (two comparisons over the block count, one pass over the template rows). -/
def asmB6 (Ti : TInst6) : Bool :=
  decide (Ti.Q.cells .K < 2 ^ 64 - 1) && decide (sbC + 2 ^ 16 ≤ Ti.Q.cells .K) && readdChk6F Ti

theorem asmB6_sound {Ti : TInst6} (h : asmB6 Ti = true) : AsmOk6 Ti := by
  simp only [asmB6, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, readdChk6F_eq ▸ h.2⟩

/-- **`AsmOk6` as one `Chk`** (PF-0): to join the guard as a field. -/
def asmChk6 (Ti : TInst6) : Chk (AsmOk6 Ti) := Chk.ofBool (asmB6 Ti) asmB6_sound

end Lvm6.Node.Asm

end ScopeLvm6NodeAsmChk

section ScopeLvm6NodeSlots
-- New for lvm6 (WP NODE3, item 4). The deployed circuit's families from its segments: `famQ6`'s rows and
-- assertions at a pointer split into `node6E`'s (at any typed instance on the same layout), `Q_link`'s, `Q_sig`'s,
-- the `σ_leaf` copy's and CC's, at explicit pointers; CA's `childLink6` then gives `hQ` and the `σ_leaf` signature.

/-!
# The SLOT conclusions on the deployed circuit (WP NODE3)

* **`ty6_congr`, `node6E_congr`**: the typed gadgets read their instance only through its layout (`pubBase`,
  `sflatBase`; `qacc6` ignores the program), so `node6E` on the exporter's `tiOf lay` is `node6E` on any instance
  with layout `lay`, in particular the one whose program is `progQ6 lay` itself.
* **`famQ6_parts`**: `Ok` of `famQ6 lay` at `p` gives `Ok` of each family at its pointer (`pL`, `pS`, `pY`, `pC`).
* **`powLanes6_of_rows`**: `PowLanes6 P6 ws` (NODE2's `pow` input) from the PoW blocks' rows (`PowRowsHold`) and
  the stream cells; the grind bound `g ≤ 64` of every plan entry is static (`powG64B_P17`).
* **`famQ6_link`**: CA's `childLink6` at the deployed cells (`lay6`, `sigI`, `sigIl`; the static facts at `P17`
  discharged: `streamOkP17`, `opensOKP17`, `qOkP17`, `cdConsts_P17`, `sigI.cL = lay6.cp`): `hQ` of
  `childOk_of_node` and the `σ_leaf` signature, from `childLink6`'s input facts only.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.QK.W LeanVM.Parameters
open Lvm6.Ty (TInst6)

/-! ## The families at their pointers -/

/-- A gadget's rows and assertions hold at `q`. -/
abbrev OkAt (c : Ctx) (M : Mem) {α : Type} (m : BM α) (q : Ptr) : Prop :=
  SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2

end Lvm6.Node.Dep

end ScopeLvm6NodeSlots

section ScopeLvm6NodeBuildF
-- New for lvm6 (WP ST-5, STARTUP). The deployed program built by the fast builder: `progQ6F lay`, with
-- `progQ6F_eq : progQ6F lay = progQ6 lay`. Additive: `famQ6`, `progQ6` and every gadget are unchanged.

/-!
# `progQ6F` (WP ST-5)

GST timed `progQ6 lay` at ≈ 3 s, CC's part (`ccGo`) at 2.2–2.6 s. The cost is `BM`'s `bind` (module doc of
`Lvm6BuildF`) at the gadgets whose left operand is large: `mapB` over the positions (`valsGenW`, `valsGen`,
`fpGen`; `t = 110` at level 0), the left-recursive loops of `posGen` (`boolsG`, `lanesG`, `posCells`), the
claim batch `wBatchG` (53 gadgets) and the four nested `glueGW` around it, and the family spine itself.

Each twin below is its gadget's text in `FM`, with `lift` at the leaves (gadgets whose own cost is small) and
the twins in place of the hot gadgets. Its `rep_…` lemma is the gadget's `Rep`, from `Lvm6BuildF`'s
homomorphism lemmas only (`rep_bind`, `rep_lift`, `rep_pure`, `rep_mapB`, `rep_forU`, `rep_leftAcc`): no gadget
semantics is reproved and no statement changes. **`progQ6F_eq`** is the only bridge to `progQ6`.
-/

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QC Lvm6.Node Lvm6.Node.Dep

section Consts

open LeanVM.Parameters LeanVM.Protocol.Whir

end Consts

/-! ## The node families (`node6E`): one `lift` per part -/

section Node

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

/-- **`treeG6`'s twin** (`16:1` RMFE zero-midstate `D = 24, S = 1`). -/
def treeG6F (κ a : ℕ) (gate : Cell) : FM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (rep 24 (P18.layerTape κ)) q1
  lift (treeHeadG κ a) >>= fun hd ↦
  lift (layers6G κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate) >>= fun cl ↦
  lift (En.treeEndG κ q2 cl gate) >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩

theorem rep_treeG6 (κ a : ℕ) (gate : Cell) : Rep (treeG6F κ a gate) (treeG6 κ a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

/-- **`spG6Multi`'s twin.** -/
def spG6MultiF (h a : ℕ) (gate : Cell) : FM SpOutC :=
  let q1 := layEnd (spHeadItemsMulti h) a
  let q2 := layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  lift (spHeadGMulti h a) >>= fun hd ↦
  lift (layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate) >>= fun cl ↦
  lift (spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate) >>= fun om ↦
  lift (En.spEndMultiG h (layEnd midItemsMulti q2) cl gate) >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩

theorem rep_spG6Multi (h a : ℕ) (gate : Cell) : Rep (spG6MultiF h a gate) (spG6Multi h a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

/-- **`node6E`'s twin.** -/
def node6EF (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : FM NodeOutE :=
  treeG6F 18 aTree gate >>= fun t ↦ spG6MultiF 12 aSp gate >>= fun s ↦
    lift (ksLinkG6 12 10 2954 3471 3936 aLink gate) >>= fun l ↦
      lift (Lvm6.QD.ty6 Ti pubC ain yIn own ownY aTy gate) >>= fun y ↦ pure ⟨t, s, l, y⟩

theorem rep_node6E (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) :
    Rep (node6EF Ti pubC ain yIn own ownY gate) (node6E Ti pubC ain yIn own ownY gate) :=
  rep_bind (rep_treeG6 _ _ _) fun _ ↦ rep_bind (rep_spG6Multi _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

end Node

end Lvm6.BF

end ScopeLvm6NodeBuildF
