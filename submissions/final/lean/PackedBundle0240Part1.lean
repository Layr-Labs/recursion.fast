import PackedBundle0237
import PackedBundle0209
import PackedBundle0232
import PackedBundle0216Part1
import PackedBundle0224Part1
import PackedBundle0063Part2
import Lvm6Chk
import LvmWiring
import PackedBundle0224
import PackedBundle0179
import PackedBundle0232Part1
import PackedBundle0138Part1
import PackedBundle0181
import Lvm6XBExp
import Lvm6XDescProg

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

theorem ColsRepN.full {m d n : ℕ} {C : ℕ → ℕ → BF64} {Tc : CT E2 m} (hn : 2 * 2 ^ m ≤ n)
    (h : ColsRepN d n C Tc) : ColsRep d C Tc := fun u i ↦
  h u i (by have := bitsToNat_lt u; have := i.2; omega)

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

/-! ## The level theorem -/

/-- **A group's layout facts** (X9's `GrpOK` without the agreement conjunct). -/
def GrpLay (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (nc : ℕ → ℕ) (sz : ℕ) (g : GroupX) (r : ℕ) : Prop :=
  ∃ K, g.sb = sbIR N ℓ B colB str d tS K ∧ g.ld = ldF tb B ℓ ∧ g.m = d + 3 ∧ K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64 ∧ colB + str * g.n ≤ sz ∧ r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ tbOcc M₀ tS (r + j) ≤ K ∧
      tbOcc M₀ tS (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧
      tbOcc M₀ tb (r + j) ≤ 4096 ∧
      (∀ q < tbOcc M₀ tS (r + j), ∀ p < 2 ^ ℓ, regs ≤ tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n, regs ≤ tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ, tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B)

/-- **Every group's layout facts.** -/
def GrpsLay (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (nc : ℕ → ℕ) (sz : ℕ) : List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GrpLay M₀ N ℓ B colB str d tb tS nc sz g r ∧ GrpsLay M₀ N ℓ B colB str d tb tS nc sz gs (r + g.nr)

theorem grpOK_of_lay {M₀ : Mem} {N ℓ B colB str d tb tS : ℕ} {nc : ℕ → ℕ} {sz : ℕ} {g : GroupX} {r : ℕ}
    (C₀ : ℕ → ℕ → BF64) (h : GrpLay M₀ N ℓ B colB str d tb tS nc sz g r)
    (hl : ∀ j < g.nr, (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  obtain ⟨K, a1, a2, a3, a4, a5, a6, a7, hR⟩ := h
  refine ⟨K, a1, a2, a3, a4, a5, a6, a7, fun j hj ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hR j hj
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hl j hj⟩

theorem grpsOK_of_lay {M₀ : Mem} {N ℓ B colB str d tb tS : ℕ} {nc : ℕ → ℕ} {sz : ℕ} (C₀ : ℕ → ℕ → BF64) :
    ∀ (gs : List GroupX) (r : ℕ), GrpsLay M₀ N ℓ B colB str d tb tS nc sz gs r →
      (∀ k, r ≤ k → k < r + (gs.map GroupX.nr).sum →
        (sbList M₀ N ℓ d tS k (colsL M₀ N ℓ d tb tS C₀ k)).length = d + 3) →
      GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r
  | [], _, _, _ => trivial
  | g :: gs, r, ⟨h1, h2⟩, hl => by
    have e : ((g :: gs).map GroupX.nr).sum = g.nr + (gs.map GroupX.nr).sum := by
      simp only [List.map_cons, List.sum_cons]
    rw [e] at hl
    exact ⟨grpOK_of_lay C₀ h1 fun j hj ↦ hl (r + j) (by omega) (by omega),
      grpsOK_of_lay C₀ gs (r + g.nr) h2 fun k hk1 hk2 ↦ hl k (by omega) (by omega)⟩

/-- **The level theorem**: a level run from a transition whose round tables are `TblOK` for the rounds `rs` of the
level's word `Q`, whose layout gives `GrpsOK` once every round's list has `d + 3` positions (`GrpsLay` with `grpsOK_of_lay`, or
EXG's `grpsOK`), and whose columns represent the coefficients `Tc` of a start tuple `P`
with W1's start facts (`GoodRs` a round, `P`'s degree, agreement with the folded word and claim) ends with its first `nc J`
columns representing the coefficients of a tuple `T` of degree `≤ d` agreeing with `Q` on `a` columns and with `W T = σ`
(the backward chain's tuple), `Inv`, the transition's output and the heap below `B` of the transition. -/
theorem levelX_back (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} (nc : ℕ → ℕ)
    (hh : ht6 i = h) {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j))
    (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (ht6 i) < 2 ^ 64)
    (hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i) (hd : d + 3 ≤ 2 ^ ht6 i) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) d tS r (colsL (semXIR I L.tr s).M (ht6 i + 1)
      (ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J)
    (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J))
    (hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s)
    {Tc : CT E2 m} {P : Tup E2 m}
    (hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc)
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ (T : Tup E2 (m + J)) (Tc' : CT E2 (m + J)), RepT d Tc' T ∧ DegLE d T ∧ a ≤ (agree dom T Q).card ∧
      W T = σ ∧ ColsRepN d (nc J) (fun q x ↦ rdK (semXIR I (levelX i L) s).M (L.colB + L.str * q + x)) Tc' ∧
      Inv (semXIR I (levelX i L) s).M ∧ (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  subst hh
  have hd1 : d + 1 ≤ 2 ^ ht6 i := by omega
  have hlens := lens_back (M₀ := (semXIR I L.tr s).M) (N := ht6 i + 1) (tb := tb) (tS := tS) le_rfl hN64 hd1 hdom
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J t rs Q W σ a hG hch ha h3 Tc P hR hP hA hW
    hT hC
  have hgs := hlay hlens
  obtain ⟨hQL, hI, hO, hF⟩ := levelX_cols I i L s nc hN64 hB hE hNN hd hcol hstr htb htS htr hgs
  obtain ⟨T, hRT, hTd, hTa, hTW⟩ := roundsBackD basisE2 (N := ht6 i + 1) le_rfl hN64 hd1 hdom J t rs Q W σ a
    hG hch ha h3 Tc P hR hP hA hW
  have hcols := colsL_descD (M₀ := (semXIR I L.tr s).M) (N := ht6 i + 1) (by omega) hN64 hd1
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J _ Q Tc hT hC
  refine ⟨T, _, hRT, hTd, hTa, hTW, fun u k hq x hx ↦ ?_, hI, hO, hF⟩
  rw [← hcols u k x hx]
  rw [hJ] at hQL
  exact hQL.1 _ hq x hx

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

/-- **The final start's exact cost.** -/
theorem cost_startIR (κ ℓ sA colB str t : ℕ) (hn : 2 ^ κ + ℓ < 2 ^ 64) :
    cost (startIR κ ℓ sA colB str) t = 33 + 26 * (2 ^ κ + ℓ) := pairG_cost _ _ _ _ t hn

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

/-- Level 0's transition within `2^37`. -/
theorem tr0IR_part37 (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hh : h ≤ 21) :
    PartOk (tr0IR h base bf ch tb tS) (2 ^ 37) := by
  obtain ⟨w, n, o, -⟩ := tr0IR_part h base bf ch tb tS hh
  refine ⟨w, n, o, fun t ↦ ?_⟩
  have hp : 2 ^ h ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hh
  have hp' : 2 ^ (h + (0 + 5)) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 := cost_expIR h base (bf 0) t (by
    have : (64 : ℕ) * 2 ^ 21 < 2 ^ 64 := by norm_num
    omega)
  have c1 := cost_foldsIR_le h t 0 5 bf ch (by omega)
  have c2 := (part_tabsIR 5 0 tb tS bf t 5).2.2.2
  simp only [tr0IR, trIR, cost]
  have e : (2 : ℕ) ^ 37 = 137438953472 := by norm_num
  have e' : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have e'' : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  rw [e]; rw [e'] at hp'; rw [e''] at hp
  omega

/-- **A mid level's transition** (levels 1–3): the glue, then X9's `trIR`. -/
def trM (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' ℓ colB' str' hA colB str) (trIR h 0 ℓ bf ch tb tS)

/-- **Level 0's transition**: the glue, then `tr0IR`. -/
def tr0M (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 5 colB' str' hA colB str) (tr0IR h base bf ch tb tS)

/-- **The final level's transition**: the start `s`, then `trIR`. -/
def trF (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (startIR κ ℓ sA colB str) (trIR h 0 ℓ bf ch tb tS)

theorem trM_part (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) (hℓ : ℓ ≤ 6) (hc : h + ℓ ≤ 27) : PartOk (trM κ' ℓ' ℓ colB' str' hA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have h1 := partOk_seq (glueIR_part κ' ℓ' ℓ colB' str' hA colB str (by omega) (by omega))
    (trIR_part37 h 0 ℓ bf ch tb tS (by omega) hℓ)
  refine ⟨h1.wf, h1.noLoopT, h1.outs, fun t ↦ (h1.cost t).trans ?_⟩
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
  simp only [trCap]
  norm_num at this ⊢
  omega

theorem tr0M_part (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) (hh : h ≤ 21) : PartOk (tr0M κ' ℓ' colB' str' hA colB str h base bf ch tb tS) trCap := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have h1 := partOk_seq (glueIR_part κ' ℓ' 5 colB' str' hA colB str (by omega) (by norm_num))
    (tr0IR_part37 h base bf ch tb tS hh)
  refine ⟨h1.wf, h1.noLoopT, h1.outs, fun t ↦ (h1.cost t).trans ?_⟩
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
  simp only [trCap]
  norm_num at this ⊢
  omega

theorem trF_part (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ ≤ 20) (hℓ : ℓ ≤ 6)
    (hc : h + ℓ ≤ 27) : PartOk (trF κ ℓ sA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have h1 := partOk_seq (pairG_part (2 ^ κ + ℓ) sA colB str (by omega))
    (trIR_part37 h 0 ℓ bf ch tb tS (by omega) hℓ)
  refine ⟨h1.wf, h1.noLoopT, h1.outs, fun t ↦ (h1.cost t).trans ?_⟩
  simp only [trCap]
  norm_num at hn ⊢
  omega

theorem sizeIR_trM_le (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hℓ' : ℓ' ≤ 6)
    (hℓ : ℓ ≤ 6) : sizeIR (trM κ' ℓ' ℓ colB' str' hA colB str h bf ch tb tS) ≤ trSz := by
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  simp only [trM, sizeIR, sizeIR_glueIR, trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  norm_num at hS ⊢
  omega

theorem sizeIR_tr0M_le (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hℓ' : ℓ' ≤ 6) :
    sizeIR (tr0M κ' ℓ' colB' str' hA colB str h base bf ch tb tS) ≤ trSz := by
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  simp only [tr0M, tr0IR, sizeIR, sizeIR_glueIR, sizeIR_expIR, trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  norm_num at hS ⊢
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

/-! ## The typed gadgets read the layout only -/

theorem qacc6_congr (Q Q' : Program) : qacc6 Q = qacc6 Q' := rfl

theorem ty6_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : ty6 Ti = ty6 Ti' := by
  funext pubC ain yIn own ownY a gate
  simp only [ty6, wire6, pubBase, onesOf, h, qacc6_congr Ti.Q Ti'.Q]

theorem node6E_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6E Ti = node6E Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6E, ty6_congr h]

/-! ## The families at their pointers -/

theorem ok_bind' {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr}
    (h : SegsHold c M p ((m >>= f) p).2 ∧ SegsAssert M p ((m >>= f) p).2) :
    (SegsHold c M p (m p).2 ∧ SegsAssert M p (m p).2) ∧
      (SegsHold c M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 ∧
        SegsAssert M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1
  rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `node6E` at the deployed cells. -/
def n6 (lay : Lay) : BM NodeOutE := node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer. -/
def pL (lay : Lay) (p : Ptr) : Ptr := p.adv (n6 lay p).2

/-- `Q_sig`'s pointer. -/
def pS (lay : Lay) (p : Ptr) : Ptr := (pL lay p).adv (layerLink (pL lay p)).2

/-- The `σ_leaf` copy's pointer. -/
def pY (lay : Lay) (p : Ptr) : Ptr := (pS lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pS lay p)).2

/-- CC's pointer. -/
def pC (lay : Lay) (p : Ptr) : Ptr := (pL lay p).adv (famR (pL lay p)).2

/-- A gadget's rows and assertions hold at `q`. -/
abbrev OkAt (c : Ctx) (M : Mem) {α : Type} (m : BM α) (q : Ptr) : Prop :=
  SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2

/-- **The families of the deployed circuit at their pointers.** -/
theorem famQ6_parts {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} (h : OkAt c M (famQ6 lay) p) :
    OkAt c M (n6 lay) p ∧ OkAt c M (layerLink) (pL lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pS lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pY lay p) ∧
      OkAt c M (ccGo (n6 lay p).1 lay ccbC gateC) (pC lay p) := by
  obtain ⟨h1, h2⟩ := ok_bind' (m := n6 lay) (f := fun o ↦ famR >>= fun _ ↦ ccGo o lay ccbC gateC) h
  obtain ⟨h3, h4⟩ := ok_bind' (m := famR) (f := fun _ ↦ ccGo (n6 lay p).1 lay ccbC gateC) h2
  obtain ⟨h5, h6⟩ := ok_bind' (m := layerLink) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

/-- **`node6E` on a typed instance with the deployed layout** (for `node6E_har`). -/
theorem famQ6_node {c : Ctx} {M : Mem} {Ti : TInst6} {p : Ptr} (h : OkAt c M (famQ6 Ti.lay) p) :
    OkAt c M (node6E Ti (pubCOf Ti.lay) ainC yInC ownC ownYC gateC) p := by
  have e : node6E Ti = node6E (tiOf Ti.lay) := node6E_congr rfl
  rw [e]
  exact (famQ6_parts h).1

/-! ## `Q_link` and `Q_sig` -/

theorem sigI_cL : sigI.cL = lay6.cp := rfl

open Multiproof.SmallCaps

def SignedChildLink (c : Digest) (ws : List Word) : Prop :=
  (wordsBytes ws).take (hashedLen6 signedPlan) = tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧ PadOkB (wordsBytes ws) (hashedLen6 signedPlan)

theorem signedChildDigest {M : Mem} {I : SigIn} {ws : List Word} {B : Nat}
    {ks : Nat → K} {Yl Mx X : Nat → Nat → K}
    (h : SignedChildLink (digAt M.k I.cL) ws)
    (hsize : hashedLen6 signedPlan ≤ (wordsBytes ws).length)
    (hB : B ≤ 3072) (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks
      (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hBL : B = Lvm.KSponge.nBlk (hashedLen6 signedPlan))
    (hM : ∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l))
    (hmd : ∀ l < 4, M.k (I.md + l) = FK.ofBF64 (Yl l (B - 1))) :
    digAt M.k I.md = traceDigest (physicalTrace ws) :=
  (digAt_of_cells6 hmd).trans (traceDigest_of_stream6 hB hout hlink h.1 hsize h.2.2 hBL hM)

theorem signedPowOK {ws : List Word} (size : hashedLen6 signedPlan ≤ 8 * ws.length)
    (h : PowLanes6 P6 ws) : PowOK6 P6 (semanticTrace ws) := by
  intro i hi st g hk
  have lanePow := h i hi st g hk
  change i < (planOf P17).length at hi
  change ((planOf P17).getD i default).k = .fs st g at hk
  rw [planOf_P17_eq] at hi hk
  change lw ws (ansLane6 (planOf P17) i + 2) < 2 ^ (64 - g) at lanePow
  rw [planOf_P17_eq] at lanePow
  obtain ⟨fixed, lane⟩ := signedPowAddress hi hk
  have hs := signedSameEntry i hi
  have hp : Lvm6.Q.powOK g (aOf (decode6 signedPlan ws) i) = true := by
    have ha := aOf_lanes6 signedStream size (i := i) (by simpa [fixed] using hs.1)
    have hb := ansLane6_bound signedStream size (e := i) (by simpa [fixed] using hs.1)
    have hl : ((ws.drop (ansLane6 signedPlan i)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop]
      omega
    have answer := Lvm.QLink.u64At_digest hl ha (k := 2) (by norm_num)
    rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 signedPlan i) (n := 4) (l := 2)
      (by norm_num) (by omega)] at answer
    change Lvm6.Q.powLane (aOf (decode6 signedPlan ws) i) = _ at answer
    rw [Lvm6.Q.powOK, answer, ← lane]
    exact decide_eq_true lanePow
  rw [signedAnswer ws hi, fixed]
  exact hp

/-- **`hQ` and the `σ_leaf` signature** on the deployed circuit (CA's `childLink6`; the static facts at `P17`
discharged). The hypotheses are `childLink6`'s input facts: the stream, table and position-bit cells (`QIn6`),
the flags, the `KS` aliases and the signature bits at `Q_sig`'s pointer. -/
theorem famQ6_link {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} {ws : List Word}
    (h : OkAt c M (famQ6 lay) p) (hin : QIn6 Multiproof.SmallCaps.physicalPlan opensP17 lay6 ws M) (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 M) (hws : 2 ^ 16 ≤ ws.length)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hg : M.k sigI.flag = 1) (hks : SigKSin sigI M.k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS lay p)).1.1 M.k)
    (hgl : M.k sigIl.flag = 1) (hksL : SigKSinC sigIl M.k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay p)).1.2.pa M.k) :
    SignedChildLink (digAt M.k sigI.cL) ws ∧
      ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 Multiproof.SmallCaps.physicalPlan ws) ∧
      SigOk (digAt M.k sigI.vk) (digAt M.k sigI.md) (sigAt' M.k sigI.sg) = true ∧
      SigOk (digAt M.k sigIl.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true := by
  obtain ⟨-, hL, hS, -, -⟩ := famQ6_parts h
  obtain ⟨hsig, hleaf, hch, hcp, hmg, hnk⟩ := qsig6_sound (by decide) hS hg hks hbits hinj' hgl hksL hbitsL
  refine ⟨?_, ?_, hsig, hleaf⟩
  · unfold SignedChildLink
    rw [physicalPlan_eq] at hin
    have hl := hL.1
    have hA := hL.2
    simp only [layerLink, physicalPlan_eq, opensP17_eq] at hl hA
    rw [opensP17_eq] at hin
    have hqOk : QOk6 signedPlan opensTabP17 lay6 := qOk6_sound
      (qOk6_of_S signedStream (qOkS6_mono signedQOk (by decide) (by decide) (by decide)))
    rw [physicalPlan_eq, opensP17_eq] at hProj
    have hlk := signedStreamSound hqOk hin hProj hws hinj hN hNs hl hA
    exact (sigI_cL ▸ hlk)
  · have h0 : (physicalPlan.getD 0 default).len = 7 := by decide +kernel
    have h2 : 2 ≤ physicalPlan.length := by rw [physicalPlan_eq, signedCount]; decide
    have h1 : 152 ≤ (physicalPlan.getD 1 default).len := by decide +kernel
    refine childHdr6_of_cells h0 h2 h1 ?_
      (fun j hj => hin.stream j (by change j < 2 ^ 16; omega)) hcp hmg hnk hch
    rw [wordsBytes_length]
    have hl : (physicalPlan.getD 1 default).len = 856 := by decide +kernel
    rw [hl]
    clear * - hws
    omega

/-! ## The PoW rows (`PowLanes6`) -/

/-- **The PoW rows hold**: for every answer `(q, g)` of `powAns` the layout has a block `powBlk g bw q` whose rows
hold (the auxiliary rows of the exporter's `specOf`). -/
def PowRowsHold (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ a ∈ powAns, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r

/-- Every grind of the plan is at most 64 bits (static). -/
def powG64B : Bool := P6.all fun e ↦ match e.k with
  | .fs _ g => decide (g ≤ 64)
  | _ => true

theorem powG64B_P17 : powG64B = true := ((Bool.and_eq_true _ _).mp nodeStaticB_true).2

theorem powG64 {i : ℕ} (hi : i < P6.length) {st g : ℕ} (hk : (P6.getD i default).k = .fs st g) :
    g ≤ 64 := by
  have hm : P6.getD i default ∈ P6 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp powG64B_P17 _ hm
  rw [hk] at h
  exact of_decide_eq_true h

/-- **`pow` from the PoW rows**: the rows of every answer's block and the stream cells give `PowLanes6`. -/
theorem powLanes6_of_rows {lay : Lay} {z : ℕ → FK} {ws : List Word} (hrows : PowRowsHold lay z)
    (hstream : ∀ j < 2 ^ 16, (memOf lay z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 P6 ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 16) : PowLanes6 P6 ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0
    exact (ws.getD _ 0).isLt
  have hmem : (sbC + Lvm6.Q.ansLane6 P6 i, g) ∈ powAns := by
    rw [powAns_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]
    simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hrows _ hmem
  have h1 := powRange_sem lay z 0 g (powG64 hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + Lvm6.Q.ansLane6 P6 i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl hb
  have h2 : kToNat ((memOf lay z).k (sbC + (Lvm6.Q.ansLane6 P6 i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : Lvm6.Q.ansLane6 P6 i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound streamOkP17 hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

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

/-! ## Positions (`posGen`) -/

/-- `boolsG` as a loop. -/
def boolsGF (B : ℕ) (gate : Cell) (n : ℕ) : FM Unit := forUF (fun i ↦ lift (boolG (kc (B + i)) gate)) n

theorem rep_boolsG (B : ℕ) (gate : Cell) (n : ℕ) : Rep (boolsGF B gate n) (boolsG B gate n) :=
  rep_forU rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) n

/-- `lanesG` as a loop. -/
def lanesGF (B : ℕ) (gate : Cell) (dd : ℕ → C2) (n : ℕ) : FM Unit :=
  forUF (fun i ↦ lift (laneG B (128 * i) (dd i).re gate >>= fun _ ↦ laneG B (128 * i + 64) (dd i).im gate)) n

theorem rep_lanesG (B : ℕ) (gate : Cell) (dd : ℕ → C2) (n : ℕ) :
    Rep (lanesGF B gate dd n) (lanesG B gate dd n) :=
  rep_forU rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) n

/-- `posCells` as `mapB` over the range, in `FM`. -/
def posCellsF (B h c t : ℕ) : FM (List Cell) :=
  mapBF (fun k ↦ lift (posCell B (128 * (k / c) + h * (k % c)) h)) (List.range t)

theorem rep_posCells (B h c t : ℕ) : Rep (posCellsF B h c t) (posCells B h c t) :=
  rep_leftAcc rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) t

/-- **`posGen`'s twin.** -/
def posGenF (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : FM (List Cell) :=
  boolsGF B gate (128 * (kq + 1)) >>= fun _ ↦ lanesGF B gate (dsAt ds) (kq + 1) >>= fun _ ↦ posCellsF B h c t

theorem rep_posGen (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) :
    Rep (posGenF B h c kq t ds gate) (posGen B h c kq t ds gate) :=
  rep_bind (rep_boolsG _ _ _) fun _ ↦ rep_bind (rep_lanesG _ _ _ _) fun _ ↦ rep_posCells _ _ _ _

/-! ## The class constants, once per process -/

section Consts

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- The diagonal `W_i(e_i)`, `i = i₀ … i₀ + k − 1`, carrying the table row `r = wRow n i` (one `wStep` a level). -/
def wDiagGo (n : ℕ) : ℕ → ℕ → List K → List K → List K
  | 0, _, _, acc => acc.reverse
  | k + 1, i, r, acc => wDiagGo n k (i + 1) (wStep i r) (r.getD i 0 :: acc)

theorem wDiagGo_eq (n : ℕ) : ∀ (k i : ℕ) (acc : List K),
    wDiagGo n k i (wRow n i) acc = acc.reverse ++ (List.range k).map fun j ↦ (wRow n (i + j)).getD (i + j) 0
  | 0, i, acc => by simp [wDiagGo]
  | k + 1, i, acc => by
    have e : wStep i (wRow n i) = wRow n (i + 1) := rfl
    rw [wDiagGo, e, wDiagGo_eq n k (i + 1), List.range_succ_eq_map]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons, List.map_map,
      Nat.add_zero]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    have h : i + 1 + j = i + j.succ := by omega
    simp only [Function.comp_apply, h]

/-- **The diagonal is `cW`** (`n²` field products instead of `Σ i²` per call). -/
theorem wDiag_eq (n : ℕ) : wDiagGo n n 0 (wRow n 0) [] = (List.range n).map cW := by
  rw [wDiagGo_eq]
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [wRow_getD n i (by omega) i hi', cW_eq]

/-- The table size: every call site has `n ≤ 20` (levels `max (ko + 2) ℓ` = 20, 16, 12, 8; final 8, 4). -/
def cWN : ℕ := 20

/-- `W_i(e_i)⁻¹` for `i < cWN` as data (printed by the ST-5 probe from `(cW i)⁻¹`). Untrusted: `invChk`
keeps an entry only if its product with `W_i(e_i)` is `1` (one product instead of an inversion, ≈ 1.9 ms). -/
def cWInvLit : List ℕ :=
  [1, 9223372036854775803, 16566595158504539616, 12911735938760240710, 2125028155691853901,
    4204569583749220094, 6707278589741703265, 1511496419735272010, 8683548997371710969, 120515905832802472,
    10797586625038654684, 5944514742312431224, 18149037763096777334, 15307119890373185988,
    18218058313307988331, 14663487748577323313, 4781568082007774283, 7330356837328886549,
    13911455371512638823, 16617999719419028343]

/-- `c⁻¹` from a candidate `d`: `d` if `c·d = 1`, else computed. -/
def invChk (c d : K) : K := if c * d == 1 then d else c⁻¹

theorem invChk_eq (c d : K) : invChk c d = c⁻¹ := by
  unfold invChk
  split
  · rename_i h
    exact (inv_eq_of_mul_eq_one_right (eq_of_beq h)).symm
  · rfl

/-- **`W_i(e_i)` and its inverse for `i < cWN`**: a closed constant, evaluated once at initialisation. -/
def cWTab : List (K × K) :=
  (wDiagGo cWN cWN 0 (wRow cWN 0) []).mapIdx fun i c ↦ (c, invChk c (K.ofBits (cWInvLit.getD i 0)))

/-- `(W_i(e_i), W_i(e_i)⁻¹)`: the table's entry, or computed past its end. -/
def cWP (i : ℕ) : K × K := if h : i < cWTab.length then cWTab[i] else (cW i, (cW i)⁻¹)

theorem cWP_eq (i : ℕ) : cWP i = (cW i, (cW i)⁻¹) := by
  unfold cWP
  split
  · rename_i h
    simp only [cWTab, wDiag_eq, List.getElem_mapIdx, List.getElem_map, List.getElem_range, invChk_eq]
  · rfl

end Consts

/-- **`wConsts`' twin**, from the table. -/
def wConstsF (z : C2) (n : ℕ) : FM (List C2 × List C2) :=
  mapBF (fun i ↦ lift (kConst (cWP i).1 z)) (List.range n) >>= fun cs ↦
    mapBF (fun i ↦ lift (kConst (cWP i).2 z)) (List.range n) >>= fun ci ↦ pure (cs, ci)

theorem rep_wConsts (z : C2) (n : ℕ) : Rep (wConstsF z n) (wConsts z n) :=
  rep_bind (rep_mapB (fun i ↦ by simp only [cWP_eq]; exact rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun i ↦ by simp only [cWP_eq]; exact rep_lift _) _) fun _ ↦ rep_pure _

/-- **`valsPre`'s twin.** -/
def valsPreF (κ ℓ : ℕ) (gate : Cell) : FM (C2 × C2 × (List C2 × List C2)) :=
  lift (g2Zero ⟨gate, gate⟩) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦ wConstsF z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z, one, k)

theorem rep_valsPre (κ ℓ : ℕ) (gate : Cell) : Rep (valsPreF κ ℓ gate) (valsPre κ ℓ gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_wConsts _ _) fun _ ↦ rep_pure _

/-- **`fpPre`'s twin.** -/
def fpPreF (κ ℓ : ℕ) (gate : Cell) : FM (C2 × C2 × (List C2 × List C2)) :=
  lift (g2Zero ⟨gate, gate⟩) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦ wConstsF z (fpN κ ℓ) >>= fun k ↦
    pure (z, one, k)

theorem rep_fpPre (κ ℓ : ℕ) (gate : Cell) : Rep (fpPreF κ ℓ gate) (fpPre κ ℓ gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_wConsts _ _) fun _ ↦ rep_pure _

/-! ## Values (`valsGenW`, `valsGen`/`fvGen`, `fpGen`) -/

/-- **`foldG`'s twin** (the round's `mapB` as a loop). -/
def foldGF (z x : C2) : ℕ → List RndC → List C2 → FM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => lift (g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α) >>= fun cc ↦
      mapBF (fun u ↦ lift (g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z))) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldGF z x j rc.tail ls'

theorem rep_foldG (z x : C2) : ∀ (j : ℕ) (rc : List RndC) (ls : List C2), Rep (foldGF z x j rc ls) (foldG z x j rc ls)
  | 0, _, _ => rep_pure _
  | j + 1, _, _ => rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
      rep_foldG z x j _ _

/-- **`valAtW`'s twin** (one position). -/
def valAtWF (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : FM (C2 × List C2) :=
  lift (vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩) >>= fun ws ↦
  mapBF (fun i ↦ lift (nStep z (k.2.getD i z) (ws.getD i z))) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapBF (fun s ↦ lift (novG z one nws s)) (List.range ℓ) >>= fun novs ↦
  lift (g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z))) >>= fun d ↦
  lift (g2Mul (nws.getD κ z) d z) >>= fun hv ↦
  foldGF z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  lift (g2Add fv hv) >>= fun o ↦ pure (o, nws)

theorem rep_valAtW (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Rep (valAtWF z one k zz ℓ κ rc hi pc r) (valAtW z one k zz ℓ κ rc hi pc r) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_foldG _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

/-- **`valAt`'s twin** (one position, CCV). -/
def valAtF (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC) (hi : List C2)
    (pc : Cell) (r : List (Option ℕ)) : FM C2 :=
  lift (vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩) >>= fun ws ↦
  mapBF (fun i ↦ lift (nStep z (k.2.getD i z) (ws.getD i z))) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapBF (fun s ↦ lift (novG z one nws s)) (List.range ℓ) >>= fun novs ↦
  lift (g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z))) >>= fun d ↦
  lift (g2Mul (nws.getD κ z) d z) >>= fun hv ↦
  foldGF z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  lift (g2Add fv hv)

theorem rep_valAt (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Rep (valAtF z one k zz ℓ κ rc hi pc r) (valAt z one k zz ℓ κ rc hi pc r) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_foldG _ _ _ _ _) fun _ ↦ rep_lift _

/-- **`valsGenW`'s twin.** -/
def valsGenWF (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : FM (List C2 × List (List C2)) :=
  valsPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ valAtWF e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

theorem rep_valsGenW (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) :
    Rep (valsGenWF zz h ℓ κ rc hi ps rows gate) (valsGenW zz h ℓ κ rc hi ps rows gate) :=
  rep_bind (rep_valsPre _ _ _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_valAtW _ _ _ _ _ _ _ _ _ _) _) fun _ ↦
    rep_pure _

/-- **`fvGen`'s twin** (`valsGen false … []`). -/
def fvGenF (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell) :
    FM (List C2) :=
  valsPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ valAtF e.1 e.2.1 e.2.2 false ℓ κ rc [] (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)

theorem rep_fvGen (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ)))
    (gate : Cell) : Rep (fvGenF h ℓ κ rc ps rows gate) (fvGen h ℓ κ rc ps rows gate) :=
  rep_bind (rep_valsPre _ _ _) fun _ ↦ rep_mapB (fun _ ↦ rep_valAt _ _ _ _ _ _ _ _ _ _) _

/-- **`fpGen`'s twin.** -/
def fpGenF (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) : FM (List C2) :=
  fpPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ lift (fpAt e.1 e.2.1 e.2.2 ℓ κ sc (ps.getD k gate))) (List.range ps.length)

theorem rep_fpGen (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) :
    Rep (fpGenF κ ℓ sc ps gate) (fpGen κ ℓ sc ps gate) :=
  rep_bind (rep_fpPre _ _ _) fun _ ↦ rep_mapB (fun _ ↦ rep_lift _) _

def fpGenHorner9F (sc : List C2) (ps : List Cell) (gate : Cell) : FM (List C2) :=
  lift (fpPre9 gate) >>= fun e ↦
    mapBF (fun k ↦ lift (fpAtHorner9 e.1 e.2.1 e.2.2 sc (ps.getD k gate))) (List.range ps.length)

theorem rep_fpGenHorner9 (sc : List C2) (ps : List Cell) (gate : Cell) :
    Rep (fpGenHorner9F sc ps gate) (fpGenHorner9 sc ps gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_mapB (fun _ ↦ rep_lift _) _

/-! ## Levels -/

/-- **`levelGenW`'s twin**, over twins of its two gadget arguments. -/
def levelGenWF {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → FM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      FM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    FM (List RndC × TailOutC × List (List C2)) :=
  lift (roundsGen g ℓ a gate) >>= fun rc ↦
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) j) gate >>= fun ps ↦
  valsGW rc ((List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)) ps
    (openRows lev wdI (tailOpenAt nh ko kq lvN (a + 27 * ℓ) - 4) t) gate >>= fun r ↦
  pure (rc, ⟨(List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9) j),
    ld2 (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko), ps,
    ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) (kq + 1), r.1⟩, r.2)

theorem rep_levelGenW {kq : ℕ} (nh ko t : ℕ) {posGF : (Fin (kq + 1) → C2) → Cell → FM (List Cell)}
    {posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell)}
    {valsGWF : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      FM (List C2 × List (List C2))}
    {valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2))}
    (hpos : ∀ ds gate, Rep (posGF ds gate) (posG ds gate))
    (hvals : ∀ rc hi ps rows gate, Rep (valsGWF rc hi ps rows gate) (valsGW rc hi ps rows gate))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    Rep (levelGenWF nh ko t posGF valsGWF g ℓ lev wdI lvN a gate)
      (levelGenW nh ko t posG valsGW g ℓ lev wdI lvN a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (hpos _ _) fun _ ↦ rep_bind (hvals _ _ _ _ _) fun _ ↦ rep_pure _

/-- **`levCall`'s twin.** -/
def levCallF (I : Inp) (B j : ℕ) (gate : Cell) : FM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenWF q.ℓ q.ko q.t (posGenF (bOf B j) q.h q.c q.kq q.t) (valsGenWF (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

theorem rep_levCall (I : Inp) (B j : ℕ) (gate : Cell) : Rep (levCallF I B j gate) (levCall I B j gate) := by
  unfold levCallF levCall
  try dsimp only
  exact rep_levelGenW _ _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ _ ↦ rep_valsGenW _ _ _ _ _ _ _ _ _)
    _ _ _ _ _ _ _

/-! ## The weight cell (`wBatchG`, `glueGW`) and the final level -/

/-- **`wBatchG`'s twin.** -/
def wBatchGF (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2) (gate : Cell) :
    FM C2 :=
  mapBF (fun G ↦ lift (G (τ ++ rc.map (·.α)) gate)) Gs >>= fun ws ↦ lift (g2Zero lc) >>= fun z ↦
    lift (Lvm6.QC.hornerG z lc ws)

theorem rep_wBatchG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2)
    (gate : Cell) : Rep (wBatchGF Gs lc rc τ gate) (wBatchG Gs lc rc τ gate) :=
  rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_lift _

/-- **`glueGW`'s twin**, over a twin of the previous weight gadget. -/
def glueGWF (wGp : List RndC → List C2 → Cell → FM C2) (rcP : List RndC) (oc : TailOutC)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) : FM C2 :=
  let y := rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  lift (g2Zero oc.lam) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦
  lift (prodFG z one (eqFac z one oc.z) oc.z.length y) >>= fun ev ↦
  lift (g2Mul oc.lam ev pv) >>= fun acc ↦
  lift (colsGW z one oc.lam y oc.z.length wss oc.lam acc)

theorem rep_glueGW {wGpF : List RndC → List C2 → Cell → FM C2} {wGp : List RndC → List C2 → Cell → BM C2}
    (hw : ∀ rcP y gate, Rep (wGpF rcP y gate) (wGp rcP y gate)) (rcP : List RndC) (oc : TailOutC)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) :
    Rep (glueGWF wGpF rcP oc wss rc τ gate) (glueGW wGp rcP oc wss rc τ gate) :=
  rep_bind (hw _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_lift _

/-- **`finGen`'s twin**, over twins of its four gadget arguments. -/
def finGenF {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → FM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → FM (List C2))
    (fpG : List C2 → List Cell → Cell → FM (List C2)) (wG : List RndC → List C2 → Cell → FM C2)
    (_g _gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : FM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (openRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  lift (chkEqsG fs es gate) >>= fun _ ↦
  lift (foldsCG σc rc) >>= fun σf ↦
  lift (sc2 κ (ao + t * openStride lev) σf) >>= fun sr ↦
  lift (g2Zero σc) >>= fun z ↦
  lift (Lvm6.QC.mleG z κ sc sr.1) >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  lift (g2Mul wv mv sr.2) >>= fun e ↦
  lift (g2Assert e gate) >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

theorem rep_finGen {kq : ℕ} (nf t : ℕ) {posGF : (Fin (kq + 1) → C2) → Cell → FM (List Cell)}
    {posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell)}
    {fvGF : List RndC → List Cell → List (List (Option ℕ)) → Cell → FM (List C2)}
    {fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)}
    {fpGF : List C2 → List Cell → Cell → FM (List C2)} {fpG : List C2 → List Cell → Cell → BM (List C2)}
    {wGF : List RndC → List C2 → Cell → FM C2} {wG : List RndC → List C2 → Cell → BM C2}
    (hpos : ∀ ds gate, Rep (posGF ds gate) (posG ds gate))
    (hfv : ∀ rc ps rows gate, Rep (fvGF rc ps rows gate) (fvG rc ps rows gate))
    (hfp : ∀ sc ps gate, Rep (fpGF sc ps gate) (fpG sc ps gate))
    (hw : ∀ rc y gate, Rep (wGF rc y gate) (wG rc y gate))
    (g gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) :
    Rep (finGenF nf t posGF fvGF fpGF wGF g gT κ ℓ lev wdI a σc gate)
      (finGen nf t posG fvG fpG wG g gT κ ℓ lev wdI a σc gate) :=
  rep_bind (hpos _ _) fun _ ↦ rep_bind (hfv _ _ _ _) fun _ ↦ rep_bind (hfp _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (hw _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_pure _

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

/-! ## CC and the families -/

/-- The fast builder for the three-level recursive check. -/
def ccGIF (I : Inp) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate) >>= fun rp ↦
  levCallF I B 0 gate >>= fun l0 ↦ levCallF I B 1 gate >>= fun l1 ↦
  lift (claimGlueG rp.val l0.1 l0.2.1) >>= fun s1 ↦ lift (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  let w0 := wBatchGF (claimGs I rp) rp.lam
  let w2 := glueGWF (glueGWF w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2
  let lev := P17.lvl 2
  finGenF P17.finalLen lev.nOpen (posGenF (bOf B 2) lev.ht 7 3 lev.nOpen)
    (fun rc ↦ fvGenF lev.ht lev.fold P17.tail rc)
    fpGenHorner9F w2 lev.gFold 2 P17.tail lev.fold lev 64
    (I.aL 2) s2 gate >>= fun _ ↦ pure ()

theorem rep_ccGI (I : Inp) (B : ℕ) (gate : Cell) : Rep (ccGIF I B gate) (ccGI I B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_finGen _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ ↦ rep_fvGen _ _ _ _ _ _ _)
      (fun _ _ _ ↦ rep_fpGenHorner9 _ _ _)
      (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_wBatchG _ _ _ _ _) _ _ _ _ _ _)
        _ _ _ _ _ _)
      _ _ _ _ _ _ _ _ _) fun _ ↦ rep_pure _

/-- **`ccGo`'s twin.** -/
def ccGoF (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre o) >>= fun pr ↦ ccGIF (inpReal o lay pr.1 pr.2.1 pr.2.2) B gate

theorem rep_ccGo (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) :
    Rep (ccGoF o lay B gate) (ccGo o lay B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_ccGI _ _ _

/-- **`famQ6`'s twin.** -/
def famQ6F (lay : Lay) : FM Unit :=
  node6EF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ lift famR >>= fun _ ↦
    ccGoF o lay ccbC gateC

theorem rep_famQ6 (lay : Lay) : Rep (famQ6F lay) (famQ6 lay) :=
  rep_bind (rep_node6E _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGo _ _ _ _

/-- **The deployed program, built fast.** -/
def progQ6F (lay : Lay) : Program := toProgramB nK 0 (famQ6F lay)

/-- **It is the deployed program**, for every layout. -/
theorem progQ6F_eq (lay : Lay) : progQ6F lay = progQ6 lay :=
  toProgramB_eq (rep_famQ6 lay) nK 0

/-- Alias kept for compatibility. -/
def progQ6Q (lay : Lay) : Program := progQ6F lay

theorem progQ6Q_eq (lay : Lay) : progQ6Q lay = progQ6 lay := progQ6F_eq lay

end Lvm6.BF

end ScopeLvm6NodeBuildF

section ScopeLvm6XBTr0
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): level 0's transition: the 32-u64 -> 64-u32-lane `Subfield32`
-- expansion (`Lvm6XBExp`), then X9's fold chain with six folds (`trIR h 0 6`) and its tables;
-- with the glue of level 1's columns (`tr0MB`).




set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X

/-- **Level 0's transition at shape B**: the expansion into buffer `0`, then `trIR` with `m = 0`, `j = 6`. -/
def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)

theorem sizeIR_tr0IRB_le (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : sizeIR (tr0IRB h base bf ch tb tS) ≤ trSz := by
  simp only [tr0IRB, sizeIR, sizeIR_expIRB h base (bf 0), trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  have : (2 : ℕ) ^ 13 = 8192 := by norm_num
  omega

/-- **Level 0's transition at shape B, with the glue**. -/
def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)

/-- **Level 0's transition at height `22` within `2^39`**. -/
theorem tr0MB_part22 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 22 base bf ch tb tS) (2 ^ 39) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 22 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 22 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `26` within `2^43`** (`A3b` level 0). -/
theorem tr0MB_part26 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 26 base bf ch tb tS) (2 ^ 43) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 26 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 26 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `23` within `2^40`**. -/
theorem tr0MB_part23 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 23 base bf ch tb tS) (2 ^ 40) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 23 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 23 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

/-- **Level 0's transition at height `24` within `2^41`**. -/
theorem tr0MB_part24 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0MB κ' ℓ' colB' str' hA colB str 24 base bf ch tb tS) (2 ^ 41) := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIRB .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIRB .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0MB, tr0IRB, trIR, outs, hg.outs, outs_expIRB, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIRB 24 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 24 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0MB, tr0IRB, trIR, cost]
    norm_num at this c1 e1 cg ⊢
    omega

theorem sizeIR_tr0MB_le (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hℓ' : ℓ' ≤ 6) :
    sizeIR (tr0MB κ' ℓ' colB' str' hA colB str h base bf ch tb tS) ≤ trSz := by
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  simp only [tr0MB, tr0IRB, sizeIR, sizeIR_glueIR, sizeIR_expIRB, trIR, sizeIR_foldsIR, sizeIR_tabsIR, trSz]
  norm_num at hS ⊢
  omega

end Lvm6.XB

end ScopeLvm6XBTr0
