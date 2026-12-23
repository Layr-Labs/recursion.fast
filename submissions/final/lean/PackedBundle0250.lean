import PackedBundle0248
import PackedBundle0245Part1
import PackedBundle0154
import PackedBundle0171Part2
import PackedBundle0240Part1
import PackedBundle0208
import PackedBundle0154Part1
import PackedBundle0237
import PackedBundle0183Part1
import PackedBundle0134Part2
import PackedBundle0138
import PackedBundle0037

section ScopeLvm6NodeAux
-- New for lvm6 (WP NODE3, STARTUP ST-3). The layout's auxiliary blocks and constants by construction: `auxOf6`
-- (the PoW blocks, then `boolBlk6`, `outBlk6` per `BITS` class row, at given word bases) and `cstOf6` (the exporter's
-- `specOf`), so that a layout built as `layOfP p (auxOf6 so base) cstOf6` meets the guard's `powAuxIn`,
-- `bitsAuxIn` and `qltCst` facts by lemma.




/-!
# Auxiliary blocks and constants by construction (WP NODE3, STARTUP ST-3)

* **`bitsSpecsS so`**: the `BITS` classes from `qsig6`'s outputs `so` (the one build's, `famQ6o`); `bitsSpecs6 lay`
  is `bitsSpecsS` at `qsig6`'s outputs at `pS lay ⟨nK, 0⟩` (`bitsSpecs6_eq`), which is `famQ6o`'s `so`.
* **`auxOf6 so base`**, **`cstOf6`**: the exporter's `specOf` blocks (PoW, then the `BITS` rows in `bitsRowsS` order)
  and constants.
* **`powAuxIn_of`**, **`bitsAuxIn_of`**, **`qltCst_of`**: their facts for any layout with `aux = auxOf6 so base` and
  `cst = cstOf6`, in the guard's statement forms.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.Q2
open Lvm6.Q (qsig6)

/-- The `BITS` classes of `qsig6`'s outputs `so`. -/
def bitsSpecsS (so : SigOut × WalkC) : List BSpec :=
  ((SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++
    posSpecs6) ++ projectionSpecs6

theorem bitsSpecs6_eq (lay : Lay) : bitsSpecs6 lay = bitsSpecsS (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1 := rfl

/-- The `BITS` rows `(S, x)` in order. -/
def bitsRowsS (so : SigOut × WalkC) : List (BSpec × ℕ) :=
  (bitsSpecsS so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

/-- **The auxiliary blocks** at word bases `base`: the PoW blocks, then the `BITS` rows (the exporter's `specOf`). -/
def auxOf6 (so : SigOut × WalkC) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAns.length).map fun k ↦ powBlk (powAns.getD k (0, 0)).2 (base k) (powAns.getD k (0, 0)).1) ++
    ((bitsRowsS so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAns.length + 2 * i)) r.2, outBlk6 r.1 (base (powAns.length + 2 * i)) r.2]

/-- **The constants** (`QLT` and the zero word; SU2: the table by `qltData6F`, `cstOf6_eq`). -/
def cstOf6 : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F P6 lay6)]

theorem cstOf6_eq : cstOf6 = [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)] := by
  rw [cstOf6, Lvm6.Q.qltData6F_eq]

theorem qltCst_of {lay : Lay} (h : lay.cst = cstOf6) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)] := h.trans cstOf6_eq

theorem powAuxIn_of {lay : Lay} {so : SigOut × WalkC} {base : ℕ → ℕ} (h : lay.aux = auxOf6 so base) :
    ∀ a ∈ powAns, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  refine ⟨base k, ?_⟩
  rw [h]
  refine List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  rw [List.getD_eq_getElem _ _ hk]

theorem bitsAuxIn_of {lay : Lay} {so : SigOut × WalkC} {base : ℕ → ℕ} (h : lay.aux = auxOf6 so base) :
    ∀ S ∈ bitsSpecsS so, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRowsS so :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
  have hz : ((S, x), i) ∈ (bitsRowsS so).zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp [hix]⟩
  refine ⟨base (powAns.length + 2 * i), ?_, ?_⟩ <;> rw [h] <;>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((S, x), i), hz, ?_⟩) <;> simp

/-- **The guard's three aux/constant facts by construction** (STARTUP ST-3): for a layout whose `aux` is `auxOf6` at
`qsig6`'s outputs at `pS lay ⟨nK, 0⟩` (the one build's, `famQ6o_so`) and whose `cst` is `cstOf6`, the facts
`staticOk6_sound` returns from `powAuxInB`, `qltCstB` and `bitsAuxInB`, in the same statement forms. -/
theorem auxFacts_of_constr {lay : Lay} {base : ℕ → ℕ}
    (ha : lay.aux = auxOf6 (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1 base) (hc : lay.cst = cstOf6) :
    (∀ a ∈ powAns, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux) ∧
      lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)] ∧
      (∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux) :=
  ⟨powAuxIn_of ha, qltCst_of hc, fun S hS ↦ bitsAuxIn_of ha S (bitsSpecs6_eq lay ▸ hS)⟩

end Lvm6.Node.Dep

end ScopeLvm6NodeAux

section ScopeLvm6NodeBitsSound
-- New for lvm6 (WP NODE3 phase 3, RV4 m5). The deployed `BITS` rows' outputs from the guard (`bitsAuxInB`) and the
-- auxiliary rows: season 1's typed-`BITS` soundness (`chunk_sound`, `sigBits_of_outs`, copied from the parked
-- `LvmNodeSoundTBV`, unchanged) at one row (`rowBlk6`), then `SigBits`, `SigBitsC` and `Q_link`'s position bits.


/-!
# The `BITS` outputs of the deployed circuit (WP NODE3, RV4 m5)

The aux rows are not gated: the prover fills them at `b = 0` too. Copied from season 1 (`lean-s1-parked/
LvmNodeSoundTBV`): `lsum_succ`, `sum_range_ofK`, `sum_filter_eq`, `arow_bool`, `arow_D`, `chunk_sound`, and
`sigBits_of_outs`. New:
* **`rowBlk6_sound`**: a row's two blocks (`boolBlk6`, `outBlk6`) whose rows hold give the class row's word and outputs.
* **`bitsOuts6`**: with `bitsAuxInB lay` and every aux row holding (N4-cells' `blkRows_of_tgoodE`), every row of every
  class of `bitsSpecs6 lay`.
* **`sigBits6`**, **`sigBitsC6`**: `Q_sig`'s `SigBits sigI o` and `SigBitsC sigIl pa` on `memOf lay z`.
* **`posOut6`**: `Q_link`'s position-bit cells hold bit `n mod 64` of answer lane `n / 64` (the `QIn6.bits` form
  modulo the stream lanes).
-/

set_option autoImplicit false

namespace Lvm6.Node.BitsS

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QTyped Lvm.QSig Lvm.SigBits

/-! ## A chunk's rows -/

section Rows

variable (lay : Typed.Lay) (z : ℕ → FK) (j : ℕ)

theorem lsum_succ (g : ℕ → FK) (n : ℕ) : lsum g (n + 1) = lsum g n + g n := rfl

/-- A sum over `range n` of embedded words is the embedded `lsum`. -/
theorem sum_range_ofK (g : ℕ → FK) : ∀ n, ((List.range n).map fun i ↦ FE.ofK (g i)).sum = FE.ofK (lsum g n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ofK g n, lsum_succ, Build.ofK_add]
    simp

/-- Terms dropped by a filter that vanish do not change the sum. -/
theorem sum_filter_eq {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (g : α → β)
    (h : ∀ a ∈ l, p a = false → g a = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · simp only [Bool.not_eq_true] at hp
      simp [List.filter_cons, hp, ih', h a List.mem_cons_self hp]

/-- A booleanity row holds: its word is a bit's square-sum. -/
theorem arow_bool {op : AOp} (h : ARowHolds lay z j ⟨[(0, op, 1), (1, op, 1), (2, op, 1)]⟩) :
    aopVal lay z j op * aopVal lay z j op + aopVal lay z j op = 0 := by
  simpa [ARowHolds, aRowMat] using h

/-- A row of `D` entries only holds: its entries sum to `0`. -/
theorem arow_D {ops : List (ℕ × AOp × FE)} (hD : ∀ e ∈ ops, e.1 = 2) (h : ARowHolds lay z j ⟨ops⟩) :
    (ops.map fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = 0 := by
  have h0 : ∀ o, o ≠ 2 → ops.filter (fun e ↦ e.1 == o) = [] := by
    intro o ho
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hD e he, Ne.symm ho]
  have h2 : ops.filter (fun e ↦ e.1 == 2) = ops := by
    rw [List.filter_eq_self]; intro e he; simp [hD e he]
  simpa [ARowHolds, aRowMat, h0 0 (by decide), h0 1 (by decide), h0 3 (by decide), h2] using h

end Rows

/-- **A chunk's rows give its real rows' outputs** (`row_sound`): where every row of the chunk at `x₀` holds at
iteration `j` and its cell operands read the cell functions at `x₀ + j`, row `x₀ + j` has a word `w` (its cell's
value when `rd`) whose output cells hold `o.word w`. -/
theorem chunk_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (bw x₀ l j : ℕ)
    (hrows : ∀ r ∈ S.chunkRows bw x₀ l, ARowHolds lay z j r)
    (hwc : S.rd = true → (cellAddr S.wc x₀ l).at [j] = S.wc (x₀ + j))
    (hoc : ∀ i < S.outs.length, (cellAddr (S.oc i) x₀ l).at [j] = S.oc i (x₀ + j)) :
    ∃ w : FK, (S.rd = true → (memOf lay z).k (S.wc (x₀ + j)) = w) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i (x₀ + j)) = ⟨(S.out i).word w.val⟩ := by
  set β : ℕ → FK := fun y ↦ z (bw + 64 * x₀ + y + 64 * j) with hβ
  have hval : ∀ y, aopVal lay z j (bitOp bw x₀ y) = FE.ofK (β y) := fun y ↦ rfl
  -- booleanity
  have hbool : ∀ y < 64, β y * β y + β y = 0 := by
    intro y hy
    have h := arow_bool lay z j (hrows _ (by
      simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨y, hy, rfl⟩)))
    rw [hval, ← Build.ofK_mul, ← Build.ofK_add] at h
    exact Build.ofK_inj (h.trans Build.ofK_zero.symm)
  -- the word
  set w : FK := if S.rd then (memOf lay z).k (S.wc (x₀ + j)) else lsum (fun y ↦ wt y * β y) 64 with hw
  have hsum : ∀ (g : ℕ → FK), (((List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (g y))).map
      fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = FE.ofK (lsum (fun y ↦ g y * β y) 64) := by
    intro g
    rw [List.map_map, ← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  have hcon : Row.Constraints ⟨w, β⟩ := by
    refine ⟨hbool, ?_⟩
    show w + lsum (fun y ↦ wt y * β y) 64 = 0
    by_cases hrd : S.rd = true
    · have hmem : (⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
          (List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (wt y))⟩ : ARow) ∈ S.chunkRows bw x₀ l := by
        simp [BSpec.chunkRows, hrd]
      have h := arow_D lay z j (by
        intro e he
        simp only [List.mem_cons, List.mem_map, List.mem_range] at he
        rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
      rw [List.map_cons, List.sum_cons, hsum] at h
      have hty : (cellAddr S.wc x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
      simp only [aopVal, hty, hwc hrd, Mem.rd, one_mul] at h
      rw [← Build.ofK_add] at h
      have h' := Build.ofK_inj (h.trans Build.ofK_zero.symm)
      rw [hw, if_pos hrd]; exact h'
    · simp only [Bool.not_eq_true] at hrd
      rw [hw, hrd]; exact CharTwo.add_self_eq_zero _
  obtain ⟨-, hout⟩ := row_sound hcon
  refine ⟨w, fun hrd ↦ by rw [hw, if_pos hrd], fun i hi hv ↦ ?_⟩
  have hmem : (⟨(2, .cell (cellAddr (S.oc i) x₀ l), 1) ::
      ((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y))⟩ :
      ARow) ∈ S.chunkRows bw x₀ l := by
    simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i, hi, rfl⟩
  have h := arow_D lay z j (by
    intro e he
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at he
    rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
  rw [List.map_cons, List.sum_cons, List.map_map] at h
  have hf : (((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map
      ((fun e : ℕ × AOp × FE ↦ e.2.2 * aopVal lay z j e.2.1) ∘ fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y)))).sum =
      FE.ofK (lsum (fun y ↦ (S.out i).coef y * β y) 64) := by
    rw [sum_filter_eq _ _ _ (fun y _ hy ↦ by
      simp only [bne_eq_false_iff_eq] at hy
      simp [Function.comp_apply, hy, Build.ofK_zero])]
    rw [← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  rw [hf] at h
  have hty : (cellAddr (S.oc i) x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
  simp only [aopVal, hty, hoc i hi, Mem.rd, one_mul] at h
  rw [← Build.ofK_add] at h
  have h' := FK.eq_neg_of_add (Build.ofK_inj (h.trans Build.ofK_zero.symm))
  rw [h']
  exact hout _ hv


/-- **Q_sig's `BITS` outputs from the classes' outputs** (roll 7's `sigBitsOk`, its case analysis, on any memory). -/
theorem sigBits_of_outs (v : ℕ → FK) (I : SigIn) (o : SigOut) (bpl : Nat → Nat → Bool × Nat) (Ss : List BSpec)
    (hT : ∀ B ∈ sigSpecs I o bpl, B ∈ Ss) (hln : 1 ≤ I.ln ∧ I.ln ≤ 62)
    (hws : ∀ B ∈ Ss, ∀ y < B.n, ∃ w : FK, (B.rd = true → v (B.wc y) = w) ∧
      ∀ j < B.outs.length, (B.out j).Valid → v (B.oc j y) = ⟨(B.out j).word w.val⟩) :
    SigBits I o v := by
  have o1 : ∀ (B : BSpec), B ∈ Ss → B.rd = true → ∀ (y j : ℕ), y < B.n → j < B.outs.length →
      ∀ {A Bc : ℕ} {b : BOut}, B.wc y = A → B.oc j y = Bc → B.out j = b → b.Valid → Out1 v A b Bc := by
    intro B hB hrd y j hy hj A Bc b hA hBc hb hv
    obtain ⟨w, h1, h2⟩ := hws B hB y hy
    have := h2 j hj (hb ▸ hv)
    unfold Out1
    rw [← hA, ← hBc, this, h1 hrd, hb]
  have tI := hT (sIdx I (bpl 0)) (by simp [sigSpecs])
  have tM := hT (sMd I (bpl 1)) (by simp [sigSpecs])
  have tC := hT (sCs I (bpl 2)) (by simp [sigSpecs])
  have t24 := hT (s24 I o (bpl 3)) (by simp [sigSpecs])
  have t8 := hT (s8 I o (bpl 4)) (by simp [sigSpecs])
  have tN := hT (sN I (bpl 5)) (by simp [sigSpecs])
  have x0 : ∀ {S : BSpec}, S.n = 1 → 0 < S.n := fun h => by (clear * - h; omega)
  refine ⟨?_, fun z hz => ?_, ?_, fun r hr => ?_, ?_, fun i hi s hs l hl => ⟨?_, ?_⟩,
    fun i hi l hl => ⟨?_, ?_⟩, fun t ht u hu l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩, ?_, ?_,
    fun z hz => ?_, ?_, ?_, fun l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩⟩
  -- idx: `shl 8`, bits, `shr 16`
  · exact o1 _ tI rfl 0 0 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tI rfl 0 (1 + z) (x0 rfl) (by simp [sIdx] <;> (clear * - hz; omega)) rfl
      (by simp [sIdx] <;> (clear * -; omega)) (getD_idx hz) (show z < 64 by (clear * - hz; omega))
  · exact o1 _ tI rfl 0 17 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  -- md: 256 bits
  · exact o1 _ tM rfl (r / 64) (r % 64) (by simp [sMd] <;> (clear * - hr; omega)) (by simp [sMd] <;> (clear * -; omega))
      rfl (by simp only [sMd] <;> (clear * -; omega))
      (getD_bit (Nat.mod_lt _ (by norm_num))) (Nat.mod_lt _ (by norm_num))
  -- cs: ten bits of a free word
  · obtain ⟨w, -, h2⟩ := hws _ tC 0 (by simp [sCs])
    refine ⟨w.val, fun k hk => ?_⟩
    have hb : (sCs I (bpl 2)).out k = .bit k := getD_bit hk
    have := h2 k (by simp [sCs, hk]) (by rw [hb]; show k < 64; (clear * - hk; omega))
    rw [hb] at this
    exact this
  -- step inputs: `shl 24`, `shr 40`
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 0 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 1 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> omega) rfl (by simp [BOut.Valid])
  -- chain ends
  · exact o1 _ t8 rfl (4 * i + l) 0 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (4 * i + l) 1 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> omega) rfl (by simp [BOut.Valid])
  -- path node halves
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 0 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 1 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  -- h'
  · exact o1 _ t8 rfl (660 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (660 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- n': `shl 8`, `shr 56`, bits, top, low
  · exact o1 _ tN rfl 0 0 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 1 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 (2 + z) (x0 rfl) (by simp [sN] <;> (clear * - hz; omega)) rfl
      (by simp [sN] <;> (clear * -; omega)) (getD_n hz) (show z < 64 by (clear * - hln hz; omega))
  · exact o1 _ tN rfl 0 (I.ln + 3) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_top (by simp only [BOut.Valid]; (clear * - hln; omega))
  · exact o1 _ tN rfl 0 (I.ln + 4) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_low (by simp only [BOut.Valid]; (clear * - hln; omega))
  -- c_L'
  · exact o1 _ t8 rfl (664 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (664 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- leafStmt lanes
  · exact o1 _ t8 rfl (668 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (668 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])



/-! ## The deployed rows -/

open Lvm6.Node.Dep
open Lvm6.Q (qsig6 opensP17 ansLane6)

theorem cellAddr00 (f : ℕ → ℕ) : (cellAddr f 0 0).at [0] = f 0 := by
  simp [cellAddr, affOn, Addr.at, Loop.dot]

/-- **A row's two blocks whose rows hold** give the class row's word and outputs. -/
theorem rowBlk6_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (w x : ℕ)
    (hb : ∀ r ∈ (boolBlk6 S w x).rows, ARowHolds lay z 0 r) (ho : ∀ r ∈ (outBlk6 S w x).rows, ARowHolds lay z 0 r) :
    ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  have hrows : ∀ r ∈ rowRows6 S w x, ARowHolds lay z 0 r := by
    intro r hr
    rw [← List.take_append_drop 64 (rowRows6 S w x), List.mem_append] at hr
    rcases hr with hr | hr
    · exact hb r hr
    · exact ho r hr
  exact chunk_sound lay z _ w 0 0 0 hrows (fun _ ↦ cellAddr00 _) (fun _ _ ↦ cellAddr00 _)

/-- **Every row of every class** of the deployed `BITS` classes, from the guard and the aux rows. -/
theorem bitsOuts6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hb, ho⟩ := bitsAuxInB_sound h S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hb) (hrow _ ho)

/-- **`Q_sig`'s `SigBits`** on the deployed layout's memory. -/
theorem sigBits6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    SigBits sigI (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)))
    ⟨by decide, by decide⟩ (bitsOuts6 h hrow)

/-- **The leaf walk's `SigBitsC`** on the deployed layout's memory. -/
theorem sigBitsC6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)))
    (bitsOuts6 h hrow)

theorem posSpec6_oc (k l zz q : ℕ) : (posSpec6 k l).oc zz q = posOut k q (64 * l + zz) := by
  simp only [posSpec6]

theorem posSpec6_wc (k l q : ℕ) :
    (posSpec6 k l).wc q = sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l := by
  simp only [posSpec6]

/-- **`Q_link`'s position-bit cells** (and the scratch cells): bit `zz` of answer lane `l` of draw `q` of opening `k`.
With `posOut`'s index arithmetic and the stream lanes this is `QIn6.bits`. -/
theorem posOut6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) {k : ℕ} (hk : k < opensP17.length)
    {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDraws k) {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOut k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpec6 k l ∈ bitsSpecs6 lay := by
    simp only [bitsSpecs6]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOuts6 h hrow _ hS q hq
  have hout : (posSpec6 k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpec6, hzz]) (by rw [hout]; exact hzz)
  rw [hout, posSpec6_oc] at this
  have e := h1 (by simp only [posSpec6])
  rw [posSpec6_wc] at e
  rw [e]
  exact this

end Lvm6.Node.BitsS

end ScopeLvm6NodeBitsSound

section ScopeLvm6NodeMaps
-- New for lvm6 (WP NODE3, STARTUP ST-2, coordinator's decision 1). The deployed word maps are region-affine by
-- construction (`regW6`, MBT): `regW6_affine` on pairwise disjoint regions, the instance shape `MapsReg`, and CC's
-- region claims (`RegAff com`) checked per region (`ccRegsRB`), the `KS` regions word by word (29 small regions).



/-!
# Region-affine word maps (WP NODE3, STARTUP ST-2)

* **`regW6_affine`**: on pairwise disjoint regions (`yDisjB`), `regW6 P lay s` maps word `r.base + i` of a region
  `r` of source `s` to `P.tgt r + i`.
* **`MapsReg Ti`**: `Ti`'s `com`, `S_flat` and `σ′` maps are `regW6 (mbPar6 Ti.lay) Ti.lay` (true by `rfl` for MBT's
  `tiOfL`).
* **`ccRegsRB`/`ccRegsRB_sound`**: `ccRegsB`'s facts, the `com` regions per region (alignment only), the `KS`
  regions as before.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm.Typed
open Lvm6.Ty (TInst6)

/-- **`regW6` is affine on each region** of its source. -/
theorem regW6_affine (tgt : YReg → ℕ) {lay : Lay} (hd : yDisjB lay.yregs = true) {r : YReg} (hr : r ∈ lay.yregs)
    {s : YSrc} (hs : r.src = s) {i : ℕ} (hi : i < 2 ^ r.log) : regW6 tgt lay s (r.base + i) = tgt r + i := by
  have hp : (fun r' : YReg ↦ r'.src == s && decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) r
      = true := by simp [hs, hi]
  obtain ⟨r', hr'⟩ : ∃ r', lay.yregs.find? (fun r' : YReg ↦ r'.src == s &&
      decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) = some r' := by
    cases h : lay.yregs.find? (fun r' : YReg ↦ r'.src == s &&
        decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) with
    | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp [hs, hi])
    | some r' => exact ⟨r', rfl⟩
  have hm' := List.mem_of_find?_eq_some hr'
  have hp' := List.find?_some hr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  have he : r' = r := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hd r' hm') r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · exact e
    · exact (yDisj_not e (y := r.base + i) (by simp [yMem]; omega) (by simp [yMem]; omega)).elim
  unfold regW6
  rw [hr', he]
  simp

/-- **The instance's word maps are `regW6`'s** (`tiOfL`, by `rfl`). -/
def MapsReg (Ti : TInst6) : Prop :=
  Ti.comW = regW6 (regTgt Ti.lay) Ti.lay .com ∧ Ti.sflatW = regW6 (regTgt Ti.lay) Ti.lay .sflat ∧
    Ti.sigmaW = regW6 (regTgt Ti.lay) Ti.lay .sigma

theorem regsOf_fst (lay : Lay) (s : YSrc) :
    (lay.yregs.filter fun r ↦ r.src == s) = (regsOf lay s).map Prod.fst := by
  simp only [regsOf, List.map_map]
  exact (List.map_id' _).symm

/-- **CC's region claims, per region**: the `com` regions aligned (their words map affinely by `MapsReg`), the `KS`
regions word by word (`regAffB`). -/
def ccRegsRB (Ti : TInst6) : Bool :=
  yDisjB Ti.lay.yregs &&
    (regsOf Ti.lay .com).all (fun p ↦ decide (p.1.base % 2 ^ p.1.log = 0) && decide (p.2 % 2 ^ p.1.log = 0)) &&
    regAffB Ti .ks Ti.ksW (regsOf Ti.lay .ks)

theorem ccRegsRB_sound {Ti : TInst6} (hM : MapsReg Ti) (h : ccRegsRB Ti = true) :
    QC.RegAff Ti .com Ti.comW (regsOf Ti.lay .com) ∧ QC.RegAff Ti .ks Ti.ksW (regsOf Ti.lay .ks) := by
  simp only [ccRegsRB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, ha⟩, hk⟩ := h
  refine ⟨⟨regsOf_fst Ti.lay .com, fun p hp ↦ ⟨(ha p hp).1, (ha p hp).2, fun i hi ↦ ?_⟩⟩, regAffB_sound hk⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com), (r, regTgt Ti.lay r) = p := by
    simpa [regsOf] using hp
  rw [List.mem_filter] at hr
  rw [hM.1, regW6_affine _ hd hr.1 (by simpa using hr.2) hi]

/-- **The node layout's facts with F2 and B1, region form** (`nodeLayB`, the `BITS` classes, `ccRegsRB`). -/
def nodeLayB3 (Ti : TInst6) : Bool := nodeLayB Ti && bitsAuxInB Ti.lay && ccRegsRB Ti

end Lvm6.Node.Dep

end ScopeLvm6NodeMaps

section ScopeLvm6XBDesc
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): the shape-B descent program and its structural obligations.
-- Three levels of fold `[6, 4, 4]` (`ht = [26, 26, 25]`, `κ = [16, 12, 8]`, `occ = [32, 32, 32]`),
-- `5 + 3 + 2` group split (`L0: [2×8, 1×16, 1×32, 1×64, 1×100]`, `L1: [2×8, 1×16, 1×32]`, `L2: [2×8, 2×32]`),
-- level-0 map copying lanes `46..49` (`STREAM_A` and `STREAM_B`) to `colB6 + m * 2^16`.




set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-! ## Level 0's numbers at Shape B (`A3b`) -/

/-- Level `i`'s fold rounds at Shape B: `6, 4, 4`. -/
def rndB : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + rndB i` at Shape B. -/
def dB (i : ℕ) : ℕ := 2 ^ XGB.kapD i - 1 + rndB i

theorem dB_eq (i : ℕ) : dB i = XGB.dD i := by
  unfold dB XGB.dD rndB XGB.rndD
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem dB_le : dB 0 + 3 ≤ 2 ^ XGB.ht6 0 := by decide +kernel

/-- A group of level 0 at Shape B: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

/-- **Level 0's groups at Shape B**: 5 groups covering 6 rounds (`[2×8, 1×16, 1×32, 1×64, 1×128]`). -/
def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 128 64]

/-- **The 3 levels at Shape B**: level 0 glues level 1's 32 columns and expands the 32-u64 committed rows
(`64` packed `u32` lanes) with six folds; levels 1–2 are `XGB.LvD F`. -/
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)

/-- Half-slot stride `2^15` (one level-0 lane at `M_32 = 21, c = 6`). -/
def laneStrideB : ℕ := 32768

/-- **`finIRB off src k`**: copy `k` lanes `off .. off + k - 1` of `2^16` words from `src m` to `colB6 + m·2^16`. -/
def finIRB (off : ℕ) (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRB off src k) (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB))

theorem finIRB_part (off : ℕ) (src : ℕ → ℕ) : ∀ k, PartOk (finIRB off src k) (k * (17 + 13 * laneStrideB) + 1)
  | 0 => ⟨by simp [finIRB, WF], by simp [finIRB, NoLoopT], fun _ ↦ by simp [finIRB, outs],
      fun _ ↦ by simp [finIRB, cost, blkSteps]⟩
  | k + 1 => by
    have ih := finIRB_part off src k
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIRB, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIRB, cost, cost_mcpIR _ _ _ _ t (show laneStrideB < 2 ^ 64 by simp only [laneStrideB]; norm_num)]
      nlinarith

theorem sizeIR_finIRB (off : ℕ) (src : ℕ → ℕ) : ∀ k, sizeIR (finIRB off src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIRB, sizeIR, sizeIR_finIRB off src k]
    rw [show sizeIR (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB)) = 30 from rfl]
    ring

theorem finIRB_sem (I : Array Word) (off N : ℕ) (src : ℕ → ℕ)
    (hsrc : ∀ m, off ≤ m → m < off + N → regs ≤ src m ∧ src m + laneStrideB < 2 ^ 64 ∧
      (src m + laneStrideB ≤ colB6 + off * laneStrideB ∨ colB6 + (off + N) * laneStrideB ≤ src m)) :
    ∀ k ≤ N, ∀ s : St, Inv s.M → colB6 + (off + N) * laneStrideB ≤ s.M.size →
      colB6 + (off + N) * laneStrideB < 2 ^ 64 →
      (∀ m, off ≤ m → m < off + k → ∀ r < laneStrideB,
        rd (semXIR I (finIRB off src k) s).M (colB6 + m * laneStrideB + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 + off * laneStrideB ∨ colB6 + (off + k) * laneStrideB ≤ x) →
        rd (semXIR I (finIRB off src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIRB off src k) s).M ∧ (semXIR I (finIRB off src k) s).o = s.o
  | 0, _, s, hM, _, _ => by
    have e : semXIR I (finIRB off src 0) s = s := by simp [finIRB, semXIR, runPrims]
    rw [e]
    exact ⟨fun _ h1 h2 ↦ absurd h2 (by omega), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz, h64 => by
    obtain ⟨a1, a2, a3, a4⟩ := finIRB_sem I off N src hsrc k (by omega) s hM hsz h64
    obtain ⟨r1, r2, r3⟩ := hsrc (off + k) (by omega) (by omega)
    have z1 := size_sem I (finIRB off src k) s
    have eS : laneStrideB = 32768 := rfl
    have eC : colB6 = 67108864 := rfl
    have hreg : regs = 256 := rfl
    have hk1 : (off + k) * laneStrideB + laneStrideB ≤ (off + N) * laneStrideB := by
      have := Nat.mul_le_mul_right laneStrideB (show off + (k + 1) ≤ off + N by omega)
      rw [show off + (k + 1) = (off + k) + 1 by omega, Nat.add_mul, Nat.one_mul] at this
      exact this
    simp only [finIRB, semXIR_seq]
    generalize semXIR I (finIRB off src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := laneStrideB) (src := src (off + k)) (str := 1)
      (dst := colB6 + (off + k) * laneStrideB) (by rw [eS]; norm_num) (by omega) (by norm_num) (by omega)
      (by omega) (by omega) (fun i _ ↦ by
        rcases r3 with h | h
        · left; have : off * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ (by omega); omega
        · right; omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm1 hm2 r hr ↦ ?_, fun x hx hxo ↦ ?_, c3, c4.trans a4⟩
    · rcases (show m < off + k ∨ m = off + k by omega) with hm | rfl
      · have hmk : (m + 1) * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by omega) (Or.inl (by omega)), a1 m hm1 hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by
          rcases r3 with h | h
          · left; omega
          · right
            have : (off + k) * laneStrideB ≤ (off + N) * laneStrideB := Nat.mul_le_mul_right _ (by omega)
            omega)]
    · have hkm : (off + (k + 1)) * laneStrideB = (off + k) * laneStrideB + laneStrideB := by
        rw [show off + (k + 1) = (off + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have ho1 : off * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ (by omega)
      rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by rw [hkm] at h; omega))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by rw [hkm] at h; omega)))]

/-- **The level-0 map at Shape B (`T0-3L-S6D4-Mid`)**: copies ONLY the 4 `STREAM` lanes `58..61` of `2^15` words from level 0's
real column `2 * m` into `colB6 + m * 2^15` (100% disjoint from `tB6 = 70,057,984`). -/
def finXB : XIR := finIRB 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4

/-- **The shape-B descent**: levels 2 down to 0, then the level-0 map. -/
def descB (F : FrontA) : XIR := XGB.descX6 (LvB F) finXB

/-! ## Parts -/

theorem finXB_part : PartOk finXB XGB.finCap := by
  obtain ⟨a, b, c, d⟩ := finIRB_part 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [laneStrideB, XGB.finCap]; norm_num)⟩

/-! ## Obligations and Level 0's layout at Shape B (`T0-3L-S6D4-Mid`) -/

/-- **The shape-B descent's structural obligations** (within `245 T`, leaving `> 36 T` for `frontAllBC`). -/
structure DescOkGB (descB : XIR) : Prop where
  wf : WF descB
  noLoopT : NoLoopT descB
  outs : ∀ t, outs descB t = 0
  cost : ∀ t, cost descB t ≤ 245000000000000

/-- **Level 0's layout facts**: the 32-u64 rows fit below `bfD 0 0`, the tables lie below
the builder's, the 128 columns and the level-0 map's slots `58..61` lie below `2^36`, and the map's
slots clear the rows. -/
theorem layoutB0 :
    XGB.wB6 0 + 32 * 2 ^ 25 ≤ XGB.bfD 0 0 ∧
    XGB.tbD 0 + 2 * rndB 0 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 128 ≤ 2 ^ 36 ∧
    colB6 + 62 * laneStrideB ≤ XGB.wB6 0 ∧
    2 ^ (4 + XGB.kapD 1) + rndB 0 ≤ XGB.strD 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Lvm6.XB

end ScopeLvm6XBDesc

section ScopeLvm6LeafQ
-- Deployed Pure-Leaf_16 circuit (`famLeaf16`, `progLeaf16`):
-- `treeG6 18` + canonical row-major `linkProgramCanon` (`.tag228` `projectField`, `lv = [2, 2]` inline MUX)
-- + single-walk `qsigLeaf` (`sigI` `K_1` only, `magicLeafK`, `b = 0`, `n = 2^17`)
-- + 1-ring-switch 2-level WHIR `ccGoLeaf` (`M = 21`, `ht = [21, 19]`, `fold = [6, 6]`, `tail = 9`, `finalLen = 518`).




set_option autoImplicit false

namespace Lvm6.Leaf.Dep

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.Node Lvm6.Node.Dep
open Multiproof.Plan

/-! ## Canonical row-major opening links (`.tag228` projected Merkle, zero SmallCaps reordering) -/

/-- Byte-to-word stride of one position in canonical row-major order: 1 leaf + `o.path` nodes. -/
def canonPosStride (o : Open6Q) : ℕ := (5 + o.row / 8) + 13 * o.path

/-- First lane of `(row, slot)` in canonical row-major order (`slot = 0` leaf, `1..o.path` nodes). -/
def canonEntryStart (base : ℕ) (o : Open6Q) (row slot : ℕ) : ℕ :=
  let rowBase := base + row * canonPosStride o
  if slot = 0 then rowBase else rowBase + (5 + o.row / 8) + 13 * (slot - 1)

/-- Answer lane of `(row, slot)` in canonical row-major order. -/
def canonEntryAnswer (base : ℕ) (o : Open6Q) (row slot : ℕ) : ℕ :=
  canonEntryStart base o row slot + if slot = 0 then 1 + o.row / 8 else 9

/-- Lane 3 input cell for the `BITS` projection of canonical predecessor `(row, layer)`. -/
def canonProjectionInput (P : List PE6) (lay : Layout6) (o : Open6Q) (x : ℕ) : ℕ :=
  canonEntryAnswer (lay.sb + eLane6 P o.i0) o (x % o.t) (x / o.t) + 3

/-- `BITS` specification for canonical row-major Merkle predecessor projections (`trimShift` bits). -/
def canonProjectionSpec (P : List PE6) (lay : Layout6) (o : Open6Q) : BSpec :=
  ⟨Nat.log2 (o.t * o.path) + 1, o.t * o.path,
    [.fld Multiproof.TruncatedMerkle.trimShift (64 - Multiproof.TruncatedMerkle.trimShift)
      Multiproof.TruncatedMerkle.trimShift], true,
    canonProjectionInput P lay o, fun _ x => projectionBase lay o + x,
    fun _ => (false, 0), 0, by intros; omega⟩

/-- Predecessor lane-3 cells carry the `.tag228` projected words of canonical predecessor answers. -/
def ProjectedLinksCanon (P : List PE6) (lay : Layout6) (os : List Open6Q) (M : Mem) : Prop :=
  ∀ o ∈ os, ∀ row < o.t, ∀ level < o.path,
    M.k (projectionCell lay o row level) =
      projectedWord (M.k (canonEntryAnswer (lay.sb + eLane6 P o.i0) o row level + 3))

theorem canonProjectionInput_index (P : List PE6) (lay : Layout6) (o : Open6Q) {row level : ℕ} (hr : row < o.t) :
    canonProjectionInput P lay o (level * o.t + row) =
      canonEntryAnswer (lay.sb + eLane6 P o.i0) o row level + 3 := by
  have h : 0 < o.t := by omega
  simp [canonProjectionInput, Nat.mul_comm level o.t, Nat.mul_add_div h,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

theorem projectedLinksCanon_of_bits {P : List PE6} {lay : Layout6} {os : List Open6Q} {M : Mem}
    (h : ∀ o ∈ os, ∀ x < o.t * o.path,
      M.k ((canonProjectionSpec P lay o).oc 0 x) =
        projectedWord (M.k ((canonProjectionSpec P lay o).wc x))) :
    ProjectedLinksCanon P lay os M := by
  intro o ho row hr level hl
  have bound : level * o.t + row < o.t * o.path := by
    have e := Nat.mul_le_mul_right o.t (show level + 1 ≤ o.path by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.path] at e
    omega
  have w := h o ho (level * o.t + row) bound
  change M.k (projectionBase lay o + (level * o.t + row)) =
    projectedWord (M.k (canonProjectionInput P lay o (level * o.t + row))) at w
  simpa [projectionCell, Nat.add_assoc, canonProjectionInput_index P lay o hr] using w

/-- Canonical row-major opening loops reusing `Multiproof.Plan`'s `capLoopStrided` and `nodeLoopStrided`. -/
def openingLoopsCanon (plan : List PE6) (lay : Layout6) (gate bits : ℕ) (o : Open6Q) : BM Unit := do
  let base := lay.sb + eLane6 plan o.i0
  let pStride := canonPosStride o
  let firstNode := base + (5 + o.row / 8)
  let cap := lay.sb + eLane6 plan o.ce + 1 + o.co / 8
  let _ ← seqAll ((Lvm.QLink.pchunks o.t).map fun chunk => do
    let on := gate + 2 ^ lay.K - Lvm.QLink.realCount o.t chunk.1 chunk.2
    let b := bits + o.h * chunk.1
    let leaf := base + pStride * chunk.1
    let first := firstNode + pStride * chunk.1
    capLoopStrided [chunk.2] leaf o.row
      (first + 13 * (o.path - 1) + 9) cap lay.sb lay.m [pStride] [pStride]
      (b + o.path) [o.h] (o.h - o.path) on [1]
    nodeLoopStrided [chunk.2] first (first + 1) (first + 5)
      (leaf + 1 + o.row / 8) (projectionCell lay o chunk.1 0)
      [pStride] [pStride] [1] b [o.h] on [1]
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path - 1)).map fun layers => do
      let previous := first + 13 * layers.1
      let curr := previous + 13
      nodeLoopStrided [layers.2, chunk.2] curr (curr + 1) (curr + 5)
        (previous + 9) (projectionCell lay o chunk.1 (layers.1 + 1))
        [13, pStride] [13, pStride] [o.t, 1] (b + layers.1 + 1) [1, o.h] on [0, 1])
    pure ())
  pure ()

/-- Canonical row-major `Q_link` with `.tag228` Merkle projection (`lv = [2, 2]` zero-readd inline cap MUX). -/
def linkProgramCanon (P : List PE6) (os : List Open6Q) (lay : Layout6) : BM Unit := do
  let zo ← Lvm.QLink.stepArr lay.K (kc lay.fg)
  Lvm.Loop.Build.qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoopsCanon P lay zo (bitBase6 os lay k) (os.getD k default))
  Lvm6.Q.seedChk P lay

/-! ## Single-walk `Q_sig` for Pure-Leaf_16 (`sigI` `K_1` only; `magicLeafK`, `b = 0`, `n = 2^17`) -/

/-- Pure-Leaf_16 magic word (`53 6C 76 6D 36 00 00 04`, little-endian). -/
def magicLeafK : FK := w64 0x040000366D766C53

/-- Header copy for Pure-Leaf_16: copies `b, vk, c', n, h`, and asserts `magic = magicLeafK`, `b = 0`, `n = 2^17`. -/
def hdrCopyLeaf (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((Lvm6.Q.hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + Lvm6.Q.hdrW 0)) magicLeafK (kc fg)
  assertEqK (kc (sb + Lvm6.Q.hdrW 1)) 0 (kc fg)
  assertEqK (kc (hd + 13)) Lvm6.Q.nStarK (kc fg)

/-- Single-walk signature circuit (`K_1` only; no `K_2` / `sigLeafCopy6`). -/
def qsigLeaf (I : SigIn) (sb : ℕ) : BM SigOut := do
  hdrCopyLeaf I.hd sb I.flag
  qsigNoSl I

theorem hdrCopyLeaf_spec {c : Ctx} {M : Mem} {hd sb fg : ℕ} {p : Ptr}
    (h : Ok c M (hdrCopyLeaf hd sb fg) p) (hg : M.k fg = 1) :
    (∀ pr ∈ Lvm6.Q.hdrPairs6 hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicLeafK ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧ M.k (hd + 13) = Lvm6.Q.nStarK := by
  unfold hdrCopyLeaf at h
  obtain ⟨q1, h1, h2⟩ := ok_bind h
  obtain ⟨q2, h2, h3⟩ := ok_bind h2
  obtain ⟨q3, h3, h4⟩ := ok_bind h3
  refine ⟨fun pr hpr => ?_, Lvm6.Q.assertEqK_spec' h2 hg,
    Lvm6.Q.assertEqK_spec' h3 hg, Lvm6.Q.assertEqK_spec' h4 hg⟩
  obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  exact assertEqKK_spec hq.1 hq.2 hg

theorem qsigLeaf_out (I : SigIn) (sb : ℕ) (p : Ptr) :
    (qsigLeaf I sb p).1 = (qsigNoSl I (p.adv (hdrCopyLeaf I.hd sb I.flag p).2)).1 := by
  simp only [qsigLeaf, out_bind_eq]

theorem qsigLeaf_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {sb : ℕ}
    (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsigLeaf I sb) p) (hg : M.k I.flag = 1)
    (hks : SigKSin I M.k) (hbits : SigBits I (qsigLeaf I sb p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOkS I M.k ∧
      (∀ pr ∈ Lvm6.Q.hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicLeafK ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧ M.k (I.hd + 13) = Lvm6.Q.nStarK := by
  unfold qsigLeaf at h
  obtain ⟨hc, hS, -⟩ := Lvm.QSig.ok_bind' h
  rw [qsigLeaf_out] at hbits
  obtain ⟨hsig, hchild⟩ := qsigNoSl_sound hln hS hg hks hbits hinj
  exact ⟨hsig, hchild, hdrCopyLeaf_spec hc hg⟩

/-! ## Terminal Horner evaluator for `tail = 9, fold = 6` (`finalLen = 518`) -/

def fpPre10 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 10 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre10 {c : Ctx} {M : Mem} (gate : Cell) :
    Hs c M (fpPre10 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧ ConstsOK M e.1 10 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner10 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 9 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 10)
  let lo ← novelFoldG z factors sc 9 0
  let novs ← mapB (novG z one factors) (List.range 6)
  let hi ← g2Dot z ((List.range 6).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z))
  g2Mul (factors.getD 9 z) hi lo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem hs_fpAtHorner10 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (hk : ConstsOK M z 10 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner10 z one k sc pc) fun o ↦ ev2 M o = fpV 9 6 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]; rfl
  unfold fpAtHorner10
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 10, ev2 M (factors.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 9 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 6, ev2 M (novs.getD j z) = algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    intro j hj; rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 6).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 6).map fun j ↦
        (sc.map (ev2 M)).getD (512 + j) 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]; rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 9 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]; ac_rfl

def fpGenHorner10 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre10 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner10 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-! ## Single-ring-switch generator for Pure-Leaf_16 (`D 16` + `λ₀`) -/

/-- Ring phase cells for 1 ring switch: `ft` (0..7), `gt` (8..15), `lam` (16), batched value `val`. -/
structure RingLeafC where
  ft : List C2
  gt : List C2
  lam : C2
  val : C2

def ringLeafCells (a : ℕ) (val : C2) : RingLeafC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j), ansAt a 16, val⟩

/-- Place the single tree ring claim right after claim 0 (`z₀`). -/
def placeLeafC {α : Type} (rt : α) (st : List α) : List α :=
  st.take 1 ++ rt :: st.drop 1

/-- 1-ring-switch phase generator (`ringPartLeaf = [.B, .G 12, .D 16]`). -/
def ringPhaseLeafGen (_g : ℕ) (svT vs : List C2) (a : ℕ) (_gate : Cell) : BM RingLeafC :=
  let c := ringLeafCells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    Lvm6.QC.hornerG z c.lam (placeLeafC tT vs) >>= fun v ↦ pure (ringLeafCells (a + 9) v)

/-! ## Stream lane geometry of `sched6 P17L` -/

/-- Item lane step using `P17L`'s level parameters (specifically `pos` draws `[7, 4]`, `cap` `16`). -/
def layStepL (L : List V.Lev) (it : V.Item) (a : ℕ) : ℕ :=
  match it with
  | .E k => a + 2 * k
  | .K k => a + k
  | .cap i => a + 4 * 2 ^ (L.getD i default).lv
  | .G _ => a + 10
  | .D k => a + 9 * k
  | .B => a + 9
  | .pos i _ => a + 10 + 9 * ((L.getD i default).draws - 1)
  | .open _ => a

/-- Lane walk along `sched6 P17L`, resynchronising after each opening. -/
def walkAL (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ | .K _ | .cap _ => walkAL L its lens (layStepL L it a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkAL L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkAL L its (lens.drop n) (layStepL L it a) (off + Lvm.QLink.slenS (lens.take n)))

def lanesL : Array ℕ :=
  (walkAL P17L.levs (sched6L P17L) ((lens6 PL).drop 2)
    (bOff6 PL 2 / 8 + 5) (bOff6 PL 2)).toArray

def geoL : Geo := ⟨lanesL, (sched6L P17L).toArray⟩

def iTL : ℕ := P17L.commitPart.length
def iRL : ℕ := iTL + P17L.treePart.length
def iOL : ℕ := iRL + (ringPartL P17L).length
def iLevL (j : ℕ) : ℕ := iOL + ((List.range j).map fun i ↦ (P17L.levelPart i).length).sum

def aTreeL : ℕ := laneAt geoL iTL

/-- Level parameters of `P17L`: L0 (`ht = 21, fold = 6, ko = 14, kq = 6, t = 38, c = 6`),
L1 final (`ht = 19, fold = 6, κ = 9, kq = 3, t = 24, c = 6`). -/
def lpL : ℕ → LP
  | 0 => ⟨14, 6, 21, 6, 38, 6⟩
  | _ => ⟨8, 6, 19, 3, 24, 6⟩

def wdOfL : ℕ → ℕ
  | 0 => 64
  | _ => 128

/-- Position-bit blocks inside `ccbC`'s `2^13`: 896 cells at `B + 0`, 512 cells at `B + 1024`. -/
def bOfL (B j : ℕ) : ℕ := B + [0, 1024].getD j 0

theorem bOfL_blocks : ∀ j < 2, bOfL 0 j + 128 * ((lpL j).kq + 1) ≤ (if j + 1 < 2 then bOfL 0 (j + 1) else 2 ^ 13) := by
  decide

/-! ## Pure-Leaf_16 CC inputs & generator (`21` stack variables, 14 claims, 2 WHIR levels) -/

structure InpL where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  treeX : List C2
  tRho : List C2
  vs : List C2

def drawsAtL (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17L.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

def drawsInL (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAtL G (lo + d)

def mkInpL (G : Geo) : InpL :=
  let y0 := scalarsAt G 4
  { aRing := laneAt G iRL
    aLev := (List.range 2).map fun j ↦ laneAt G (iLevL j)
    z0 := drawsInL G 2 4
    y0 := y0
    svT := scalarsAt G (iRL - 1)
    treeX := ((drawsInL G iTL iRL).reverse.take 22 |>.reverse).take 21
    tRho := ((drawsInL G iTL iRL).reverse.take 22 |>.reverse).take 17
    vs := y0 ++ (scalarsAt G (iTL + 5)).take 12 }

def inpDL : InpL := mkInpL geoL

/-- Tree claims on `M = 21` variables (trailing 0 dropped): 8 wire claims `ρ ‖ 0 ‖ bits(m, 3)` (`21` vars)
and 4 root claims `bits(0, 18) ‖ bits(4 + m, 3)` (`21` vars). -/
def treeClaimGsL (I : InpL) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 4) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 21

/-- Level-0 claim weight gadgets of `P17L` (`14` claims total): `z₀`, tree ring (`21` vars), 12 tree claims. -/
def claimGsL (I : InpL) (rp : RingLeafC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 21 I.treeX rp.ft rp.gt] ++ treeClaimGsL I

/-- Canonical row-major opening row (`oldOpenRow`): stride `openStride lev` instead of SmallCaps layer-major. -/
def canonOpenRow (lev : Level) (wd b k : ℕ) : List (Option ℕ) :=
  List.replicate (wd - lev.leafB / 8) none ++
    (List.range (lev.leafB / 8)).map fun j ↦ some (b + k * openStride lev + j)

def canonOpenRows (lev : Level) (wd b t : ℕ) : List (List (Option ℕ)) :=
  (List.range t).map (canonOpenRow lev wd b)

/-- `levelGenW` reading canonical row-major `canonOpenRows`. -/
def levelGenWCanon {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    BM (List RndC × TailOutC × List (List C2)) :=
  roundsGen g ℓ a gate >>= fun rc ↦
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) j) gate >>= fun ps ↦
  valsGW rc ((List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)) ps
    (canonOpenRows lev wdI (tailOpenAt nh ko kq lvN (a + 27 * ℓ) - 4) t) gate >>= fun r ↦
  pure (rc, ⟨(List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9) j),
    ld2 (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko), ps,
    ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) (kq + 1), r.1⟩, r.2)

/-- `finGen` reading canonical row-major `canonOpenRows`. -/
def finGenCanon {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2)) (wG : List RndC → List C2 → Cell → BM C2)
    (_g _gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : BM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (canonOpenRows lev wdI (ao - 4) t) gate >>= fun fs ↦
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

/-- 64-lane level-0 / `E2`-lane level-`≥1` lane reader (`63 - s` on level 0, `Whir.domE` domain). -/
noncomputable def laneVal64 (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (63 - s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Word of commitment `i` with `63 - s` level-0 lane order (`Whir.domE` domain). -/
noncomputable def wordE64 (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    Whir.Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal64 z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (LeanVM.Protocol.Whir.bitsToNat u)
    | none => 0

theorem wordE64_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word) (hl : cs.length = i + 1) :
    wordE64 z i m h (cs ++ [c]) = wordE64 z i m h cs := by
  funext u p
  simp only [wordE64, List.getElem?_append_left (by omega : i < cs.length)]

/-- Mid-level opened row values using `laneVal64` (`63 - s`) and `Whir.domE` (`K.ofBits`). -/
noncomputable def valsE64 (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Whir.foldRowE (Whir.domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal64 z (Whir.rowAt rows k) (LeanVM.Protocol.Whir.bitsToNat v)) Whir.lane0 -
    (Whir.highF κ ℓ hi).eval (Whir.domE h hh (ps k))

theorem hread_valsE64 (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE64 z h ℓ κ hh rs hi ps rows = fun k ↦
      Whir.foldsQ (Whir.domE h hh) ℓ rs
        (wordE64 z i (0 + ℓ) h (commits h₀)) Whir.lane0 (ps k) -
        (Whir.highF κ ℓ hi).eval (Whir.domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Whir.rowAt_of_answer hans k
  rw [valsE64, Whir.foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE64, hc]

/-- 64-lane level-0 / `E2`-lane level-`≥1` cell reader matching `laneVal64` (`63 - s`). -/
def laneC64 (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (63 - s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩

def lanesC64 (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC64 zz zk r)

theorem ev2_laneC64 {M : Mem} {zk : Cell} (hzk : kv M zk = 0) (zz : Bool) (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneC64 zz zk r s) = laneVal64 zz (r.map (lw M)) s := by
  cases zz
  · simp only [laneC64, laneVal64, Bool.false_eq_true, ite_false, ev2_mk, kv_entC hzk, getD_rowsOf]
  · simp only [laneC64, laneVal64, ite_true, ev2_mk, kv_entC hzk, getD_rowsOf, hzk, algebraMap_E2]

noncomputable def valOf64 (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K) (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (laneVal64 zz row) 0 +
    algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s a)).sum

theorem valsE64_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    valsE64 zz h ℓ κ hh rs hi ps rows k =
      valOf64 rs zz ℓ κ hi (K.ofBits (ps k)) (rows.getD k []) := by
  rw [valsE64, valOf64, CharTwo.sub_eq_add,
    show Whir.domE h hh (ps k) = algebraMap K E2 (K.ofBits (ps k)) from rfl,
    foldRowE_nat _ ℓ rs (laneVal64 zz _), bitsToNat_lane0, eval_highF]
  rfl

def valAtW64 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC64 zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

theorem hs_valAtW64 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAtW64 z one k zz ℓ κ rc hi pc r) fun o ↦
      (ev2 M o.1, o.2.map (ev2 M)) = (valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)),
        (List.range (max (κ + 1) ℓ)).map fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (laneVal64 zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_bind (hs2_add fv hv) fun o ho ↦ hs_pure ?_
  · rw [lanesC64, getD_range_map _ _ hs, ev2_laneC64 hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    refine Prod.ext ?_ hnws
    show ev2 M o = _
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

def valsGenW64 (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAtW64 e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

theorem valsGenW64_ok (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (valsE64 zz h ℓ κ hh rs) (max (κ + 1) ℓ)
      (valsGenW64 zz h ℓ κ rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_bind (hs_mapB2 _ (fun k ↦ (valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
      ((rows.getD k []).map (lw M)), (List.range (max (κ + 1) ℓ)).map fun i ↦
        algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o ↦ (ev2 M o.1, o.2.map (ev2 M)))
    (fun k ↦ hs_valAtW64 hz hone e.2.2 zz ℓ κ hk hrep hi _ _) _) fun prs hprs ↦ hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k ↦
        valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate)) ((rows.getD k []).map (lw M)) := by
      have := congrArg (List.map Prod.fst) hprs
      rw [List.map_map, List.map_map] at this
      rw [List.map_map]
      exact this
    have hlen : ps.length = t := by simpa [QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem
    · simp [hlen]
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e := congrArg (fun l ↦ l[k]?) hp
      simp only [QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some] at e
      simp only [hk', ↓reduceDIte] at e
      exact Option.some.inj e
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [valsE64_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 1
    show _ = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this
    rw [List.map_map, ← map_range_getD _ ps gate]
    exact this

def levCallL (I : InpL) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lpL j
  levelGenWCanon q.ℓ q.ko q.t (posGen (bOfL B j) q.h q.c q.kq q.t) (valsGenW64 (j == 0) q.h q.ℓ (q.ko + 1))
    (P17L.lvl j).gFold q.ℓ (P17L.lvl j) (wdOfL j) (P17L.lvl (j + 1)).lv (I.aLev.getD j 0) gate

/-- 2-level WHIR check for `P17L`: 1 ring switch, level 0 (`ht = 21`), final level 1 (`ht = 19, tail = 9`). -/
def ccGIL (I : InpL) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseLeafGen P17L.gRing I.svT I.vs I.aRing gate
  let (r0, c0, p0) ← levCallL I B 0 gate
  let s1 ← claimGlueG rp.val r0 c0
  let w0 := wBatchG (claimGsL I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let lev := P17L.lvl 1
  let _ ← finGenCanon P17L.finalLen lev.nOpen (posGen (bOfL B 1) lev.ht 6 3 lev.nOpen)
    (fvGen lev.ht lev.fold P17L.tail) fpGenHorner10 w1
    lev.gFold 2 P17L.tail lev.fold lev 128 (I.aLev.getD 1 0) s1 gate
  pure ()

/-- Compute `z`, `one`, and tree claim values `D⁰_m + eq(ρ, 0)·δ_m` from `treeG6`'s output. -/
def ccPreL (t : TreeOutC) : BM (C2 × C2 × List C2) :=
  g2Zero t.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one t.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨t.δ.getD m z.re, z.re⟩ (t.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

def inpRealL (t : TreeOutC) (z : C2) (tv : List C2) : InpL :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpDL with
    svT := t.s
    treeX := t.pt.take 21
    tRho := t.ρ
    vs := inpDL.y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) }

def ccGoLeaf (t : TreeOutC) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPreL t >>= fun pr ↦ ccGIL (inpRealL t pr.1 pr.2.2) B gate

/-! ## Deployed `Q_leaf` cells, `KS` parameters, `BITS`/`aux`/`cst`, and `famLeaf16` -/

/-- `Q_link` layout for `P17L`: `m = 16` (`2^16` stream window), `K = 6`, `aQ = 10` (`qlt = 786 ≤ 1024`). -/
def lay6L : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 10, pbC + 7⟩

/-- `Q_leaf` `KS` targets in `P17`-shaped view coordinates (`B_leaf = 2066`, `md` at row `2065`, `ys` at `2560 < 3072`). -/
def ksTL : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12, 2 ^ 21 + 200 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 2560, 3072, 2065⟩

/-- `Q_leaf` `KS` alias cells: `xs` `17 × 449` (`2^9` a lane), `ys` `4 × 449` (`2^9` a lane), `ysl` `0`, `md` `4`. -/
def ksCDL : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 9, mdC, 17, 449, 9, 4, 449, 9, 0, 9⟩

def ksPL : Lvm6.KSP.KSParams := ksTL.params ksCDL

theorem ksPL_ok : ksPL.Ok := by decide

def ksWOfL (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksPL lay
def ksTgtL (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksPL lay r

/-- Region targets for `Q_leaf`: `σ` at `35 * 2^10` inside `STREAM_B`, `com` at `3 * 2^20 + r.base`, `ks` via `ksTgtL`. -/
def regTgtL (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 35 * 2 ^ 10
  | .ks => ksTgtL lay r
  | _ => 0

/-- **The deployed Pure-Leaf_16 circuit**: `treeG6 18`, canonical `linkProgramCanon`, single-walk `qsigLeaf`, `ccGoLeaf`. -/
def famLeaf16 : BM Unit :=
  treeG6 18 aTreeL gateC >>= fun t ↦
    linkProgramCanon PL opensP17L lay6L >>= fun _ ↦
      (qsigLeaf sigI sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
        ccGoLeaf t ccbC gateC

/-- **The deployed Pure-Leaf_16 program** (`Q_leaf`). -/
def progLeaf16 : Program := Lvm.VF.toProgramF nK 0 famLeaf16

/-! ## PoW, `BITS` classes, `aux`, and constants of `Q_leaf` -/

def powAnsL : List (ℕ × ℕ) := powAnsOf PL

def nDrawsL (k : ℕ) : ℕ := ((opensP17L.getD k default).t + (opensP17L.getD k default).per - 1) /
  (opensP17L.getD k default).per

def usedBitsL (k : ℕ) : ℕ := (opensP17L.getD k default).per * (opensP17L.getD k default).h

def posOutL (k q n : ℕ) : ℕ :=
  let o := opensP17L.getD k default
  if n < usedBitsL k ∧ q * o.per + n / o.h < o.t then
    bitBase6 opensP17L lay6L k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBitsL k then
    lay6L.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6L.bb + 5120 + 256 * k + q * (128 - usedBitsL k) + (n - usedBitsL k)

def posSpecL (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDrawsL k) + 1, nDrawsL k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 PL ((opensP17L.getD k default).pd0 + q) + l,
    fun z q ↦ posOutL k q (64 * l + z), noPl, 0, by intros; omega⟩

def posSpecsL : List BSpec := (List.range opensP17L.length).flatMap fun k ↦ [posSpecL k 0, posSpecL k 1]

def projectionSpecsL : List BSpec := opensP17L.map (canonProjectionSpec PL lay6L)

/-- Pointer at which `qsigLeaf` starts inside `famLeaf16`. -/
def pSL : Ptr :=
  let p0 : Ptr := ⟨nK, 0⟩
  let p1 := p0.adv (treeG6 18 aTreeL gateC p0).2
  p1.adv (linkProgramCanon PL opensP17L lay6L p1).2

/-- Outputs of `qsigLeaf` inside `famLeaf16`. -/
def soRL : SigOut := (qsigLeaf sigI sbC pSL).1

/-- All `BITS` classes of `Q_leaf`: `sigI` (`6` classes), `posSpecsL` (`4` classes), `projectionSpecsL` (`2` classes). -/
def bitsSpecsSL (so : SigOut) : List BSpec :=
  (SigBits.sigSpecs sigI so (fun _ ↦ noPl) ++ posSpecsL) ++ projectionSpecsL

def bitsRowsSL (so : SigOut) : List (BSpec × ℕ) :=
  (bitsSpecsSL so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

def auxOfLeaf (so : SigOut) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAnsL.length).map fun k ↦ powBlk (powAnsL.getD k (0, 0)).2 (base k) (powAnsL.getD k (0, 0)).1) ++
    ((bitsRowsSL so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAnsL.length + 2 * i)) r.2, outBlk6 r.1 (base (powAnsL.length + 2 * i)) r.2]

def cstOfLeaf : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F PL lay6L)]

theorem cstOfLeaf_eq : cstOfLeaf = [(zC, [0]), (qtC, Lvm6.Q.qltData6 PL lay6L)] := by
  rw [cstOfLeaf, Lvm6.Q.qltData6F_eq]

end Lvm6.Leaf.Dep

end ScopeLvm6LeafQ

section ScopeLvm6NodeLayF
-- New for lvm6 (SU2, start-up): `nodeLayB3`'s fast twin. Additive: no definition or statement changes; the guard
-- (`staticOk6`) calls `nodeLayB3F`, and `nodeLayB3F_eq` makes its facts `nodeLayB3`'s.




/-!
# `nodeLayB3F` (SU2)

G0/ST-6 timed `nodeLayB3` at 1.5–4.2 s. Its cost was three things, each replaced by an equal computation:
* **`qltCstB`** built `qltData6 P6 lay6`, quadratic in the plan: **`qltCstBF`** compares with `cstOf6` (built once,
  by `qltData6F`; `cstOf6_eq`).
* **`pS lay ⟨nK, 0⟩`** (the `BITS` classes' pointer) ran `node6E` in `BM`, whose `bind` is quadratic: **`pSF`** runs
  ST-5's `FM` twin (`node6EF`, `rep_node6E`) and reads the pointer of the final state (`pushAll_p`); **`pSF_eq`**.
* **`pairsB`** built every expected `BITS` block (`rowRows6`, twice per row) and compared lists of operand lists:
  **`pairsBF`** compares each aux row with its expected entries as they are generated (`matchMap`), the booleanity
  rows against `boolOps`, the word and output rows against `outRowsF`; **`pairsBF_eq`**.

**`nodeLayB3F_eq : nodeLayB3F Ti = nodeLayB3 Ti`**, for every instance; **`nodeLayB3C c`** reads the pointer from a
cache `(cl, cp)` when the regions agree (`pS_congrY`: `pS` depends on `lay.yregs` only), **`nodeLayB3C_eq`**
given `cp = pS cl ⟨nK, 0⟩`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.Q2 Lvm.QTyped Lvm.Loop.Build
open Lvm6.Q (qsig6 qlink6 opensP17)
open Lvm6.Ty (TInst6)
open Lvm6.BF (FM St lift node6EF rep_node6E pushAll pushAll_p bind_def)

/-! ## The QLT constants -/

/-- **`qltCstB` against `cstOf6`** (the table built once, by `qltData6F`). -/
def qltCstBF (lay : Lay) : Bool := decide (lay.cst = cstOf6)

theorem qltCstBF_eq (lay : Lay) : qltCstBF lay = qltCstB lay := by
  rw [qltCstBF, qltCstB, cstOf6_eq]

/-! ## `Q_sig`'s pointer by the fast builder -/

/-- `node6E`'s twin, then `Q_link`, from the state at `p` (no blocks). -/
def preSF (lay : Lay) : FM Unit :=
  node6EF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun _ ↦ lift (layerLink)

/-- **`Q_sig`'s pointer, fast**: the pointer of `preSF`'s final state. -/
def pSF (lay : Lay) (p : Ptr) : Ptr := (preSF lay ⟨p, #[], []⟩).2.p

theorem lift_snd_p {α : Type} (m : BM α) (s : Lvm6.BF.St) : (lift m s).2.p = s.p.adv (m s.p).2 :=
  pushAll_p s (m s.p).2

theorem pSF_eq (lay : Lay) (p : Ptr) : pSF lay p = pS lay p := by
  have h1 : (node6EF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC ⟨p, #[], []⟩).2.p = pL lay p := by
    rw [rep_node6E, pushAll_p]
    rfl
  rw [pSF, preSF, bind_def, lift_snd_p, h1]
  rfl

/-! ## `Q_sig`'s pointer from the layout's regions only

`node6E` reads its instance's layout only through the regions `lay.yregs` (`pubBase`, `sflatBase`, `onesOf`;
`qacc6` ignores it), so `pS lay p` depends on `lay.yregs` alone: a pointer computed once for one layout serves every
layout with the same regions (`pSC`). -/

theorem ty6_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs) : Lvm6.QD.ty6 Ti = Lvm6.QD.ty6 Ti' := by
  funext pubC ain yIn own ownY a gate
  simp only [Lvm6.QD.ty6, Lvm6.QD.wire6, Lvm6.QD.pubBase, Lvm6.QD.onesOf, h, Lvm6.QD.qacc6]

theorem n6_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) : n6 lay = n6 lay' := by
  have hb : Lvm6.QD.pubBase (tiOf lay) = Lvm6.QD.pubBase (tiOf lay') := by
    simp only [Lvm6.QD.pubBase, tiOf, h]
  have hp : pubCOf lay = pubCOf lay' := by
    funext y
    unfold pubCOf
    rw [hb]
  have ht : Lvm6.QD.ty6 (tiOf lay) = Lvm6.QD.ty6 (tiOf lay') := ty6_congrY h
  simp only [n6, Lvm6.Node.node6E, ht, hp]

theorem pS_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) (p : Ptr) : pS lay p = pS lay' p := by
  simp only [pS, pL, n6_congrY h]

/-- **`pS lay ⟨nK, 0⟩` with a cache**: a layout `cl` and its pointer `cp`, used when the regions agree. -/
def pSC (cl : Lay) (cp : Ptr) (lay : Lay) : Ptr := if lay.yregs = cl.yregs then cp else pSF lay ⟨nK, 0⟩

theorem pSC_eq {cl : Lay} {cp : Ptr} (hc : cp = pS cl ⟨nK, 0⟩) (lay : Lay) : pSC cl cp lay = pS lay ⟨nK, 0⟩ := by
  unfold pSC
  split
  · rename_i h
    rw [hc, pS_congrY h]
  · exact pSF_eq lay _

/-! ## The `BITS` rows, matched as generated -/

/-- `l` is `s.map g`, element by element, `R a b` deciding `a = g b`. -/
def matchMap {α β : Type} (R : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => R a b && matchMap R as bs
  | _, _ => false

theorem matchMap_map {α β γ : Type} [DecidableEq γ] {R : α → β → Bool} {p : α → γ} {g : β → γ}
    (hR : ∀ a b, R a b = decide (p a = g b)) :
    ∀ (l : List α) (s : List β), matchMap R l s = decide (l.map p = s.map g)
  | [], [] => rfl
  | [], _ :: _ => by simp [matchMap]
  | _ :: _, [] => by simp [matchMap]
  | a :: as, b :: bs => by
    rw [matchMap, hR, matchMap_map hR as bs, List.map_cons, List.map_cons]
    simp only [List.cons.injEq, Bool.decide_and]

theorem matchMap_eq {α β : Type} [DecidableEq α] {R : α → β → Bool} {g : β → α} (hR : ∀ a b, R a b = decide (a = g b))
    (l : List α) (s : List β) : matchMap R l s = decide (l = s.map g) := by
  rw [matchMap_map (p := id) hR, List.map_id]

/-- An entry's equality, field by field. -/
def entEqB (a b : ℕ × AOp × FE) : Bool := decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2)

theorem entEqB_eq (a b : ℕ × AOp × FE) : entEqB a b = decide (a = b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [entEqB, Prod.mk.injEq, Bool.decide_and, Bool.and_assoc]

/-- Two entry lists are equal (`entEqB` per entry). -/
def opsEqB (l l' : List (ℕ × AOp × FE)) : Bool := matchMap entEqB l l'

theorem opsEqB_eq (l l' : List (ℕ × AOp × FE)) : opsEqB l l' = decide (l = l') := by
  rw [opsEqB, matchMap_eq (g := id) (fun a b ↦ entEqB_eq a b), List.map_id]

/-- The booleanity row `z` of a row whose bits start at word `w`. -/
def boolOps (w z : ℕ) : List (ℕ × AOp × FE) := [(0, bitOp w 0 z, 1), (1, bitOp w 0 z, 1), (2, bitOp w 0 z, 1)]

/-- The word row's bit entries. -/
def wordOps (w : ℕ) : List (ℕ × AOp × FE) := (List.range 64).map fun z ↦ (2, bitOp w 0 z, FE.ofK (wt z))

/-- An output's bits with a nonzero coefficient. -/
def outBitsO (o : BOut) : List ℕ := (List.range 64).filter fun z ↦ o.coef z != 0

/-- An output's bit entries. -/
def outOpsO (o : BOut) (w : ℕ) : List (ℕ × AOp × FE) :=
  (outBitsO o).map fun z ↦ (2, bitOp w 0 z, FE.ofK (o.coef z))

/-- Output `j`'s bit entries. -/
def outOps (S : BSpec) (w j : ℕ) : List (ℕ × AOp × FE) := outOpsO (S.out j) w

/-- A map over the indices of `l` reading `l.getD j d` is a map over `l.zipIdx` (no `getD`). -/
theorem range_map_getD {α β : Type} (l : List α) (d : α) (f : ℕ → α → β) :
    (List.range l.length).map (fun j ↦ f j (l.getD j d)) = l.zipIdx.map fun p ↦ f p.2 p.1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- Output `j` of row `x` (its cell, then its bit entries), with `o` the output. -/
def outRowO (S : BSpec) (w x : ℕ) (p : BOut × ℕ) : ARow := ⟨(2, .cell ⟨.K, S.oc p.2 x, [0]⟩, 1) :: outOpsO p.1 w⟩

theorem outRows_zipIdx (S : BSpec) (w x : ℕ) :
    (List.range S.outs.length).map (fun j ↦ (⟨(2, .cell ⟨.K, S.oc j x, [0]⟩, 1) :: outOps S w j⟩ : ARow)) =
      S.outs.zipIdx.map (outRowO S w x) :=
  range_map_getD S.outs (.bit 0) fun j o ↦ (⟨(2, .cell ⟨.K, S.oc j x, [0]⟩, 1) :: outOpsO o w⟩ : ARow)

/-- The address of a cell function on a one-row chunk. -/
theorem cellAddr_one (f : ℕ → ℕ) : cellAddr f 0 0 = ⟨.K, f 0, [0]⟩ := by
  simp [cellAddr, affOn]

/-- **Row `x`'s rows of class `S`** (`rowRows6`), spelled out: the booleanity rows, then the word and output rows. -/
theorem rowRows6_eq (S : BSpec) (w x : ℕ) : rowRows6 S w x =
    (List.range 64).map (fun z ↦ (⟨boolOps w z⟩ : ARow)) ++
      ((if S.rd then [⟨(2, .cell ⟨.K, S.wc x, [0]⟩, 1) :: wordOps w⟩] else []) ++
        (List.range S.outs.length).map fun j ↦ (⟨(2, .cell ⟨.K, S.oc j x, [0]⟩, 1) :: outOps S w j⟩ : ARow)) := by
  simp only [rowRows6, BSpec.chunkRows, cellAddr_one, List.append_assoc]
  rfl

theorem boolBlk6_rows (S : BSpec) (w x : ℕ) :
    (boolBlk6 S w x).rows = (List.range 64).map (fun z ↦ (⟨boolOps w z⟩ : ARow)) := by
  rw [boolBlk6, rowRows6_eq, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem outBlk6_rows (S : BSpec) (w x : ℕ) : (outBlk6 S w x).rows =
    (if S.rd then [⟨(2, .cell ⟨.K, S.wc x, [0]⟩, 1) :: wordOps w⟩] else []) ++
      (List.range S.outs.length).map fun j ↦ (⟨(2, .cell ⟨.K, S.oc j x, [0]⟩, 1) :: outOps S w j⟩ : ARow) := by
  rw [outBlk6, rowRows6_eq, List.drop_left' (by simp)]

/-- Booleanity row `z`: `boolOps w z`, entry by entry. -/
def boolRowB (w : ℕ) (r : ARow) (z : ℕ) : Bool := opsEqB r.ops (boolOps w z)

/-- A row is a cell entry `(2, cell c, 1)` then the entries `t`, matched by `R`. -/
def cellRowB {β : Type} (c : ℕ) (R : (ℕ × AOp × FE) → β → Bool) (t : List β) (r : ARow) : Bool :=
  match r.ops with
  | e :: es => entEqB e (2, .cell ⟨.K, c, [0]⟩, 1) && matchMap R es t
  | [] => false

theorem cellRowB_eq {β : Type} {c : ℕ} {R : (ℕ × AOp × FE) → β → Bool} {g : β → ℕ × AOp × FE}
    (hR : ∀ a b, R a b = decide (a = g b)) (t : List β) (r : ARow) :
    cellRowB c R t r = decide (r.ops = (2, .cell ⟨.K, c, [0]⟩, 1) :: t.map g) := by
  unfold cellRowB
  split
  · rename_i e es h
    rw [h, entEqB_eq, matchMap_eq hR]
    simp only [List.cons.injEq, Bool.decide_and]
  · rename_i h
    rw [h]
    simp

/-- The word and output rows of row `x` of class `S`, bits at `w`, matched as generated. -/
def outRowsB (S : BSpec) (w x : ℕ) (rows : List ARow) : Bool :=
  let outs := matchMap (fun r (p : BOut × ℕ) ↦ cellRowB (S.oc p.2 x)
    (fun e z ↦ entEqB e (2, bitOp w 0 z, FE.ofK (p.1.coef z))) (outBitsO p.1) r)
  if S.rd then
    match rows with
    | r :: rs => cellRowB (S.wc x) (fun e z ↦ entEqB e (2, bitOp w 0 z, FE.ofK (wt z))) (List.range 64) r &&
        outs rs S.outs.zipIdx
    | [] => false
  else outs rows S.outs.zipIdx

theorem outRowB_eq (S : BSpec) (w x : ℕ) (p : BOut × ℕ) (r : ARow) :
    cellRowB (S.oc p.2 x) (fun e z ↦ entEqB e (2, bitOp w 0 z, FE.ofK (p.1.coef z))) (outBitsO p.1) r =
      decide (r.ops = (outRowO S w x p).ops) :=
  cellRowB_eq (g := fun z ↦ (2, bitOp w 0 z, FE.ofK (p.1.coef z))) (fun _ _ ↦ entEqB_eq _ _) _ r

theorem outRowsB_eq (S : BSpec) (w x : ℕ) (rows : List ARow) :
    outRowsB S w x rows = decide (rows.map ARow.ops = (outBlk6 S w x).rows.map ARow.ops) := by
  have ho : ∀ rs : List ARow, matchMap (fun r (p : BOut × ℕ) ↦ cellRowB (S.oc p.2 x)
      (fun e z ↦ entEqB e (2, bitOp w 0 z, FE.ofK (p.1.coef z))) (outBitsO p.1) r) rs S.outs.zipIdx =
      decide (rs.map ARow.ops = ((List.range S.outs.length).map fun j ↦
        (⟨(2, .cell ⟨.K, S.oc j x, [0]⟩, 1) :: outOps S w j⟩ : ARow)).map ARow.ops) := fun rs ↦ by
    rw [outRows_zipIdx, List.map_map]
    exact matchMap_map (fun r p ↦ outRowB_eq S w x p r) rs _
  have hw : ∀ r : ARow, cellRowB (S.wc x) (fun e z ↦ entEqB e (2, bitOp w 0 z, FE.ofK (wt z))) (List.range 64) r =
      decide (r.ops = (2, .cell ⟨.K, S.wc x, [0]⟩, 1) :: wordOps w) :=
    cellRowB_eq (g := fun z ↦ (2, bitOp w 0 z, FE.ofK (wt z))) (fun _ _ ↦ entEqB_eq _ _) _
  rw [outBlk6_rows]
  unfold outRowsB
  cases hrd : S.rd
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact ho rows
  · simp only [↓reduceIte, List.cons_append, List.nil_append]
    cases rows with
    | nil => simp
    | cons r rs =>
      simp only
      rw [hw, ho, List.map_cons, List.map_cons]
      simp only [List.cons.injEq, Bool.decide_and]

/-- **A `BITS` row's two blocks** (booleanity at the block's bit base, then the word and output rows), matched as
generated. -/
def blkPairB (b c : ABlk) (S : BSpec) (x : ℕ) : Bool :=
  decide (b.l = 0) && matchMap (boolRowB (blkBw b)) b.rows (List.range 64) &&
    (decide (c.l = 0) && outRowsB S (blkBw b) x c.rows)

theorem blkPairB_eq (b c : ABlk) (S : BSpec) (x : ℕ) :
    blkPairB b c S x = ablksEqB [b, c] [boolBlk6 S (blkBw b) x, outBlk6 S (blkBw b) x] := by
  have hb : matchMap (boolRowB (blkBw b)) b.rows (List.range 64) =
      decide (b.rows.map ARow.ops = (boolBlk6 S (blkBw b) x).rows.map ARow.ops) := by
    rw [boolBlk6_rows, List.map_map]
    exact matchMap_map (p := ARow.ops) (g := boolOps (blkBw b)) (fun r z ↦ opsEqB_eq r.ops _) _ _
  rw [blkPairB, hb, outRowsB_eq]
  simp only [ablksEqB, Bool.and_true]
  rfl

/-- **`pairsB`, rows matched as generated.** -/
def pairsBF : List ABlk → List (BSpec × ℕ) → Bool
  | _, [] => true
  | b :: c :: bs, (S, x) :: rs => blkPairB b c S x && pairsBF bs rs
  | _, _ :: _ => false

theorem pairsBF_eq : ∀ (bs : List ABlk) (rs : List (BSpec × ℕ)), pairsBF bs rs = pairsB bs rs
  | _, [] => by simp [pairsBF, pairsB]
  | [], _ :: _ => by simp [pairsBF, pairsB]
  | [_], _ :: _ => by simp [pairsBF, pairsB]
  | b :: c :: bs, (S, x) :: rs => by rw [pairsBF, pairsB, blkPairB_eq, pairsBF_eq bs rs]

/-- **`bitsAuxInB`, fast**: the pointer by `pSF`, the rows matched as generated. -/
def bitsAuxInBF (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAns.length) (bitsRowsS (qsig6 sigI sigIl sbC (pSF lay ⟨nK, 0⟩)).1)

theorem bitsAuxInBF_eq (lay : Lay) : bitsAuxInBF lay = bitsAuxInB lay := by
  rw [bitsAuxInBF, pSF_eq, pairsBF_eq]
  rfl

/-! ## The auxiliary blocks, built directly (the layout's start-up build) -/

/-- The booleanity rows of a row whose bits start at `w`. -/
def boolRowsF (w : ℕ) : List ARow := (List.range 64).map fun z ↦ (⟨boolOps w z⟩ : ARow)

/-- The word and output rows of row `x` of class `S`, bits at `w`. -/
def outRowsL (S : BSpec) (w x : ℕ) : List ARow :=
  (if S.rd then [⟨(2, .cell ⟨.K, S.wc x, [0]⟩, 1) :: wordOps w⟩] else []) ++ S.outs.zipIdx.map (outRowO S w x)

theorem boolBlk6_eq (S : BSpec) (w x : ℕ) : boolBlk6 S w x = ⟨0, boolRowsF w⟩ := by
  show ABlk.mk 0 ((rowRows6 S w x).take 64) = ABlk.mk 0 (boolRowsF w)
  exact congrArg (ABlk.mk 0) (boolBlk6_rows S w x)

theorem outBlk6_eq (S : BSpec) (w x : ℕ) : outBlk6 S w x = ⟨0, outRowsL S w x⟩ := by
  show ABlk.mk 0 ((rowRows6 S w x).drop 64) = ABlk.mk 0 (outRowsL S w x)
  exact congrArg (ABlk.mk 0) ((outBlk6_rows S w x).trans (by rw [outRows_zipIdx]; rfl))

/-- **`auxOf6`, built directly**: each `BITS` row's two blocks from `boolRowsF`/`outRowsL` (not two `rowRows6`
builds and a `take`/`drop`). -/
def auxOf6F (so : SigOut × WalkC) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAns.length).map fun k ↦ powBlk (powAns.getD k (0, 0)).2 (base k) (powAns.getD k (0, 0)).1) ++
    ((bitsRowsS so).zipIdx).flatMap fun (r, i) ↦
      [⟨0, boolRowsF (base (powAns.length + 2 * i))⟩, ⟨0, outRowsL r.1 (base (powAns.length + 2 * i)) r.2⟩]

theorem auxOf6F_eq (so : SigOut × WalkC) (base : ℕ → ℕ) : auxOf6F so base = auxOf6 so base := by
  simp only [auxOf6F, auxOf6, boolBlk6_eq, outBlk6_eq]

/-- **`bitsAuxInB` with the pointer cache `(cl, cp)`.** -/
def bitsAuxInBC (cl : Lay) (cp : Ptr) (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAns.length) (bitsRowsS (qsig6 sigI sigIl sbC (pSC cl cp lay)).1)

theorem bitsAuxInBC_eq {cl : Lay} {cp : Ptr} (hc : cp = pS cl ⟨nK, 0⟩) (lay : Lay) :
    bitsAuxInBC cl cp lay = bitsAuxInB lay := by
  rw [bitsAuxInBC, pSC_eq hc, pairsBF_eq]
  rfl

/-! ## The guard's Bool -/

/-- **`nodeLayB3`, fast** (the same conjuncts in the same order, `qltCstBF`, `bitsAuxInBF`). -/
def nodeLayB3F (Ti : TInst6) : Bool :=
  powAuxInB Ti.lay && qltCstBF Ti.lay && pubCellsB Ti && noPubB Ti && bitsAuxInBF Ti.lay && ccRegsRB Ti

theorem nodeLayB3F_eq (Ti : TInst6) : nodeLayB3F Ti = nodeLayB3 Ti := by
  rw [nodeLayB3F, nodeLayB3, nodeLayB, qltCstBF_eq, bitsAuxInBF_eq]

/-- **`nodeLayB3`, fast, with the pointer cache `(cl, cp)`** (`nodeLayB3F` with `bitsAuxInBC`). -/
def nodeLayB3C (cl : Lay) (cp : Ptr) (Ti : TInst6) : Bool :=
  powAuxInB Ti.lay && qltCstBF Ti.lay && pubCellsB Ti && noPubB Ti && bitsAuxInBC cl cp Ti.lay && ccRegsRB Ti

theorem nodeLayB3C_eq {cl : Lay} {cp : Ptr} (hc : cp = pS cl ⟨nK, 0⟩) (Ti : TInst6) :
    nodeLayB3C cl cp Ti = nodeLayB3 Ti := by
  rw [nodeLayB3C, nodeLayB3, nodeLayB, qltCstBF_eq, bitsAuxInBC_eq hc]

end Lvm6.Node.Dep

end ScopeLvm6NodeLayF

section ScopeLvm6XBFront
-- Shape B (`M = 22`, `081-43L-23`, `26x25x23-TIGHT-b224`): the shape-B branch's chain schedule, cap offsets,
-- and row geometry (`msgsB`, `nChB = 365`, `chainOKB`, `occB = [43, 32, 32]`, `zpB = [21, 0, 0]`,
-- `capWB = [194, 1241, 4382]`, `htB = [26, 25, 23]`, `wBB`, `bXB`, `pLB = 8797`, `frontDB`, `rowsB_layout`).




/-!
# The 3-level front metadata at Shape B (`25x24x24-TIGHT-b228`)

* `msgsB`, `nChB = 372`, `tabB`, **`chainOKB`**.
* `occB` (`43, 32, 32`), `zpB` (`21, 0, 0`), **`capWB`** `= 194, 1241, 4382`, `htB = 26, 25, 23`, `lvB = 0`,
  `pLB = posL pzB = 8,797`, rows at `XGB.wB6`, log index at `bXB = 6,710,886,400`.
* **`frontDB`** (kernel), `occB_le`, `rowsB_layout`, `sizeIR_descX6D`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-! ## The chain at Shape B (`CONV-CROWN-24`) -/

/-- **The chain's messages at Shape B**: the seed (`HDR`), then `sched6B P17B`'s draws. -/
def msgsB : List (ℕ × ℕ) := seedMsg6 P17B :: msgsAux (levsB P17B) (sched6B P17B) (hdrLen P17B) 0

/-- The message of chain position `p ≥ 1`. -/
def msgB (p : ℕ) : ℕ × ℕ := msgsB.getD (p - 1) (0, 0)

/-- The scan's targets: `q₀` and one per message (`372`). -/
def nChB : ℕ := msgsB.length + 1

/-- A message is lane-aligned, inside a `pzB`-byte proof and its query within `queryCap`. -/
def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzB && 32 + m.2 ≤ queryCap

/-- One table entry (`chain6`'s at Shape B). -/
def tabEntB (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + (msgB p).1 / 8), 0, 0]

/-- **The table at Shape B.** -/
def tabB : List Word := (List.range (nChB + 1)).flatMap tabEntB

/-- `pzB` is `P17B`'s proof length (`70,336`). -/
theorem pzB_eq : pzB = piLenOfB P17B := piLen_P17B.symm

/-- **The chain's static facts at Shape B (`T0-3L-S6D4-Mid`).** -/
theorem chainOKB : msgsB.all msgOkB = true ∧ nChB = 324 ∧ pzB < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel

theorem tabB_length : tabB.length = 4 * (nChB + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap tabEntB).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntB p).length = 4 := fun p => by unfold tabEntB; split <;> rfl
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

/-! ## The 3-level geometry at Shape B (`A3b`, `[26, 26, 25]`) -/

/-- Level `i`'s occupied words (`32` `u64` words at level 0 = `64` packed `u32` lanes; `32` at levels 1–2). -/
def occB : ℕ → ℕ
  | 0 => 32
  | 1 => 32
  | _ => 32

/-- Level `i`'s zero words before the occupied ones (`0` at all levels). -/
def zpB : ℕ → ℕ
  | _ => 0

/-- Level `i`'s cap: tape word `5 + off/8`. -/
def capWB : ℕ → ℕ
  | 0 => 110
  | 1 => 987
  | _ => 4650

/-- Level `i`'s tree height (`25, 24, 24`). -/
def htB : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | _ => 24

/-- Level `i`'s cap level (`0, 0, 0`). -/
def lvB : ℕ → ℕ
  | _ => 0

/-- Level `i`'s rows (identical to `XGB.wB6`). -/
def wBB : ℕ → ℕ
  | 0 => 134217728
  | 1 => 2281701376
  | _ => 4429185024

/-- The log index base (`5,600,000,000 ≥ wBB 2 + 32 * 2^25 = 5,502,926,848`). -/
def bXB : ℕ := 5600000000

theorem htB_le (i : ℕ) : htB i ≤ 26 := by unfold htB; split <;> omega

theorem lvB_le_htB (i : ℕ) : lvB i ≤ htB i := by
  simp [lvB]

/-- The tape word of the log count (`posL 74728 = 9346`). -/
def pLB : ℕ := 9346

theorem pLB_eq : pLB = posL pzB := rfl

/-- The openings of level `i`. -/
def tPB (i : ℕ) : ℕ := ((levsB P17B).getD i default).t

/-- **The walk at Shape B (`CONV-CROWN-24`)** (kernel): the chain's messages, contiguity, the 3 caps at `capWB`, their levels. -/
theorem frontDB :
    msgsB.drop 1 = msgsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
      (hdrLen P17B) 0 (opsOf (levsB P17B) (sched6B P17B)) ∧
    contigOp (V.capOfL (levsB P17B)) [] (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)) = true ∧
    capsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) (hdrLen P17B)
      (opsOf (levsB P17B) (sched6B P17B)) = (List.range 3).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) ∧
    (List.range 3).all (fun i => V.capOfL (levsB P17B) (htB i) (zpB i + occB i) == lvB i &&
      V.occL (levsB P17B) (htB i) (zpB i + occB i) == occB i && 5 ≤ capWB i) = true := by
  unfold msgsB
  decide +kernel

theorem occB_le (i : ℕ) : occB i ≤ 64 := by unfold occB; split <;> omega

/-- **The rows' layout**: level `i`'s block `[wBB i, wBB i + occB i · 2^htB i)` below `bXB`. -/
theorem rowsB_layout : regs ≤ wBB 0 ∧ (∀ i < 2, wBB i + occB i * 2 ^ htB i ≤ wBB (i + 1)) ∧
    wBB 2 + occB 2 * 2 ^ htB 2 ≤ bXB := by
  refine ⟨by decide, fun i hi => ?_, by decide⟩
  interval_cases i <;> decide

end Lvm6.XB

end ScopeLvm6XBFront

section ScopeLvm6NodeLay
-- New for lvm6 (WP MBT, item 3; ST-1 since STARTUP-decision): the deployed layout `layQ6`, decoded from the
-- exporter's data (`Lvm6DataLay`, `LayP`'s lowercase hex), with the auxiliary blocks and constants by construction
-- (`auxOf6`, `cstOf6`). The solver that produced the data is `Lvm6NodeLaySolve` (exporter-only).





/-!
# The deployed layout (`layQ6`, ST-1)

* **`layP6`**: the layout's parameters, decoded from `Lvm6.Data.layHex` (`none` on a malformed string).
* **`layR6`**: the layout without its auxiliary blocks (`layOfP p [] cstOf6`); **`soR6`**: `qsig6`'s outputs at
  `pS layR6 ⟨nK, 0⟩`, the `BITS` rows' cells (the program before `Q_sig` does not read `lay.aux`).
* **`layQ6`** `= layOfP p (auxOf6 soR6 (auxBaseOfP p)) cstOf6` (built by SU2's
  equal fast forms, `layQOf_eq`) (`default` on a decode failure, which the guard's
  `lay.okB Q` rejects).

Nothing is proved about `layQ6`: every fact goes through the guard's Booleans (`staticOk6`) and NODE3's
construction lemmas (`auxFacts_of_constr`).
-/

set_option autoImplicit false

namespace Lvm6.Node.LayQ

open Lvm Lvm.Loop Lvm.Typed Lvm.QSig Lvm6.Node.Dep Lvm6.LayData
open Lvm6.Q (qsig6)

/-- **The deployed layout's parameters**, decoded. -/
def layP6 : Option LayP :=
  LayP.ofHex Lvm6.Data.layHex

/-- The decoded layout without its auxiliary blocks. -/
def layR6 : Lay := match layP6 with
  | some p => layOfP p [] cstOf6
  | none => default

/-- `Q_sig`'s pointer on the decoded layout (SU2: by `pSF`, once per process; with `layR6`, the guard's pointer
cache, `nodeLayB3C layR6 pS0`). -/
def pS0 : Lvm.Loop.Build.Ptr := pSF layR6 ⟨nK, 0⟩

theorem pS0_eq : pS0 = pS layR6 ⟨nK, 0⟩ := by
  rw [pS0, pSF_eq]

/-- `qsig6`'s outputs on the decoded layout (the `BITS` rows' cells; SU2: at `pS0`). -/
def soR6 : SigOut × WalkC := (qsig6 sigI sigIl sbC pS0).1

theorem soR6_eq : soR6 = (qsig6 sigI sigIl sbC (pS layR6 ⟨nK, 0⟩)).1 := by
  rw [soR6, pS0_eq]

/-- The deployed layout of decoded parameters, from `r` (meant: `layR6`, whose fields other than `aux` it keeps, so
the blocks are converted once; SU2: `auxOf6F`, the bases' array built once). -/
def layQOf (r : Lay) : Option LayP → Lay
  | some p => { r with aux := auxOf6F soR6 (auxBaseArr p.auxBase.toArray) }
  | none => default

/-- `layQOf` at the layout without aux blocks is the reference construction (`auxOf6`, `auxBaseOfP`, `qsig6` at
`pS`, `qltData6`). -/
theorem layQOf_eq (o : Option LayP) : layQOf (match o with | some p => layOfP p [] cstOf6 | none => default) o =
    match o with
    | some p => layOfP p (auxOf6 (qsig6 sigI sigIl sbC (pS layR6 ⟨nK, 0⟩)).1 (auxBaseOfP p))
        [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)]
    | none => default := by
  cases o with
  | none => rfl
  | some p =>
    simp only [layQOf]
    rw [auxOf6F_eq, soR6_eq, cstOf6_eq]
    rfl

/-- **The deployed layout**: decoded, the auxiliary blocks and the constants by construction (`layQOf_eq`). -/
def layQ6 : Lay := layQOf layR6 layP6

end Lvm6.Node.LayQ

end ScopeLvm6NodeLay
