import Lvm6WhirCommit

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir Finset

def blockSwap (group : Fin 3) (idx : Fin 23) : Fin 23 :=
  let base := if group = 2 then 11 else 10
  if bound : base ≤ idx.val ∧ idx.val < base + (4 - group.val) then ⟨idx.val + (17 - base), by omega⟩
  else if 17 ≤ idx.val ∧ idx.val < 21 - group.val then ⟨idx.val - (17 - base), by omega⟩
  else idx

theorem blockSwap_twice : ∀ group idx, blockSwap group (blockSwap group idx) = idx := by decide +kernel

def exchange (group : Fin 3) : Fin 23 ≃ Fin 23 :=
  Function.Involutive.toPerm (blockSwap group) (blockSwap_twice group)

def transposeBits (bits : Fin 23 → Bool) : Fin 23 → Bool :=
  if bits 22 then bits
  else if !bits 21 then bits ∘ blockSwap 0
  else if !bits 20 then bits ∘ blockSwap 1
  else if !bits 19 then bits ∘ blockSwap 2
  else bits

theorem transpose_twice (bits : Fin 23 → Bool) : transposeBits (transposeBits bits) = bits := by
  have fixed : ∀ group : Fin 3, blockSwap group 22 = 22 ∧ blockSwap group 21 = 21 ∧
      (group ≠ 0 → blockSwap group 20 = 20) ∧ (group = 2 → blockSwap group 19 = 19) := by decide
  have mid := (fixed 1).2.2.1 (by decide)
  have last := (fixed 2).2.2.1 (by decide)
  have edge := (fixed 2).2.2.2 rfl
  funext idx
  cases hi : bits 22 <;> cases top : bits 21 <;> cases next : bits 20 <;> cases low : bits 19 <;>
    simp [transposeBits, Function.comp_def, hi, top, next, low, (fixed _).1, (fixed _).2.1,
      mid, last, edge, blockSwap_twice]

def transposeCube : (Fin 23 → Bool) ≃ (Fin 23 → Bool) :=
  Function.Involutive.toPerm transposeBits transpose_twice

def transposeAddr (word : ℕ) : ℕ :=
  bitsToNat (transposeBits fun idx ↦ word.testBit idx)

theorem transposeAddr_high {word : ℕ} (lo : 28 * 2 ^ 17 ≤ word) (hi : word < 2 ^ 23) :
    transposeAddr word = word := by
  have high : word.testBit 22 = true ∨
      word.testBit 21 = true ∧ word.testBit 20 = true ∧ word.testBit 19 = true := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  rcases high with top | ⟨mid, low, edge⟩
  · simp [transposeAddr, transposeBits, top, bitsToNat_testBit hi]
  · simp [transposeAddr, transposeBits, mid, low, edge, bitsToNat_testBit hi]

theorem transposeAddr_bits (bits : Fin 23 → Bool) :
    transposeAddr (bitsToNat bits) = bitsToNat (transposeBits bits) := by
  simp only [transposeAddr, testBit_bitsToNat]

def plugCoord {α : Type} (point : Fin 23 → α) (idx : Fin 23) (value : α) (pos : Fin 23) : α :=
  if pos = idx then value else point pos

def splitCoord {α : Type} [Zero α] [One α] [Add α] [Mul α] (idx : Fin 23)
    (left right : (Fin 23 → α) → α) (point : Fin 23 → α) : α :=
  (1 + point idx) * left (plugCoord point idx 0) + point idx * right (plugCoord point idx 1)

def transposeAt {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (weight : List α → α) : (Fin 23 → α) → α :=
  let moved := fun group point ↦ weight (List.ofFn (point ∘ blockSwap group))
  let unchanged := fun point ↦ weight (List.ofFn point)
  splitCoord 22 (splitCoord 21 (moved 0) (splitCoord 20 (moved 1)
    (splitCoord 19 (moved 2) unchanged))) unchanged

def transposeWeight {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (weight : List α → α) (point : List α) : α :=
  transposeAt weight fun idx ↦ point.getD idx 0

theorem transposeWeight_ofFn (weight : List E2 → E2) (point : Fin 23 → E2) :
    transposeWeight weight (List.ofFn point) = transposeAt weight point := by
  unfold transposeWeight
  congr 1
  funext idx
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def fieldBits (bits : Fin 23 → Bool) (idx : Fin 23) : E2 := if bits idx then 1 else 0

theorem boolPt_cube (bits : Fin 23 → Bool) :
    boolPt 23 (bitsToNat bits) = List.ofFn (fieldBits bits) := by
  rw [boolPt_eq]
  simp only [testBit_bitsToNat]
  rfl

theorem splitCoord_cube (idx : Fin 23) (left right : (Fin 23 → E2) → E2) (bits : Fin 23 → Bool) :
    splitCoord idx left right (fieldBits bits) = if bits idx then right (fieldBits bits) else left (fieldBits bits) := by
  have same : plugCoord (fieldBits bits) idx (fieldBits bits idx) = fieldBits bits := by
    funext pos
    by_cases hit : pos = idx <;> simp [plugCoord, hit]
  unfold splitCoord
  cases sel : bits idx <;> simp [fieldBits, sel, CharTwo.add_self_eq_zero] at same ⊢ <;> rw [same]

theorem transposeWeight_cube (weight : List E2 → E2) (bits : Fin 23 → Bool) :
    transposeWeight weight (boolPt 23 (bitsToNat bits)) =
      weight (boolPt 23 (bitsToNat (transposeBits bits))) := by
  rw [boolPt_cube, boolPt_cube, transposeWeight_ofFn]
  simp only [transposeAt, splitCoord_cube, transposeBits]
  cases bits 22 <;> cases bits 21 <;> cases bits 20 <;> cases bits 19 <;> simp <;> rfl

theorem swap_eqPt (bits : Fin 23 → Bool) (group : Fin 3) (point : Fin 23 → E2) :
    eqPt (List.ofFn (fieldBits bits)) (List.ofFn (point ∘ blockSwap group)) =
      eqPt (List.ofFn (fieldBits (bits ∘ blockSwap group))) (List.ofFn point) := by
  rw [eqPt_ofFn, eqPt_ofFn, ← (exchange group).prod_comp]
  refine prod_congr rfl fun idx _ ↦ ?_
  have swap : exchange group idx = blockSwap group idx := rfl
  simp only [swap, blockSwap_twice, fieldBits, Function.comp_apply]

def eqWeight (bits : Fin 23 → Bool) (point : Fin 23 → E2) : E2 :=
  eqPt (List.ofFn (fieldBits bits)) (List.ofFn point)

theorem splitCoord_eq (idx : Fin 23) (left right : Fin 23 → Bool) (same : left idx = right idx) :
    splitCoord idx (eqWeight left) (eqWeight right) = eqWeight (if left idx then right else left) := by
  let term (bits : Fin 23 → Bool) (values : Fin 23 → E2) := fun pos ↦
    fieldBits bits pos * values pos + (1 + fieldBits bits pos) * (1 + values pos)
  have parts (bits : Fin 23 → Bool) (point : Fin 23 → E2) :
      eqWeight bits point = term bits point idx * ∏ pos ∈ univ.erase idx, term bits point pos := by
    rw [eqWeight, eqPt_ofFn, mul_prod_erase _ _ (mem_univ _)]
  funext point
  have rest (bits : Fin 23 → Bool) (value : E2) :
      (∏ pos ∈ univ.erase idx, term bits (plugCoord point idx value) pos) =
      ∏ pos ∈ univ.erase idx, term bits point pos := by
    refine prod_congr rfl fun pos member ↦ ?_
    simp [term, plugCoord, (mem_erase.mp member).1]
  unfold splitCoord
  cases sel : right idx <;> simp only [parts, rest, same, sel, Bool.false_eq_true, ↓reduceIte] <;>
    simp [term, fieldBits, plugCoord, same, sel, CharTwo.add_self_eq_zero]

theorem transpose_eqPt (bits : Fin 23 → Bool) (point : Fin 23 → E2) :
    transposeAt (eqPt (List.ofFn (fieldBits bits))) point = eqWeight (transposeBits bits) point := by
  have moved (group : Fin 3) :
      (fun input ↦ eqPt (List.ofFn (fieldBits bits)) (List.ofFn (input ∘ blockSwap group))) =
        eqWeight (bits ∘ blockSwap group) := funext (swap_eqPt bits group)
  have unchanged : (fun input ↦ eqPt (List.ofFn (fieldBits bits)) (List.ofFn input)) = eqWeight bits := rfl
  unfold transposeAt
  dsimp only
  rw [moved, moved, moved, unchanged]
  rw [splitCoord_eq 19 _ _ (by rfl)]
  change splitCoord 22 (splitCoord 21 _ (splitCoord 20 _ (eqWeight (if bits 19 then bits else bits ∘ blockSwap 2)))) _ _ = _
  rw [splitCoord_eq 20 _ _ (by split <;> rfl)]
  change splitCoord 22 (splitCoord 21 _ (eqWeight (if bits 20 then _ else _))) _ _ = _
  rw [splitCoord_eq 21 _ _ (by split_ifs <;> rfl)]
  change splitCoord 22 (eqWeight (if bits 21 then _ else _)) _ _ = _
  rw [splitCoord_eq 22 _ _ (by split_ifs <;> rfl)]
  simp only [transposeBits]
  cases hi : bits 22 <;> cases top : bits 21 <;> cases next : bits 20 <;> cases low : bits 19 <;>
    simp [hi, Function.comp_apply, show blockSwap 0 22 = 22 by decide,
      show blockSwap 1 22 = 22 by decide, show blockSwap 2 22 = 22 by decide]

theorem transpose_sum (claim : StackClaim6) (hma : claim.Multiaffine 23)
    (pt : List E2) (hlen : pt.length = 23) :
    transposeWeight claim.1 pt = ∑ bits : Fin 23 → Bool,
      claim.1 (List.ofFn (fieldBits bits)) * eqPt (List.ofFn (fieldBits (transposeBits bits))) pt := by
  have full (coords : Fin 23 → E2) : claim.1 (List.ofFn coords) =
      ∑ bits : Fin 23 → Bool, claim.1 (List.ofFn (fieldBits bits)) *
        eqPt (List.ofFn (fieldBits bits)) (List.ofFn coords) := by
    rw [hma _ (by simp), ← (bitsEquiv 23).sum_comp]
    simp only [bitsEquiv_val, boolPt_cube]
  let point := fun idx : Fin 23 ↦ pt.getD idx 0
  have repr : List.ofFn point = pt := List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ by
    simp only [point, List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
  rw [← repr, transposeWeight_ofFn]
  simp only [transposeAt, splitCoord]
  conv_lhs =>
    pattern (occs := *) claim.1 (List.ofFn _)
    all_goals rw [full]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun bits _ ↦ ?_
  change _ = _ * eqWeight (transposeBits bits) point
  rw [← transpose_eqPt]
  simp only [transposeAt, splitCoord]
  ring

def transposeClaim (claim : StackClaim6) : StackClaim6 := (transposeWeight claim.1, claim.2)

theorem transpose_ma (claim : StackClaim6) (hma : claim.Multiaffine 23) :
    (transposeClaim claim).Multiaffine 23 := by
  intro pt hlen
  simp only [transposeClaim]
  rw [transpose_sum claim hma pt hlen, ← (bitsEquiv 23).sum_comp]
  conv_rhs => rw [← transposeCube.sum_comp]
  have swap (bits : Fin 23 → Bool) : transposeCube bits = transposeBits bits := rfl
  simp only [swap, bitsEquiv_val, transposeWeight_cube, transpose_twice]
  simp only [boolPt_cube]

theorem transpose_holds (claim : StackClaim6) (stack : Stack)
    (holds : (transposeClaim claim).Holds 23 stack) :
    claim.Holds 23 (fun idx ↦ stack (transposeAddr idx)) := by
  unfold StackClaim6.Holds at *
  rw [← (bitsEquiv 23).sum_comp] at holds ⊢
  rw [← transposeCube.sum_comp] at holds
  have swap (bits : Fin 23 → Bool) : transposeCube bits = transposeBits bits := rfl
  simp only [transposeClaim, swap, bitsEquiv_val, transposeWeight_cube, transpose_twice] at holds
  simpa only [bitsEquiv_val, transposeAddr_bits] using holds

end Lvm6.Whir
