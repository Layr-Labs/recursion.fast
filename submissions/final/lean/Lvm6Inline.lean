-- New for v4c R2 (2026-12-16): the certified inlining pass at the lowering layer. An inline set (data) names
-- K-linear defining rows; a start-up plan checks them and substitutes the defined words away; one generic theorem
-- lifts the substituted relation on the committed words to the original relation on the extended words.
import LvmE2TWiring

/-!
# Inlining linear words in an entry list (v4c R2)

An entry list `es : List EntT` (matrix `o`, slot `x`, word `y`, coefficient `c ∈ E2`) defines at every slot `x`
the relation `relL es z x = (M₀z)(M₁z) + (M₂z + M₃z)` in `E2`, on a vector `z` of `K` words. The two `K`
coordinates (limbs) of a coefficient act on `z` limb-wise.

An **inline item** `(x, w)` says that row `x` *defines* word `w` on one limb `k`:
* the row has no `A`/`B` entry (`o ∈ {2, 3}` only);
* `w` occurs in the row exactly once, with coefficient the unit of limb `k` (`unitL k`).

On limb `k` the row then reads `z_w + Σ cᵢ[k]·z_{yᵢ} = 0`, so in characteristic 2 `z_w = Σ cᵢ[k]·z_{yᵢ}`.

**The plan** (`plan`) processes the items in order. It keeps a definition map `D` (word to a linear form in
words that are not defined) and expands each new definition through the definitions already made. It rejects the
set (`none`) unless every check passes:
* each item's row is a defining row;
* the words are distinct and every defined word is a `com` word (`src w = some .com`);
* every form is fully expanded, which rules out cycles;
* every limb of a deleted row with a nonzero coefficient is defined by an item.

(Single writer is hygiene: the start-up check runs it beside the plan, on the keys, in `Lvm6.V.inlKO`; no proof
uses it.)

From an accepted plan:
* **`inlineEnts`**: delete the defining rows, and replace every entry on a defined word, in every matrix and row,
  by its form;
* **`extendE`**: overwrite each defined word with its form evaluated on `z`.

A rejected or empty set changes nothing (both are the identity).

**`relL_extendE`** (the one generic theorem): the relation of the inlined list on `z` implies the relation of `es`
on `extendE … z`. It needs no hypothesis: the definitions guard themselves.

**`extendE_of_ne_com`**: `extendE` changes only `com` words. **`mem_inlineEnts`**: every inlined entry keeps an
original entry's matrix and slot and some original entry's word.
-/

set_option autoImplicit false

namespace Lvm6.Inl

open Lvm Lvm.Typed

/-! ## The relation over an entry list -/

/-- **`(M_o z)(x)` over an entry list** (`matZT`'s shape). -/
def matL (es : List EntT) (o : ℕ) (z : ℕ → FK) (x : ℕ) : FE2 :=
  (es.filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE2.ofK (z e.y) + acc) 0

/-- **The relation at slot `x` over an entry list**: `A·B + (D + W)` in `E2`. -/
def relL (es : List EntT) (z : ℕ → FK) (x : ℕ) : FE2 :=
  matL es 0 z x * matL es 1 z x + (matL es 2 z x + matL es 3 z x)

/-- **The relation of an entry list holds on `z`**: it vanishes at every slot. -/
def RelL (es : List EntT) (z : ℕ → FK) : Prop := ∀ x, relL es z x = 0

/-! ## Linear forms, substitution and extension -/

/-- A linear form over `K` words: `Σ c·z_y` over its pairs `(y, c)`. -/
abbrev LinF : Type := List (ℕ × FK)

/-- The value of a linear form on `z`. -/
def evalF (f : LinF) (z : ℕ → FK) : FK := (f.map fun p ↦ p.2 * z p.1).sum

/-- A definition map: `D w = some f` when word `w` is defined by the form `f`. -/
abbrev DMap : Type := ℕ → Option LinF

/-- **The extension of `z` by `D`**: a defined word is its form's value on `z`; every other word is `z`'s. -/
def extendD (D : DMap) (z : ℕ → FK) (y : ℕ) : FK :=
  match D y with
  | none => z y
  | some f => evalF f z

/-- A form with its defined words replaced by their definitions. -/
def expandF (D : DMap) (f : LinF) : LinF :=
  f.flatMap fun p ↦ match D p.1 with
    | none => [p]
    | some g => g.map fun q ↦ (q.1, p.2 * q.2)

/-- An entry on a defined word becomes one entry per term of the word's form (same matrix and slot). -/
def substE (D : DMap) (e : EntT) : List EntT :=
  match D e.y with
  | none => [e]
  | some f => f.map fun q ↦ ⟨e.o, e.x, q.1, e.c * FE2.ofK q.2⟩

/-- **Substitution**: drop the entries of the deleted slots `S`, substitute the defined words in the rest. -/
def substEnts (D : DMap) (S : ℕ → Bool) (es : List EntT) : List EntT :=
  (es.filter fun e ↦ !S e.x).flatMap (substE D)

/-! ## Defining rows -/

/-- Limb `k` of a coefficient (`false`: the constant coordinate, `true`: the `X` coordinate). -/
def limb (c : FE2) (k : Bool) : FK := if k then c.im else c.re

/-- The unit of limb `k`: `1` or `X`. -/
def unitL (k : Bool) : FE2 := if k then ⟨0, 1⟩ else ⟨1, 0⟩

/-- A defining row has no `A` or `B` entry. -/
def rowOk (row : List EntT) : Bool := row.all fun e ↦ e.o == 2 || e.o == 3

/-- **The limb `w` is defined on in `row`**: `w` occurs exactly once, with the unit coefficient of one limb. -/
def defLimb (row : List EntT) (w : ℕ) : Option Bool :=
  match row.filter fun e ↦ e.y == w with
  | [e] => if e.c = unitL false then some false else if e.c = unitL true then some true else none
  | _ => none

/-- **The form of `w` in `row` on limb `k`**: the other entries' nonzero limb-`k` coefficients. -/
def othersF (row : List EntT) (w : ℕ) (k : Bool) : LinF :=
  row.filterMap fun e ↦ if e.y = w ∨ limb e.c k = 0 then none else some (e.y, limb e.c k)

/-! ## The plan (executed at start-up) -/

/-- **An inline item** `(x, w, k)`: slot `x`'s row defines word `w` on limb `k`. -/
abbrev InlIt : Type := ℕ × ℕ × Bool

/-- The plan's state: the definitions (indexed by word) and, per slot, which limbs are defined. -/
structure PSt where
  /-- `D[w]`: the form of defined word `w`. -/
  D : Array (Option LinF)
  /-- `lim[x]`: limbs `0` and `1` of slot `x` are defined. -/
  lim : Array (Bool × Bool)

/-- The definition map of an array. -/
def dOf (a : Array (Option LinF)) : DMap := fun y ↦ a.getD y none

/-- One item `(x, w, k)`: check row `x` defines `w` on limb `k`, `w` is a fresh `com` word, then record `w`'s form
expanded through the definitions so far. -/
def stepP (rows : Array (List EntT)) (src : ℕ → Option YSrc) (st : Option PSt) (it : InlIt) : Option PSt :=
  match st with
  | none => none
  | some s =>
    let row := rows.getD it.1 []
    match defLimb row it.2.1 with
    | none => none
    | some k =>
      if rowOk row && (s.D.getD it.2.1 none).isNone && decide (src it.2.1 = some .com) &&
          decide (it.2.1 < s.D.size) && decide (it.1 < s.lim.size) && decide (k = it.2.2) then
        some ⟨s.D.set! it.2.1 (some (expandF (dOf s.D) (othersF row it.2.1 k))),
          s.lim.modify it.1 fun p ↦ if k then (p.1, true) else (true, p.2)⟩
      else none

/-- **The final checks**, per item: its row is a defining row; its form is fully expanded (no defined word in it:
no cycle); every limb of its row with a nonzero coefficient is defined. -/
def finOk (rows : Array (List EntT)) (inl : List InlIt) (s : PSt) : Bool :=
  inl.all fun it ↦
    let row := rows.getD it.1 []
    let p := s.lim.getD it.1 (false, false)
    rowOk row &&
      (match s.D.getD it.2.1 none with
        | some f => f.all fun q ↦ (s.D.getD q.1 none).isNone
        | none => false) &&
      (p.1 || row.all fun e ↦ decide (limb e.c false = 0)) &&
      (p.2 || row.all fun e ↦ decide (limb e.c true = 0))

/-- Each item's word's slot, plus one (`0`: not an item's word; `nW` words). -/
def wslotArr (nW : ℕ) (inl : List InlIt) : Array ℕ :=
  inl.foldl (fun a it ↦ a.set! it.2.1 (it.1 + 1)) (Array.replicate nW 0)

/-- The deleted slots: the items' slots (an array of `nX` flags). -/
def slotsArr (nX : ℕ) (inl : List InlIt) : Array Bool :=
  inl.foldl (fun a it ↦ a.set! it.1 true) (Array.replicate nX false)

/-- The deleted slots' rows, in one pass over the entries (each row reversed). -/
def rowsArr (S : Array Bool) (es : List EntT) : Array (List EntT) :=
  es.foldl (fun a e ↦ if S.getD e.x false then a.modify e.x (e :: ·) else a) (Array.replicate S.size [])

/-- **The plan on a row builder**: `rowsOf S` must give the deleted slots' rows (`plan`: `rowsArr S es`; the start-up
check builds them from keyed entries, `rowsArrF`). The definitions and the deleted slots, or `none` (an empty or
rejected set). -/
def planR (rowsOf : Array Bool → Array (List EntT)) (src : ℕ → Option YSrc) (inl : List InlIt) :
    Option (Array (Option LinF) × Array Bool) :=
  match inl with
  | [] => none
  | _ =>
    let nX := inl.foldl (fun m it ↦ max m (it.1 + 1)) 0
    let nW := inl.foldl (fun m it ↦ max m (it.2.1 + 1)) 0
    let S := slotsArr nX inl
    let rows := rowsOf S
    match inl.foldl (stepP rows src) (some ⟨Array.replicate nW none, Array.replicate nX (false, false)⟩) with
    | none => none
    | some s => if finOk rows inl s then some (s.D, S) else none

/-- **The plan**: the definitions and the deleted slots, or `none` (an empty or rejected set). -/
def plan (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) :
    Option (Array (Option LinF) × Array Bool) :=
  planR (fun S ↦ rowsArr S es) src inl

/-- **The deleted slots' rows from encoded entries** (`dec` decodes one; the start-up check's keys). -/
def rowsArrF {α : Type} (dec : α → EntT) (S : Array Bool) (ka : Array α) : Array (List EntT) :=
  ka.foldl (fun a k ↦ let e := dec k; if S.getD e.x false then a.modify e.x (e :: ·) else a)
    (Array.replicate S.size [])

theorem rowsArrF_eq {α : Type} (dec : α → EntT) (S : Array Bool) (ka : Array α) :
    rowsArrF dec S ka = rowsArr S (ka.toList.map dec) := by
  unfold rowsArrF rowsArr
  rw [List.foldl_map, Array.foldl_toList]

/-- **The plan on encoded entries is the plan on the decoded list.** -/
theorem planR_rowsArrF {α : Type} (dec : α → EntT) (ka : Array α) (src : ℕ → Option YSrc) (inl : List InlIt) :
    planR (fun S ↦ rowsArrF dec S ka) src inl = plan (ka.toList.map dec) src inl := by
  unfold plan
  simp only [rowsArrF_eq]

/-- **The inlined entry list**: the plan's substitution, or `es` itself for an empty or rejected set. -/
def inlineEnts (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) : List EntT :=
  match plan es src inl with
  | none => es
  | some (D, S) => substEnts (dOf D) (fun x ↦ S.getD x false) es

/-- **The extended words**: the plan's extension of `z`, or `z` itself for an empty or rejected set. -/
def extendE (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z : ℕ → FK) : ℕ → FK :=
  match plan es src inl with
  | none => z
  | some (D, _) => extendD (dOf D) z

/-! ## Proof helpers -/

section Helpers

theorem aux_sum_filter {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    ((l.filter p).map f).sum = (l.map fun a ↦ if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem aux_matL (es : List EntT) (o : ℕ) (z : ℕ → FK) (x : ℕ) :
    matL es o z x = (es.map fun e ↦ if (e.o == o && e.x == x) = true then e.c * FE2.ofK (z e.y) else 0).sum := by
  unfold matL
  exact tw_foldr_filter es _ _

theorem aux_ofK_add (a b : FK) : FE2.ofK (a + b) = FE2.ofK a + FE2.ofK b := FE2.ofKRingHom.map_add a b

theorem aux_ofK_mul (a b : FK) : FE2.ofK (a * b) = FE2.ofK a * FE2.ofK b := FE2.ofKRingHom.map_mul a b

theorem aux_ofK_sum {α : Type} (l : List α) (f : α → FK) :
    FE2.ofK (l.map f).sum = (l.map fun a ↦ FE2.ofK (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, aux_ofK_add, ih]

theorem aux_re_mul_ofK (c : FE2) (k : FK) : (c * FE2.ofK k).re = c.re * k := by
  rw [FE2.mul_def]; simp only [FE2.ofK]; ring

theorem aux_im_mul_ofK (c : FE2) (k : FK) : (c * FE2.ofK k).im = c.im * k := by
  rw [FE2.mul_def]; simp only [FE2.ofK]; ring

theorem aux_limb_add (a b : FE2) (k : Bool) : limb (a + b) k = limb a k + limb b k := by
  cases k <;> rfl

theorem aux_limb_mul_ofK (c : FE2) (v : FK) (k : Bool) : limb (c * FE2.ofK v) k = limb c k * v := by
  cases k
  · exact aux_re_mul_ofK c v
  · exact aux_im_mul_ofK c v

theorem aux_limb_sum {α : Type} (l : List α) (f : α → FE2) (k : Bool) :
    limb (l.map f).sum k = (l.map fun a ↦ limb (f a) k).sum := by
  induction l with
  | nil => cases k <;> rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, aux_limb_add, ih]

theorem aux_fe2_ext {a : FE2} (h : ∀ k, limb a k = 0) : a = 0 := by
  obtain ⟨r, i⟩ := a
  have h0 := h false
  have h1 := h true
  simp only [limb] at h0 h1
  subst h0 h1
  rfl

theorem aux_limb_unit (k : Bool) : limb (unitL k) k = 1 := by cases k <;> rfl

theorem aux_sum_mul_left {α R : Type} [CommRing R] (l : List α) (a : R) (f : α → R) :
    (l.map fun i ↦ a * f i).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem evalF_expandF (D : DMap) (f : LinF) (z : ℕ → FK) :
    evalF (expandF D f) z = (f.map fun p ↦ p.2 * extendD D z p.1).sum := by
  unfold evalF expandF
  rw [tw_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  unfold extendD
  cases hd : D p.1 with
  | none => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  | some g =>
    simp only [List.map_map, evalF, ← aux_sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
    simp only [Function.comp_apply]
    ring

/-- Off the deleted slots a matrix of the substituted list on `z` is the original's on the extension. -/
theorem matL_substEnts (D : DMap) (S : ℕ → Bool) (es : List EntT) (o : ℕ) (z : ℕ → FK) {x : ℕ}
    (hx : S x = false) : matL (substEnts D S es) o z x = matL es o (extendD D z) x := by
  rw [aux_matL, aux_matL, substEnts, tw_sum_flatMap, aux_sum_filter]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  by_cases hs : S e.x = true
  · have hne : e.x ≠ x := fun h ↦ by rw [h, hx] at hs; exact Bool.false_ne_true hs
    simp [hs, hne]
  · simp only [hs, Bool.not_false, ↓reduceIte]
    unfold substE extendD
    rcases D e.y with _ | f
    · simp
    · simp only [List.map_map]
      by_cases hc : (e.o == o && e.x == x) = true
      · simp only [Function.comp_def, hc, ↓reduceIte, evalF, aux_ofK_sum, aux_ofK_mul, mul_assoc,
          ← aux_sum_mul_left]
      · simp only [Function.comp_def, hc, Bool.false_eq_true, ↓reduceIte, List.map_const', List.sum_replicate,
          smul_zero]

end Helpers

/-! ## What an accepted plan guarantees -/

/-- **The guarantees of an accepted plan** on `D` (the definitions) and `S` (the deleted slots):
* every defined word is a `com` word, its form is fully expanded and uses only `es`'s words;
* every deleted slot's row (`es`'s entries at that slot) is a defining row, and each of its limbs is either zero
  or defines a word whose form is the row's other entries expanded through a sub-map of `D`. -/
structure Good (es : List EntT) (src : ℕ → Option YSrc) (D : DMap) (S : ℕ → Bool) : Prop where
  com : ∀ w f, D w = some f → src w = some .com
  exp : ∀ w f, D w = some f → ∀ q ∈ f, D q.1 = none
  words : ∀ w f, D w = some f → ∀ q ∈ f, ∃ e ∈ es, e.y = q.1
  rows : ∀ x, S x = true → ∃ row : List EntT, row = (es.filter fun e ↦ e.x == x).reverse ∧ rowOk row = true ∧
    ∀ k, (row.all fun e ↦ decide (limb e.c k = 0)) = true ∨
      ∃ w, ∃ D' : DMap, (∀ y g, D' y = some g → D y = some g) ∧ defLimb row w = some k ∧
        D w = some (expandF D' (othersF row w k))

section GoodThm

variable {es : List EntT} {src : ℕ → Option YSrc} {D : DMap} {S : ℕ → Bool}

theorem aux_sum_row (x : ℕ) (g : EntT → FE2) :
    (es.map fun e ↦ if (e.x == x) = true then g e else 0).sum =
      (((es.filter fun e ↦ e.x == x).reverse).map g).sum := by
  rw [List.map_reverse, List.sum_reverse, aux_sum_filter]

theorem aux_sum_filterMap_others (row : List EntT) (w : ℕ) (k : Bool) (F : ℕ → FK) :
    ((othersF row w k).map fun p ↦ p.2 * F p.1).sum =
      (row.map fun e ↦ if e.y = w then 0 else limb e.c k * F e.y).sum := by
  induction row with
  | nil => rfl
  | cons e row ih =>
    simp only [othersF] at ih ⊢
    by_cases h1 : e.y = w
    · simp [h1, ih]
    · by_cases h2 : limb e.c k = 0
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]

theorem aux_mem_expandF {D' : DMap} {f : LinF} {p : ℕ × FK} (hp : p ∈ f) (hn : D' p.1 = none) :
    p ∈ expandF D' f := by
  unfold expandF
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rw [hn]
  exact List.mem_singleton_self p

/-- A matrix depends on its entry list only up to order. -/
theorem matL_perm {l₁ l₂ : List EntT} (h : l₁.Perm l₂) (o : ℕ) (z : ℕ → FK) (x : ℕ) :
    matL l₁ o z x = matL l₂ o z x := by
  rw [aux_matL, aux_matL]
  exact (h.map _).sum_eq

/-- **A deleted slot holds on the extension.** -/
theorem relL_deleted (hG : Good es src D S) (z : ℕ → FK) {x : ℕ} (hx : S x = true) :
    relL es (extendD D z) x = 0 := by
  obtain ⟨row, hrow, hok, hlim⟩ := hG.rows x hx
  set z' := extendD D z with hz'
  have hm : ∀ o, matL es o z' x = (row.map fun e ↦ if e.o = o then e.c * FE2.ofK (z' e.y) else 0).sum := by
    intro o
    rw [aux_matL, hrow, ← aux_sum_row x]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    by_cases h1 : e.x = x <;> by_cases h2 : e.o = o <;> simp [h1, h2]
  have ho : ∀ e ∈ row, e.o = 2 ∨ e.o = 3 := by
    intro e he
    have := List.all_eq_true.mp hok e he
    simpa [Bool.or_eq_true, beq_iff_eq] using this
  have h01 : ∀ o, o = 0 ∨ o = 1 → matL es o z' x = 0 := by
    intro o hO
    rw [hm o]
    refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := ho e he
    have hne : e.o ≠ o := by omega
    simp [hne]
  have h23 : matL es 2 z' x + matL es 3 z' x = (row.map fun e ↦ e.c * FE2.ofK (z' e.y)).sum := by
    rw [hm 2, hm 3, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    rcases ho e he with h | h <;> simp [h]
  unfold relL
  rw [h01 0 (Or.inl rfl), h01 1 (Or.inr rfl), zero_mul, zero_add, h23]
  refine aux_fe2_ext fun k ↦ ?_
  rw [aux_limb_sum]
  simp only [aux_limb_mul_ofK]
  rcases hlim k with hz | ⟨w, D', hD', hdl, hDw⟩
  · refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := List.all_eq_true.mp hz e he
    simp only [decide_eq_true_eq] at this
    rw [this, zero_mul]
  · -- the defined word's entry is `z' w`; the rest is `z' w` again
    have hsplit : (row.map fun e ↦ limb e.c k * z' e.y).sum =
        ((row.filter fun e ↦ e.y == w).map fun e ↦ limb e.c k * z' e.y).sum +
          (row.map fun e ↦ if e.y = w then 0 else limb e.c k * z' e.y).sum := by
      rw [aux_sum_filter, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun e _ ↦ ?_
      by_cases h : e.y = w <;> simp [h]
    have hone : ((row.filter fun e ↦ e.y == w).map fun e ↦ limb e.c k * z' e.y).sum = z' w := by
      unfold defLimb at hdl
      split at hdl
      · rename_i e he
        have hy : e.y = w := by
          have : e ∈ row.filter fun e ↦ e.y == w := by rw [he]; exact List.mem_singleton_self e
          simpa using (List.mem_filter.mp this).2
        rw [he]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hy]
        have hc : e.c = unitL k := by
          split at hdl
          · rename_i h; cases hdl; exact h
          · split at hdl
            · rename_i _ h; cases hdl; exact h
            · cases hdl
        rw [hc, aux_limb_unit, one_mul]
      · cases hdl
    have hw : z' w = (row.map fun e ↦ if e.y = w then 0 else limb e.c k * z' e.y).sum := by
      rw [hz']
      unfold extendD
      rw [hDw]
      simp only
      rw [evalF_expandF, aux_sum_filterMap_others]
      congr 1
      refine List.map_congr_left fun e he ↦ ?_
      by_cases h1 : e.y = w
      · simp [h1]
      · by_cases h2 : limb e.c k = 0
        · simp [h1, h2]
        · simp only [h1, ↓reduceIte]
          congr 1
          -- `extendD D' z` and `extendD D z` agree on the row's other words
          unfold extendD
          rcases hd : D' e.y with _ | g
          · have hmem : (e.y, limb e.c k) ∈ expandF D' (othersF row w k) := by
              refine aux_mem_expandF ?_ hd
              unfold othersF
              refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
              simp [h1, h2]
            have := hG.exp w _ hDw _ hmem
            simp only at this
            rw [this]
          · rw [hD' _ _ hd]
    rw [hsplit, hone, ← hw, CharTwo.add_self_eq_zero]

/-- **The lifting theorem** (under the plan's guarantees). -/
theorem relL_extendD (hG : Good es src D S) (z : ℕ → FK) (h : RelL (substEnts D S es) z) :
    RelL es (extendD D z) := by
  intro x
  by_cases hx : S x = true
  · exact relL_deleted hG z hx
  · have hx' : S x = false := by simpa using hx
    have := h x
    unfold relL at this ⊢
    simpa only [matL_substEnts D S es _ z hx'] using this

theorem extendD_of_ne_com (hG : Good es src D S) (z : ℕ → FK) {y : ℕ} (hy : src y ≠ some .com) :
    extendD D z y = z y := by
  unfold extendD
  rcases hd : D y with _ | f
  · rfl
  · exact absurd (hG.com y f hd) hy

theorem mem_substEnts (hG : Good es src D S) {e : EntT} (he : e ∈ substEnts D S es) :
    ∃ e₀ ∈ es, e.o = e₀.o ∧ e.x = e₀.x ∧ ∃ e₁ ∈ es, e.y = e₁.y := by
  unfold substEnts at he
  obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.mp he
  have he₀' := (List.mem_filter.mp he₀).1
  unfold substE at he
  rcases hd : D e₀.y with _ | f
  · rw [hd] at he
    rw [List.mem_singleton.mp he]
    exact ⟨e₀, he₀', rfl, rfl, e₀, he₀', rfl⟩
  · rw [hd] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨e₁, he₁, hy⟩ := hG.words _ f hd q hq
    exact ⟨e₀, he₀', rfl, rfl, e₁, he₁, hy.symm⟩

end GoodThm

/-! ## An accepted plan is good -/

section PlanThm

theorem aux_foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) (l : List α) (b : β) (hb : P b)
    (h : ∀ b, ∀ a ∈ l, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (h b a List.mem_cons_self hb) fun b' a' ha' hb' ↦ h b' a' (List.mem_cons_of_mem _ ha') hb'

theorem aux_getD_set {α : Type} (a : Array α) (i j : ℕ) (v d : α) :
    (a.set! i v).getD j d = if j = i ∧ i < a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h
    by_cases hs : j < a.size <;> simp [hs]
  · simp [Ne.symm h, h]

theorem aux_getD_modify {α : Type} (a : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (a.modify i f).getD j d = if j = i ∧ j < a.size then f (a.getD j d) else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = i
  · subst h
    by_cases hs : j < a.size
    · simp [hs]
    · simp [hs]
  · simp [Ne.symm h, h]

theorem aux_getD_replicate {α : Type} (n j : ℕ) (v : α) : (Array.replicate n v).getD j v = v := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem aux_lt_of_getD {a : Array Bool} {x : ℕ} (h : a.getD x false = true) : x < a.size := by
  by_contra hx
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hx)] at h

/-- Every deleted slot is an item's slot. -/
theorem slotsArr_spec (nX : ℕ) (inl : List InlIt) {x : ℕ} (h : (slotsArr nX inl).getD x false = true) :
    ∃ it ∈ inl, it.1 = x := by
  unfold slotsArr at h
  refine aux_foldl_inv (fun a it ↦ a.set! it.1 true)
    (fun a : Array Bool ↦ ∀ x, a.getD x false = true → ∃ it ∈ inl, it.1 = x) inl (Array.replicate nX false)
    (fun x hx ↦ by rw [aux_getD_replicate] at hx; cases hx) (fun a it hit ha x hx ↦ ?_) x h
  rw [aux_getD_set] at hx
  split at hx
  · exact ⟨it, hit, (‹x = it.1 ∧ _›).1.symm⟩
  · exact ha x hx

/-- **The rows**: a deleted slot's is its entries, reversed; any other slot's is empty. -/
theorem rowsArr_spec (S : Array Bool) (es : List EntT) (x : ℕ) :
    (rowsArr S es).getD x [] = if S.getD x false = true then (es.filter fun e ↦ e.x == x).reverse else [] := by
  unfold rowsArr
  suffices h : ∀ (l : List EntT) (a : Array (List EntT)), a.size = S.size →
      (l.foldl (fun a e ↦ if S.getD e.x false then a.modify e.x (e :: ·) else a) a).getD x [] =
        (if S.getD x false = true then (l.filter fun e ↦ e.x == x).reverse else []) ++ a.getD x [] by
    rw [h es _ (by simp), aux_getD_replicate, List.append_nil]
  intro l
  induction l with
  | nil => intro a _; split <;> simp
  | cons e l ih =>
    intro a ha
    simp only [List.foldl_cons]
    rw [ih _ (by split <;> simp [ha])]
    by_cases hS : S.getD e.x false = true
    · simp only [hS, ↓reduceIte, aux_getD_modify]
      by_cases hx : x = e.x
      · subst hx
        have hlt : e.x < a.size := ha ▸ aux_lt_of_getD hS
        simp [hS, hlt]
      · simp [hx, Ne.symm hx]
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      by_cases hx : x = e.x
      · subst hx; simp [hS]
      · simp [Ne.symm hx]

/-- Limb `k`'s flag. -/
def limK (p : Bool × Bool) (k : Bool) : Bool := if k then p.2 else p.1

/-- Row `x` (of `rows`) defines `w` on limb `k`, and `D` holds `w`'s form expanded through a sub-map of `D`. -/
def DefAt (rows : Array (List EntT)) (D : DMap) (x w : ℕ) (k : Bool) : Prop :=
  rowOk (rows.getD x []) = true ∧ defLimb (rows.getD x []) w = some k ∧
    ∃ D' : DMap, (∀ y g, D' y = some g → D y = some g) ∧ D w = some (expandF D' (othersF (rows.getD x []) w k))

theorem DefAt.mono {rows : Array (List EntT)} {D D₂ : DMap} {x w : ℕ} {k : Bool} (h : DefAt rows D x w k)
    (hD : ∀ y g, D y = some g → D₂ y = some g) : DefAt rows D₂ x w k := by
  obtain ⟨h1, h2, D', hD', hw⟩ := h
  exact ⟨h1, h2, D', fun y g hy ↦ hD y g (hD' y g hy), hD _ _ hw⟩

/-- The plan's invariant. -/
structure PInv (rows : Array (List EntT)) (src : ℕ → Option YSrc) (inl : List InlIt) (s : PSt) : Prop where
  defs : ∀ w f, dOf s.D w = some f → (∃ it ∈ inl, it.2.1 = w) ∧ src w = some .com ∧
    ∀ q ∈ f, ∃ x, ∃ e ∈ rows.getD x [], e.y = q.1
  lims : ∀ x k, limK (s.lim.getD x (false, false)) k = true → ∃ w, DefAt rows (dOf s.D) x w k

theorem stepP_some {rows : Array (List EntT)} {src : ℕ → Option YSrc} {s s' : PSt} {it : InlIt}
    (h : stepP rows src (some s) it = some s') :
    ∃ k, defLimb (rows.getD it.1 []) it.2.1 = some k ∧ rowOk (rows.getD it.1 []) = true ∧
      dOf s.D it.2.1 = none ∧ src it.2.1 = some .com ∧ it.2.1 < s.D.size ∧ it.1 < s.lim.size ∧
      s' = ⟨s.D.set! it.2.1 (some (expandF (dOf s.D) (othersF (rows.getD it.1 []) it.2.1 k))),
        s.lim.modify it.1 fun p ↦ if k then (p.1, true) else (true, p.2)⟩ := by
  unfold stepP at h
  simp only at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := hc
      exact ⟨k, hk, h1, h2, h3, h4, h5, (Option.some.inj h).symm⟩
    · cases h

theorem stepP_inv (rows : Array (List EntT)) (src : ℕ → Option YSrc) (inl : List InlIt) (s s' : PSt)
    (it : InlIt) (hit : it ∈ inl) (hs : PInv rows src inl s) (h : stepP rows src (some s) it = some s') :
    PInv rows src inl s' := by
  obtain ⟨k, hk, hok, hnone, hsrc, hw, hx, rfl⟩ := stepP_some h
  set row := rows.getD it.1 []
  set form := expandF (dOf s.D) (othersF row it.2.1 k)
  have hget : ∀ y, dOf (s.D.set! it.2.1 (some form)) y = if y = it.2.1 then some form else dOf s.D y := by
    intro y
    simp only [dOf, aux_getD_set, hw, and_true]
  have hmono : ∀ y g, dOf s.D y = some g → dOf (s.D.set! it.2.1 (some form)) y = some g := by
    intro y g hy
    rw [hget]
    have : y ≠ it.2.1 := fun e ↦ by rw [e, hnone] at hy; cases hy
    simp [this, hy]
  refine ⟨fun w f hf ↦ ?_, fun x k' hk' ↦ ?_⟩
  · rw [hget] at hf
    split at hf
    · rename_i hwe
      subst hwe
      cases hf
      refine ⟨⟨it, hit, rfl⟩, hsrc, fun q hq ↦ ?_⟩
      unfold form expandF at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      have hpo : ∃ e ∈ row, e.y = p.1 := by
        unfold othersF at hp
        obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
        split at hep
        · cases hep
        · cases hep; exact ⟨e, he, rfl⟩
      cases hd : dOf s.D p.1 with
      | none =>
        rw [hd] at hq
        rw [List.mem_singleton.mp hq]
        exact ⟨it.1, hpo⟩
      | some g =>
        rw [hd] at hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact (hs.defs _ g hd).2.2 q' hq'
    · exact ⟨(hs.defs w f hf).1, (hs.defs w f hf).2.1, (hs.defs w f hf).2.2⟩
  · rw [aux_getD_modify] at hk'
    split at hk'
    · rename_i hxe
      obtain ⟨rfl, -⟩ := hxe
      by_cases hkk : k' = k
      · subst hkk
        refine ⟨it.2.1, hok, hk, dOf s.D, hmono, ?_⟩
        rw [hget]
        simp only [↓reduceIte, form, row]
      · have hold : limK (s.lim.getD it.1 (false, false)) k' = true := by
          cases k <;> cases k' <;> simp_all [limK]
        obtain ⟨w, hw'⟩ := hs.lims _ _ hold
        exact ⟨w, hw'.mono hmono⟩
    · obtain ⟨w, hw'⟩ := hs.lims _ _ hk'
      exact ⟨w, hw'.mono hmono⟩

/-- **An accepted plan is good.** -/
theorem plan_good {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt}
    {Da : Array (Option LinF)} {Sa : Array Bool} (h : plan es src inl = some (Da, Sa)) :
    Good es src (dOf Da) (fun x ↦ Sa.getD x false) := by
  unfold plan planR at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i s hs
      split at h
      · rename_i hfin
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        set nX := inl.foldl (fun m it ↦ max m (it.1 + 1)) 0
        set S := slotsArr nX inl
        set rows := rowsArr S es
        have hinv : PInv rows src inl s := by
          have := aux_foldl_inv (stepP rows src)
            (fun o ↦ match o with | none => True | some s => PInv rows src inl s) inl
            (some ⟨Array.replicate (inl.foldl (fun m it ↦ max m (it.2.1 + 1)) 0) none,
              Array.replicate nX (false, false)⟩) ?_ ?_
          · rw [hs] at this; exact this
          · refine ⟨fun w f hf ↦ ?_, fun x k hk ↦ ?_⟩
            · simp only [dOf, aux_getD_replicate] at hf; cases hf
            · simp only [aux_getD_replicate, limK] at hk; cases k <;> cases hk
          · intro o it hit ho
            cases o with
            | none => simp [stepP]
            | some s₀ =>
              cases hst : stepP rows src (some s₀) it with
              | none => trivial
              | some s₁ => exact stepP_inv rows src inl s₀ s₁ it hit ho hst
        have hfin' := List.all_eq_true.mp hfin
        have hrow : ∀ e x, e ∈ rows.getD x [] → e ∈ es := by
          intro e x he
          rw [rowsArr_spec] at he
          split at he
          · exact (List.mem_filter.mp (List.mem_reverse.mp he)).1
          · cases he
        refine ⟨fun w f hf ↦ (hinv.defs w f hf).2.1, fun w f hf ↦ ?_, fun w f hf q hq ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨it, hit, rfl⟩ := (hinv.defs w f hf).1
          have := hfin' it hit
          simp only [Bool.and_eq_true] at this
          have h2 := this.1.1.2
          unfold dOf at hf
          rw [hf] at h2
          simp only [List.all_eq_true, Option.isNone_iff_eq_none] at h2
          exact h2
        · obtain ⟨x, e, he, hy⟩ := (hinv.defs w f hf).2.2 q hq
          exact ⟨e, hrow e x he, hy⟩
        · obtain ⟨it, hit, rfl⟩ := slotsArr_spec nX inl hx
          have hr : rows.getD it.1 [] = (es.filter fun e ↦ e.x == it.1).reverse := by
            rw [rowsArr_spec]; simp [hx]
          have := hfin' it hit
          simp only [Bool.and_eq_true, Bool.or_eq_true] at this
          obtain ⟨⟨⟨hok, -⟩, h0⟩, h1⟩ := this
          refine ⟨rows.getD it.1 [], hr, hok, fun k ↦ ?_⟩
          have hk : limK (s.lim.getD it.1 (false, false)) k = true ∨
              ((rows.getD it.1 []).all fun e ↦ decide (limb e.c k = 0)) = true := by
            cases k
            · exact h0
            · exact h1
          rcases hk with hk | hk
          · obtain ⟨w, -, hdl, D', hD', hw⟩ := hinv.lims _ _ hk
            exact Or.inr ⟨w, D', hD', hdl, hw⟩
          · exact Or.inl hk
      · cases h

/-! ## The theorems on the inlined list -/

/-- **The lifting theorem**: the inlined list's relation on `z` gives `es`'s relation on the extended words. -/
theorem relL_extendE (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z : ℕ → FK)
    (h : RelL (inlineEnts es src inl) z) : RelL es (extendE es src inl z) := by
  unfold inlineEnts at h
  unfold extendE
  split
  · rename_i hp; rw [hp] at h; exact h
  · rename_i D S hp
    rw [hp] at h
    exact relL_extendD (plan_good hp) z h

/-- **The extension changes only `com` words.** -/
theorem extendE_of_ne_com (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z : ℕ → FK) {y : ℕ}
    (hy : src y ≠ some .com) : extendE es src inl z y = z y := by
  rcases hp : plan es src inl with _ | ⟨D, S⟩
  · simp only [extendE, hp]
  · simp only [extendE, hp]
    exact extendD_of_ne_com (plan_good hp) z hy

/-- **Every inlined entry keeps an original entry's matrix and slot, and some original entry's word.** -/
theorem mem_inlineEnts {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt} {e : EntT}
    (he : e ∈ inlineEnts es src inl) : ∃ e₀ ∈ es, e.o = e₀.o ∧ e.x = e₀.x ∧ ∃ e₁ ∈ es, e.y = e₁.y := by
  unfold inlineEnts at he
  split at he
  · exact ⟨e, he, rfl, rfl, e, he, rfl⟩
  · rename_i D S hp
    exact mem_substEnts (plan_good hp) he

/-- The empty set inlines nothing. -/
theorem inlineEnts_nil (es : List EntT) (src : ℕ → Option YSrc) : inlineEnts es src [] = es := rfl

/-- The empty set extends nothing. -/
theorem extendE_nil (es : List EntT) (src : ℕ → Option YSrc) (z : ℕ → FK) : extendE es src [] z = z := rfl


/-! ## The values at the defined words (v4c R2 round 1, review A-R2)

The inlined relation and the extended words do not read `z` at a word the plan defines: the prover may put any
value there (e.g. zero), and the certificate's statement side does not change. -/

/-- **The words the plan defines** (none for an empty or rejected set). -/
def defW (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (y : ℕ) : Bool :=
  match plan es src inl with
  | none => false
  | some (D, _) => (dOf D y).isSome

/-- **Every item's word is a defined word** of an accepted plan (round 2, B-N1): so the value theorems below cover
every word the prover may leave uncommitted (`finOk`'s per-item check). -/
theorem plan_item_defW {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt}
    {Da : Array (Option LinF)} {Sa : Array Bool} (h : plan es src inl = some (Da, Sa)) {it : InlIt}
    (hit : it ∈ inl) : defW es src inl it.2.1 = true := by
  unfold defW
  rw [h]
  unfold plan planR at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i s _
      split at h
      · rename_i hfin
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hi := List.all_eq_true.mp hfin it hit
        revert hi
        unfold dOf
        cases hg : s.D.getD it.2.1 none <;> simp [hg]
      · cases h

/-- **An item repeated at once is rejected**: the second finds its word defined. -/
theorem stepP_twice (rows : Array (List EntT)) (src : ℕ → Option YSrc) (st : Option PSt) (it : InlIt) :
    stepP rows src (stepP rows src st it) it = none := by
  cases st with
  | none => rfl
  | some s =>
    cases h1 : stepP rows src (some s) it with
    | none => rfl
    | some s1 =>
      cases h2 : stepP rows src (some s1) it with
      | none => rfl
      | some s2 =>
        obtain ⟨_, -, -, -, -, hw, -, rfl⟩ := stepP_some h1
        obtain ⟨-, -, -, hn, -⟩ := stepP_some h2
        simp [dOf, hw] at hn

/-- **The set `[it, it]` is rejected for every list** (round 2: the malformed-data fallback of `Lvm6InlData.inl6`). -/
theorem plan_dup (es : List EntT) (src : ℕ → Option YSrc) (it : InlIt) : plan es src [it, it] = none := by
  unfold plan planR
  simp only [List.foldl_cons, List.foldl_nil, stepP_twice]

/-- **The substituted list reads no defined word** (reviewer A's `substEnts_undef`, v4c R2 review round 1,
`review-A/tree/probe/PE.lean`). -/
theorem substEnts_undef {es : List EntT} {src : ℕ → Option YSrc} {D : DMap} {S : ℕ → Bool}
    (hG : Good es src D S) {e : EntT} (he : e ∈ substEnts D S es) : D e.y = none := by
  unfold substEnts at he
  obtain ⟨e₀, _, he⟩ := List.mem_flatMap.mp he
  unfold substE at he
  rcases hd : D e₀.y with _ | f
  · rw [hd] at he
    rw [List.mem_singleton.mp he]; exact hd
  · rw [hd] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hG.exp _ f hd q hq

/-- **The inlined list has no entry on a defined word.** -/
theorem inlineEnts_undef {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt} {e : EntT}
    (he : e ∈ inlineEnts es src inl) : defW es src inl e.y = false := by
  unfold inlineEnts at he
  unfold defW
  split
  · rfl
  · rename_i D S hp
    rw [hp] at he
    rw [substEnts_undef (plan_good hp) he]
    rfl

/-- A matrix reads `z` only at its entries' words. -/
theorem matL_congr {es : List EntT} {z z' : ℕ → FK} (h : ∀ e ∈ es, z e.y = z' e.y) (o x : ℕ) :
    matL es o z x = matL es o z' x := by
  rw [aux_matL, aux_matL]
  exact congrArg List.sum (List.map_congr_left fun e he ↦ by rw [h e he])

/-- The relation reads `z` only at its entries' words. -/
theorem relL_congr {es : List EntT} {z z' : ℕ → FK} (h : ∀ e ∈ es, z e.y = z' e.y) (x : ℕ) :
    relL es z x = relL es z' x := by
  simp only [relL, matL_congr h]

/-- **The inlined relation ignores the defined words**: two vectors that agree off the defined words give the
same inlined relation. -/
theorem relL_inline_congr {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt} {z z' : ℕ → FK}
    (h : ∀ y, defW es src inl y = false → z y = z' y) (x : ℕ) :
    relL (inlineEnts es src inl) z x = relL (inlineEnts es src inl) z' x :=
  relL_congr (fun e he ↦ h e.y (inlineEnts_undef he)) x

/-- **The extended words ignore the defined words** of `z`: two vectors that agree off the defined words have
the same extension. -/
theorem extendE_congr {es : List EntT} {src : ℕ → Option YSrc} {inl : List InlIt} {z z' : ℕ → FK}
    (h : ∀ y, defW es src inl y = false → z y = z' y) : extendE es src inl z = extendE es src inl z' := by
  funext y
  rcases hp : plan es src inl with _ | ⟨D, S⟩
  · have h' : ∀ y, z y = z' y := fun y ↦ h y (by simp only [defW, hp])
    simp only [extendE, hp, h' y]
  · have hG := plan_good hp
    have hund : ∀ q, dOf D q = none → z q = z' q := fun q hq ↦ h q (by simp only [defW, hp, hq, Option.isSome_none])
    simp only [extendE, hp]
    unfold extendD
    rcases hd : dOf D y with _ | f
    · exact hund y hd
    · unfold evalF
      exact congrArg List.sum (List.map_congr_left fun q hq ↦ by rw [hund q.1 (hG.exp y f hd q hq)])

end PlanThm

end Lvm6.Inl
