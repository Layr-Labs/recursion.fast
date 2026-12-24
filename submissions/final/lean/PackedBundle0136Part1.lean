import LvmWiring
import PackedBundle0128Part1
import Std.Data.HashMap
import LvmE2QFieldCorrect
import PackedBundle0091

section ScopeLvmWiringX
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §1.2, the coordinate-split zerocheck): the wiring of a program with
-- `E2` twin rows. Statement 13 (`PhiQCX_eq`) frozen on day 0; its proof is E2F-Q's.



/-!
# The wiring with `E2` rows: two coordinates per slot, read in `E2 ⊗_K E3`

E2AC-DES §1.2 names the mechanism "`Ty.E2`"; lvm2 E2F realises it without a third memory (E2F-LEAD, 2026-11-13):
an `E2` value is two `K` cells written by a twin pair of rows `e2 f false`, `e2 f true` (`LvmLoopIR`). The
first row's slot carries both coordinates.

* **Entries** (`instEntsX`): every entry has a matrix `o ∈ [0, 8)`, `o = m + 4s`: `m` the matrix (`A, B, D, W`),
  `s` the coordinate (`E2 = K ⊕ K·X`). Rows other than `e2` keep `instEnts`'s entries (`s = 0`). The first row of
  an `e2 mul` twin pair `[a₀, a₁, b₀, b₁, d₀, d₁]` at slot `x`: `A_s = a_s`, `B_s = b_s`, `D_s = d_s`, `W_0` its
  result cell, `W_1` the next `K` cell (the twin's result); `e2 (lin k k₀ k₁)`: `D_s = a_s + k·b_s + k_s·1`. The
  second row has no slot and no entries.
* **The relation** (`WiringRelX`): at every slot, with `M_o = (M_o z)(x)` and `A = A_0 + A_1 X` etc., the
  value `A·B + D + W` of `E2 ⊗_K E3` is zero, coordinate by coordinate (`X² = 1 + xX`):
  `relX0 = A₀B₀ + A₁B₁ + D₀ + W₀`, `relX1 = A₀B₁ + A₁B₀ + x·A₁B₁ + D₁ + W₁`. On slots without `s = 1` entries
  `relX1` is `0` and `relX0` is roll 8's relation.
* **`Φ_Q`** (`PhiQFX`, `PhiQX`): the sparse multilinear extension of the eight matrices in
  `phiVarsX = 3 + 20 + 21 = 44` variables, the selector `o` lowest (bits `m` then `s`), then `x`, then `y`.
* **The fast evaluator** (`PhiQCX`): roll 8's evaluator `PhiQC` on each coordinate's terms, combined by the
  selector bit `s` (`pt[2]`): `(1 + p₂)·Φ₀ + p₂·Φ₁`. The cache (`cacheWX`) and its check (`PhiCacheX.okB`) are
  `K.deriveTermsG`/`K.checkTermsG` on the coordinate's entries (`srcEntsX`). **`PhiQCX_eq`** (statement 13).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters

/-! ## Entries -/

/-- **The entries of one instance, coordinate-split**: an `e2` twin's first row at its slot (both coordinates;
the second row's result is the next `K` cell), every other row as `instEnts`. -/
def instEntsX (Q : Program) (lay : Lay) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  let res1 : List (ℕ × FE) := lay.cellEnts .K (i.ck + 1) 1
  match i.row.op with
  | .e2 .mul false =>
      tagE 0 x (lay.argEnts i 0 1) ++ tagE 4 x (lay.argEnts i 1 1) ++
      tagE 1 x (lay.argEnts i 2 1) ++ tagE 5 x (lay.argEnts i 3 1) ++
      tagE 2 x (lay.argEnts i 4 1) ++ tagE 6 x (lay.argEnts i 5 1) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 2 (FE.ofK k) ++ [(lay.one, FE.ofK k₀)]) ++
      tagE 6 x (lay.argEnts i 1 1 ++ lay.argEnts i 3 (FE.ofK k) ++ [(lay.one, FE.ofK k₁)]) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => instEnts Q lay i

/-- **The eight matrices' entries** of `(Q, lay)`: every instance's, then the auxiliary rows' (`s = 0`). -/
def entsX (Q : Program) (lay : Lay) : List Ent := Q.insts.flatMap (instEntsX Q lay) ++ auxEnts lay

/-! ## The relation -/

/-- **`(M_o z)(x)`** for `o < 8` (`o = m + 4s`). -/
def matZX (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) : FE :=
  ((entsX Q lay).filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE.ofK (z e.y) + acc) 0

/-- Coordinate `1` of `A·B + D + W` at slot `x`: `A₀B₀ + A₁B₁ + D₀ + W₀` (`X² = 1 + xX`). -/
def relX0 (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE :=
  matZX Q lay 0 z x * matZX Q lay 1 z x + matZX Q lay 4 z x * matZX Q lay 5 z x + matZX Q lay 2 z x +
    matZX Q lay 3 z x

/-- Coordinate `X` of `A·B + D + W` at slot `x`: `A₀B₁ + A₁B₀ + x·A₁B₁ + D₁ + W₁`. -/
def relX1 (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE :=
  matZX Q lay 0 z x * matZX Q lay 5 z x + matZX Q lay 4 z x * matZX Q lay 1 z x +
    FE.ofK FK.x * (matZX Q lay 4 z x * matZX Q lay 5 z x) + matZX Q lay 6 z x + matZX Q lay 7 z x

/-- **The coordinate-split wiring relation**: `A z·B z + D z + W z = 0` in `E2 ⊗_K E3` at every slot, both
coordinates. -/
def WiringRelX (Q : Program) (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ x, relX0 Q lay z x = 0 ∧ relX1 Q lay z x = 0

/-! ## `Φ_Q` in 44 variables -/

/-- `Φ_Q`'s variables with the coordinate bit: the selector `o` (3: `m`, then `s`), `x` (20), `y` (21). -/
abbrev phiVarsX : ℕ := 3 + xVars + yVars

/-- An entry's index on the 44-variable cube: `o` the low 3 bits, then `x`, then `y`. -/
def Ent.idxX (e : Ent) : ℕ := e.o + 8 * (e.x + 2 ^ xVars * e.y)

/-- **`Φ_Q` natively, coordinate-split**: at a point of `phiVarsX` coordinates (`o ++ x ++ y`). -/
def PhiQFX (Q : Program) (lay : Lay) (pt : List FE) : FE :=
  (entsX Q lay).foldr (fun e acc ↦ e.c * eqW pt e.idxX + acc) 0

/-- **`Φ_Q` over `E`, coordinate-split** (the accumulator's `Φ`, 44 variables). -/
def PhiQX (Q : Program) (lay : Lay) (pt : List E) : E := FE.toExt3 (PhiQFX Q lay (pt.map FE.ofExt3))

/-- **Matrix `o`'s extension at `(r_x, r_y)`** (`o < 8`; natively; `rxy = r_x ++ r_y`). -/
def matMleFX (Q : Program) (lay : Lay) (o : ℕ) (rxy : List FE) : FE :=
  ((entsX Q lay).filter fun e ↦ e.o == o).foldr (fun e acc ↦ e.c * eqW rxy (e.x + 2 ^ xVars * e.y) + acc) 0

/-- Matrix `o`'s extension over `E`. -/
def matMleX (Q : Program) (lay : Lay) (o : ℕ) (rxy : List E) : E :=
  FE.toExt3 (matMleFX Q lay o (rxy.map FE.ofExt3))

/-! ## The fast evaluator -/

/-- Coordinate `s`'s entries of a row at an iteration (matrix `o mod 4`; the auxiliary rows are coordinate `0`). -/
def srcEntsX (Q : Program) (lay : Lay) (s : Bool) : TSrc → ℕ → List Ent
  | .row b t, jf => ((instEntsX Q lay (Q.inst b jf t)).filter fun e ↦ (e.o / 4 == 1) == s).map
      fun e ↦ { e with o := e.o % 4 }
  | .aux k r, j => if s then [] else auxRowEnts lay k r j

/-- The canonical term keys of coordinate `s`: every row's entry positions (a row's entry count does not depend
on the iteration). -/
def termKeysX (Q : Program) (lay : Lay) (s : Bool) : List (TSrc × ℕ) :=
  (rowsOf Q lay).flatMap fun src ↦ (List.range (srcEntsX Q lay s src 0).length).map (src, ·)

/-- The terms of coordinate `s`, in the canonical order (rows, then entry positions; `K.rowTermsG` per row). -/
def deriveTermsX (Q : Program) (lay : Lay) (s : Bool) : Array CTerm :=
  let ents : TSrc → ℕ → Array Ent := fun src jf ↦ (srcEntsX Q lay s src jf).toArray
  ((rowsOf Q lay).map fun src ↦ K.rowTermsG ents src (srcL Q lay src) (srcEntsX Q lay s src 0).length
    (match src with
      | .row b _ => K.fields (Q.blk b).dims
      | .aux k _ => [(0, (lay.aux.getD k default).l)])).foldl (· ++ ·) #[]

/-- **The coordinate-split cache**: one `PhiCache` per coordinate. -/
structure PhiCacheX where
  /-- Coordinate `1`'s terms and evaluator. -/
  c0 : PhiCache
  /-- Coordinate `X`'s terms and evaluator. -/
  c1 : PhiCache
  deriving Inhabited

/-- The cache of `(Q, lay)`: each coordinate's terms, compiled (`K.compileT`). -/
def cacheWX (Q : Program) (lay : Lay) : PhiCacheX :=
  let t0 := deriveTermsX Q lay false
  let t1 := deriveTermsX Q lay true
  ⟨⟨t0.toList, K.compileT t0⟩, ⟨t1.toList, K.compileT t1⟩⟩

/-- **The class check of one coordinate** (as `PhiCache.okB`, on `srcEntsX`): the terms are the canonical keys in
order, have their row's iteration count and are well formed, and are their row's entries at every iteration. -/
def PhiCache.okBX (Q : Program) (lay : Lay) (s : Bool) (c : PhiCache) : Bool :=
  c.terms.map (fun t ↦ (t.src, t.idx)) == termKeysX Q lay s &&
    c.terms.all (fun t ↦ t.l == srcL Q lay t.src && K.termWFB t) &&
    K.checkTermsG (srcEntsX Q lay s) c.terms.toArray

/-- **The class check of the coordinate-split cache.** -/
def PhiCacheX.okB (Q : Program) (lay : Lay) (c : PhiCacheX) : Bool :=
  c.c0.okBX Q lay false && c.c1.okBX Q lay true

/-- **The fast evaluator, coordinate-split**: `(1 + p₂)·Φ₀(p') + p₂·Φ₁(p')`, `p₂ = pt[2]` the coordinate bit and
`p'` the point without it (characteristic 2: `1 − p₂ = 1 + p₂`). -/
def PhiQCX (c : PhiCacheX) (pt : List FE) : FE :=
  let p := pt.getD 2 0
  let pt' := pt.take 2 ++ pt.drop 3
  (1 + p) * PhiQC c.c0 pt' + p * PhiQC c.c1 pt'

/-! ## Statement 13's proof -/

/-- `phi_checkTerms` on any entry function (the same loop). -/
theorem phi_checkTermsG (ents : TSrc → ℕ → List Ent) (ts : Array CTerm)
    (hl : ∀ k k', k < ts.size → k' < ts.size → (ts.getD k default).src = (ts.getD k' default).src →
      (ts.getD k default).l = (ts.getD k' default).l)
    (h : K.checkTermsG ents ts = true) :
    ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      (ents (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf := by
  unfold K.checkTermsG at h
  dsimp only [Id.run] at h
  generalize hR : (forIn (m := Id) Lean.Loop.mk ((none : Option Bool), (0 : ℕ)) _) = R at h
  have hpost : (R.1 = none → ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      (ents (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf) ∧ R.1 ≠ some true := by
    rw [← hR]
    refine phi_loop_inv _ (fun s : Option Bool × ℕ => s.1 = none ∧ s.2 ≤ ts.size ∧ ∀ k < s.2, ∀ jf < 2 ^ (ts.getD k default).l,
      (ents (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf)
      (fun s : Option Bool × ℕ => (s.1 = none → ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      (ents (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf) ∧ s.1 ≠ some true) (fun s : Option Bool × ℕ => ts.size - s.2) ?_ _ ⟨rfl, Nat.zero_le _, by simp⟩
    rintro ⟨o, i⟩ ⟨ho, hi, hgood⟩
    dsimp only at ho hi hgood ⊢
    subst ho
    by_cases hlt : i < ts.size
    · rw [ite_eq_left hlt]
      simp only [phi_id_bind]
      generalize hJd : (forIn (m := Id) Lean.Loop.mk i _) = J
      obtain ⟨J, rfl⟩ : ∃ J' : ℕ, J' = J := ⟨J, rfl⟩
      have hJ : i < J ∧ J ≤ ts.size ∧
          ∀ k, i ≤ k → k < J → (ts.getD k default).src = (ts.getD i default).src := by
        rw [← hJd]
        refine phi_loop_inv _ (fun j : ℕ => i ≤ j ∧ j ≤ ts.size ∧
            ∀ k, i ≤ k → k < j → (ts.getD k default).src = (ts.getD i default).src)
          (fun j : ℕ => i < j ∧ j ≤ ts.size ∧
            ∀ k, i ≤ k → k < j → (ts.getD k default).src = (ts.getD i default).src)
          (fun j => ts.size - j) ?_ i ⟨le_rfl, hi, fun k h1 h2 => absurd h2 (by omega)⟩
        rintro j ⟨h1, h2, h3⟩
        by_cases hc : (decide (j < ts.size) && (ts.getD j default).src == (ts.getD i default).src) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          refine ⟨fun v hv => (by cases hv), fun v hv => ?_⟩
          cases hv
          refine ⟨⟨by omega, by omega, fun k hk1 hk2 => ?_⟩, by omega⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk2 with hk | rfl
          · exact h3 k hk1 hk
          · exact hc.2
        · rw [ite_eq_right hc]
          refine ⟨fun v hv => ?_, fun v hv => by cases hv⟩
          cases hv
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_or_eq_of_le h1 with h | rfl
          · exact h
          · exact absurd (by simp [hlt]) hc
      generalize hSd : (forIn (m := Id) [:2 ^ (ts.getD i default).l] ((none : Option Bool), ()) _) = S
      obtain ⟨S, rfl⟩ : ∃ S' : Option Bool × Unit, S' = S := ⟨S, rfl⟩
      have hS : (S.1 = none → ∀ jf < 2 ^ (ts.getD i default).l, ∀ k, i ≤ k → k < J →
          (ents (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
            (ts.getD k default).at jf) ∧ S.1 ≠ some true := by
        rw [← hSd, Std.Legacy.Range.forIn_eq_forIn_range']
        refine phi_forIn_early' _ _ (fun jf => ∀ k, i ≤ k → k < J →
          (ents (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
            (ts.getD k default).at jf) _ (fun H jf hjf => H jf (List.mem_range'_1.2 ⟨Nat.zero_le _, by simp only [Std.Legacy.Range.size]; omega⟩)) ?_
        intro jf _
        generalize hKd : (forIn (m := Id) [i:J] ((none : Option Bool), ()) _) = KR
        obtain ⟨KR, rfl⟩ : ∃ K' : Option Bool × Unit, K' = KR := ⟨KR, rfl⟩
        have hK : (KR.1 = none → ∀ k, i ≤ k → k < J →
            (ents (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
              (ts.getD k default).at jf) ∧ KR.1 ≠ some true := by
          rw [← hKd, Std.Legacy.Range.forIn_eq_forIn_range']
          refine phi_forIn_early' _ _ (fun k =>
            (ents (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
              (ts.getD k default).at jf) _
            (fun H k hk1 hk2 => H k (List.mem_range'_1.2 ⟨hk1, by simp only [Std.Legacy.Range.size]; omega⟩)) ?_
          intro k _
          by_cases hc : (!(ents (ts.getD i default).src jf).toArray.getD
              (ts.getD k default).idx default == (ts.getD k default).at jf) = true
          · rw [ite_eq_left hc]; right; rfl
          · rw [ite_eq_right hc]
            left
            exact ⟨rfl, by simpa using hc⟩
        obtain ⟨o', u⟩ := KR
        cases o' with
        | none => exact Or.inl ⟨rfl, hK.1 rfl⟩
        | some r =>
          cases r
          · exact Or.inr rfl
          · exact absurd rfl hK.2
      obtain ⟨o'', u⟩ := S
      cases o'' with
      | none =>
        refine ⟨fun v hv => (by cases hv), fun v hv => ?_⟩
        cases hv
        refine ⟨⟨rfl, hJ.2.1, fun k hk jf hjf => ?_⟩, by dsimp only; omega⟩
        by_cases hki : k < i
        · exact hgood k hki jf hjf
        · have hsrc := hJ.2.2 k (by omega) hk
          have hlk := hl k i (by omega) hlt hsrc
          rw [hsrc]
          exact hS.1 rfl jf (hlk ▸ hjf) k (by omega) hk
      | some r =>
        refine ⟨fun v hv => ?_, fun v hv => by cases hv⟩
        cases hv
        exact ⟨fun hn => (by cases hn), hS.2⟩
    · rw [ite_eq_right hlt]
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · cases hv
        exact ⟨fun _ k hk => hgood k (by omega), by simp⟩
      · cases hv
  obtain ⟨o, n⟩ := R
  cases o with
  | none => exact hpost.1 rfl
  | some r =>
    cases r
    · change false = true at h
      cases h
    · exact absurd rfl hpost.2

/-- `eqW` at a coordinate-split index: the coordinate bit splits off. -/
theorem eqW_idxX (a b c : FE) (rest : List FE) (o R : ℕ) (ho : o < 8) :
    eqW (a :: b :: c :: rest) (o + 8 * R) =
      (if o / 4 = 1 then c else 1 - c) * eqW (a :: b :: rest) (o % 4 + 4 * R) := by
  simp only [eqW]
  have e1 : (o + 8 * R) % 2 = o % 2 := by omega
  have e2 : (o + 8 * R) / 2 % 2 = o / 2 % 2 := by omega
  have e3 : (o + 8 * R) / 2 / 2 % 2 = o / 4 := by omega
  have e4 : (o + 8 * R) / 2 / 2 / 2 = R := by omega
  have f1 : (o % 4 + 4 * R) % 2 = o % 2 := by omega
  have f2 : (o % 4 + 4 * R) / 2 % 2 = o / 2 % 2 := by omega
  have f3 : (o % 4 + 4 * R) / 2 / 2 = R := by omega
  rw [e1, e2, e3, e4, f1, f2, f3]
  ring

/-- The selector split of one entry list (entries with matrices below `8`). -/
theorem phiX_split (L : List Ent) (hL : ∀ e ∈ L, e.o < 8) (a b c : FE) (rest : List FE) :
    (L.map fun e ↦ e.c * eqW (a :: b :: c :: rest) e.idxX).sum =
      (1 + c) * (((L.filter fun e ↦ (e.o / 4 == 1) == false).map fun e ↦ { e with o := e.o % 4 }).map
          fun e ↦ e.c * eqW (a :: b :: rest) e.idx).sum +
        c * (((L.filter fun e ↦ (e.o / 4 == 1) == true).map fun e ↦ { e with o := e.o % 4 }).map
          fun e ↦ e.c * eqW (a :: b :: rest) e.idx).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have ih' := ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
    have hx : e.c * eqW (a :: b :: c :: rest) e.idxX =
        (if e.o / 4 = 1 then c else 1 + c) * (e.c * eqW (a :: b :: rest) ({ e with o := e.o % 4 } : Ent).idx) := by
      show e.c * eqW _ (e.o + 8 * (e.x + 2 ^ xVars * e.y)) = _ * (e.c * eqW _ (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y)))
      rw [eqW_idxX a b c rest e.o _ he, show (1 : FE) - c = 1 + c from rfl]
      split <;> ring
    rw [List.map_cons, List.sum_cons, ih', hx]
    by_cases h4 : e.o / 4 = 1
    · have h4' : (e.o / 4 == 1) = true := by simpa using h4
      rw [List.filter_cons_of_neg (by simp [h4']), List.filter_cons_of_pos (by simp [h4'])]
      simp only [List.map_cons, List.sum_cons, if_pos h4]
      ring
    · have h4' : (e.o / 4 == 1) = false := by simpa using h4
      rw [List.filter_cons_of_pos (by simp [h4']), List.filter_cons_of_neg (by simp [h4'])]
      simp only [List.map_cons, List.sum_cons, if_neg h4]
      ring

theorem phiX_sum_add {α : Type} (l : List α) (f g : α → FE) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem phiX_sum_mul {α : Type} (l : List α) (c : FE) (f : α → FE) :
    c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring


/-- The raw entries of a row at an iteration (the eight matrices). -/
def rawX (Q : Program) (lay : Lay) : TSrc → ℕ → List Ent
  | .row b t, jf => instEntsX Q lay (Q.inst b jf t)
  | .aux k r, j => auxRowEnts lay k r j

theorem phiX_rows (Q : Program) (lay : Lay) (pt : List FE) :
    PhiQFX Q lay pt = ((rowsOf Q lay).map fun s => ((List.range (2 ^ srcL Q lay s)).map fun jf =>
      ((rawX Q lay s jf).map fun e => e.c * eqW pt e.idxX).sum).sum).sum := by
  unfold PhiQFX entsX rowsOf auxEnts
  rw [phi_foldr_eq_sum (fun e : Ent => e.c * eqW pt e.idxX)]
  simp only [List.map_append, List.sum_append, phi_sum_flatMap, phi_insts, List.map_map,
    Function.comp_def, srcL, rawX]
  congr 1
  · apply congrArg
    apply List.map_congr_left
    intro b _
    exact phi_sum_comm _ _ _
  · apply congrArg
    apply List.map_congr_left
    intro k _
    exact phi_sum_comm _ _ _

/-- The coordinate-split entries have matrices below `8`. -/
theorem instEntsX_o (Q : Program) (lay : Lay) (i : Inst) : ∀ e ∈ instEntsX Q lay i, e.o < 8 := by
  intro e he
  simp only [instEntsX] at he
  split at he
  · simp only [List.mem_append] at he
    rcases he with ((((((he | he) | he) | he) | he) | he) | he) | he <;> (have := (lh_mem_tagE he).1; omega)
  · simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> (have := (lh_mem_tagE he).1; omega)
  · exact absurd he List.not_mem_nil
  · have := (lh_instEnts_mem Q lay i he).1; omega


theorem auxRowEnts_o' {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (k r j : ℕ) :
    ∀ e ∈ auxRowEnts lay k r j, e.o < 4 := by
  intro e he
  unfold auxRowEnts at he
  simp only [List.mem_flatMap] at he
  obtain ⟨op, hop, he⟩ := he
  rw [(lh_mem_tagE he).1]
  by_cases hk : k < lay.aux.length
  · by_cases hr : r < (lay.aux.getD k default).rows.length
    · exact ((lh_aux hlay hk).1 _ (lh_getD_mem _ hr) op hop).1
    · rw [K.fl_getD_ge _ _ _ (by omega)] at hop; exact absurd hop List.not_mem_nil
  · rw [K.fl_getD_ge lay.aux _ _ (by omega)] at hop; exact absurd hop List.not_mem_nil

theorem phiX_split_rows (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (a b c : FE) (rest : List FE) (src : TSrc)
    (jf : ℕ) :
    ((rawX Q lay src jf).map fun e ↦ e.c * eqW (a :: b :: c :: rest) e.idxX).sum =
      (1 + c) * ((srcEntsX Q lay false src jf).map fun e ↦ e.c * eqW (a :: b :: rest) e.idx).sum +
        c * ((srcEntsX Q lay true src jf).map fun e ↦ e.c * eqW (a :: b :: rest) e.idx).sum := by
  cases src with
  | row b' t => exact phiX_split _ (instEntsX_o Q lay _) a b c rest
  | aux k r =>
    have ho := auxRowEnts_o' hlay k r jf
    rw [show rawX Q lay (.aux k r) jf = auxRowEnts lay k r jf from rfl,
      phiX_split _ (fun e he ↦ by have := ho e he; omega) a b c rest]
    have h0 : ((auxRowEnts lay k r jf).filter fun e ↦ (e.o / 4 == 1) == false).map
        (fun e ↦ { e with o := e.o % 4 }) = auxRowEnts lay k r jf := by
      rw [List.filter_eq_self.mpr fun e he ↦ by
        have := ho e he; simp [show e.o / 4 = 0 by omega]]
      conv_rhs => rw [← List.map_id (auxRowEnts lay k r jf)]
      exact List.map_congr_left fun e he ↦ by
        have := ho e he; rw [Nat.mod_eq_of_lt this]; rfl
    have h1 : (auxRowEnts lay k r jf).filter (fun e ↦ (e.o / 4 == 1) == true) = [] :=
      List.filter_eq_nil_iff.mpr fun e he ↦ by have := ho e he; simp [show e.o / 4 = 0 by omega]
    simp only [srcEntsX, h0, h1, if_true, if_false, Bool.false_eq_true, List.map_nil]

theorem phiX_termSum_eq (Q : Program) (lay : Lay) (s : Bool) (t : CTerm) (pt : List FE)
    (hl : t.l = srcL Q lay t.src)
    (hg : ∀ jf < 2 ^ t.l, (srcEntsX Q lay s t.src jf).toArray.getD t.idx default = t.at jf) :
    K.termSum t pt = ((List.range (2 ^ srcL Q lay t.src)).map fun jf =>
      ((srcEntsX Q lay s t.src jf).getD t.idx default).c *
        eqW pt ((srcEntsX Q lay s t.src jf).getD t.idx default).idx).sum := by
  rw [phi_termSum, ← hl]
  congr 1
  apply List.map_congr_left
  intro jf hjf
  have hw : t.wAt jf = (t.at jf).c := rfl
  rw [K.termAt, hw, ← hg jf (List.mem_range.1 hjf), Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

theorem phiX_sum_keys (Q : Program) (lay : Lay) (s : Bool) (ts : List CTerm) (F : TSrc → ℕ → FE)
    (hkeys : ts.map (fun t => (t.src, t.idx)) = termKeysX Q lay s) :
    (ts.map fun t => F t.src t.idx).sum =
      ((rowsOf Q lay).map fun src => ((List.range (srcEntsX Q lay s src 0).length).map (F src)).sum).sum := by
  have : (ts.map fun t => F t.src t.idx) = (ts.map fun t => (t.src, t.idx)).map fun p => F p.1 p.2 := by
    rw [List.map_map]; rfl
  rw [this, hkeys, termKeysX, phi_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- A filtered tagged list's length. -/
theorem lhx_len_tag (s : Bool) (o x : ℕ) (l : List (ℕ × FE)) :
    ((tagE o x l).filter fun e ↦ (e.o / 4 == 1) == s).length = if (o / 4 == 1) == s then l.length else 0 := by
  induction l with
  | nil => simp [tagE]
  | cons p l ih =>
    simp only [tagE, List.map_cons, List.filter_cons] at ih ⊢
    by_cases h : ((o / 4 == 1) == s) = true <;> simp [h, ih]

theorem lhx_instEntsX_ne' (Q : Program) (lay : Lay) (i : Inst) (he2 : ∀ f h, i.row.op ≠ .e2 f h) :
    instEntsX Q lay i = instEnts Q lay i := by
  simp only [instEntsX]
  split
  · rename_i hop; exact absurd hop (he2 _ _)
  · rename_i hop; exact absurd hop (he2 _ _)
  · rename_i hop; exact absurd hop (he2 _ _)
  · rfl

/-- **A row's coordinate entry count does not depend on the iteration.** -/
theorem lhx_len (Q : Program) (lay : Lay) (s : Bool) (src : TSrc) (jf : ℕ) :
    (srcEntsX Q lay s src jf).length = (srcEntsX Q lay s src 0).length := by
  cases src with
  | aux k r =>
    cases s
    · simp only [srcEntsX, Bool.false_eq_true, if_false]
      exact (entCount_eq Q lay (.aux k r) jf).trans (entCount_eq Q lay (.aux k r) 0).symm
    · simp [srcEntsX]
  | row b t =>
    simp only [srcEntsX, List.length_map]
    have hrow : ∀ j, (Q.inst b j t).row = (Q.blk b).tpl.getD t default := fun _ ↦ rfl
    by_cases he : ∃ f hh, ((Q.blk b).tpl.getD t default).op = .e2 f hh
    · obtain ⟨f, hh, hop⟩ := he
      have hop' : ∀ j, (Q.inst b j t).row.op = .e2 f hh := fun j ↦ hop
      cases hh <;> cases f <;>
        simp only [instEntsX, hop', hrow, hop, List.filter_append, List.length_append, lhx_len_tag, Lay.argEnts,
          Lay.resEnts, fl_cellEnts_length, List.filter_nil, List.length_nil, hrow]
    · have he2 : ∀ j, ∀ f hh, (Q.inst b j t).row.op ≠ .e2 f hh := fun j f hh h' ↦ he ⟨f, hh, h'⟩
      have hlo : ∀ j, ∀ e ∈ instEnts Q lay (Q.inst b j t), e.o < 4 := fun j e he ↦ (lh_instEnts_mem Q lay _ he).1
      rw [lhx_instEntsX_ne' Q lay _ (he2 jf), lhx_instEntsX_ne' Q lay _ (he2 0)]
      cases s
      · rw [List.filter_eq_self.mpr fun e he ↦ by have := hlo jf e he; simp [show e.o / 4 = 0 by omega],
          List.filter_eq_self.mpr fun e he ↦ by have := hlo 0 e he; simp [show e.o / 4 = 0 by omega]]
        exact (entCount_eq Q lay (.row b t) jf).trans (entCount_eq Q lay (.row b t) 0).symm
      · rw [List.filter_eq_nil_iff.mpr fun e he ↦ by have := hlo jf e he; simp [show e.o / 4 = 0 by omega],
          List.filter_eq_nil_iff.mpr fun e he ↦ by have := hlo 0 e he; simp [show e.o / 4 = 0 by omega]]

theorem phiX_row_swap (Q : Program) (lay : Lay) (s : Bool) (pt : List FE) (src : TSrc) :
    ((List.range (srcEntsX Q lay s src 0).length).map fun i => ((List.range (2 ^ srcL Q lay src)).map fun jf =>
      ((srcEntsX Q lay s src jf).getD i default).c * eqW pt ((srcEntsX Q lay s src jf).getD i default).idx).sum).sum =
    ((List.range (2 ^ srcL Q lay src)).map fun jf =>
      ((srcEntsX Q lay s src jf).map fun e => e.c * eqW pt e.idx).sum).sum := by
  rw [phi_sum_comm (srcEntsX Q lay s src 0).length (2 ^ srcL Q lay src) fun i jf =>
      ((srcEntsX Q lay s src jf).getD i default).c * eqW pt ((srcEntsX Q lay s src jf).getD i default).idx]
  apply congrArg
  apply List.map_congr_left
  intro jf _
  rw [← lhx_len Q lay s src jf]
  exact phi_sum_getD (srcEntsX Q lay s src jf) fun e => e.c * eqW pt e.idx

/-- **One coordinate's fast evaluator** is its entries' sparse sum. -/
theorem phiX_coord (Q : Program) (lay : Lay) (s : Bool)
    (hc : PhiCache.okBX Q lay s ⟨(deriveTermsX Q lay s).toList, K.compileT (deriveTermsX Q lay s)⟩ = true)
    (pt : List FE) (hpt : pt.length = phiVars) :
    PhiQC ⟨(deriveTermsX Q lay s).toList, K.compileT (deriveTermsX Q lay s)⟩ pt =
      ((rowsOf Q lay).map fun src => ((List.range (2 ^ srcL Q lay src)).map fun jf =>
        ((srcEntsX Q lay s src jf).map fun e => e.c * eqW pt e.idx).sum).sum).sum := by
  set ts := deriveTermsX Q lay s
  unfold PhiCache.okBX at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.toArray_toList] at hc
  obtain ⟨⟨hkeys, hall⟩, hchk⟩ := hc
  have hl : ∀ t ∈ ts.toList, t.l = srcL Q lay t.src := fun t ht ↦ (hall t ht).1
  have hwf : ∀ t ∈ ts, K.TermWF t := fun t ht ↦ phi_termWF t (hall t (Array.mem_toList_iff.2 ht)).2
  have hg := phi_checkTermsG (srcEntsX Q lay s) ts
    (fun k k' hk hk' hs ↦ by rw [hl _ (phi_getD_mem _ k hk), hl _ (phi_getD_mem _ k' hk'), hs]) hchk
  show K.evalC (K.compileT ts) pt = _
  rw [K.compileT_eq ts hwf pt hpt]
  rw [List.map_congr_left fun t ht ↦ phiX_termSum_eq Q lay s t pt (hl t ht) (by
    obtain ⟨k, hk, rfl⟩ := phi_mem_getD _ t ht
    exact hg k hk)]
  rw [phiX_sum_keys Q lay s _ (fun src i ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
      ((srcEntsX Q lay s src jf).getD i default).c * eqW pt ((srcEntsX Q lay s src jf).getD i default).idx).sum)
    hkeys]
  simp only [phiX_row_swap]


/-- **Statement 13: the fast evaluator is `Φ_Q` with the third selector bit** (E2AC-DES §6): on a checked layout
and a checked cache, at every point of `phiVarsX` coordinates. Owner **E2F-Q**. -/
theorem PhiQCX_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (hc : (cacheWX Q lay).okB Q lay = true)
    (pt : List FE) (hpt : pt.length = phiVarsX) :
    PhiQCX (cacheWX Q lay) pt = PhiQFX Q lay pt := by
  obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, pt = a :: b :: c :: rest := by
    match pt, hpt with
    | a :: b :: c :: rest, _ => exact ⟨a, b, c, rest, rfl⟩
  have hrest : (a :: b :: rest).length = phiVars := by
    simp only [List.length_cons, phiVarsX, phiVars] at hpt ⊢; omega
  have hc0 := (Bool.and_eq_true _ _).mp hc
  unfold PhiQCX
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append]
  rw [show (cacheWX Q lay).c0 = ⟨(deriveTermsX Q lay false).toList, K.compileT (deriveTermsX Q lay false)⟩ from rfl,
    show (cacheWX Q lay).c1 = ⟨(deriveTermsX Q lay true).toList, K.compileT (deriveTermsX Q lay true)⟩ from rfl,
    phiX_coord Q lay false hc0.1 _ hrest, phiX_coord Q lay true hc0.2 _ hrest, phiX_rows]
  simp only [phiX_split_rows Q lay hlay a b c rest, phiX_sum_add, ← phiX_sum_mul]

end Lvm.Typed

end ScopeLvmWiringX

section ScopeLvm6LayI
-- New for lvm6 (WP LAY): the node circuit's layout under PHI-decision R2 (`cell(x) = x`) and R3 (uniform
-- instance blocks). A layout solver beside `mkLayD`; its result is a `Lay`, checked by `Lay.okB Q`.



/-!
# The instance layout `mkLayI` (PHI-decision R2, R3)

`mkLayD` splits each block's slots and words into binary chunks, largest first, so the repeated gadget instances
(the 24 Keccak layer checks) land at unrelated places. `mkLayI` lays a program of glue blocks (`dims = []`, the
builder's unrolled programs) by two rules:

* **R2, `cell(x) = x`.** The constraint rows of a block take increasing slots (LAY4: per-block first fit,
  below). A row's `K` results take the words
  `wb + 2x` and `wb + 2x + 1` of the last constraint row's slot `x` (an `E2` twin pair: the first row is the
  constraint row, the second has no slot). So every twin's `W` entries are `(3, x, wb + 2x, 1)` and
  `(3, x, wb + 2x + 1, X)`: one affine rule for the whole program (a closed-form prefix sum in `V`). A check-only
  slot leaves its two words unused (a dummy cell).
* **R3, instance classes.** An `IMark` names the program rows `[lo, hi)` as one instance of class `cls` (one
  generator call). The instances of a class are consecutive in program order; instance `j` of a class of `n`
  takes the slots `xb + j·2^a + i` (`2^a` ≥ its constraint rows, `xb` a multiple of `2^(a + ⌈log₂ n⌉)`), so by R2
  its words are `yb + j·2^b + w` with `yb = wb + 2xb`, `b = a + 1`. A mark's anchors (`subs`) start its later
  parts at slot offsets common to the class (layer 0's first-claim prefix is not the other layers' prefix, and
  without the anchor it would shift layer 0's whole body). An entry inside an instance then depends on `j`
  only through `xb + j·2^a`, `yb + j·2^b`, and `Φ_Q` sums a class as one template (`Lvm6PhiCls`).
* **Loop blocks** (LAY3: season 1's `Q_link`/`Q_sig` loops, `dims ≠ []`, `2^l` iterations): one constraint
  chunk, rank `r` at iteration `jf` at slot `xb + r·2^l + jf` (`xb` aligned to `2^(l + ⌈log₂ nc⌉)`, above the
  glue slots), its committed `K` results in binary chunks of ranks (`chunksOf`), rank `k` of a chunk at word
  `base + (k − s0)·2^l + jf` (each chunk an aligned committed item). `LGeom` records the geometry for `Φ_Q`'s loop
  classes (`Lvm6PhiCls.LCls`). A static `readd` (QLT) is an alias; any other `readd` (the caps') is committed
  (the mini-bus proves it), as in `mkLayD`.
* **Multi-part instances** (LAY3, lever A5): `IMark.ext` lists further row ranges of the same instance, later in
  program order (CC8's glue step `colsGW` for position `k` after `valAtW`'s instance `k`); they are the
  instance's later parts, at the class's common part offsets, so their reads of the earlier part's words are the
  instance's own words.
* **Auxiliary blocks** (the PoW rows): `auxCls k` puts aux block `k` (with its word region `k`) in a class; its rows
  take slots `xb + j·2^a + r` above the program's, its free words `yb + j·2^b + w` in the committed region.

The committed region holds the twin words `[wb, wb + 2^t)`, the auxiliary word regions and the committed inputs
(each item a power of two, aligned, `packSeq`); the virtual inputs and the word `1` lie above it, as in `mkLayD`.
`CGeom` records each class's geometry for the class table of `Φ_Q`. The solver is not trusted: `Lay.okB Q`
checks the result, and the class table's guard (`Lvm6.Phi.clsOkB`) checks the geometry against the entries.

**HARs.** Nothing here touches a generator or a program: `Q` is the same, only the words and slots move. Every
HAR speaks of cells (`Mem`), so no HAR changes; the layout facts the wiring bridge needs are `Lay.okB Q` (as for
`mkLayD`).
-/

set_option autoImplicit false

namespace Lvm6.LayI

open Lvm.Loop Lvm.Typed

/-- **An instance mark**: the program's rows `[lo, hi)` (global template rows, blocks in order) are one
instance of class `cls`. -/
structure IMark where
  /-- The class. -/
  cls : ℕ
  /-- The first row. -/
  lo : ℕ
  /-- The row after the last. -/
  hi : ℕ
  /-- Anchors: the rows (in `(lo, hi)`, increasing) where the instance's parts after the first start. Part `k`
  of every instance of the class starts at the same slot offset (the largest constraint-row count of the earlier
  parts over the instances), so a part that differs between instances does not shift the parts after it. -/
  subs : List ℕ := []
  /-- LAY3: further row ranges `[lo', hi')` of the instance (after `hi`, increasing), each one more part. -/
  ext : List (ℕ × ℕ) := []
  deriving Repr, Inhabited, BEq

/-- **A class's geometry**: instance `j < n` at the slots `xb + j·2^a + i` (`i < 2^a`) and the words
`yb + j·2^b + w` (`w < 2^b`). -/
structure CGeom where
  /-- The first slot. -/
  xb : ℕ
  /-- `log₂` of the slot stride. -/
  a : ℕ
  /-- The first word. -/
  yb : ℕ
  /-- `log₂` of the word stride. -/
  b : ℕ
  /-- The instances. -/
  n : ℕ
  deriving Repr, Inhabited, BEq, DecidableEq

/-- **The geometry is aligned and fits**: `xb`, `yb` are multiples of the class's region sizes, and the regions fit
`2^20 × 2^21` (the template evaluator's factorisation `eq(x_lo, i)·eq(x_mid, j)·eq(x_hi, ·)`). -/
def CGeom.okB (g : CGeom) : Bool :=
  g.xb % 2 ^ (g.a + clog2 g.n) == 0 && g.yb % 2 ^ (g.b + clog2 g.n) == 0 &&
    decide (g.xb + g.n * 2 ^ g.a ≤ 2 ^ xVars) && decide (g.yb + g.n * 2 ^ g.b ≤ 2 ^ yVars)

/-- **A loop block's geometry** (LAY3): block `blk`, `nc` constraint ranks, rank `r` at iteration `jf < 2^l`
at slot `xb + r·2^l + jf`; `dims` the loop dimensions (`dims.sum = l`, the first dimension lowest in `jf`). -/
structure LGeom where
  /-- The block. -/
  blk : ℕ
  /-- The first slot. -/
  xb : ℕ
  /-- `log₂` of the iterations. -/
  l : ℕ
  /-- The loop dimensions. -/
  dims : List ℕ
  /-- The constraint ranks. -/
  nc : ℕ
  deriving Repr, Inhabited, BEq

/-- The solver's result: the layout, the classes' geometries `(class, geometry)`, the twin words' base `wb`, the
program's slot extent and `log₂` of the committed region. -/
structure LayI where
  /-- The layout. -/
  lay : Lay
  /-- The classes' geometries. -/
  geo : List (ℕ × CGeom)
  /-- The twin words' base: a constraint row at slot `x` writes the words `wb + 2x`, `wb + 2x + 1`. -/
  wb : ℕ
  /-- The program's slot extent. -/
  slotsP : ℕ
  /-- `log₂` of the committed region. -/
  comLog : ℕ
  /-- LAY3: the loop blocks' geometries. -/
  loops : List LGeom := []
  deriving Inhabited

/-- Round `x` up to a multiple of `2^k`. -/
def alignUp (x k : ℕ) : ℕ := (x + 2 ^ k - 1) / 2 ^ k * 2 ^ k

/-- **First fit** (LAY4): the lowest start `x ≥ c` aligned to `2^al` with `[x, x + len)` free, in the free
intervals `free` (sorted, disjoint, below `top`; every slot from `top` up is free), scanning from interval `k0`.
Returns the start, the free intervals after the allocation, the new `top`, and the interval to scan from next. -/
def firstFit (free : Array (ℕ × ℕ)) (top c len al k0 : ℕ) : ℕ × Array (ℕ × ℕ) × ℕ × ℕ := Id.run do
  for k in [k0:free.size] do
    let (s, e) := free.getD k (0, 0)
    if c < e then
      let x := alignUp (max s c) al
      if x + len ≤ e then
        if x == s then
          if x + len == e then return (x, free.extract 0 k ++ free.extract (k + 1) free.size, top, k)
          else return (x, free.set! k (x + len, e), top, k)
        else
          if x + len == e then return (x, free.set! k (s, x), top, k + 1)
          else return (x, free.extract 0 k ++ #[(s, x), (x + len, e)] ++ free.extract (k + 1) free.size, top, k + 1)
  let x := alignUp (max top c) al
  let fr := if top < x then free.push (top, x) else free
  return (x, fr, x + len, fr.size)

/-- **The instance layout** of `Q` (glue blocks only, no `E` writers): R2 and R3 above, the marks sorted and
disjoint, a class's instances consecutive; `auxCls k` the class of auxiliary block `k` (aux block `k` uses word
region `k`); the committed region at least `2^comLogMin` words. -/
def mkLayI (Q : Program) (S : LSpec) (marks : List IMark) (auxCls : List (Option ℕ)) (comLogMin : ℕ) :
    Except String LayI := do
  let qb := Q.blocks.toArray
  let nB := qb.size
  if !(qb.all fun B ↦ B.tw .E == 0) then throw "mkLayI: an E writer"
  let isLoop (b : ℕ) : Bool := !(qb.getD b default).dims.isEmpty
  -- the program's rows in order: (block, template row, row)
  let mut rows : Array (ℕ × ℕ × Row) := #[]
  for b in [0:nB] do
    let tp := (qb.getD b default).tpl.toArray
    for t in [0:tp.size] do
      rows := rows.push (b, t, tp.getD t default)
  let nR := rows.size
  -- marks: sorted, disjoint, non-empty; a class's instances consecutive; every row in at most one part
  let ms := marks.toArray
  let nCls := (ms.foldl (fun (m : ℕ) (k : IMark) ↦ max m (k.cls + 1)) 0).max
    (auxCls.foldl (fun (m : ℕ) (o : Option ℕ) ↦ match o with | some c => max m (c + 1) | none => m) 0)
  let mut instIx : Array ℕ := #[]
  let mut cnt : Array ℕ := Array.replicate nCls 0
  let mut partMax : Array (Array ℕ) := Array.replicate nCls #[]
  let mut lastM : Array (Option ℕ) := Array.replicate nCls none
  -- the owner of each row: (mark, part)
  let mut own : Array (Option (ℕ × ℕ)) := Array.replicate nR none
  for k in [0:ms.size] do
    let m := ms.getD k default
    if !(m.lo < m.hi && m.hi ≤ nR) then throw s!"mkLayI: mark {k} empty or past the rows"
    if k > 0 && (ms.getD (k - 1) default).hi > m.lo then throw s!"mkLayI: marks {k - 1}, {k} overlap"
    match lastM.getD m.cls none with
    | some k' => if !(k' + 1 == k && (ms.getD k' default).hi == m.lo) then
        throw s!"mkLayI: class {m.cls}'s instances are not consecutive (mark {k})"
    | none => pure ()
    lastM := lastM.set! m.cls (some k)
    instIx := instIx.push (cnt.getD m.cls 0)
    cnt := cnt.set! m.cls (cnt.getD m.cls 0 + 1)
    -- the parts: `[lo, subs…, hi)`, then the `ext` ranges
    let cuts := m.lo :: m.subs ++ [m.hi]
    if !(List.range (cuts.length - 1)).all (fun i ↦ cuts.getD i 0 < cuts.getD (i + 1) 0) then
      throw s!"mkLayI: mark {k}'s anchors are not increasing inside it"
    let rgs : List (ℕ × ℕ) := (List.range (cuts.length - 1)).map (fun i ↦ (cuts.getD i 0, cuts.getD (i + 1) 0)) ++
      m.ext
    if !(m.ext.all fun e ↦ decide (e.1 < e.2 ∧ e.2 ≤ nR)) then throw s!"mkLayI: mark {k}'s ext ranges"
    if !(List.range rgs.length).all (fun i ↦ i == 0 || decide ((rgs.getD (i - 1) (0, 0)).2 ≤ (rgs.getD i (0, 0)).1))
      then throw s!"mkLayI: mark {k}'s parts are not increasing"
    for pi in [0:rgs.length] do
      let (lo, hi) := rgs.getD pi (0, 0)
      for g in [lo:hi] do
        if (own.getD g none).isSome then throw s!"mkLayI: row {g} in two parts (mark {k})"
        if isLoop (rows.getD g default).1 then throw s!"mkLayI: mark {k} holds a loop block's row {g}"
        own := own.set! g (some (k, pi))
    let pc := rgs.map fun (lo, hi) ↦
      ((List.range (hi - lo)).filter fun r ↦ Row.isCon (rows.getD (lo + r) default).2.2).length
    let pm := partMax.getD m.cls #[]
    if instIx.getD k 0 > 0 && pm.size != pc.length then throw s!"mkLayI: mark {k}'s parts differ from its class's"
    partMax := partMax.set! m.cls ((Array.range pc.length).map fun i ↦ max (pm.getD i 0) (pc.getD i 0))
  -- part `i`'s slot offset in its class's instances
  let partOff (c i : ℕ) : ℕ := ((partMax.getD c #[]).toList.take i).sum
  let aOf (c : ℕ) : ℕ := clog2 ((partMax.getD c #[]).toList.sum)
  -- slots (R2, R3) and word offsets `2x + k`; loop blocks' rows are laid below
  let mut slotOf : Array ℕ := Array.replicate nR 0
  let mut wordOf : Array ℕ := Array.replicate nR 0
  let mut xb : Array ℕ := Array.replicate nCls 0
  let mut placed : Array Bool := Array.replicate nCls false
  -- LAY4: per-block first fit. `Lay.okB` (`chunksCover`) wants each block's constraint rows at slots increasing
  -- with their rank, so a block keeps a cursor; a class's region (`n·2^a`, aligned to `2^(a + ⌈log₂ n⌉)`) and a
  -- loose row take the lowest free place at or after it, and the alignment gaps one block leaves are free for the
  -- blocks laid after it. A class's instances may straddle consecutive glue blocks (`toProgram` cuts glue at
  -- `2^16` rows), so the runs of consecutive glue blocks are laid whole, in program order, the run with the most
  -- rows first (then by position).
  let bStart : Array ℕ := K.psumA (qb.map fun B ↦ B.tpl.length) 0
  let mut runs : Array (Array ℕ) := #[]
  let mut run : Array ℕ := #[]
  for b in [0:nB] do
    if isLoop b then
      if !run.isEmpty then runs := runs.push run
      run := #[]
    else run := run.push b
  if !run.isEmpty then runs := runs.push run
  let rRows (rn : Array ℕ) : ℕ := rn.foldl (fun n b ↦ n + (qb.getD b default).tpl.length) 0
  let bord := (runs.qsort fun u v ↦ rRows u > rRows v || (rRows u == rRows v && u.getD 0 0 < v.getD 0 0)).flatMap id
  let mut free : Array (ℕ × ℕ) := #[]
  let mut top := 0
  -- the next slot of each (mark, part)
  let mut nxt : Std.HashMap (ℕ × ℕ) ℕ := {}
  for b in bord do
    let mut cur := 0
    let mut hint := 0
    let g0 := bStart.getD b 0
    for g in [g0:g0 + (qb.getD b default).tpl.length] do
      let (_, _, r) := rows.getD g default
      match own.getD g none with
      | some (k, pi) =>
        let m := ms.getD k default
        let a := aOf m.cls
        if !(placed.getD m.cls false) then
          let (x, fr, tp, h) := firstFit free top cur (cnt.getD m.cls 0 * 2 ^ a) (a + clog2 (cnt.getD m.cls 0)) hint
          free := fr
          top := tp
          hint := h
          xb := xb.set! m.cls x
          placed := placed.set! m.cls true
        cur := max cur (xb.getD m.cls 0 + cnt.getD m.cls 0 * 2 ^ a)
        if Row.isCon r then
          let base := xb.getD m.cls 0 + instIx.getD k 0 * 2 ^ a + partOff m.cls pi
          let s := nxt.getD (k, pi) base
          nxt := nxt.insert (k, pi) (s + 1)
          slotOf := slotOf.set! g s
      | none =>
        if Row.isCon r then
          let (x, fr, tp, h) := firstFit free top cur 1 0 hint
          free := fr
          top := tp
          hint := h
          slotOf := slotOf.set! g x
          cur := x + 1
  let xp := top
  let mut used := 0
  let mut lastSlot : Option ℕ := none
  for g in [0:nR] do
    let (b, t, r) := rows.getD g default
    if isLoop b then
      lastSlot := none
      continue
    if Row.isCon r then
      lastSlot := some (slotOf.getD g 0)
      used := 0
    let isAlias := match r.op, S.aliasOf b t with
      | .readd .., some _ => true
      | _, _ => false
    if r.writes == some .K && !isAlias then
      match lastSlot with
      | none => throw s!"mkLayI: a result before the first constraint row (row {g})"
      | some s =>
        if used ≥ 2 then throw s!"mkLayI: a third result at slot {s} (row {g})"
        wordOf := wordOf.set! g (2 * s + used)
        used := used + 1
  let slotsP := xp
  -- the loop blocks: constraint chunks above the glue slots (largest first), committed `K` rank chunks
  let mut lnc : Array ℕ := Array.replicate nB 0
  let mut lnk : Array ℕ := Array.replicate nB 0
  for b in [0:nB] do
    if isLoop b then
      let B := qb.getD b default
      let tp := B.tpl.toArray
      lnc := lnc.set! b (tp.foldl (fun n r ↦ if Row.isCon r then n + 1 else n) 0)
      let mut nk := 0
      for t in [0:tp.size] do
        let r := tp.getD t default
        if r.writes == some .K then
          match r.op, S.aliasOf b t with
          | .readd .., some _ => pure ()
          | _, _ => nk := nk + 1
      lnk := lnk.set! b nk
  let lsz (b : ℕ) : ℕ := (qb.getD b default).lsize + clog2 (lnc.getD b 0)
  let lord := ((List.range nB).filter fun b ↦ isLoop b && lnc.getD b 0 > 0).toArray.qsort
    fun a c ↦ lsz a > lsz c || (lsz a == lsz c && a < c)
  let mut lxb : Array ℕ := Array.replicate nB 0
  let mut xl := slotsP
  for b in lord do
    let x := alignUp xl (lsz b)
    lxb := lxb.set! b x
    xl := x + lnc.getD b 0 * 2 ^ (qb.getD b default).lsize
  let loops : List LGeom := lord.toList.map fun b ↦
    ⟨b, lxb.getD b 0, (qb.getD b default).lsize, (qb.getD b default).dims, lnc.getD b 0⟩
  -- the committed items: the twin words, the auxiliary word regions (per class one item), committed inputs
  let auxW := S.auxWords.toArray
  let ac := auxCls.toArray
  let mut aCnt : Array ℕ := Array.replicate nCls 0
  let mut aMaxW : Array ℕ := Array.replicate nCls 0
  let mut aJ : Array ℕ := #[]
  for k in [0:auxW.size] do
    match ac.getD k none with
    | some c =>
      aJ := aJ.push (aCnt.getD c 0)
      aCnt := aCnt.set! c (aCnt.getD c 0 + 1)
      aMaxW := aMaxW.set! c (max (aMaxW.getD c 0) (auxW.getD k 0))
    | none => aJ := aJ.push 0
  let inK := S.inK.toArray
  let laneOf (k : ℕ) : ℕ := S.inLanes.getD k 1
  let isCom (k : ℕ) : Bool := (inK.getD k (0, 0, .com)).2.2 == .com
  -- item ids: 0 twin words; 1 + c aux class c; 1 + nCls + k loose aux region k; then committed inputs
  let mut citems : Array (ℕ × ℕ × Bool) := #[(0, clog2 (2 * slotsP), false)]
  for c in [0:nCls] do
    if aCnt.getD c 0 > 0 then
      citems := citems.push (1 + c, clog2 (aMaxW.getD c 0) + clog2 (aCnt.getD c 0), false)
  for k in [0:auxW.size] do
    if (ac.getD k none).isNone then citems := citems.push (1 + nCls + k, clog2 (auxW.getD k 0), false)
  let inId (k l : ℕ) : ℕ := 1 + nCls + auxW.size + 64 * k + l
  let mut vitems : Array (ℕ × ℕ × Bool) := #[]
  for k in [0:inK.size] do
    let (lo, hi, _) := inK.getD k (0, 0, .com)
    let ls := laneOf k
    for l in [0:max ls 1] do
      let it := (inId k l, clog2 ((hi - lo) / max ls 1), false)
      if isCom k then citems := citems.push it else vitems := vitems.push it
  let oneId := inId inK.size 0
  vitems := vitems.push (oneId, 0, false)
  -- LAY3: the loop blocks' committed `K` rank chunks (item `loopId b c`)
  let loopId (b c : ℕ) : ℕ := inId (inK.size + 1 + b) c
  for b in lord do
    let l := (qb.getD b default).lsize
    for (c, (_, n)) in (chunksOf (lnk.getD b 0)).zipIdx.map (fun (x, i) ↦ (i, x)) do
      citems := citems.push (loopId b c, l + clog2 n, false)
  let (cbase, cext) := packSeq citems
  let comLog := max comLogMin (clog2 cext)
  let (vbase, _) := packSeq vitems
  let vb (i : ℕ) : ℕ := 2 ^ comLog + vbase.getD i 0
  let wb := cbase.getD 0 0
  let auxBase (k : ℕ) : ℕ := match ac.getD k none with
    | some c => cbase.getD (1 + c) 0 + aJ.getD k 0 * 2 ^ clog2 (aMaxW.getD c 0)
    | none => cbase.getD (1 + nCls + k) 0
  let inBase (k l : ℕ) : ℕ := if isCom k then cbase.getD (inId k l) 0 else vb (inId k l)
  -- the blocks: sources, constraint ranks, word chunks; the constraint chunks
  let stK := K.psumA (qb.map fun B ↦ B.tw .K * B.size) Q.nInK
  let stE := K.psumA (qb.map fun B ↦ B.tw .E * B.size) Q.nInE
  let mut blocks : Array BLay := #[]
  let mut xcs : Array XChunk := #[]
  let mut g := 0
  for b in [0:nB] do
    let B := qb.getD b default
    let tp := B.tpl.toArray
    if isLoop b then
      -- LAY3: a loop block (one constraint chunk, the committed ranks in binary chunks)
      let l := B.lsize
      let mut crL : Array (Option ℕ) := #[]
      let mut sKL : Array CSrc := #[]
      let mut nc := 0
      let mut nk := 0
      for t in [0:tp.size] do
        let r := tp.getD t default
        crL := crL.push (if Row.isCon r then some nc else none)
        if Row.isCon r then nc := nc + 1
        if r.writes == some .K then
          match r.op, S.aliasOf b t with
          | .readd .., some tg => sKL := sKL.push (.alias tg)
          | _, _ =>
            sKL := sKL.push (.slot nk)
            nk := nk + 1
      let chL : List RChunk := (chunksOf nk).zipIdx.map fun ((s0, n), c) ↦ ⟨s0, n, [cbase.getD (loopId b c) 0]⟩
      if nc > 0 then xcs := xcs.push ⟨b, l, 0, nc, lxb.getD b 0⟩
      blocks := blocks.push ⟨B.dims, stK.getD b 0, stE.getD b 0, B.tw .K, B.tw .E, sKL.toList, [], chL, [],
        crL.toList⟩
      g := g + tp.size
      continue
    let mut cr : Array (Option ℕ) := #[]
    let mut sK : Array CSrc := #[]
    let mut ch : Array RChunk := #[]
    let mut ncon := 0
    let mut nk := 0
    let mut xr0 := 0
    let mut xbs := 0
    let mut xn := 0
    let mut cs0 := 0
    let mut cbw := 0
    let mut cn := 0
    for t in [0:tp.size] do
      let r := tp.getD t default
      if Row.isCon r then
        cr := cr.push (some ncon)
        let s := slotOf.getD g 0
        if xn > 0 && xbs + xn == s then xn := xn + 1
        else
          if xn > 0 then xcs := xcs.push ⟨b, 0, xr0, xn, xbs⟩
          xr0 := ncon
          xbs := s
          xn := 1
        ncon := ncon + 1
      else cr := cr.push none
      if r.writes == some .K then
        match r.op, S.aliasOf b t with
        | .readd .., some tg => sK := sK.push (.alias tg)
        | _, _ =>
          sK := sK.push (.slot nk)
          let w := wb + wordOf.getD g 0
          if cn > 0 && cbw + cn == w then cn := cn + 1
          else
            if cn > 0 then ch := ch.push ⟨cs0, cn, [cbw]⟩
            cs0 := nk
            cbw := w
            cn := 1
          nk := nk + 1
      g := g + 1
    if xn > 0 then xcs := xcs.push ⟨b, 0, xr0, xn, xbs⟩
    if cn > 0 then ch := ch.push ⟨cs0, cn, [cbw]⟩
    blocks := blocks.push ⟨B.dims, stK.getD b 0, stE.getD b 0, B.tw .K, B.tw .E, sK.toList, [], ch.toList, [],
      cr.toList⟩
  -- the auxiliary blocks on their word regions; their slots above the program's
  let aux := (S.auxOf auxBase).toArray
  if !ac.isEmpty && aux.size != auxW.size then throw "mkLayI: aux blocks and word regions differ"
  let mut aRows : Array ℕ := Array.replicate nCls 0
  for k in [0:aux.size] do
    match ac.getD k none with
    | some c =>
      let A := aux.getD k default
      if A.l != 0 then throw s!"mkLayI: aux block {k} of a class is looped"
      aRows := aRows.set! c (max (aRows.getD c 0) A.rows.length)
    | none => pure ()
  let mut axb : Array (Option ℕ) := Array.replicate nCls none
  let mut xq := xl
  for k in [0:aux.size] do
    let A := aux.getD k default
    match ac.getD k none with
    | some c =>
      let a := clog2 (aRows.getD c 0)
      if (axb.getD c none).isNone then
        let x := alignUp xq (a + clog2 (aCnt.getD c 0))
        xq := x + aCnt.getD c 0 * 2 ^ a
        axb := axb.set! c (some x)
      let base := (axb.getD c none).getD 0
      if A.rows.length > 0 then xcs := xcs.push ⟨nB + k, 0, 0, A.rows.length, base + aJ.getD k 0 * 2 ^ a⟩
    | none =>
      if A.rows.length > 0 then
        let x := alignUp xq A.l
        xcs := xcs.push ⟨nB + k, A.l, 0, A.rows.length, x⟩
        xq := x + A.rows.length * 2 ^ A.l
  let xsS := xcs.qsort fun a b ↦ a.base < b.base
  -- input regions, the word `1`, the word regions
  let inp : List DReg := (List.range inK.size).map fun k ↦
    let (lo, hi, _) := inK.getD k (0, 0, .com)
    if laneOf k ≤ 1 then ⟨.K, lo, hi - lo, [inBase k 0], 1, []⟩
    else
      let lb := (List.range (laneOf k)).map fun l ↦ inBase k l
      ⟨.K, lo, hi - lo, [lb.headD 0], laneOf k, lb⟩
  let mut ys : Array YReg := #[]
  for k in [0:inK.size] do
    let (lo, hi, src) := inK.getD k (0, 0, .com)
    if !isCom k then
      for l in [0:max (laneOf k) 1] do
        ys := ys.push ⟨inBase k l, clog2 ((hi - lo) / max (laneOf k) 1), src⟩
  ys := ys.push ⟨vb oneId, 0, .one⟩
  let ysS := #[(⟨0, comLog, .com⟩ : YReg)] ++ ys.qsort fun a b ↦ a.base < b.base
  -- the classes' geometries: program classes (`yb = wb + 2xb`, `b = a + 1`), then auxiliary classes
  let mut geo : Array (ℕ × CGeom) := #[]
  for c in [0:nCls] do
    if cnt.getD c 0 > 0 then
      geo := geo.push (c, ⟨xb.getD c 0, aOf c, wb + 2 * xb.getD c 0, aOf c + 1, cnt.getD c 0⟩)
    else if aCnt.getD c 0 > 0 then
      geo := geo.push (c, ⟨(axb.getD c none).getD 0, clog2 (aRows.getD c 0), cbase.getD (1 + c) 0,
        clog2 (aMaxW.getD c 0), aCnt.getD c 0⟩)
  let lay : Lay := ⟨Q.nInK, Q.nInE, inp, [], blocks.toList, aux.toList, xsS.toList, vb oneId, ysS.toList, S.cst⟩
  return ⟨lay, geo.toList, wb, slotsP, comLog, loops⟩

end Lvm6.LayI

end ScopeLvm6LayI

section ScopeLvmTypedX
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §1.2, §6 statement 11): the typed backend's circuit theorem with
-- `E2` twin rows. Frozen on day 0; proofs E2F-Q's.





-- ===== merged from `LvmLoopE2` (VQ module merge: `LvmLoopE2.lean` removed) =====
section
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §6 statement 10, "`Ty.E2` in LoopIR", renamed "the `E2` rows in
-- LoopIR" with E2F-LEAD's approval of the twin-row design, 2026-11-13).

/-!
# The `E2` rows of LoopIR

Statement 10 of E2AC-DES §6 asks for a 2-word cell type `Ty.E2` and `interp_unique` restated with it. lvm2 E2F
realises the 2-word cell without a third memory (`LvmLoopIR`, `Op.e2`): an `E2` value is the pair of `K` cells
`(c, c + 1)` written by a twin pair of adjacent template rows `e2 f false`, `e2 f true` with the same operands
(`Program.twinsOk`). So `Ty`, the memories, the clocks and the interpreter's state are roll 11's, and
**`Program.interp_unique` holds with `E2` rows under its unchanged statement** (`LvmLoopInterp`; its proof has the
`e2` case).

* **`e2Pair_of_holds`** (statement 10): on a memory where every row relation holds, the two cells of a twin pair
  are the `E2` value `f(a)` of its operands.
* `inst_mem_insts`: the closed-form instance of an in-range `(b, jf, t)` is an instance of the program.
-/

namespace Lvm.Loop

/-! ## The twin check -/

theorem twin?_some {o o' : Op} (h : o.twin? = some o') : ∃ f, o = .e2 f false ∧ o' = .e2 f true := by
  unfold Op.twin? at h
  split at h
  · exact ⟨_, rfl, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

theorem twin?_e2 (f : E2Fn) : (Op.e2 f false).twin? = some (.e2 f true) := rfl

theorem default_op : (default : Row).op = .assert0 := rfl

/-- **The twin check at a first row**: an `e2 f false` row is followed by `e2 f true` with its operands and
result memory. -/
theorem twinsTpl_lo : ∀ (l : List Row), twinsTpl l = true → ∀ (t : Nat) (f : E2Fn),
    (l.getD t default).op = .e2 f false →
    t + 1 < l.length ∧ (l.getD (t + 1) default).op = .e2 f true ∧
      (l.getD (t + 1) default).args = (l.getD t default).args ∧
      (l.getD (t + 1) default).ty = (l.getD t default).ty
  | [], _, t, f, hop => by simp [default_op] at hop
  | [r], h, t, f, hop => by
    rcases t with _ | t
    · simp only [List.getD_cons_zero] at hop
      simp [twinsTpl, hop, twin?_e2] at h
    · simp [default_op] at hop
  | r :: r' :: rs, h, t, f, hop => by
    unfold twinsTpl at h
    rcases hr : r.op.twin? with _ | o
    · rw [hr] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hop, twin?_e2] at hr; exact absurd hr (by simp)
      · obtain ⟨h1, h2, h3, h4⟩ := twinsTpl_lo (r' :: rs) h.2 t f (by simpa using hop)
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    · rw [hr] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨ho, ha⟩, hty⟩, hrs⟩ := h
      obtain ⟨g, hg, rfl⟩ := twin?_some hr
      rcases t with _ | _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hg] at hop; injection hop with hf; subst hf
        exact ⟨by simp, by simpa using ho, by simpa using ha, by simpa using hty⟩
      · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
        rw [ho] at hop; simp at hop
      · obtain ⟨h1, h2, h3, h4⟩ := twinsTpl_lo rs hrs t f (by simpa using hop)
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

/-- **The twin check at a second row**: an `e2 f true` row follows an `e2 f false` row. -/
theorem twinsTpl_hi : ∀ (l : List Row), twinsTpl l = true → ∀ (t : Nat) (f : E2Fn),
    (l.getD t default).op = .e2 f true → 0 < t ∧ (l.getD (t - 1) default).op = .e2 f false
  | [], _, t, f, hop => by simp [default_op] at hop
  | [r], h, t, f, hop => by
    rcases t with _ | t
    · simp only [List.getD_cons_zero] at hop
      simp [twinsTpl, hop, Op.isHi, Op.twin?] at h
    · simp [default_op] at hop
  | r :: r' :: rs, h, t, f, hop => by
    unfold twinsTpl at h
    rcases hr : r.op.twin? with _ | o
    · rw [hr] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hop
        simp [hop, Op.isHi] at h
      · obtain ⟨h1, h2⟩ := twinsTpl_hi (r' :: rs) h.2 t f (by simpa using hop)
        refine ⟨by omega, ?_⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simpa using h2
    · rw [hr] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨ho, -⟩, -⟩, hrs⟩ := h
      obtain ⟨g, hg, rfl⟩ := twin?_some hr
      rcases t with _ | _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hg] at hop; simp at hop
      · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
        rw [ho] at hop; injection hop with hf; subst hf
        exact ⟨by omega, by simpa using hg⟩
      · obtain ⟨h1, h2⟩ := twinsTpl_hi rs hrs t f (by simpa using hop)
        refine ⟨by omega, ?_⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simpa using h2

namespace Program

variable (Q : Program)

/-- The twin check of the program at a block. -/
theorem twinsTpl_blk (htw : Q.twinsOk = true) {b : Nat} (hb : b < Q.blocks.length) : twinsTpl (Q.blk b).tpl = true := by
  simp only [twinsOk, List.all_eq_true] at htw
  apply htw
  simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  exact List.getElem_mem hb

/-- The closed-form instance of a block, loop index and template row in range is an instance of the program. -/
theorem inst_mem_insts {b jf t : Nat} (hb : b < Q.blocks.length) (hjf : jf < (Q.blk b).size)
    (ht : t < (Q.blk b).tpl.length) : Q.inst b jf t ∈ Q.insts :=
  (Q.mem_insts _).2 ⟨b, hb, jf, hjf, t, ht, rfl⟩

/-- **Statement 10: an `E2` value is two `K` cells.** With the program check and the twin check, on a memory where
every row relation holds, the twin pair at `(b, jf, t)` (`t` the first row) writes the cells `c`, `c + 1`
(`c` its `K` clock) holding the `E2` value of `f` at its operands. Owner **E2F-Q**. -/
theorem e2Pair_of_holds (hwf : Q.wf = true) (htw : Q.twinsOk = true) (M : Mem) (hH : Q.Holds M)
    {b jf t : Nat} (hb : b < Q.blocks.length) (hjf : jf < (Q.blk b).size) (ht : t < (Q.blk b).tpl.length)
    {f : E2Fn} (hop : ((Q.blk b).tpl.getD t default).op = .e2 f false) :
    (⟨M.k (Q.inst b jf t).ck, M.k ((Q.inst b jf t).ck + 1)⟩ : FE2) =
      f.val fun o => (M.arg (Q.inst b jf t) o).c₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := twinsTpl_lo _ (Q.twinsTpl_blk htw hb) t f hop
  have hok := Q.instOk_of_mem hwf (Q.inst_mem_insts hb hjf ht)
  have hty : ((Q.blk b).tpl.getD t default).ty = .K := by
    have h := hok.typeOk
    change ((Q.blk b).tpl.getD t default).typeOk = true at h
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  -- the twin's clock is the next `K` cell
  have hck : (Q.inst b jf (t + 1)).ck = (Q.inst b jf t).ck + 1 := by
    have hw : ((Q.blk b).tpl.getD t default).w .K = 1 := by
      unfold Row.w Row.writes; rw [hop]; simp only [hty, if_true]
    have hr : (Q.blk b).rank .K (t + 1) = (Q.blk b).rank .K t + ((Q.blk b).tpl.getD t default).w .K := by
      simp only [Block.rank, List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        Option.getD_some, Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [Program.inst]
    rw [hr, hw]; omega
  have hargs : ∀ o, M.arg (Q.inst b jf (t + 1)) o = M.arg (Q.inst b jf t) o := by
    intro o
    simp only [Mem.arg, Inst.arg, Program.inst]
    rw [h3]
  have hd0 := hH _ (Q.inst_mem_insts hb hjf ht)
  have hd1 := hH _ (Q.inst_mem_insts hb hjf h1)
  change (match ((Q.blk b).tpl.getD t default).op with
    | _ => _) at hd0
  simp only [RowDef, Program.inst, hop] at hd0
  simp only [RowDef, Program.inst, h2] at hd1
  simp only [Mem.res, hty, h4, Inst.clock, Mem.rd] at hd0 hd1
  have e0 : M.k (Q.inst b jf t).ck = (f.val fun o => (M.arg (Q.inst b jf t) o).c₀).coord false :=
    congrArg FE.c₀ hd0
  have e1 : M.k (Q.inst b jf (t + 1)).ck = (f.val fun o => (M.arg (Q.inst b jf (t + 1)) o).c₀).coord true :=
    congrArg FE.c₀ hd1
  simp only [hargs, hck] at e1
  exact FE2.ext_coord (by rw [← e0]; rfl) (by rw [← e1]; rfl)

end Program

end Lvm.Loop
end
-- ===== end of `LvmLoopE2` =====

/-!
# The circuit theorem with `E2` rows (`holds_of_wiringX`)

`LvmTyped.holds_of_wiring` (roll 8) reads one relation in `E` per slot; with `E2` twin rows (`LvmLoopIR`) a slot
of a twin's first row carries both coordinates of the `E2` relation (`LvmWiringX.WiringRelX`).

* **`twin_of_wiringX`**: from the one slot of a twin pair's first row, **both** rows' relations (the two
  coordinates of the `E2` value; E2F-LEAD's condition 2). The twin check `Program.twinsOk` (decided, static; the
  layout check makes the first row a constraint row and the second none, `Row.isCon`) is the only structural fact
  it consumes besides the program and layout checks.
* **`holds_of_wiringX`** (statement 11): the coordinate-split relation at every slot and the mini-bus obligation
  give every row relation and every gated assertion on the memory read off the words.
* **`typed_soundX`**: then `Program.interp_unique` (unchanged statement): the memory is the interpreter's.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-! ## The entries at a slot -/

theorem lhx_ofK_add (a b : FK) : FE.ofK (a + b) = FE.ofK a + FE.ofK b := FE.ofKRingHom.map_add a b
theorem lhx_ofK_mul (a b : FK) : FE.ofK (a * b) = FE.ofK a * FE.ofK b := FE.ofKRingHom.map_mul a b

/-- An instance's coordinate-split entries lie at its slot, and it is a constraint row. -/
theorem lhx_instEntsX_slot (Q : Program) (lay : Lay) (i : Inst) {e : Ent} (he : e ∈ instEntsX Q lay i) :
    e.x = lay.slot i.blk i.t i.jf ∧ Row.isCon i.row = true := by
  simp only [instEntsX] at he
  split at he
  · rename_i hop
    refine ⟨?_, by simp only [Row.isCon, hop]⟩
    simp only [List.mem_append] at he
    rcases he with ((((((he | he) | he) | he) | he) | he) | he) | he <;> exact (lh_mem_tagE he).2.1
  · rename_i hop
    refine ⟨?_, by simp only [Row.isCon, hop]⟩
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> exact (lh_mem_tagE he).2.1
  · exact absurd he List.not_mem_nil
  · exact ⟨(lh_instEnts_mem Q lay i he).2.1, lh_instEnts_con Q lay i he⟩

/-- **At a constraint slot only its instance has entries** (`lh_ents_at` for the eight matrices). -/
theorem lhx_ents_at {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b t jf : ℕ}
    (hb : b < Q.blocks.length) (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true) (o : ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) =
      (instEntsX Q lay (Q.inst b jf t)).filter (·.o == o) := by
  have hother : ∀ b' < Q.blocks.length, ∀ jf' < 2 ^ (Q.blk b').lsize, ∀ t' < (Q.blk b').tpl.length,
      ¬ (b' = b ∧ jf' = jf ∧ t' = t) →
        (instEntsX Q lay (Q.inst b' jf' t')).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) = [] := by
    intro b' hb' jf' hjf' t' ht' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    obtain ⟨h2, hcon⟩ := lhx_instEntsX_slot Q lay _ he
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have := lh_slot_inj hlay hb' ht' hjf' hcon hb ht hjf hc (h2.symm.trans hp.2)
    exact hne ⟨this.1, this.2.2, this.2.1⟩
  have haux : (auxEnts lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact lh_aux_ne_slot hlay hb ht hjf hc e he hp.2
  rw [entsX, List.filter_append, haux, List.append_nil, List.filter_flatMap, phi_insts, List.flatMap_assoc]
  rw [lh_flatMap_single _ b _ hb ?_]
  · rw [List.flatMap_assoc, lh_flatMap_single _ jf _ hjf ?_]
    · rw [List.flatMap_map, lh_flatMap_single _ t _ ht ?_]
      · refine List.filter_congr fun e he ↦ ?_
        have h2 : e.x = lay.slot b t jf := (lhx_instEntsX_slot Q lay _ he).1
        simp only [h2, beq_self_eq_true, Bool.and_true]
      · intro t' ht' hne; exact hother b hb jf hjf t' ht' fun h ↦ hne h.2.2
    · intro jf' hjf' hne
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro t' ht'
      exact hother b hb jf' hjf' t' (List.mem_range.mp ht') fun h ↦ hne h.2.1
  · intro b' hb' hne
    rw [List.flatMap_assoc, List.flatMap_eq_nil_iff]
    intro jf' hjf'
    rw [List.flatMap_map, List.flatMap_eq_nil_iff]
    intro t' ht'
    exact hother b' hb' jf' (List.mem_range.mp hjf') t' (List.mem_range.mp ht') fun h ↦ hne h.1

theorem lhx_matZX_eq (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) :
    matZX Q lay o z x = lh_val z ((entsX Q lay).filter fun e ↦ e.o == o && e.x == x) :=
  phi_foldr_eq_sum (fun e : Ent ↦ e.c * FE.ofK (z e.y)) _

/-- The value of matrix `o` of an instance's entries. -/
abbrev lvX (Q : Program) (lay : Lay) (z : ℕ → FK) (i : Inst) (o : ℕ) : FE :=
  lh_val z ((instEntsX Q lay i).filter (·.o == o))

/-- **The relation at a constraint row's slot**, on its own entries. -/
theorem lhx_slot (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (h : WiringRelX Q lay z) {b t jf : ℕ}
    (hb : b < Q.blocks.length) (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true) :
    let i := Q.inst b jf t
    lvX Q lay z i 0 * lvX Q lay z i 1 + lvX Q lay z i 4 * lvX Q lay z i 5 + lvX Q lay z i 2 + lvX Q lay z i 3 = 0 ∧
      lvX Q lay z i 0 * lvX Q lay z i 5 + lvX Q lay z i 4 * lvX Q lay z i 1 +
        FE.ofK FK.x * (lvX Q lay z i 4 * lvX Q lay z i 5) + lvX Q lay z i 6 + lvX Q lay z i 7 = 0 := by
  have := h (lay.slot b t jf)
  simp only [relX0, relX1, lhx_matZX_eq, lhx_ents_at hlay hb ht hjf hc] at this
  exact this

/-- Roll 8's entries have matrices below `4`. -/
theorem lhx_val_hi (Q : Program) (lay : Lay) (z : ℕ → FK) (i : Inst) {o : ℕ} (ho : 4 ≤ o) :
    lh_val z ((instEnts Q lay i).filter (·.o == o)) = 0 := by
  rw [List.filter_eq_nil_iff.mpr fun e he hp ↦ by
    have := (lh_instEnts_mem Q lay i he).1
    simp only [beq_iff_eq] at hp; (clear * - o ho e this hp; omega)]
  rfl

/-- **Both rows of an `E2` twin pair hold from its one slot.** With the program and twin checks, on a checked
layout, with `z(one) = 1` and the coordinate-split relation, the first row `t` (`e2 f false`) and its twin `t + 1`
have their relations on the memory read off `z`. Owner **E2F-Q**. -/
theorem twin_of_wiringX (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (hlay : lay.Ok Q) (hone : z lay.one = 1) (h : WiringRelX Q lay z) {b jf t : ℕ} (hb : b < Q.blocks.length)
    (hjf : jf < (Q.blk b).size) (ht : t < (Q.blk b).tpl.length) {f : E2Fn}
    (hop : ((Q.blk b).tpl.getD t default).op = .e2 f false) :
    Q.RowDef (memOf lay z) (Q.inst b jf t) ∧ Q.RowDef (memOf lay z) (Q.inst b jf (t + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := twinsTpl_lo _ (Q.twinsTpl_blk htw hb) t f hop
  have htyOk := lh_wf_typeOk hwf hb ht
  simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at htyOk
  obtain ⟨⟨hlen, hallK⟩, hty⟩ := htyOk
  set M := memOf lay z with hM
  set i := Q.inst b jf t with hi
  have hopi : i.row.op = .e2 f false := hop
  -- the operands are `K` cells
  have hA : ∀ o < f.arity, FE.ofK (M.arg i o).c₀ = M.arg i o := by
    intro o ho
    have hmem : (i.row.args.getD o default) ∈ i.row.args := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o < i.row.args.length by
        change o < ((Q.blk b).tpl.getD t default).args.length; (clear * - o Q b t jf f hlen ho; omega)), Option.getD_some]
      exact List.getElem_mem _
    have hK : (i.row.args.getD o default).ty = .K :=
      beq_iff_eq.mp (List.all_eq_true.mp hallK _ (List.mem_map_of_mem (f := fun a : Addr ↦ a.ty) hmem))
    simp only [Mem.arg, Inst.arg, hK]; rfl
  -- the twin reads the same operands and writes the next `K` cell
  have hargs : ∀ o, M.arg (Q.inst b jf (t + 1)) o = M.arg i o := by
    intro o; simp only [hi, Mem.arg, Inst.arg, Program.inst]; rw [h3]
  have hck : (Q.inst b jf (t + 1)).ck = i.ck + 1 := by
    have hw : ((Q.blk b).tpl.getD t default).w .K = 1 := by
      unfold Row.w Row.writes; rw [hop]; simp only [hty, if_true]
    have hr : (Q.blk b).rank .K (t + 1) = (Q.blk b).rank .K t + ((Q.blk b).tpl.getD t default).w .K := by
      simp only [Block.rank, List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        Option.getD_some, Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [hi, Program.inst]
    rw [hr, hw]; (clear * - Q b jf t f; omega)
  have hres0 : M.res i = M.rd .K i.ck := by simp only [Mem.res]; rw [show i.row.ty = .K from hty]; rfl
  have hres1 : M.res (Q.inst b jf (t + 1)) = M.rd .K (i.ck + 1) := by
    simp only [Mem.res]; rw [show (Q.inst b jf (t + 1)).row.ty = .K from h4.trans hty, Inst.clock_K, hck]
  have hc : Row.isCon ((Q.blk b).tpl.getD t default) = true := by simp only [Row.isCon, hop]
  obtain ⟨R0, R1⟩ := lhx_slot Q lay z hlay h hb ht hjf hc
  simp only [lvX] at R0 R1
  rw [← hi] at R0 R1
  have hd0 : Q.RowDef M i ↔ M.res i = FE.ofK ((f.val fun o ↦ (M.arg i o).c₀).coord false) := by
    simp only [Program.RowDef, hopi]
  have hd1 : Q.RowDef M (Q.inst b jf (t + 1)) ↔
      M.res (Q.inst b jf (t + 1)) = FE.ofK ((f.val fun o ↦ (M.arg i o).c₀).coord true) := by
    have hop1 : (Q.inst b jf (t + 1)).row.op = .e2 f true := h2
    simp only [Program.RowDef, hop1, hargs]
  rw [hd0, hd1, hres1]
  cases f with
  | mul =>
    simp only [instEntsX, hopi, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      lh_argSum hone, lh_resSum hone, lh_cellSum hone, one_mul] at R0 R1
    simp only [E2Fn.arity] at hA
    simp only [E2Fn.val, E2Fn.opd, FE2.mul_def, FE2.add_def, FE2.coord_false, FE2.coord_true, Nat.mul_zero,
      Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, lhx_ofK_add, lhx_ofK_mul,
      hA 0 (by (clear * - Q b jf t; omega)), hA 1 (by (clear * - Q b jf t; omega)), hA 2 (by (clear * - Q b jf t; omega)), hA 3 (by (clear * - Q b jf t; omega)), hA 4 (by (clear * - Q b jf t; omega)), hA 5 (by (clear * - Q b jf t; omega))]
    exact ⟨lh_c2 R0, lh_c2 R1⟩
  | lin k k₀ k₁ =>
    simp only [instEntsX, hopi, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      lh_psum_append, lh_argSum hone, lh_resSum hone, lh_cellSum hone, lh_psum_one hone, one_mul, mul_zero,
      zero_mul] at R0 R1
    simp only [E2Fn.arity] at hA
    simp only [E2Fn.val, E2Fn.opd, FE2.mul_def, FE2.add_def, FE2.ofK, FE2.coord_false, FE2.coord_true,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, zero_mul, mul_zero, add_zero,
      lhx_ofK_add, lhx_ofK_mul, hA 0 (by (clear * - Q b jf t k k₀ k₁; omega)), hA 1 (by (clear * - Q b jf t k k₀ k₁; omega)), hA 2 (by (clear * - Q b jf t k k₀ k₁; omega)), hA 3 (by (clear * - Q b jf t k k₀ k₁; omega))]
    exact ⟨lh_c2 R0, lh_c2 R1⟩

/-- **One instance's relation and gated assertion from the coordinate-split wiring relation** (its `readd` case from
`hrd`; `holds_of_wiringX`'s step, also giving the non-`readd` rows without `ReaddOk`). -/
theorem rowDef_of_wiringX (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (hlay : lay.Ok Q) (hone : z lay.one = 1) (h : WiringRelX Q lay z) {i : Inst} (hi : i ∈ Q.insts)
    (hrd : ∀ lo m, i.row.op = .readd lo m → Q.RowDef (memOf lay z) i) :
    Q.RowDef (memOf lay z) i ∧ Program.RowAssert (memOf lay z) i := by
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
  by_cases he : ∃ f hh, (Q.inst b jf t).row.op = .e2 f hh
  · obtain ⟨f, hh, hop⟩ := he
    refine ⟨?_, by simp only [Program.RowAssert, hop]⟩
    cases hh
    · exact (twin_of_wiringX Q lay z hwf htw hlay hone h hb hjf ht hop).1
    · obtain ⟨hpos, hprev⟩ := twinsTpl_hi _ (Q.twinsTpl_blk htw hb) t f hop
      have := (twin_of_wiringX Q lay z hwf htw hlay hone h hb hjf (t := t - 1) (by (clear * - t Q b jf ht hpos; omega)) hprev).2
      rwa [Nat.sub_add_cancel hpos] at this
  · have he2 : ∀ f hh, (Q.inst b jf t).row.op ≠ .e2 f hh := fun f hh h' ↦ he ⟨f, hh, h'⟩
    refine lh_row_at Q lay z hwf hlay hone hb hjf ht hi (fun hc ↦ ?_) (fun lo m hop ↦ hrd lo m hop) he2
    obtain ⟨R0, -⟩ := lhx_slot Q lay z hlay h hb ht hjf hc
    simp only [lvX, lhx_instEntsX_ne' Q lay _ he2, lhx_val_hi Q lay z _ (le_refl 4),
      lhx_val_hi Q lay z _ (show 4 ≤ 5 by (clear * - Q b jf t; omega)), mul_zero, add_zero] at R0
    exact R0

/-- **Statement 11: the coordinate-split wiring relation is the program's relations** (E2AC-DES §1.2, §6): with
the program and twin checks, on a checked layout, with `z(one) = 1`, the coordinate-split relation at every slot
and the mini-bus obligation, every row relation and every gated assertion holds on the memory read off `z`.
Owner **E2F-Q**. -/
theorem holds_of_wiringX (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (hlay : lay.Ok Q) (hone : z lay.one = 1) (h : WiringRelX Q lay z) (hrd : ReaddOk Q (memOf lay z)) :
    Q.Holds (memOf lay z) ∧ Q.Asserts (memOf lay z) :=
  ⟨fun i hi ↦ (rowDef_of_wiringX Q lay z hwf htw hlay hone h hi (hrd _ hi)).1,
    fun i hi ↦ (rowDef_of_wiringX Q lay z hwf htw hlay hone h hi (hrd _ hi)).2⟩

/-- **The typed backend's circuit theorem with `E2` rows**: `holds_of_wiringX`, then `Program.interp_unique`. -/
theorem typed_soundX (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (inK : Array FK) (inE : Array FE) (hsz : inK.size = Q.nInK ∧ inE.size = Q.nInE) (hlay : lay.Ok Q)
    (hone : z lay.one = 1) (h : WiringRelX Q lay z) (hrd : ReaddOk Q (memOf lay z))
    (hin : Q.Inputs (memOf lay z) inK inE) (hinj : GInj (max (Q.cells .K) (Q.cells .E)))
    (hinb : (Q.interp inK inE).inb = true) :
    (memOf lay z).Agrees (Q.interpMem inK inE) (Q.cells .K) (Q.cells .E) ∧
      (Q.interp inK inE).ok = true := by
  obtain ⟨hH, hA⟩ := holds_of_wiringX Q lay z hwf htw hlay hone h hrd
  obtain ⟨hag, hiff⟩ := Q.interp_unique hwf inK inE hsz _ hin hH hinj hinb
  exact ⟨hag, hiff.mpr hA⟩

end Lvm.Typed

end ScopeLvmTypedX
