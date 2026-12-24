-- New for lvm6 (ST-4, STARTUP2 route (b)): `rowsK`, `phiChk`, `phiChk_ok` — the class table checked against `Q`'s rows.
import Lvm6VPhiChk
import Lvm6VPhiConsA
import Lvm6VPhiRowsQ

/-!
# `phiChk`: an untrusted class table checked against the rows

* `rowsK Q lay`: `Q`'s entries as (coefficient, index), one push per entry over the row instances through the layout's
  caches (`FLF`); **`rowsK_toList`**: on a checked layout, `((rowIs Q lay).flatMap (rowE Q lay)).map keyE`.
* **`phiChk Q lay P`**: `P.okB`, `P`'s entries on `Φ_Q`'s cube, and `cancelChk` of `P`'s entries against `rowsK`
  after the layout's inline set (`inlKO`, v4c R2: the plan on the keys, `stepKI` per key; `none`, so `false`, when a
  nonempty set is rejected; **`inlKO_rowsK`**: on a checked layout these are `entsE`'s keys).
* **`phiChk_ok`**: `lay.Ok Q → phiChk Q lay P = true → PhiOk P.eval Q lay`, for every `P` (`P` untrusted, e.g. embedded).
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- **`Q`'s entries as (coefficient, index)**, pushed row by row through the caches. -/
def rowsK (Q : Program) (lay : Lay) : Array (FE2 × ℕ) :=
  let G := K.FLF.ofLay Q lay
  (rowIs Q lay).foldl (fun a r => pushL keyE a (((rawXF G r.1 r.2).flatMap splitEnt).filter fun e => decide (e.o < 4)))
    (Array.mkEmpty 1700000)

theorem rowsK_toList (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    (rowsK Q lay).toList = ((rowIs Q lay).flatMap (rowE Q lay)).map keyE := by
  unfold rowsK
  rw [foldl_app _ (fun r => (rowE Q lay r).map keyE) (fun a r => by rw [pushL_toList, rowE, rawXF_eq Q lay hlay])]
  simp [List.map_flatMap]

/-- An entry from its key (`keyE`, `idx = o + 4·(x + 2^20·y)`). -/
def unkeyE (p : FE2 × ℕ) : EntT := ⟨p.2 % 4, p.2 / 4 % 2 ^ 20, p.2 / 4 / 2 ^ 20, p.1⟩

theorem unkeyE_keyE {e : EntT} (ho : e.o < 4) (hx : e.x < 2 ^ 20) : unkeyE (keyE e) = e := by
  obtain ⟨o, x, y, c⟩ := e
  simp only at ho hx
  have h1 : (o + 4 * (x + 2 ^ 20 * y)) % 4 = o := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
  have h2 : (o + 4 * (x + 2 ^ 20 * y)) / 4 = x + 2 ^ 20 * y := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ho, zero_add]
  have h3 : (x + 2 ^ 20 * y) % 2 ^ 20 = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h4 : (x + 2 ^ 20 * y) / 2 ^ 20 = y := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx, zero_add]
  simp only [unkeyE, keyE, Lvm6.Ty.EntT.idxE, xVars, h1, h2, h3, h4]

/-- The key of a decoded key is the key (no bounds needed). -/
theorem keyE_unkeyE (p : FE2 × ℕ) : keyE (unkeyE p) = p := by
  obtain ⟨c, k⟩ := p
  simp only [keyE, unkeyE, Lvm6.Ty.EntT.idxE, xVars]
  congr 1
  have h1 := Nat.mod_add_div (k / 4) (2 ^ 20)
  have h2 := Nat.mod_add_div k 4
  omega

/-- **One keyed entry after inlining** (v4c R2): dropped in a deleted slot, replaced by its word's form on a defined
word, else pushed unchanged. -/
@[inline] def stepKI (D : Array (Option Lvm6.Inl.LinF)) (S : Array Bool) (a : Array (FE2 × ℕ)) (k : FE2 × ℕ) :
    Array (FE2 × ℕ) :=
  let e := unkeyE k
  if S.getD e.x false then a
  else match D.getD e.y none with
    | none => a.push k
    | some f => pushL (fun q : ℕ × FK => keyE ⟨e.o, e.x, q.1, k.1 * FE2.ofK q.2⟩) a f

theorem stepKI_toList (D : Array (Option Lvm6.Inl.LinF)) (S : Array Bool) (a : Array (FE2 × ℕ))
    (k : FE2 × ℕ) : (stepKI D S a k).toList =
      a.toList ++ (Lvm6.Inl.substEnts (Lvm6.Inl.dOf D) (fun x => S.getD x false) [unkeyE k]).map keyE := by
  unfold stepKI Lvm6.Inl.substEnts
  dsimp only
  by_cases hs : S.getD (unkeyE k).x false = true
  · simp only [hs, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true, List.filter_nil,
      List.flatMap_nil, List.map_nil, List.append_nil]
  · have hs' : S.getD (unkeyE k).x false = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.not_false, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold Lvm6.Inl.substE Lvm6.Inl.dOf
    cases hd : D.getD (unkeyE k).y none with
    | none => simp only [Array.toList_push, List.map_cons, List.map_nil, keyE_unkeyE]
    | some f => simp only [pushL_toList, List.map_map]; rfl

/-- **The keyed entries after inlining** (v4c R2), or `none` when a nonempty inline set is rejected (by the plan or
by the single-writer hygiene check below, which no proof uses: every `W` entry on an item's word lies in that
item's slot). Without an inline set: the array itself. -/
def inlKO (lay : Lay) (ka : Array (FE2 × ℕ)) : Option (Array (FE2 × ℕ)) :=
  match lay.inl with
  | [] => some ka
  | inl =>
    match Lvm6.Inl.planR (fun S => Lvm6.Inl.rowsArrF unkeyE S ka) (ysrcL lay.yregs) inl with
    | none => none
    | some (D, S) =>
      let wx := Lvm6.Inl.wslotArr (inl.foldl (fun m it => max m (it.2.1 + 1)) 0) inl
      if ka.all fun k => let e := unkeyE k; e.o != 3 || (let s := wx.getD e.y 0; s == 0 || s == e.x + 1) then
        some (ka.foldl (stepKI D S) (Array.mkEmpty ka.size))
      else none

/-- **The inlined keys are the keys of the inlined decoded list.** -/
theorem inlKO_spec {lay : Lay} {ka kb : Array (FE2 × ℕ)} (h : inlKO lay ka = some kb) :
    kb.toList = (Lvm6.Inl.inlineEnts (ka.toList.map unkeyE) (ysrcL lay.yregs) lay.inl).map keyE := by
  unfold inlKO at h
  split at h
  · rename_i hn
    cases h
    rw [hn, Lvm6.Inl.inlineEnts_nil, List.map_map]
    exact ((List.map_congr_left fun p _ => keyE_unkeyE p).trans (List.map_id _)).symm
  · rename_i inl hn
    rw [Lvm6.Inl.planR_rowsArrF] at h
    split at h
    · cases h
    · rename_i D S hp
      simp only at h
      split at h
      · cases h
        have hfold : ∀ (l : List (FE2 × ℕ)) (a : Array (FE2 × ℕ)), (l.foldl (stepKI D S) a).toList =
            a.toList ++ (Lvm6.Inl.substEnts (Lvm6.Inl.dOf D) (fun x => S.getD x false) (l.map unkeyE)).map keyE :=
          by
          intro l
          induction l with
          | nil => intro a; simp [Lvm6.Inl.substEnts]
          | cons k l ih =>
            intro a
            rw [List.foldl_cons, ih, stepKI_toList, List.append_assoc, ← List.map_append]
            congr 2
            simp [Lvm6.Inl.substEnts, List.filter_cons]
            split <;> simp
        rw [← Array.foldl_toList, hfold, Lvm6.Inl.inlineEnts, hp]
        simp
      · cases h

/-- The decoded keyed rows are `entsR` (a checked layout). -/
theorem rowsK_unkey (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    (rowsK Q lay).toList.map unkeyE = Lvm6.Ty.entsR Q lay := by
  rw [rowsK_toList Q lay hlay, entsR_eq, List.map_map]
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  have hf := Lvm6.Ty.entsE0_fit Q lay hlay e (Lvm6.Ty.mem_entsR he)
  exact unkeyE_keyE hf.1 hf.2.1

/-- **The inlined keyed rows are `entsE`'s keys** (a checked layout). -/
theorem inlKO_rowsK (Q : Program) (lay : Lay) (hlay : lay.Ok Q) {kb : Array (FE2 × ℕ)}
    (h : inlKO lay (rowsK Q lay) = some kb) : kb.toList = (Lvm6.Ty.entsE Q lay).map keyE := by
  rw [inlKO_spec h, rowsK_unkey Q lay hlay]
  rfl

/-- **A start-up inlining that succeeds with a nonempty set accepted the plan** (on the decoded keys). -/
theorem inlKO_plan {lay : Lay} {ka kb : Array (FE2 × ℕ)} (hne : lay.inl ≠ []) (h : inlKO lay ka = some kb) :
    (Lvm6.Inl.plan (ka.toList.map unkeyE) (ysrcL lay.yregs) lay.inl).isSome = true := by
  unfold inlKO at h
  split at h
  · rename_i hn
    exact absurd hn hne
  · rw [Lvm6.Inl.planR_rowsArrF] at h
    split at h
    · cases h
    · rename_i D S hp
      rw [hp]; rfl

/-- **The set `[it, it]` fails the start-up inlining** (round 2: the malformed-data fallback), for every layout. -/
theorem inlKO_dup {lay : Lay} {ka : Array (FE2 × ℕ)} {it : Lvm6.Inl.InlIt} (h : lay.inl = [it, it]) :
    inlKO lay ka = none := by
  unfold inlKO
  simp only [h, Lvm6.Inl.planR_rowsArrF, Lvm6.Inl.plan_dup]

/-- **The table check on keyed entries**: `P.okB`, `P`'s entries on the cube, and `cancelChk` against `ka`. -/
def phiBody (ka : Array (FE2 × ℕ)) (P : PT) : Bool :=
  let pe := P.ents
  P.okB && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) && cancelChk ka (mkIx ka) (pe.map toIdx)

/-- **The start-up check of a class table** `P` against `(Q, lay)` (v4c R2: against the inlined entries; `false`
when a nonempty inline set is rejected). -/
def phiChk (Q : Program) (lay : Lay) (P : PT) : Bool :=
  match inlKO lay (rowsK Q lay) with
  | none => false
  | some ka => phiBody ka P

/-- **A checked class table computes `Φ_Q`.** -/
theorem phiChk_ok {Q : Program} {lay : Lay} {P : PT} (hlay : lay.Ok Q) (h : phiChk Q lay P = true) :
    PhiOk P.eval Q lay := by
  intro pt
  unfold phiChk at h
  split at h
  · cases h
  · rename_i ka hka
    simp only [phiBody, Bool.and_eq_true] at h
    obtain ⟨⟨hok, hb⟩, hc⟩ := h
    rw [eval_ents P hok hb pt]
    have hs := cancelChk_sound hc (eqAtF pt)
    unfold sumL at hs
    rw [hs, inlKO_rowsK Q lay hlay hka, Lvm6.Ty.PhiQFE, foldr_add_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply, keyE, eqWT_eq]

/-- **A set `[it, it]` fails the start-up check** for every layout and table (round 2, A-N2/B-N2). -/
theorem phiChk_dup {Q : Program} {lay : Lay} {P : PT} {it : Lvm6.Inl.InlIt} (h : lay.inl = [it, it]) :
    phiChk Q lay P = false := by
  unfold phiChk
  rw [inlKO_dup h]

/-- **A passing start-up check with a nonempty set means the plan accepted it on `entsR`** (round 2, B-N1). -/
theorem phiChk_plan {Q : Program} {lay : Lay} {P : PT} (hlay : lay.Ok Q) (hne : lay.inl ≠ [])
    (h : phiChk Q lay P = true) :
    (Lvm6.Inl.plan (Lvm6.Ty.entsR Q lay) (ysrcL lay.yregs) lay.inl).isSome = true := by
  unfold phiChk at h
  split at h
  · cases h
  · rename_i ka hka
    have hp := inlKO_plan hne hka
    rwa [rowsK_unkey Q lay hlay] at hp

/-- **After a passing start-up check every item's word is a defined word** (round 2, B-N1): the value theorems
(`Lvm6.Ty.wiringRelE_congr_inl`, `extE_congr_inl`, on `Inl.defW`) cover every item's word. -/
theorem phiChk_item_defW {Q : Program} {lay : Lay} {P : PT} (hlay : lay.Ok Q) (h : phiChk Q lay P = true)
    {it : Lvm6.Inl.InlIt} (hit : it ∈ lay.inl) :
    Lvm6.Inl.defW (Lvm6.Ty.entsR Q lay) (ysrcL lay.yregs) lay.inl it.2.1 = true := by
  have hp := phiChk_plan hlay (List.ne_nil_of_mem hit) h
  obtain ⟨⟨Da, Sa⟩, hDa⟩ := Option.isSome_iff_exists.mp hp
  exact Lvm6.Inl.plan_item_defW hDa hit

end Lvm6.V
