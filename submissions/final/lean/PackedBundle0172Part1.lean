import PackedBundle0078
import PackedBundle0171Part1
import PackedBundle0116Part1
import PackedBundle0145
import PackedBundle0103

section ScopeLvm6WhirCode
-- New for lvm6 (WP W1). The deployed code facts of a WHIR level at `E2` as `TailIface`/`FinIface`
-- instances (FORMAT6 v2.2.1 §5, §6.6): the domain `K(p)` of `2^h` positions, the next tuple's
-- message (the low parts of its lanes, `lowMsgF`), the current polynomial of a message
-- (`msgPolyF`), the high part `Ŵ_κ·Σ_s φ_s X_s`, the OOD functional (the message's multilinear
-- extension, separated by Schwartz–Zippel) and the positions (`posE2`). After leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,Escape,Tuple}.lean` @ fdb317982.





/-!
# The deployed levels' code facts (W1)

* `domE h`: position `p < 2^h` is the point `K(p)` (`K.ofBits p`) of `E2`.
* `vanNF κ`: the normalised subspace polynomial `Ŵ_κ` over `E2`; `highF κ ℓ hi = Ŵ_κ·Σ_{s<ℓ} hi_s X_s`.
* `keyE κ' ℓ' ko hκ U`: the message of a next tuple `U` (`ℓ'` lanes, low parts on `κ'` variables),
  on `ko + 1 = ℓ' + κ'` variables, lane bits first.
* **`tailE2`**: the `TailIface` of a level with `κ = ko + 1` message variables, `ℓ` rounds, positions
  `2^h`, next level `(κ', ℓ', h')`: `φ U = P_{key U}`, `hp = highF`, `ood z = mleEval z ∘ key`,
  `δ = ko + 1`, `pos = posE2`.
* **`finE2`**: the `FinIface` of the final level: `fpoly s = P_{s[0..2^κ)} + Ŵ_κ·Σ_{j<ℓ} s_{2^κ+j} X_j`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Whir Polynomial Finset
open scoped ENNReal

/-! ## The domain and the high part -/

/-- **The domain of `2^h` positions**: `p ↦ K(p)`. -/
noncomputable def domE (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ E2 where
  toFun p := algebraMap K E2 (K.ofBits p)
  inj' p q hpq := by
    have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (ofBits_injOn hp hq ((algebraMap K E2).injective hpq))

/-- The normalised subspace polynomial `Ŵ_κ` over `E2`. -/
noncomputable def vanNF (κ : ℕ) : E2[X] := (normVanishing κ).map (algebraMap K E2)

theorem natDegree_vanNF {κ : ℕ} (hκ : κ < 64) : (vanNF κ).natDegree = 2 ^ κ := by
  rw [vanNF, natDegree_map, natDegree_normVanishing hκ]

/-- **The high part** `Ŵ_κ·Σ_{s<ℓ} hi_s X_s` (FORMAT6 §6.7: `φ_s` is the coefficient of `Ŵ_κ X_s`). -/
noncomputable def highF (κ ℓ : ℕ) (hi : List E2) : E2[X] :=
  vanNF κ * ∑ s ∈ range ℓ, C (hi.getD s 0) * novelF s

theorem natDegree_highF_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ64 : ℓ ≤ 2 ^ 64)
    (hi : List E2) : (highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  unfold highF
  refine natDegree_mul_le.trans ?_
  rw [natDegree_vanNF hκ]
  have hs : (∑ s ∈ range ℓ, C (hi.getD s 0) * novelF (F := E2) s).natDegree ≤ ℓ - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    have hs' := Finset.mem_range.mp hs
    rw [natDegree_map, natDegree_novel (by omega)]
    omega
  have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  omega

/-! ## The next tuple's message -/

/-- **The message of a next tuple**: lane bits first (`ℓ'`), then the low part's `κ'` bits. -/
noncomputable def keyE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] ((Fin (ko + 1) → Bool) → E2) where
  toFun U w := lowMsgF κ' (U fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))))
    fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j)))
  map_add' U V := by funext w; simp
  map_smul' c U := by funext w; simp

/-- The current polynomial of a next tuple's message, as a single-lane tuple. -/
noncomputable def phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp

theorem phiE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) : phiE κ' ℓ' ko hκ U r = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl

/-- A message polynomial plus a high part has degree at most `2^κ − 1 + ℓ`. -/
theorem natDegree_msg_high_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (g : (Fin κ → Bool) → E2) (hi : List E2) :
    (msgPolyF κ g + highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_highF_le hκ hℓ
    (hℓ'.trans (Nat.lt_two_pow_self).le) hi))
  have h1 := natDegree_msgPolyF_lt (F := E2) (show κ ≤ 64 by omega) g
  by_cases h0 : msgPolyF κ g = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := (natDegree_lt_iff_degree_lt h0).mpr h1
    omega

open Classical in
/-- **The code facts of a deployed level** with a next one. -/
noncomputable def tailE2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    TailIface E2 (2 ^ h) (2 ^ h') (0 + ℓ') where
  dom := domE h hh
  dom' := domE h' hh'
  d := 2 ^ (ko + 1) - 1 + ℓ
  d' := 2 ^ κ' - 1 + ℓ'
  Msg := (Fin (ko + 1) → Bool) → E2
  msgDec := inferInstance
  key := keyE κ' ℓ' ko hκ
  φ := phiE κ' ℓ' ko hκ
  φ_key U V hUV := by
    funext r
    show msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ V)
    rw [hUV]
  nh := ℓ
  hp hi := fun _ ↦ highF (ko + 1) ℓ hi
  cand_deg U hi _ := fun r ↦ by
    rw [Pi.add_apply, phiE_apply]
    exact natDegree_msg_high_le hko hℓ hℓ' _ hi
  ko := ko
  ood z := mleEval z ∘ₗ keyE κ' ℓ' ko hκ
  ood_key z U V hUV := by simp [hUV]
  δ := ko + 1
  ood_sep U V _ _ hk := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    exact card_mle_eq_le hk
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rwa [card_E2] at this ⊢

/-! ## The final level -/

/-- **The final polynomial** from `2^κ + ℓ` scalars: the message, then the high part. -/
noncomputable def fpolyE (κ ℓ : ℕ) (s : List E2) : Tup E2 0 := fun _ ↦
  msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + highF κ ℓ (s.drop (2 ^ κ))

open Classical in
/-- **The code facts of the final level.** -/
noncomputable def finE2 (κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : FinIface E2 (2 ^ h) where
  dom := domE h hh
  d := 2 ^ κ - 1 + ℓ
  nf := 2 ^ κ + ℓ
  fpoly := fpolyE κ ℓ
  fdeg s := fun r ↦ natDegree_msg_high_le hκ hℓ hℓ' _ _
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rwa [card_E2] at this ⊢

end Lvm6.Whir

end ScopeLvm6WhirCode

section ScopeSubfield32Code
-- New for lvm6 (WP W1). The deployed code facts of a WHIR level at `E2` as `TailIface`/`FinIface`
-- instances (FORMAT6 v2.2.1 §5, §6.6): the domain `K(p)` of `2^h` positions, the next tuple's
-- message (the low parts of its lanes, `lowMsgF`), the current polynomial of a message
-- (`msgPolyF`), the high part `Ŵ_κ·Σ_s φ_s X_s`, the OOD functional (the message's multilinear
-- extension, separated by Schwartz–Zippel) and the positions (`posE2`). After leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,Escape,Tuple}.lean` @ fdb317982.





/-!
# The deployed levels' code facts (W1)

* `domE h`: position `p < 2^h` is the point `K(p)` (`Lvm6.Subfield32.point p`) of `E2`.
* `vanNF κ`: the normalised subspace polynomial `Ŵ_κ` over `E2`; `highF κ ℓ hi = Ŵ_κ·Σ_{s<ℓ} hi_s X_s`.
* `keyE κ' ℓ' ko hκ U`: the message of a next tuple `U` (`ℓ'` lanes, low parts on `κ'` variables),
  on `ko + 1 = ℓ' + κ'` variables, lane bits first.
* **`tailE2`**: the `TailIface` of a level with `κ = ko + 1` message variables, `ℓ` rounds, positions
  `2^h`, next level `(κ', ℓ', h')`: `φ U = P_{key U}`, `hp = highF`, `ood z = mleEval z ∘ key`,
  `δ = ko + 1`, `pos = posE2`.
* **`finE2`**: the `FinIface` of the final level: `fpoly s = P_{s[0..2^κ)} + Ŵ_κ·Σ_{j<ℓ} s_{2^κ+j} X_j`.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Finset
open scoped ENNReal

/-! ## The domain and the high part -/

/-- **The domain of `2^h` positions**: `p ↦ K(p)`. -/
noncomputable def domE (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ E2 where
  toFun p := algebraMap K E2 (Lvm6.Subfield32.point p)
  inj' p q hpq := by
    have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (ofBits_injOn hp hq ((algebraMap K E2).injective hpq))

/-- The normalised subspace polynomial `Ŵ_κ` over `E2`. -/
noncomputable def vanNF (κ : ℕ) : E2[X] := (normVanishing κ).map (algebraMap K E2)

theorem natDegree_vanNF {κ : ℕ} (hκ : κ < 64) : (vanNF κ).natDegree = 2 ^ κ := by
  rw [vanNF, natDegree_map, natDegree_normVanishing hκ]

/-- **The high part** `Ŵ_κ·Σ_{s<ℓ} hi_s X_s` (FORMAT6 §6.7: `φ_s` is the coefficient of `Ŵ_κ X_s`). -/
noncomputable def highF (κ ℓ : ℕ) (hi : List E2) : E2[X] :=
  vanNF κ * ∑ s ∈ range ℓ, C (hi.getD s 0) * novelF s

theorem natDegree_highF_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ64 : ℓ ≤ 2 ^ 64)
    (hi : List E2) : (highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  unfold highF
  refine natDegree_mul_le.trans ?_
  rw [natDegree_vanNF hκ]
  have hs : (∑ s ∈ range ℓ, C (hi.getD s 0) * novelF (F := E2) s).natDegree ≤ ℓ - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    have hs' := Finset.mem_range.mp hs
    rw [natDegree_map, natDegree_novel (by omega)]
    omega
  have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  omega

/-! ## The next tuple's message -/

/-- **The message of a next tuple**: lane bits first (`ℓ'`), then the low part's `κ'` bits. -/
noncomputable def keyE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] ((Fin (ko + 1) → Bool) → E2) where
  toFun U w := lowMsgF κ' (U fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))))
    fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j)))
  map_add' U V := by funext w; simp
  map_smul' c U := by funext w; simp

/-- The current polynomial of a next tuple's message, as a single-lane tuple. -/
noncomputable def phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp

theorem phiE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) : phiE κ' ℓ' ko hκ U r = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl

/-- A message polynomial plus a high part has degree at most `2^κ − 1 + ℓ`. -/
theorem natDegree_msg_high_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (g : (Fin κ → Bool) → E2) (hi : List E2) :
    (msgPolyF κ g + highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_highF_le hκ hℓ
    (hℓ'.trans (Nat.lt_two_pow_self).le) hi))
  have h1 := natDegree_msgPolyF_lt (F := E2) (show κ ≤ 64 by omega) g
  by_cases h0 : msgPolyF κ g = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := (natDegree_lt_iff_degree_lt h0).mpr h1
    omega

open Classical in
/-- **The code facts of a deployed level** with a next one. -/
noncomputable def tailE2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    TailIface E2 (2 ^ h) (2 ^ h') (0 + ℓ') where
  dom := domE h hh
  dom' := domE h' hh'
  d := 2 ^ (ko + 1) - 1 + ℓ
  d' := 2 ^ κ' - 1 + ℓ'
  Msg := (Fin (ko + 1) → Bool) → E2
  msgDec := inferInstance
  key := keyE κ' ℓ' ko hκ
  φ := phiE κ' ℓ' ko hκ
  φ_key U V hUV := by
    funext r
    show msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ V)
    rw [hUV]
  nh := ℓ
  hp hi := fun _ ↦ highF (ko + 1) ℓ hi
  cand_deg U hi _ := fun r ↦ by
    rw [Pi.add_apply, phiE_apply]
    exact natDegree_msg_high_le hko hℓ hℓ' _ hi
  ko := ko
  ood z := mleEval z ∘ₗ keyE κ' ℓ' ko hκ
  ood_key z U V hUV := by simp [hUV]
  δ := ko + 1
  ood_sep U V _ _ hk := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    exact card_mle_eq_le hk
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rwa [card_E2] at this ⊢

/-! ## The final level -/

/-- **The final polynomial** from `2^κ + ℓ` scalars: the message, then the high part. -/
noncomputable def fpolyE (κ ℓ : ℕ) (s : List E2) : Tup E2 0 := fun _ ↦
  msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + highF κ ℓ (s.drop (2 ^ κ))

open Classical in
/-- **The code facts of the final level.** -/
noncomputable def finE2 (κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : FinIface E2 (2 ^ h) where
  dom := domE h hh
  d := 2 ^ κ - 1 + ℓ
  nf := 2 ^ κ + ℓ
  fpoly := fpolyE κ ℓ
  fdeg s := fun r ↦ natDegree_msg_high_le hκ hℓ hℓ' _ _
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rwa [card_E2] at this ⊢

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Code

section ScopeLvm6WhirLanes
-- New for lvm6 (WP W1). The deployed reading of a level's commitment (FORMAT6 v2.2.1 §5 "Lanes",
-- "Level-0 leaf", "Level i ≥ 1 leaf"): the word of commitment `i` as lanes (level 0: the `K` word
-- `63 − s` of the verifier's 64-word row for slot `s`; levels `≥ 1`: lane `u` is the `E2` value of
-- words `2u, 2u+1`), the fold of an opened row by the rounds (`foldRowE`, the pointwise
-- `foldsQ`), and the verifier's values `valsE`/`fvE` with the read facts the ladder asks for
-- (`MidOK.hread`, `MidOK.hstab`, `FinOK.hread`). After leanVM `Whir/Sound/State.lean`
-- (`lanesOf`, `laneO`, `foldRow_eq`) @ fdb317982.


/-!
# Lanes of a commitment (W1)

* `laneVal z row s`: lane `s` of an opened row (`z = true` at level 0).
* `wordE z i cs`: **the word of commitment `i`** of the commitments `cs`, on `m` lane variables
  (lane index `bitsToNat u`, low bit first), position `p` read at `p mod 2^ht`.
* `foldRowE x j rs L`: the lanes `L` folded by `j` rounds at the point `x`; `foldsQ_eq_foldRowE`.
* `valsE`, `fvE`: the folded row at each queried position (minus the high part at a mid level);
  `hread_valsE`, `hread_fvE`, `wordE_append`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir Finset

/-- **Lane `s` of an opened row**: level 0 reads `K` word `31 − s`, later levels the `E2` value of
words `2s, 2s + 1` (low limb first). -/
noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (31 - s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- **The word of commitment `i`**, on `m` lane variables, `2^h` positions. -/
noncomputable def wordE (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

theorem wordE_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : wordE z i m h (cs ++ [c]) = wordE z i m h cs := by
  funext u p
  simp only [wordE, List.getElem?_append_left (by omega : i < cs.length)]

/-- **The lanes folded by `j` rounds** at the point `x`. -/
def foldRowE {m : ℕ} (x : E2) : (j : ℕ) → List (Rnd E2) → ((Fin (m + j) → Bool) → E2) →
    ((Fin m → Bool) → E2)
  | 0, _, L => L
  | j + 1, rs, L => foldRowE x j rs.tail fun u ↦
      L (Fin.cons true u) + ((rs.headD default).α + (rs.headD default).β * x) * L (Fin.cons false u)

theorem foldsQ_eq_foldRowE {n m : ℕ} (dom : Fin n ↪ E2) :
    ∀ (j : ℕ) (rs : List (Rnd E2)) (Q : Wd E2 n (m + j)) (u : Fin m → Bool) (x : Fin n),
      foldsQ dom j rs Q u x = foldRowE (dom x) j rs (fun v ↦ Q v x) u
  | 0, _, _, _, _ => rfl
  | j + 1, rs, Q, u, x => foldsQ_eq_foldRowE dom j rs.tail _ u x

/-- The row of position `k` among the opened rows. -/
def rowAt {t : ℕ} (rows : List (List K)) (k : Fin t) : List K := rows.getD k []

/-- **The verifier's values at a mid level**: each opened row folded by the rounds, minus the high
part at its point. -/
noncomputable def valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- **The verifier's values at the final level**: each opened row folded by the rounds. -/
noncomputable def fvE (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0

/-- The opened rows are the committed rows at the positions. -/
theorem rowAt_of_answer {h₀ : List Ev} {i h t : ℕ} {ps : Fin t → Fin (2 ^ h)}
    {rows : List (List K)} (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows)
    (k : Fin t) : ∃ c, (commits h₀)[i]? = some c ∧ rowAt rows k = c.2.2 ((ps k : ℕ) % 2 ^ c.1) := by
  unfold answer at hans
  cases hc : (commits h₀)[i]? with
  | none => rw [hc] at hans; exact absurd hans (by simp)
  | some c =>
    rw [hc] at hans
    simp only [Option.map_some, Option.some.injEq] at hans
    refine ⟨c, rfl, ?_⟩
    rw [rowAt, ← hans]
    simp

/-- **`MidOK.hread`** for the deployed values. -/
theorem hread_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE z h ℓ κ hh rs hi ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [valsE, foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE, hc]

/-- **`FinOK.hread`** for the deployed values. -/
theorem hread_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) :
    fvE z h ℓ hh rs ps rows = fun k ↦
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := rowAt_of_answer hans k
  rw [fvE, foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [wordE, hc]

end Lvm6.Whir

end ScopeLvm6WhirLanes
