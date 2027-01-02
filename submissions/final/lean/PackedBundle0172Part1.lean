import LvmLog
import PackedBundle0171Part1
import PackedBundle0116Part1
import PackedBundle0145
import Subfield32Wire
import LvmXLayout
import LvmMPXNtt
import LvmMPXLayout
section
section ScopeLvm6WhirCode
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Whir Polynomial Finset
open scoped ENNReal
noncomputable def domE (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ E2 where
  toFun p := algebraMap K E2 (K.ofBits p)
  inj' p q hpq := by
    have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (ofBits_injOn hp hq ((algebraMap K E2).injective hpq))
noncomputable def vanNF (κ : ℕ) : E2[X] := (normVanishing κ).map (algebraMap K E2)
theorem natDegree_vanNF {κ : ℕ} (hκ : κ < 64) : (vanNF κ).natDegree = 2 ^ κ := by
  rw [vanNF, natDegree_map, natDegree_normVanishing hκ]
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
noncomputable def keyE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] ((Fin (ko + 1) → Bool) → E2) where
  toFun U w := lowMsgF κ' (U fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))))
    fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j)))
  map_add' U V := by funext w; simp
  map_smul' c U := by funext w; simp
noncomputable def phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp
theorem phiE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) : phiE κ' ℓ' ko hκ U r = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl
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
noncomputable def fpolyE (κ ℓ : ℕ) (s : List E2) : Tup E2 0 := fun _ ↦
  msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + highF κ ℓ (s.drop (2 ^ κ))
open Classical in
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
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Finset
open scoped ENNReal
noncomputable def domE (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ E2 where
  toFun p := algebraMap K E2 (Lvm6.Subfield32.point p)
  inj' p q hpq := by
    have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (ofBits_injOn hp hq ((algebraMap K E2).injective hpq))
noncomputable def vanNF (κ : ℕ) : E2[X] := (normVanishing κ).map (algebraMap K E2)
theorem natDegree_vanNF {κ : ℕ} (hκ : κ < 64) : (vanNF κ).natDegree = 2 ^ κ := by
  rw [vanNF, natDegree_map, natDegree_normVanishing hκ]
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
noncomputable def keyE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] ((Fin (ko + 1) → Bool) → E2) where
  toFun U w := lowMsgF κ' (U fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))))
    fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j)))
  map_add' U V := by funext w; simp
  map_smul' c U := by funext w; simp
noncomputable def phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp
theorem phiE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) : phiE κ' ℓ' ko hκ U r = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl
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
noncomputable def fpolyE (κ ℓ : ℕ) (s : List E2) : Tup E2 0 := fun _ ↦
  msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + highF κ ℓ (s.drop (2 ^ κ))
open Classical in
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
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir Finset
noncomputable def laneVal (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (31 - s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩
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
def rowAt {t : ℕ} (rows : List (List K)) (k : Fin t) : List K := rows.getD k []
noncomputable def valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))
noncomputable def fvE (z : Bool) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal z (rowAt rows k) (bitsToNat v)) lane0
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
end Lvm6.Whir
end ScopeLvm6WhirLanes
end
section
section ScopeLvmMPXRead
namespace Lvm.X
open RecursionFast
def crCapGPs (capW D : ℕ) : List Prim :=
  [.const crK (toWord D), .op .shr crB crP crK, .const crK 2, .op .shl crB crB crK,
   .const crK (toWord capW), .op .add crTA crB crK]
def crZeroG (z : ℕ) : XIR :=
  .seq (.blk [.const crV 0, .const crNw (toWord z)]) (.loopK crCw crNw (toWord z) crZeroBody)
def crCopyG (z occ : ℕ) : XIR :=
  .seq (crZeroG z)
    (.seq (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
      (.loopK crCw crNw (toWord occ) crCopyBody))
end Lvm.X
end ScopeLvmMPXRead
section ScopeLvm6XReadG
section
namespace Lvm.X
open RecursionFast
attribute [local irreducible] entryK storeM
theorem crG_wf_zero (z : ℕ) : WF (crZeroG z) := by
  simp +decide only [crZeroG, crZeroBody, WF, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, regs,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]
theorem crG_zero_nw (z : ℕ) {r : ℕ} (hr : r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) :
    ¬ Writes (crZeroG z) r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  simp +decide only [crZeroG, crZeroBody, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, crX, crQe,
    crP, crTA, cr8, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false,
    not_or, exists_false, not_false_eq_true, and_self]
theorem crZeroG_sem (I : Array Word) (s : St) (hM : Inv s.M) {z a : ℕ} (ha : regs ≤ a)
    (ha2 : a + z < 2 ^ 64) (hsz : a + z ≤ s.M.size) (hA : rd s.M crWA = toWord a) :
    (∀ i < z, rd (semXIR I (crZeroG z) s).M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z) ≤ y) → rd (semXIR I (crZeroG z) s).M y = rd s.M y) ∧
    Inv (semXIR I (crZeroG z) s).M ∧ rd (semXIR I (crZeroG z) s).M crWA = toWord (a + (z)) := by
  have hs := hM.1
  simp only [regs] at hs ha
  rw [crZeroG, semXIR_seq]
  have w0 : WF (.blk [.const crV 0, .const crNw (toWord (z))]) := by
    simp +decide only [WF, Prim.dst, crV, crNw, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
      forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const crV 0, .const crNw (toWord (z))]) s
  have r0 : rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crV = 0 ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crNw =
        toWord (z) ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crWA =
        toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crV, crNw, crWA]; (clear * - s I z a hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hA
  have k0 : ∀ y, regs ≤ y →
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M y = rd s.M y :=
    hframe I _ s (by simp +decide only [Lo, Prim.dst, regs, crV, crNw, List.mem_cons,
      List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  generalize semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s = s0
    at hM0 z0 r0 k0
  obtain ⟨v0, n0, a0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M crV = 0 ∧ rd s'.M crWA = toWord (a + j) ∧ (∀ i < j, rd s'.M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + j ≤ y) → rd s'.M y = rd s.M y)
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp →
      rd (entryK crCw crNw (toWord (z)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK crCw crNw (toWord (z)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun y hy _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), v0]
    · rw [hE _ (by decide) (by decide), a0, Nat.add_zero]
    · simp only [regs] at hy
      rw [hE _ (by simp only [crCw]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega)),
        k0 y (by simp only [regs]; (clear * - hy; omega))]
  have hstep : ∀ j s', j < z → P j s' →
      P (j + 1) (decS crCw (semXIR I crZeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [crZeroBody, semXIR_seq]
    obtain ⟨c1, c2, hM1⟩ := store_sem I s' i1 (p := crWA) (v := crV) (x := a + j) (by decide)
      (by decide) i4 (by simp only [regs]; (clear * - ha; omega)) (by (clear * - ha2 hj; omega)) (by (clear * - hsz z0 h0 hj i2; omega))
    have z1 := size_sem I (.store crWA crV) s'
    generalize semXIR I (.store crWA crV) s' = s1 at c1 c2 hM1 z1
    have hs1 := hM1.1
    simp only [regs] at hs1
    have hdr : ∀ r, r < regs → r ≠ a + j := fun r hr => by simp only [regs] at hr; (clear * - ha ha2 hr; omega)
    have b2 : ∀ r, r ≠ crWA → rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M r = rd s1.M r :=
      fun r hr => by
        simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
    have hM2 := inv_sem I (P := .blk [.op .add crWA crWA cOne])
      (by simp +decide only [WF, Prim.dst, crWA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
        forall_eq, or_false, and_true]) hM1
    have hd : ∀ y, y ≠ crCw → rd (decS crCw (semXIR I (.blk [.op .add crWA crWA cOne]) s1)).M y =
        rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M y := fun y hy => rd_decS (Ne.symm hy) _
    have hx : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ crWA ∧ y ≠ cTmp := fun y hy => by
      simp only [regs, crCw, crWA, cTmp] at *; (clear * - hy; omega)
    refine ⟨inv_decS hM2 (by decide), by rw [size_decS, size_sem, z1, i2], ?_, ?_,
      fun i hi => ?_, fun y hy hy2 => ?_⟩
    · rw [hd _ (by decide), b2 _ (by decide), c2 _ (hdr _ (by decide)) (by decide), i3]
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [crWA]; (clear * - hs z0 h0 i2 z1; omega)), c2 _ (hdr _ (by decide)) (by decide), i4,
        c2 _ (hdr _ (by decide)) (by decide), show rd s'.M cOne = 1 from i1.2 0 (by decide),
        add_one_toWord, Nat.add_assoc]
    · obtain ⟨x1, x2, x3⟩ := hx (a + i) (by simp only [regs]; (clear * - ha; omega))
      rw [hd _ x1, b2 _ x2]
      by_cases hij : i = j
      · subst hij; rw [c1, i3]
      · rw [c2 _ (by (clear * - hij; omega)) x3, i5 i (by (clear * - hi hij; omega))]
    · obtain ⟨x1, x2, x3⟩ := hx y hy
      rw [hd _ x1, b2 _ x2, c2 _ (by (clear * - hy2 x1 x2 x3; omega)) x3, i6 y hy (by (clear * - hy2 x1 x2 x3; omega))]
  have hfin := loopK_run I crZeroBody P s0 hM0 (c := crCw) (n := crNw) (K := z)
    (by decide) (by decide) (by decide) n0 (by (clear * - ha ha2; omega)) h0 hstep
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2, hfin.1, hfin.2.2.2.1⟩
def crCpRowG (I : Array Word) (x : Word) (ql z i : ℕ) : Word :=
  if i < z then 0 else crCpW I x ql (i - z)
theorem crCopyG_sem (I : Array Word) (s : St) (hM : Inv s.M) {x : Word} {ql z occ a : ℕ}
    (hql : ql < 2 ^ 64) (ho : occ < 2 ^ 60) (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64)
    (hsz : a + (z + occ) ≤ s.M.size)
    (hX : rd s.M crX = x) (hQ : rd s.M crQe = toWord ql) (hA : rd s.M crWA = toWord a) :
    (∀ i < z + occ, rd (semXIR I (crCopyG z occ) s).M (a + i) = crCpRowG I x ql z i) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) → rd (semXIR I (crCopyG z occ) s).M y = rd s.M y) ∧
    Inv (semXIR I (crCopyG z occ) s).M ∧ rd (semXIR I (crCopyG z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR I (crCopyG z occ) s).M crP = rd s.M crP := by
  obtain ⟨z1, z2, hMz, az⟩ := crZeroG_sem I s hM (z := z) ha (by (clear * - ho ha2; omega)) (by (clear * - ho hsz; omega)) hA
  have fz : ∀ r, (r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) →
      rd (semXIR I (crZeroG z) s).M r = rd s.M r := fun r hr =>
    frame I _ s (crG_wf_zero z) hM r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (crG_zero_nw z hr)
  have hszz := size_sem I (crZeroG z) s
  rw [crCopyG, semXIR_seq]
  generalize semXIR I (crZeroG z) s = s1 at z1 z2 hMz az fz hszz
  have hX1 : rd s1.M crX = x := (fz _ (.inl rfl)).trans hX
  have hQ1 : rd s1.M crQe = toWord ql := (fz _ (.inr (.inl rfl))).trans hQ
  have hP1 : rd s1.M crP = rd s.M crP := fz _ (.inr (.inr (.inl rfl)))
  have hs := hMz.1
  have h1 : rd s1.M cOne = 1 := hMz.2 0 (by decide)
  simp only [regs] at hs
  have wf0 : WF (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) := by
    simp +decide only [WF, Prim.dst, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I wf0 hMz
  have hH0 := hframe I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) s1
    (by simp +decide only [Lo, Prim.dst, regs, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hsz0 := size_sem I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1
  have r0 : rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crTA = x + toWord (1 + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M cr8 = toWord (8 * 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crNw = toWord occ ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crQe = toWord ql ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crWA = toWord (a + z + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crP = rd s1.M crP := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; (clear * - s1 I s ql z occ a hs hsz0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hQ1 | exact az | (rw [hX1, h1]; all_goals rfl)
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1 = s0 at hM0 hH0 hsz0 r0
  obtain ⟨t0, e0, n0, q0, a0, p0⟩ := r0
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp → rd (entryK crCw crNw (toWord occ) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCw crNw (toWord occ) s0.M) crCw = toWord occ :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCw) (n := crNw) (K := toWord occ) hM0 (by decide)
  have e : semXIR I (.loopK crCw crNw (toWord occ) crCopyBody) s0 =
      iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show occ < 2 ^ 64 by (clear * - ho; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ cTmp := fun y hy => by
    simp only [crCw, cTmp, regs] at *; (clear * - hy; omega)
  obtain ⟨d1, d2, d3, d4, d5⟩ := cr_copyLoop I (a := a + z) (nw := occ) hql
    (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (by (clear * - ha2; omega)) ho occ 0 ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - occ; omega))) hME (by simp only [size_entryK]; (clear * - hsz hszz hsz0; omega)) (by rw [hE _ (by decide) (by decide), a0])
    (by rw [hE _ (by decide) (by decide), t0]) (by rw [hE _ (by decide) (by decide), e0])
    (by rw [hE _ (by decide) (by decide), q0])
  have back : ∀ y, regs ≤ y → (y < a + z ∨ a + (z + occ) ≤ y) →
      rd (iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩).M y =
        rd s1.M y := fun y hy1 hy2 => by
    rw [d2 y hy1 (by (clear * - hy2; omega))]
    show rd (entryK crCw crNw (toWord occ) s0.M) y = rd s1.M y
    rw [hE y (hy y hy1).1 (hy y hy1).2, hH0 y hy1]
  refine ⟨fun i hi => ?_, fun y hy1 hy2 => ?_, d3, ?_, ?_⟩
  · rw [crCpRowG]
    split_ifs with h
    · rw [back _ (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (.inl (by (clear * - h; omega))), z1 i h]
    · rw [show a + i = a + z + (i - z) by (clear * - h; omega)]
      exact d1 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i z; omega))) (by (clear * - hi h; omega))
  · rw [back y hy1 (by (clear * - ho hy2; omega)), z2 y hy1 (by (clear * - ho hy2; omega))]
  · rw [d4, show a + z + (0 + occ) = a + (z + occ) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  · rw [d5]
    show rd (entryK crCw crNw (toWord occ) s0.M) crP = rd s.M crP
    rw [hE _ (by decide) (by decide), p0, hP1]
section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL
end PosG
end Lvm.X
end
end ScopeLvm6XReadG
end
