import PackedBundle0212
import PackedBundle0214Part1
import PackedBundle0200
import PackedBundle0205
import PackedBundle0208
import LvmE2VRingA
import Lvm6VMulB

section ScopeLvm6QCFinW
-- New for lvm6 (WP CC8). The glue step of the final weight cell `wFinG` (NODE §6a (ii), CC-8g of
-- `Lvm6QCFinStmt`): from a weight gadget of a level, the next level's weight gadget adds the OOD
-- term `λ·eq(z, y)` and the query terms `λ^(k+2)·∏_i ((1 − y_i) + y_i·Ŵ_i(K(p_k)))` at the point
-- `y` = the next level's fold challenges, then the tail point. The fold of an admitted (multiaffine)
-- table is evaluation (`foldsT_MA`), so the previous level's gadget is called at the longer point.


/-!
# The glue step of `wFinG` (generator and proof)

* `foldsT`, `wFolds_snd`, **`foldsT_MA`**: the folded table is the table at `α ++ y` when it is
  affine in each folded variable.
* `prodFG`, `hsA_prodFG`: a product `∏_{i<n} a_i(y_i)` (W1's `prodL`) with one factor gadget call per
  factor; `eqFac` (`1 + z_i + y_i`) and `colFac` (`1 + y_i·w_i + y_i`) in characteristic 2,
  `eqL_eq`, `colL_eq`.
* `colsG`, `hsA_colsG`: one instance per query position (the `Ŵ` gadget, the factor product, the
  power of `λ` carried as a cell).
* `glueG`; **`glueHar : WGlueStmt glueG`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## Folds of tables -/

/-- A table folded by a list of challenges, first first (W1's `foldTab`). -/
noncomputable def foldsT : List E2 → (List E2 → E2) → (List E2 → E2)
  | [], Φ => Φ
  | α :: as, Φ => foldsT as (Whir.foldTab Φ α)

theorem wFolds_snd : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (w : Whir.WtE.Wt (0 + j)),
    rs.length = j → (Whir.wFolds (m := 0) Whir.WtE j rs w).2 = foldsT (rs.map (·.α)) w.2
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (by simp)
  | _ + 1, [], _, h => absurd h (by simp)
  | j + 1, r :: rs, w, h => wFolds_snd j rs (Whir.WtE.wFold w r.α) (by simpa using h)

/-- **Folding an affine table is evaluating it.** -/
theorem foldsT_MA : ∀ (as : List E2) (Φ : List E2 → E2) (n : ℕ), Whir.MA (as.length + n) Φ →
    ∀ y, foldsT as Φ y = Φ (as ++ y)
  | [], _, _, _, _ => rfl
  | α :: as, Φ, n, h, y => by
    have h' : Whir.MA (as.length + n + 1) Φ := by
      rwa [show as.length + n + 1 = (α :: as).length + n by simp only [List.length_cons]; omega]
    show foldsT as (Whir.foldTab Φ α) y = Φ (α :: (as ++ y))
    rw [foldsT_MA as _ n (Whir.MA.fold h' α) y]
    exact (h'.1 α (as ++ y)).symm

theorem rndsRep_alpha {rc : List RndC} {rs : List (Whir.Rnd E2)} (h : RndsRep M rc rs) :
    (rc.map (·.α)).map (ev2 M) = rs.map (·.α) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.map_cons, ih]
    rw [h1.2.2.2.2.1]

/-! ## Products of affine factors -/

/-- `∏_{i<n} a_i(y_i)` (`y_i` the cells of `y`, the zero `z` past its end), one `fac` call each. -/
def prodFG (z one : C2) : (ℕ → C2 → BM C2) → ℕ → List C2 → BM C2
  | _, 0, _ => pure one
  | fac, n + 1, y => fac 0 (y.headD z) >>= fun f ↦ prodFG z one (fun j ↦ fac (j + 1)) n y.tail >>=
      fun p ↦ g2Mul f p z

theorem hsA_prodFG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (n : ℕ) (fac : ℕ → C2 → BM C2) (a : ℕ → E2 → E2),
      (∀ i x, HsA c M (fac i x) fun r ↦ ev2 M r = a i (ev2 M x)) → ∀ y : List C2,
      HsA c M (prodFG z one fac n y) fun r ↦ ev2 M r = Whir.prodL a n (y.map (ev2 M))
  | 0, _, _, _, _ => hsA_pure hone
  | n + 1, fac, a, hfac, y =>
    hsA_bind (hfac 0 (y.headD z)) fun f hf ↦
      hsA_bind (hsA_prodFG hz hone n (fun j ↦ fac (j + 1)) (fun j ↦ a (j + 1))
        (fun i x ↦ hfac (i + 1) x) y.tail) fun p hp ↦
      hsA_mono (hsA_of_hs (hs_g2Mul f p z)) fun r hr ↦ by
        have e1 : (y.map (ev2 M)).headD 0 = ev2 M (y.headD z) := by
          cases y <;> simp [ev2_of_zero hz]
        have e2 : (y.map (ev2 M)).tail = y.tail.map (ev2 M) := by cases y <;> rfl
        rw [ev2_mul hr, ev2_of_zero hz, add_zero, hf, hp]
        show _ = a 0 ((y.map (ev2 M)).headD 0) * Whir.prodL (fun j ↦ a (j + 1)) n (y.map (ev2 M)).tail
        rw [e1, e2]

theorem prodL_congr : ∀ (n : ℕ) (a b : ℕ → E2 → E2) (y : List E2),
    (∀ i < n, ∀ X, a i X = b i X) → Whir.prodL a n y = Whir.prodL b n y
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, y, h => by
    show a 0 _ * _ = b 0 _ * _
    rw [h 0 (by omega), prodL_congr n _ _ _ fun i hi X ↦ h (i + 1) (by omega) X]

/-- The OOD factor `1 + z_i + y_i` (characteristic 2: `z·y + (1 − z)(1 − y)`). -/
def eqFac (z one : C2) (zs : List C2) (i : ℕ) (x : C2) : BM C2 :=
  g2Add (zs.getD i z) x >>= fun s ↦ g2Add one s

theorem hs_eqFac {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (zs : List C2) (i : ℕ)
    (x : C2) : Hs c M (eqFac z one zs i x) fun r ↦
      ev2 M r = 1 + ((zs.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Add _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr, ev2_add hs, hone, ev2_getD (ev2_of_zero hz)]

/-- The query factor `1 + y_i·w_i + y_i` (characteristic 2: `(1 − y) + y·w`). -/
def colFac (z one : C2) (ws : List C2) (i : ℕ) (x : C2) : BM C2 :=
  g2Mul x (ws.getD i z) x >>= fun t ↦ g2Add one t

theorem hs_colFac {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ws : List C2) (i : ℕ)
    (x : C2) : Hs c M (colFac z one ws i x) fun r ↦
      ev2 M r = 1 + (ev2 M x * (ws.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Mul _ _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr, ev2_mul hs, hone, ev2_getD (ev2_of_zero hz)]

theorem eqL_eq {ν : ℕ} (zv : Fin ν → E2) (zl : List E2) (hz : zl = List.ofFn zv) (y : List E2) :
    Whir.eqL zv y = Whir.prodL (fun i X ↦ 1 + (zl.getD i 0 + X)) ν y := by
  refine prodL_congr ν _ _ y fun i hi X ↦ ?_
  rw [dif_pos hi, hz, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  linear_combination (zv ⟨i, hi⟩ * X - X - zv ⟨i, hi⟩) * two_E2

theorem colL_eq (κ x : ℕ) (wl : List E2)
    (hw : wl = (List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits x)))
    (y : List E2) :
    Whir.colL κ x y = Whir.prodL (fun i X ↦ 1 + (X * wl.getD i 0 + X)) κ y := by
  refine prodL_congr κ _ _ y fun i hi X ↦ ?_
  rw [hw, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  linear_combination (-X) * two_E2

/-! ## The query terms -/

/-- `Σ_k λ^(m+k+2)·col(x_k)`. -/
noncomputable def colsV (lam : E2) (col : ℕ → E2) : List ℕ → ℕ → E2
  | [], _ => 0
  | x :: xs, m => lam ^ (m + 2) * col x + colsV lam col xs (m + 1)

theorem colsV_ofFn (lam : E2) (col : ℕ → E2) : ∀ (t : ℕ) (f : Fin t → ℕ) (m : ℕ),
    colsV lam col (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 2) * col (f k)
  | 0, _, _ => by simp [colsV]
  | t + 1, f, m => by
    rw [List.ofFn_succ, colsV, colsV_ofFn lam col t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 2 = m + ((k.succ : Fin (t + 1)) : ℕ) + 2 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

/-- **The query terms**, one instance per position cell: `pw` the cell of `λ^(m+1)`, `λ^(m+2)`
next, the position's `Ŵ` cells from `whG`, the factor product at `y`, accumulated. -/
def colsG (z one : C2) (whG : Cell → Cell → BM (List C2)) (lam : C2) (y : List C2) (ν : ℕ)
    (gate : Cell) : List Cell → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | x :: xs, pw, acc => g2Mul pw lam z >>= fun pw' ↦ whG x gate >>= fun ws ↦
      prodFG z one (colFac z one ws) ν y >>= fun cv ↦ g2Mul pw' cv acc >>= fun acc' ↦
        colsG z one whG lam y ν gate xs pw' acc'

theorem hsA_colsG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1)
    {whG : Cell → Cell → BM (List C2)} {ν : ℕ} (hwh : WhAt ν whG) {gate : Cell}
    (hg : gate.val M = 1) (lam : C2) (y : List C2) : ∀ (xs : List Cell) (m : ℕ) (pw acc : C2),
      ev2 M pw = ev2 M lam ^ (m + 1) →
      HsA c M (colsG z one whG lam y ν gate xs pw acc) fun r ↦ ev2 M r = ev2 M acc +
        colsV (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [], _, _, _, _ => hsA_pure (by simp [colsV])
  | x :: xs, m, pw, acc, hpw =>
    hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hwh c M x gate hg) fun ws hws ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsG hz hone hwh hg lam y xs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hpw]
        ring)) fun r hr ↦ by
        have hp1 : ev2 M pw' = ev2 M lam ^ (m + 2) := by
          rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hpw]
          ring
        rw [hr, ev2_mul hacc', hp1, hcv, ← colL_eq ν _ _ hws]
        simp only [List.map_cons, colsV]
        ring

/-! ## The glue step -/

/-- **The glue step of `wFinG`**: at the point `y` = the next level's `α` cells then `τ`, the
previous level's weight cell (`wGp` at `y`), plus `λ·eq(z, y)`, plus the query terms. -/
def glueG (wGp : List RndC → List C2 → Cell → BM C2) (whG : Cell → Cell → BM (List C2))
    (rcP : List RndC) (oc : TailOutC) (rc : List RndC) (τ : List C2) (gate : Cell) : BM C2 :=
  let y := rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  g2Zero oc.lam >>= fun z ↦ g2Const 1 z >>= fun one ↦
  prodFG z one (eqFac z one oc.z) oc.z.length y >>= fun ev ↦
  g2Mul oc.lam ev pv >>= fun acc ↦
  colsG z one whG oc.lam y oc.z.length gate oc.ps oc.lam acc

/-- **CC-8g proved**: the glue step builds the next level's weight gadget. -/
theorem glueHar : WGlueStmt glueG := by
  intro κ' ℓ' ko t h ℓ hκ w Pre wGp whG hwok hwp hwh rcP rs oc o hlenP c M hpre rc rs' hr' hl' τ
    hτ gate hgate
  obtain ⟨hP, hrP, hoc⟩ := hpre
  obtain ⟨_, hzs, _, hps, hlam, _⟩ := hoc
  have hν : oc.z.length = ko + 1 := by simpa using congrArg List.length hzs
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  unfold glueG
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = κ' := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
    omega
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone ↦ ?_
  have hone' : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X ↦ 1 + ((oc.z.map (ev2 M)).getD i 0 + X)) (fun i x ↦ hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc hacc ↦ ?_
  have hwh' : WhAt oc.z.length whG := by rw [hν]; exact hwh
  refine hsA_mono (hsA_colsG hz hone' hwh' hgate oc.lam _ oc.ps 0 oc.lam acc (by simp))
    fun r hr ↦ ?_
  -- the table side
  have hma : Whir.MA ((rs'.map (·.α)).length + κ')
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o).2 := by
    rw [List.length_map, hl']
    exact (Whir.hglue_E hκ w hwok rs o).2
  rw [wFolds_snd ℓ' rs' _ hl', foldsT_MA _ _ κ' hma, hr, ev2_mul hacc, hev, hpv, ← hY]
  have hps' : oc.ps.map (fun x ↦ kToNat (kv M x)) = List.ofFn fun k ↦ (o.ps k : ℕ) := hps
  rw [hps', colsV_ofFn, hν, ← eqL_eq o.z _ hzs, hlam]
  show _ = _ + o.lam * _ + _
  simp only [Nat.zero_add]
  ring

end Lvm6.QC

end ScopeLvm6QCFinW

section ScopeSubfield32Good
-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`): the extractor's facts of shape B's opening (`GWB cl h`, `openGood_B`)
-- and its operations (`opsDB`, `whirPB_follows_opsDB`, `opsDB_eq`, `whirPB_follows`) over `ladPS` and `openPartB P17B`.





/-!
# The opening's facts at shape B (`CONV-CROWN-24`)

* **`GWB cl h`**, **`openGood_B`** (via `ladSpecUS`, at `1,056,552 − 6`).
* `follows_grpT`, `follows_roundPT`, `follows_roundsPT`, `tailOps2`, `follows_tailP2`.
* `opsDB` (3 levels: L0/L1 folds 6/4 with next row widths 32/32 and `ko = 15/11`, `kq = 5/3`; L2 final
  fold 4 with 260 scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`), **`whirPB_follows_opsDB`**,
  **`opsDB_eq`**, **`whirPB_follows`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Lvm6.Subfield32.Whir
open scoped ENNReal

/-- **The extractor's facts at shape B, at a given claim.** -/
def GWB (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧ (whirPB cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSemS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2 (1055113 - 6) (commits h) (h.drop N₀)

/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εIB`. -/
theorem openGood_B (cl : StackClaim6) : Nonempty (Spec (whirPB cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWB cl h) Lvm6.Params17BS.εIB_enn 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = Lvm6.Subfield32.Deployed.ladB.i + 1 ∧ h₀.length = N) →
      (whirPB cl).Reach h₀ l → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecUS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (1055113 - 6) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- **MCHG-Merkle adaptive opening soundness**: from one height-25 commitment, `whirPB cl` accepts
only on histories with `GWB cl`, at `εIB`. -/
theorem openGoodA_B (cl : StackClaim6) : Nonempty (ASpec (whirPB cl)
    (fun h ↦ (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc))
    (fun b h ↦ b = true → GWB cl h) Lvm6.Params17BS.εIB_enn) := by
  refine ⟨ASpec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ σs₀ l σs b,
      ((commits h₀).length = Lvm6.Subfield32.Deployed.ladB.i + 1 ∧
        (∃ wd0 Wc, (commits h₀)[Lvm6.Subfield32.Deployed.ladB.i]? = some (25, wd0, Wc)) ∧ h₀.length = N) →
      AReach (whirPB cl) h₀ σs₀ l σs → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha, ?_⟩
      have hi : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
      rw [← hp.2.2]; simpa [hi] using hp.1
  exact (((ladASpecUS Lvm6.Subfield32.Deployed.ladB 25 (1055113 - 6) ladB_ok_mchg' (w₀B cl) cl.2 N).mono
    (fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl).traceAnd
    (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1)
    (fun h₀ σs₀ l σs b hp hr ha ↦ hR h₀ σs₀ l σs b ⟨hp.1.1, hp.1.2, hp.2⟩ hr ha)).mono
    (fun _ hp ↦ hp) (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl

/-! ## The threshold pieces follow their operations -/

theorem follows_grpT (T k : ℕ) : Follows (chalE2T.grpT T k) (.rd :: List.replicate (k + 1) .smp) := by
  refine ⟨rfl, fun _ ↦ ⟨rfl, fun c ↦ ?_⟩⟩
  show Follows (if powOKT T c then _ else _) _
  split
  · simpa using follows_drawN (f := fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o := []) (fun _ ↦ rfl) k
  · trivial

theorem follows_roundPT (T : ℕ) : Follows (roundPT chalE2T T) roundOps := by
  unfold roundPT roundOps
  rw [show List.replicate 4 Op.rd ++ (Op.rd :: List.replicate 2 Op.smp) =
    [Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ([Op.rd] ++ ((Op.rd :: List.replicate (1 + 1) Op.smp) ++
      [])))) by rfl]
  exact Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
    Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
      Follows.bind' (follows_grpT T 1) fun _ ↦ rfl

theorem follows_roundsPT (T : ℕ) : ∀ j, Follows (roundsPT chalE2T T j) ((List.replicate j roundOps).flatten)
  | 0 => rfl
  | j + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← List.append_nil (List.flatten _)]
    exact Follows.bind' (follows_roundPT T) fun _ ↦ Follows.bind' (follows_roundsPT T j) fun _ ↦ rfl

/-- The operations of a level's interface with two OOD points (`open-before-lam`): the high part, the commitment,
the bind, the pair group (`2(ko + 1)` draws), both values, the position group (`kq + 1` draws), the openings,
`nBind` raw-leaf binding reads, bind `.smp`, and post-opening `λ` (`1` draw). -/
def tailOps2 (nh ht wd ko kq i nBind : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ [])) ++
      (List.replicate nBind .rd ++ ([] ++ ([.smp] ++ ((.rd :: List.replicate (0 + 1) .smp) ++ []))))))))))

theorem follows_tailP2 {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i TO TQ TLam nBind : ℕ)
    (rowBind : List (List K) → List E2) (vals) :
    Follows (tailP2 L chalE2T ht wd i TO TQ TLam nBind rowBind vals) (tailOps2 L.nh ht wd L.ko L.kq i nBind) := by
  unfold tailP2 tailOps2
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' follows_readF fun _ ↦ Follows.bind' follows_readF fun _ ↦
        Follows.bind' (Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl) fun _ ↦
          Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' (follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)) fun _ ↦
            Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦ rfl

/-- **A mid level in `ladPS`** follows its rounds, its two-point interface and the rest. -/
theorem follows_ladPS_mid {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (rest : LadS E2 WtE n' ℓ')
    (os : List Op) (hrest : ∀ w σ, Follows (ladPS WtE chalE2T rest w σ) os) (w : WtE.Wt (0 + ℓ))
    (σ : E2) : Follows (ladPS WtE chalE2T (.mid M rest) w σ) ((List.replicate ℓ roundOps).flatten ++
      (tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i M.nBind ++ os)) :=
  Follows.bind' (follows_roundsPT M.Tf ℓ) fun _ ↦ Follows.bind' (follows_tailP2 _ _ _ _ _ _ _ _ _ _)
    fun _ ↦ hrest _ _

/-- **A final level `finEOfIS` in `ladPS`** follows its rounds, `2^κ + ℓ` scalars, bind `.smp`, position group,
openings, and direct terminal check (`tail = 0`, 0 rounds). -/
theorem follows_ladPS_finEIS (TF TQ b : ℕ) (pl : PLv) (i κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (w : WtE.Wt (0 + ℓ)) (σ : E2) :
    Follows (ladPS WtE chalE2T (.fin (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ []))))) :=
  Follows.bind' (follows_roundsPT TF ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (o₁ := [Op.smp]) (show Follows chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩) fun _ ↦
    Follows.bind' (follows_grpT TQ kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ (rfl : Follows (chkDirect _ _ _ _) []))
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

theorem follows_ladPS_finB (w : WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladPS WtE chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate (2 ^ 7 + 4) .rd ++ ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ []))))) :=
  follows_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- **The opening's operations at shape B (`T0-3L-S6D4-Mid` `[25, 24, 24]`)** (3 levels, folds 6/4/4, next heights 24/24,
next widths 32/32, pair OOD groups, bind `.smp` after 132 final scalars, direct terminal check `tail = 0`). -/
def opsDB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 24 32 14 4 0 352 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps2 4 24 32 10 3 1 272 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 7 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ []))))))))

/-- `whirPB cl` follows `opsDB`. -/
theorem whirPB_follows_opsDB (cl : (List E2 → E2) × E2) : Follows (whirPB cl) opsDB :=
  follows_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ _ (fun _ _ ↦ follows_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ _ (fun _ _ ↦
    follows_ladPS_finB _ _) _ _) _ _

/-- The schedule's opening part at shape B is `opsDB`. -/
theorem opsDB_eq : opsOf (levsB P17B) (openPartB P17B) = opsDB := by decide +kernel

/-- **Shape B's opening follows §6.6 of the schedule.** -/
theorem whirPB_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPB cl) (opsOf (levsB P17B) (openPartB P17B)) := by
  rw [opsDB_eq]
  exact whirPB_follows_opsDB cl

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Good

section ScopeLvm6VPhiV
-- New for lvm6 (WP-PHIV): the flat cover-form `Φ_Q`. TWT's `phiCov` (PHI-decision R1) on flat arrays: per bucket
-- the group keys, the member offsets and the members as arrays of indices, the products inlined on the words, the
-- group sums accumulated in three words (`X·Σ p₁` once per bucket), no allocation in the group loop. The flat
-- table reads back as a `Cov` (`FCov.toCov`), and the evaluator is `phiCov` of it (`phiFlat_eq`), so TWT's start-up
-- check (`covCheck`) on the decoded table gives `PhiOk`.




/-!
# The flat cover-form `Φ_Q`

* `mulI`, `mulE`: `FK` and `FE2` products with the carry-less product inlined (`mulI_eq`: definitional; `mulE` is
  MUL's `m2B`, `mulE_eq` by `m2B_eq`).
* `FBk`, `FCov`: a bucket as flat index arrays (`byRow`: keys are slots, members cells; else the converse);
  `FCov.toCov` the `Cov` it stands for (the keys' values read off the key tables).
* `memRe`, `memIm`, `bkGo`, `bkSum`: a bucket's `Σ_g key_g·Σ_{members} val` (`bkSum_eq`).
* **`phiFlat`**, **`phiFlat_eq`**: `phiFlat ft pt = phiCov ft.toCov pt` for every flat table; **`phiOk_flat`**,
  **`tw_typedPhase6_flat`** under `covCheck ft.toCov (entsE …)`.
* `FCov.ofCov` (a hint): TWT's `mkCov` flattened.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Inlined products -/

/-- `FK.mul` inlined. -/
@[inline] def mulI (a b : FK) : FK :=
  let p := FK.clmul64 a.val b.val
  ⟨FK.reduce p.lo p.hi⟩

theorem mulI_eq (a b : FK) : mulI a b = a * b := rfl

/-- `FE2.mul` inlined: season 1's `m2` (three carry-less products, two reductions, `x·p₁` by a shift) on `bmul64`
low words and bit-reversed high words (`m2B`, 96 integer multiplies instead of 144). -/
@[inline] def mulE (a b : FE2) : FE2 := m2B a b

theorem mulE_eq (a b : FE2) : mulE a b = a * b := (m2B_eq a b).trans (Lvm.Typed.KT.m2_eq a b)

/-- `SEq.at` with the inlined product. -/
@[inline] def SEq.atI (s : SEq FE2) (ρ : List FE2) (i : ℕ) : FE2 :=
  if s.ok && decide (i < s.bound) then mulE (s.lo.getD (i % 2048) 0) (s.hi.getD (i / 2048) 0) else eqAtF ρ i

theorem SEq.atI_eq (s : SEq FE2) (ρ : List FE2) (i : ℕ) : s.atI ρ i = s.at ρ i := by
  unfold SEq.atI SEq.at
  rw [mulE_eq]

/-! ## The flat table -/

/-- **A flat bucket**: group `g` has key index `gk[g]` and members `mm[off[g] .. off[g+1])`. -/
structure FBk where
  byRow : Bool
  gk : Array ℕ
  off : Array ℕ
  mm : Array ℕ
  deriving Inhabited

/-- **The flat cover table**: TWT's `Cov` with flat buckets. -/
structure FCov where
  slots : Array ℕ
  als : Array ℕ
  ods : Array ℕ
  bk : Array FBk
  sgl : Array CSgl

/-- Group `g`'s member positions. -/
def FBk.mem (b : FBk) (g : ℕ) : List ℕ := List.range' (b.off.getD g 0) (b.off.getD (g + 1) 0 - b.off.getD g 0)

/-- The groups of a bucket as `CGrp`s, keys valued in `kk`, members in `mm`. -/
def FBk.grps (b : FBk) (kk mm : Array ℕ) : Array CGrp :=
  ((List.range b.gk.size).map fun g =>
    (⟨b.gk.getD g 0, kk.getD (b.gk.getD g 0) 0,
      ((b.mem g).map fun j => (⟨b.mm.getD j 0, mm.getD (b.mm.getD j 0) 0⟩ : CMem)).toArray⟩ : CGrp)).toArray

/-- The cell table of bucket `β`. -/
def FCov.cells (ft : FCov) (β : ℕ) : Array ℕ := if β % 2 == 1 then ft.als else ft.ods

/-- **The `Cov` a flat table stands for.** -/
def FCov.toCov (ft : FCov) : Cov :=
  ⟨ft.slots, ft.als, ft.ods,
    ((List.range 8).map fun β =>
      if (ft.bk.getD β default).byRow then (ft.bk.getD β default).grps ft.slots (ft.cells β) else #[]).toArray,
    ((List.range 8).map fun β =>
      if (ft.bk.getD β default).byRow then #[] else (ft.bk.getD β default).grps (ft.cells β) ft.slots).toArray,
    ft.sgl⟩

/-! ## The bucket loop -/

/-- A table value by index (`f` of the key past the table). -/
@[inline] def rd (vals : Array FE2) (keys : Array ℕ) (f : ℕ → FE2) (k : ℕ) : FE2 :=
  if h : k < vals.size then vals[k] else f (keys.getD k 0)

theorem rd_map (keys : Array ℕ) (f : ℕ → FE2) (k : ℕ) : rd (keys.map f) keys f k = f (keys.getD k 0) := by
  unfold rd
  split
  · rename_i h
    rw [Array.getElem_map]
    have h' : k < keys.size := by simpa using h
    simp [Array.getD, h']
  · rfl

/-- `Σ re` of the members `mk[j .. e)`. -/
@[specialize] def memRe (MV : Array FE2) (MK : Array ℕ) (fm : ℕ → FE2) (mk : Array ℕ) (e j : ℕ) (acc : FK) : FK :=
  if j < e then memRe MV MK fm mk e (j + 1) (acc + (rd MV MK fm (mk.getD j 0)).re) else acc
termination_by e - j

/-- `Σ im` of the members `mk[j .. e)`. -/
@[specialize] def memIm (MV : Array FE2) (MK : Array ℕ) (fm : ℕ → FE2) (mk : Array ℕ) (e j : ℕ) (acc : FK) : FK :=
  if j < e then memIm MV MK fm mk e (j + 1) (acc + (rd MV MK fm (mk.getD j 0)).im) else acc
termination_by e - j

/-- `Σ` of the members `mk[j .. e)` in one pass (both words). -/
@[specialize] def memGo (MV : Array FE2) (MK : Array ℕ) (fm : ℕ → FE2) (mk : Array ℕ) (e j : ℕ) (re im : FK) : FE2 :=
  if j < e then
    let v := rd MV MK fm (mk.getD j 0)
    memGo MV MK fm mk e (j + 1) (re + v.re) (im + v.im)
  else ⟨re, im⟩
termination_by e - j

/-- The accumulator `R + (I + x·T)·X`. -/
def accE (R I T : FK) : FE2 := ⟨R, I + FK.x * T⟩

/-- **A bucket's groups from `g` on**, the sum in three words. -/
@[specialize] def bkGo (b : FBk) (KV MV : Array FE2) (KK MK : Array ℕ) (fk fm : ℕ → FE2) (g : ℕ) (R I T : FK) : FE2 :=
  if g < b.gk.size then
    let s := b.off.getD g 0
    let e := b.off.getD (g + 1) 0
    let sm := memGo MV MK fm b.mm e s 0 0
    let sr := sm.re
    let si := sm.im
    let k := rd KV KK fk (b.gk.getD g 0)
    let p0 := mulI k.re sr
    let p1 := mulI k.im si
    let m := mulI (k.re + k.im) (sr + si)
    bkGo b KV MV KK MK fk fm (g + 1) (R + (p0 + p1)) (I + (m + p0 + p1)) (T + p1)
  else accE R I T
termination_by b.gk.size - g

/-- A bucket's sum, keys and members by `byRow`. -/
@[specialize] def bkSum (b : FBk) (SK WK : Array ℕ) (SV WV : Array FE2) (fs fw : ℕ → FE2) : FE2 :=
  if b.byRow then bkGo b SV WV SK WK fs fw 0 0 0 0 else bkGo b WV SV WK SK fw fs 0 0 0 0

section Loops

variable (MV : Array FE2) (MK : Array ℕ) (fm : ℕ → FE2) (mk : Array ℕ)

theorem memRe_eq (e : ℕ) : ∀ (d j : ℕ) (acc : FK), e - j = d →
    memRe MV MK fm mk e j acc = acc + ((List.range' j (e - j)).map fun j' => (rd MV MK fm (mk.getD j' 0)).re).sum
  | 0, j, acc, hd => by
    rw [memRe, if_neg (by omega), hd]; simp
  | d + 1, j, acc, hd => by
    rw [memRe, if_pos (by omega), memRe_eq e d (j + 1) _ (by omega),
      show e - j = (e - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, add_assoc]

theorem memIm_eq (e : ℕ) : ∀ (d j : ℕ) (acc : FK), e - j = d →
    memIm MV MK fm mk e j acc = acc + ((List.range' j (e - j)).map fun j' => (rd MV MK fm (mk.getD j' 0)).im).sum
  | 0, j, acc, hd => by
    rw [memIm, if_neg (by omega), hd]; simp
  | d + 1, j, acc, hd => by
    rw [memIm, if_pos (by omega), memIm_eq e d (j + 1) _ (by omega),
      show e - j = (e - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, add_assoc]

theorem fe2_sum_re {α : Type} (l : List α) (f : α → FE2) : ((l.map f).sum).re = (l.map fun x => (f x).re).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl

theorem fe2_sum_im {α : Type} (l : List α) (f : α → FE2) : ((l.map f).sum).im = (l.map fun x => (f x).im).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl

theorem memGo_eq (e : ℕ) : ∀ (d j : ℕ) (re im : FK), e - j = d →
    memGo MV MK fm mk e j re im = (⟨re, im⟩ : FE2) +
      ((List.range' j (e - j)).map fun j' => rd MV MK fm (mk.getD j' 0)).sum
  | 0, j, re, im, hd => by
    rw [memGo, if_neg (by omega), hd]; simp
  | d + 1, j, re, im, hd => by
    rw [memGo, if_pos (by omega), memGo_eq e d (j + 1) _ _ (by omega),
      show e - j = (e - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

/-- The members' sum. -/
theorem mem_pair (e s : ℕ) :
    (⟨memRe MV MK fm mk e s 0, memIm MV MK fm mk e s 0⟩ : FE2) =
      ((List.range' s (e - s)).map fun j => rd MV MK fm (mk.getD j 0)).sum := by
  rw [memRe_eq MV MK fm mk e _ s 0 rfl, memIm_eq MV MK fm mk e _ s 0 rfl, zero_add, zero_add, ← fe2_sum_re,
    ← fe2_sum_im]

end Loops

theorem fe2_mul_def (a b : FE2) : a * b =
    ⟨a.re * b.re + a.im * b.im, (a.re + a.im) * (b.re + b.im) + a.re * b.re + a.im * b.im + FK.x * (a.im * b.im)⟩ :=
  rfl

theorem fe2_add_def (a b : FE2) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl

theorem accE_step (R I T : FK) (k s : FE2) :
    accE (R + (mulI k.re s.re + mulI k.im s.im))
        (I + (mulI (k.re + k.im) (s.re + s.im) + mulI k.re s.re + mulI k.im s.im)) (T + mulI k.im s.im) =
      accE R I T + k * s := by
  show (⟨R + (k.re * s.re + k.im * s.im),
      I + ((k.re + k.im) * (s.re + s.im) + k.re * s.re + k.im * s.im) + FK.x * (T + k.im * s.im)⟩ : FE2) =
    ⟨R + (k.re * s.re + k.im * s.im),
      (I + FK.x * T) + ((k.re + k.im) * (s.re + s.im) + k.re * s.re + k.im * s.im + FK.x * (k.im * s.im))⟩
  congr 1
  ring

theorem accE_zero : accE 0 0 0 = 0 := by
  show (⟨0, 0 + FK.x * 0⟩ : FE2) = ⟨0, 0⟩
  rw [mul_zero, add_zero]

theorem bkGo_eq (b : FBk) (KV MV : Array FE2) (KK MK : Array ℕ) (fk fm : ℕ → FE2) :
    ∀ (d g : ℕ) (R I T : FK), b.gk.size - g = d →
      bkGo b KV MV KK MK fk fm g R I T = accE R I T + ((List.range' g (b.gk.size - g)).map fun g' =>
        rd KV KK fk (b.gk.getD g' 0) * ((b.mem g').map fun j => rd MV MK fm (b.mm.getD j 0)).sum).sum
  | 0, g, R, I, T, hd => by
    rw [bkGo, if_neg (by omega), hd]; simp
  | d + 1, g, R, I, T, hd => by
    rw [bkGo, if_pos (by omega)]
    simp only
    have hs := memGo_eq MV MK fm b.mm (b.off.getD (g + 1) 0) _ (b.off.getD g 0) 0 0 rfl
    rw [show (⟨0, 0⟩ : FE2) = 0 from rfl, zero_add] at hs
    set sm := memGo MV MK fm b.mm (b.off.getD (g + 1) 0) (b.off.getD g 0) 0 0
    have := accE_step R I T (rd KV KK fk (b.gk.getD g 0)) sm
    rw [bkGo_eq b KV MV KK MK fk fm d (g + 1) _ _ _ (by omega), this, show b.gk.size - g = (b.gk.size - (g + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, List.sum_cons, hs]
    simp only [FBk.mem, add_assoc]

/-- **A bucket's sum**: `Σ_g key_g·Σ_{members} val`. -/
theorem bkGo_zero (b : FBk) (KV MV : Array FE2) (KK MK : Array ℕ) (fk fm : ℕ → FE2) :
    bkGo b KV MV KK MK fk fm 0 0 0 0 = ((List.range b.gk.size).map fun g =>
      rd KV KK fk (b.gk.getD g 0) * ((b.mem g).map fun j => rd MV MK fm (b.mm.getD j 0)).sum).sum := by
  rw [bkGo_eq b KV MV KK MK fk fm _ 0 0 0 0 rfl, List.range_eq_range', Nat.sub_zero, accE_zero, zero_add]

/-! ## The evaluation -/

/-- The sum over the buckets and the singles (as `covSum`, the buckets flat). -/
def flatSum (ft : FCov) (a : List FE2) (T : FE2) (fsv fcv fov fy : ℕ → FE2) (SV CV OV : Array FE2) : FE2 :=
  (List.range 8).foldl (fun s β =>
    let al := β % 2 == 1
    let b := ft.bk.getD β default
    let S := if al then bkSum b ft.slots ft.als SV CV fsv fcv else bkSum b ft.slots ft.ods SV OV fsv fov
    s + eqAtF a (β / 2) * ((if al then T else 1) * S)) 0 +
    ft.sgl.foldl (fun s e => s + e.c * (eqAtF a e.o * (fsv e.x * fy e.y))) 0

/-- The three tables of a point (`slots`, aligned cells, odd cells). -/
def flatTabs (ft : FCov) (mid bt b : List FE2) : Array FE2 × Array FE2 × Array FE2 :=
  let sm := mkSEq mid
  let st := mkSEq bt
  let sb := mkSEq b
  (ft.slots.map fun x => sm.atI mid x, ft.als.map fun c => st.atI bt c,
    ft.ods.map fun c => sb.atI b (2 * c + 1) + xF * sb.atI b (2 * c + 2))

/-- **The flat cover-form `Φ_Q`** (`phiCov` of the decoded table at a point not of 43 coordinates). -/
def phiFlat (ft : FCov) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let mid := (pt.drop 2).take 20
    let b := pt.drop 22
    let bt := b.tail
    let b0 := b.headD 0
    let sm := mkSEq mid
    let st := mkSEq bt
    let sb := mkSEq b
    let tabs := flatTabs ft mid bt b
    flatSum ft a ((1 + b0) + xF * b0) (fun x => sm.at mid x) (fun c => st.at bt c)
      (fun c => sb.at b (2 * c + 1) + xF * sb.at b (2 * c + 2)) (fun y => sb.at b y) tabs.1 tabs.2.1 tabs.2.2
  else phiCov ft.toCov pt

/-! ## Correctness -/

theorem getD_mapRange {α : Type} (n : ℕ) (f : ℕ → α) (d : α) (β : ℕ) (hβ : β < n) :
    ((List.range n).map f).toArray.getD β d = f β := by
  simp [Array.getD, hβ]

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) (l : List β) (h : ∀ x ∈ l, ∀ s, f s x = g s x) :
    ∀ a, l.foldl f a = l.foldl g a := by
  induction l with
  | nil => intro a; rfl
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, h x (by simp) a]
    exact ih (fun y hy s => h y (by simp [hy]) s) _

/-- A bucket's groups summed as `grpSum` sums them. -/
theorem grps_sum (b : FBk) (kk mm : Array ℕ) (fk fm : ℕ → FE2) :
    ((b.grps kk mm).toList.map fun g => fk g.v * (g.mem.toList.map fun m => fm m.v).sum).sum =
      ((List.range b.gk.size).map fun g =>
        rd (kk.map fk) kk fk (b.gk.getD g 0) * ((b.mem g).map fun j => rd (mm.map fm) mm fm (b.mm.getD j 0)).sum).sum := by
  simp only [FBk.grps, List.toList_toArray, List.map_map, Function.comp_def, rd_map]

theorem covSum_toCov (ft : FCov) (a : List FE2) (T : FE2) (fsv fcv fov fy : ℕ → FE2) :
    covSum ft.toCov a T fsv fcv fov fy (ft.slots.map fsv) (ft.als.map fcv) (ft.ods.map fov) =
      flatSum ft a T fsv fcv fov fy (ft.slots.map fsv) (ft.als.map fcv) (ft.ods.map fov) := by
  unfold covSum flatSum
  refine congrArg₂ (· + ·) ?_ rfl
  refine foldl_congr_mem _ _ _ (fun β hβ s => ?_) 0
  have hβ8 : β < 8 := List.mem_range.mp hβ
  have key : ∀ (kk mm : Array ℕ) (fk fm : ℕ → FE2) (rows cols : Array CGrp),
      grpSum kk (kk.map fk) fk mm (mm.map fm) fm rows cols =
        (rows.toList.map fun g => fk g.v * (g.mem.toList.map fun m => fm m.v).sum).sum +
          (cols.toList.map fun g => fm g.v * (g.mem.toList.map fun m => fk m.v).sum).sum := by
    intro kk mm fk fm rows cols
    simp only [grpSum, memT_eq, lk_eq, arr_foldl_sum]
  rcases Bool.eq_false_or_eq_true (β % 2 == 1) with hal | hal <;>
    by_cases hb : (ft.bk.getD β default).byRow <;>
    simp only [FCov.toCov, getD_mapRange 8 _ _ β hβ8, FCov.cells, hal, hb, if_true, if_false, Bool.false_eq_true,
      bkSum, key, bkGo_zero, ← grps_sum] <;> simp

/-- **The flat evaluator is `phiCov` of its decoded table.** -/
theorem phiFlat_eq (ft : FCov) (pt : List FE2) : phiFlat ft pt = phiCov ft.toCov pt := by
  unfold phiFlat phiCov
  split
  · unfold covEval
    simp only [flatTabs, SEq.atI_eq]
    rw [← covSum_toCov]
    rfl
  · rfl

/-- **The flat `Φ_Q` computes `Φ_Q`** once TWT's start-up check passed on the decoded table. -/
theorem phiOk_flat {Q : Program} {lay : Lay} {ft : FCov} (h : covCheck ft.toCov (Lvm6.Ty.entsE Q lay) = true) :
    PhiOk (phiFlat ft) Q lay := fun pt => by rw [phiFlat_eq]; exact phiCov_ents _ _ h pt

/-- **The typed phase with the flat `Φ_Q`.** -/
theorem tw_typedPhase6_flat (sh : Lvm6.Shape) (i : Lvm6.Ty.TyInst6) (hlay : Lvm6.QD.TyLayOk i.Ti) {ft : FCov}
    (h : covCheck ft.toCov (Lvm6.Ty.entsE i.Ti.Q i.Ti.lay) = true) :
    TwinF (List.map FClaim.dec) (Lvm6.Ty.typedPhase6 sh i) (fTypedPhase6 sh i (phiFlat ft)) :=
  tw_typedPhase6 sh i hlay (phiOk_flat h)

/-! ## The flat table of a cover (a hint) -/

/-- A bucket's groups flattened. -/
def flatGrps (byRow : Bool) (gs : Array CGrp) : FBk :=
  let r := gs.foldl (fun (st : Array ℕ × Array ℕ × Array ℕ) g =>
    (st.1.push g.k, st.2.1.push st.2.2.size, g.mem.foldl (fun mk m => mk.push m.k) st.2.2)) (#[], #[], #[])
  ⟨byRow, r.1, r.2.1.push r.2.2.size, r.2.2⟩

/-- **The flat table of a cover** (not proved: the check on `toCov` decides). -/
def FCov.ofCov (c : Cov) : FCov :=
  ⟨c.slots, c.als, c.ods,
    ((List.range 8).map fun β =>
      let rows := c.rowsB.getD β #[]
      if rows.size = 0 then flatGrps false (c.colsB.getD β #[]) else flatGrps true rows).toArray, c.sgl⟩

end Lvm6.V

end ScopeLvm6VPhiV

section ScopeLvm6QKEndAlg
-- New for lvm6 (WP CB-E). The weight algebra of the two Keccak input ends (FORMAT6 §6.2 row 10,
-- §6.3) in CB's circuit form: the claim's weights after a layer are product weights through the
-- transpose, so the ends' slice weights are lane forms of three rotated sums of the slices.


/-!
# The input ends' weight algebra (CB-E)

A claim after a layer carries `W = Lᵀ(batchWF p β)` (`WRep.lt`). Here, over a field or at `E2`:

* `batchW_eq`, `laneWB` (the 25 lane weights of the batch) are CB-L's (`Lvm6QKLayAlg`).
* **`laneForm_pairs`**: a lane form (`laneFormF`) is a sum over 11 fixed (lane, shift) pairs.
* The slice vectors of the byte shift: `uHi s z = s_{z−8}` (`z ≥ 8`), `uLo s z = s_{z+56}`
  (`z < 8`), `uS s z = s_z`; **`rot_hi`**, **`rot_lo`** (their rotated sums as plain sums) and
  **`rot_s`** (`rotSum uS = rotSum uHi + rotSum uLo`, both shifted by 56): 4,096 products for
  all three tables.
* **`shW_dot`**: `Σ_z s_z·shW(W, o, z)` is lane `o` against `uHi` plus lane `o+1` against `uLo`.
* **`treeSum`**: the tree end's check sum `Σ_z treeWt(…, z)·s_z` on `Lᵀ(prodWG A B)` is
  `c^P·Σ_{o<8} eq(ϱ, o)·X(o) + c^L·Σ_{o<4} eq(ϱ, o)·X(o) + c^M·Σ_{ℓ<25} eq(ϱ, 8+ℓ)·LD(ℓ)`,
  `X(o) = laneForm(rotSum uHi)(o) + laneForm(rotSum uLo)(o+1)`, `LD = laneForm(rotSum uS)`.
* **`spSum`**: the sponge's: `(1+r)·Σ_ℓ eq(ϱ, ℓ)·LD(ℓ) + r·Σ_ℓ eq(ϱ, 25+ℓ)·LD(ℓ)`.
-/

set_option autoImplicit false

namespace Lvm6.QK.En

open Lvm Lvm.E2V Lvm.Q1 Finset
open Lvm6.K
open LeanVM.Parameters (E2)

section

variable {F : Type} [Field F]

/-! ## Lane forms, slice vectors, rotated sums -/

/-- The 11 (lane weight, shift) pairs of lane `ℓ`'s form. -/
def lanePairs (l : ℕ) : List (ℕ × ℕ) :=
  (Lvm.keccakPi l, Lvm.Q1.rho l) ::
    ((List.range 5).map (fun y ↦ (Lvm.keccakPi ((l % 5 + 1) % 5 + 5 * y),
        Lvm.Q1.rho ((l % 5 + 1) % 5 + 5 * y))) ++
      (List.range 5).map (fun y ↦ (Lvm.keccakPi ((l % 5 + 4) % 5 + 5 * y),
        (Lvm.Q1.rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64)))

theorem laneForm_pairs (B : List F) (R : ℕ → F) (l : ℕ) :
    laneFormF B R l = ((lanePairs l).map fun p ↦ B.getD p.1 0 * R p.2).sum := by
  simp only [laneFormF, lanePairs, sumF_eq_sum, List.map_cons, List.map_append, List.map_map,
    List.sum_cons, List.sum_append, Function.comp_def, add_assoc]

/-- The high part of the byte shift: `s_{z−8}` for `z ≥ 8`. -/
def uHi (s : List F) (z : ℕ) : F := if 8 ≤ z then s.getD (z - 8) 0 else 0

/-- The low part of the byte shift: `s_{z+56}` for `z < 8`. -/
def uLo (s : List F) (z : ℕ) : F := if z < 8 then s.getD (z + 56) 0 else 0

/-- The slices unshifted. -/
def uS (s : List F) (z : ℕ) : F := s.getD z 0

theorem rotSum_mod' (u A : ℕ → F) (t : ℕ) : rotSumG u A (t % 64) = rotSumG u A t := by
  unfold rotSumG
  exact congrArg sumF (List.map_congr_left fun z _ ↦ by rw [Nat.add_mod_mod])

theorem rot_hi (s : List F) (A : ℕ → F) (t : ℕ) :
    rotSumG (uHi s) A t = ∑ i ∈ range 56, s.getD i 0 * A ((i + 8 + t) % 64) := by
  have h := Finset.sum_range_add (fun z ↦ uHi s z * A ((z + t) % 64)) 8 56
  simp only [Nat.reduceAdd] at h
  have h0 : ∑ z ∈ range 8, uHi s z * A ((z + t) % 64) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [uHi, if_neg (by have := Finset.mem_range.mp hz; omega), zero_mul]
  rw [rotSumG, sumF_map_range, h, h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uHi, if_pos (by omega), show 8 + i - 8 = i by omega, show 8 + i + t = i + 8 + t by omega]

theorem rot_lo (s : List F) (A : ℕ → F) (t : ℕ) :
    rotSumG (uLo s) A t = ∑ i ∈ range 8, s.getD (56 + i) 0 * A ((i + t) % 64) := by
  have h := Finset.sum_range_add (fun z ↦ uLo s z * A ((z + t) % 64)) 8 56
  simp only [Nat.reduceAdd] at h
  have h0 : ∑ z ∈ range 56, uLo s (8 + z) * A ((8 + z + t) % 64) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by rw [uLo, if_neg (by omega), zero_mul]
  rw [rotSumG, sumF_map_range, h, h0, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uLo, if_pos (Finset.mem_range.mp hi), Nat.add_comm i 56]

/-- **The unshifted table from the two shifted ones.** -/
theorem rot_s (s : List F) (A : ℕ → F) (t : ℕ) :
    rotSumG (uS s) A t = rotSumG (uHi s) A ((t + 56) % 64) + rotSumG (uLo s) A ((t + 56) % 64) := by
  have h := Finset.sum_range_add (fun z ↦ uS s z * A ((z + t) % 64)) 56 8
  simp only [Nat.reduceAdd] at h
  rw [rot_hi, rot_lo, rotSumG, sumF_map_range, h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uS, show (i + 8 + (t + 56) % 64) % 64 = (i + t) % 64 by omega]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uS, show (i + (t + 56) % 64) % 64 = (56 + i + t) % 64 by omega]

/-- **A lane of `Lᵀ(prodWG A B)` against a slice vector** (`lane_dotG` as a `Finset` sum). -/
theorem ld (A : ℕ → F) (B : List F) (u : ℕ → F) {l : ℕ} (hl : l < 25) :
    ∑ z ∈ range 64, u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0 =
      laneFormF B (rotSumG u A) l := by
  rw [← sumF_map_range]
  exact lane_dotG A u B hl

theorem sum_ite_lt (f : ℕ → F) {n m : ℕ} (h : n ≤ m) :
    ∑ o ∈ range m, (if o < n then f o else 0) = ∑ o ∈ range n, f o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : ∑ o ∈ range n, (if o < n then f o else 0) = ∑ o ∈ range n, f o :=
    Finset.sum_congr rfl fun o ho ↦ if_pos (Finset.mem_range.mp ho)
  have h2 : ∑ x ∈ range k, (if n + x < n then f (n + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ if_neg (by omega)
  rw [Finset.sum_range_add, h1, h2, add_zero]

theorem sum_ite_off (a n : ℕ) (h : a + n ≤ 64) (g : ℕ → F) :
    ∑ o ∈ range 64, (if a ≤ o ∧ o < a + n then g o else 0) = ∑ l ∈ range n, g (a + l) := by
  have hsplit : 64 = a + (64 - a) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h0 : ∑ o ∈ range a, (if a ≤ o ∧ o < a + n then g o else 0) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ if_neg (by have := Finset.mem_range.mp ho; omega)
  rw [h0, zero_add, ← sum_ite_lt (fun l ↦ g (a + l)) (show n ≤ 64 - a by omega)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x < n
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hx]
  · rw [if_neg (by omega), if_neg hx]

theorem sum_range_two (f : ℕ → F) : ∑ m ∈ range 2, f m = f 0 + f 1 := by
  simp [Finset.sum_range_succ]

end

/-! ## The byte shift's pull-back against the slices -/

theorem shW_dot (w s : List E2) (o : ℕ) :
    ∑ z ∈ range 64, shW w o z * s.getD z 0 =
      ∑ z ∈ range 64, uHi s z * w.getD (64 * o + z) 0 +
        ∑ z ∈ range 64, uLo s z * w.getD (64 * (o + 1) + z) 0 := by
  have h1 := Finset.sum_range_add (fun z ↦ shW w o z * s.getD z 0) 56 8
  have h2 := Finset.sum_range_add (fun z ↦ uHi s z * w.getD (64 * o + z) 0) 8 56
  have h3 := Finset.sum_range_add (fun z ↦ uLo s z * w.getD (64 * (o + 1) + z) 0) 8 56
  simp only [Nat.reduceAdd] at h1 h2 h3
  have e1 : ∑ x ∈ range 8, uHi s x * w.getD (64 * o + x) 0 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [uHi, if_neg (by have := Finset.mem_range.mp hx; omega), zero_mul]
  have e2 : ∑ x ∈ range 56, uLo s (8 + x) * w.getD (64 * (o + 1) + (8 + x)) 0 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [uLo, if_neg (by omega), zero_mul]
  rw [h1, h2, h3, e1, e2, zero_add, add_zero]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
  · rw [shW, if_pos (Finset.mem_range.mp hx), uHi, if_pos (by omega), show 8 + x - 8 = x by omega,
      show 64 * o + x + 8 = 64 * o + (8 + x) by omega]
    ring
  · rw [shW, if_neg (by omega), uLo, if_pos (Finset.mem_range.mp hx),
      show 64 * (o + 1) + (56 + x) - 56 = 64 * (o + 1) + x by omega, show x + 56 = 56 + x by omega]
    ring

/-! ## The two check sums -/

/-- Slot `o`'s shifted lane pair: lane `o` against `uHi`, lane `o + 1` against `uLo`. -/
def XF (A : ℕ → E2) (B s : List E2) (o : ℕ) : E2 :=
  laneFormF B (rotSumG (uHi s) A) o + laneFormF B (rotSumG (uLo s) A) (o + 1)

theorem eqAt_kernelN {ϱs : List E2} {n o : ℕ} (hϱ : ϱs.length = n) (ho : o < 2 ^ n) :
    Lvm.E2V.eqAtF ϱs o = (eqKernelF ϱs).getD o 0 := by
  rw [eqKernelF_getD, hϱ, if_pos ho]

theorem eqAt_kernel {ϱs : List E2} (hϱ : ϱs.length = 6) {o : ℕ} (ho : o < 64) :
    Lvm.E2V.eqAtF ϱs o = (eqKernelF ϱs).getD o 0 :=
  eqAt_kernelN hϱ (lt_of_lt_of_eq ho (by norm_num))

/-- **The zero-midstate tree end's check sum** as lane forms of the two rotated sums (tree slots `0..7`). -/
theorem treeSum (A : ℕ → E2) (B : List E2) (rtop ϱtop : E2) (ϱs s : List E2)
    (hϱ : ϱs.length = 3) :
    ∑ z ∈ range 64, treeWt rtop ϱtop (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      (1 + rtop) * (1 + ϱtop) * ∑ o ∈ range 8, (eqKernelF ϱs).getD o 0 * XF A B s o +
      rtop * ϱtop * ∑ o ∈ range 4, (eqKernelF ϱs).getD o 0 * XF A B s o := by
  have hP : ∀ o < 8, ∑ z ∈ range 64, pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
      XF A B s o := by
    intro o ho
    have h : ∑ z ∈ range 64, pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
        ∑ z ∈ range 64, shW (linearTransposeF (prodWG A B)) o z * s.getD z 0 :=
      Finset.sum_congr rfl fun z _ ↦ by rw [pwP, if_pos ho]
    rw [h, shW_dot, ld A B (uHi s) (show o < 25 by omega),
      ld A B (uLo s) (show o + 1 < 25 by omega), XF]
  have hL : ∀ o, ∑ z ∈ range 64, pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
      if o < 4 then XF A B s o else 0 := by
    intro o
    by_cases ho : o < 4
    · have h : ∑ z ∈ range 64, pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
          ∑ z ∈ range 64, shW (linearTransposeF (prodWG A B)) o z * s.getD z 0 :=
        Finset.sum_congr rfl fun z _ ↦ by rw [pwL, if_pos ho]
      rw [if_pos ho, h, shW_dot, ld A B (uHi s) (show o < 25 by omega),
        ld A B (uLo s) (show o + 1 < 25 by omega), XF]
    · rw [if_neg ho]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [pwL, if_neg ho, zero_mul]
  have hsplit : ∀ z, treeWt rtop ϱtop (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ o ∈ range 8, (eqKernelF ϱs).getD o 0 *
        ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
          rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)) := by
    intro z
    rw [treeWt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [eqAt_kernelN hϱ (lt_of_lt_of_eq (Finset.mem_range.mp ho) (by norm_num))]
    ring
  have hinner : ∀ o ∈ range 8, ∑ z ∈ range 64, (eqKernelF ϱs).getD o 0 *
        ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
          rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)) =
      (1 + rtop) * (1 + ϱtop) * ((eqKernelF ϱs).getD o 0 * XF A B s o) +
        rtop * ϱtop * (if o < 4 then (eqKernelF ϱs).getD o 0 * XF A B s o else 0) := by
    intro o ho
    have ho' := Finset.mem_range.mp ho
    have hf : ∑ z ∈ range 64, (eqKernelF ϱs).getD o 0 *
          ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
            rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)) =
        (eqKernelF ϱs).getD o 0 * ((1 + rtop) * (1 + ϱtop) *
            ∑ z ∈ range 64, pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 +
          rtop * ϱtop *
            ∑ z ∈ range 64, pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hf, hP o ho', hL o]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun z _ ↦ hsplit z, Finset.sum_comm,
    Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ite_lt (n := 4) (m := 8) _ (by norm_num)]

/-- **The multi-segment (`D = 3, S = 8`) sponge end's check sum** as lane forms of the rotated sum. -/
theorem spSumMulti (A : ℕ → E2) (B : List E2) (rseg ϱs s : List E2)
    (hr : rseg.length = 3) (hϱ : ϱs.length = 8) :
    ∑ z ∈ range 64, Lvm6.KB.spWtB rseg (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m ∈ range 8, (eqKernelF rseg).getD m 0 *
        ∑ l ∈ range 25, (eqKernelF ϱs).getD (25 * m + l) 0 *
          laneFormF B (rotSumG (uS s) A) l := by
  have hz : ∀ z, Lvm6.KB.spWtB rseg (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m ∈ range 8, ∑ l ∈ range 25, (eqKernelF rseg).getD m 0 *
        ((eqKernelF ϱs).getD (25 * m + l) 0 *
          (uS s z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0)) := by
    intro z
    rw [Lvm6.KB.spWtB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.mp hl
    rw [eqAt_kernelN hr (show m < 2 ^ 3 by omega),
      eqAt_kernelN hϱ (show 25 * m + l < 2 ^ 8 by omega), uS]
    ring
  rw [Finset.sum_congr rfl fun z _ ↦ hz z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.mp hl
  rw [← Finset.mul_sum, ← Finset.mul_sum, ld A B (uS s) hl']

end Lvm6.QK.En

end ScopeLvm6QKEndAlg

section ScopeLvm6QKLayKit
-- New for lvm6 (WP CB-L). The layer gadget's parts as season-1 `BM` programs on `C2` cells
-- (`LvmE2QWKit`), with their values in `E2` (`Hs` form): the projection, the iota sums, the
-- instance weights, Horner, the lane forms, the lane weights, the rotated-sum tables and the two
-- final-check weights.


/-!
# The layer gadget's parts (CB-L)

Every table is read with the zero cell `z` as its default (`getD k z`), so a read past the end
is `0` (`ev2_getDz`). Values are stated in `E2` (`ev2`): `hs2_*` restate the kit's `Hs` lemmas.

* `projG`: `Σ_c (Σ_{i: mask_i ∋ c} μ_i)·product_c` (`projectedF`); `iotaG`: `ι(rc, W)` from the
  seven weights `W(2^i − 1)`; `instG`: `instWeightsF s`; `hornerG`: `polyEvalF`.
* `laneFormG`: `laneFormF`; `laneWG`: the next claim's lane weights (`laneWB`); `firstIotaG`,
  `ltIotaG`: the seven weights `W(2^i − 1)` of the two kinds of claim.
* `firstDotG`, `ltDotG`: the final check's weight `dot(eq(lp)[:1600], W)` (`dot_prod`,
  `dot_lt`); `ltDotG` builds the rotated sum through `shiftLHG`'s tables (`lowG`, `highG`,
  `shiftG`).
* `failG`: an assertion that fails under the gate (an ill-shaped claim).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm.Q1 (eqAtG prodWG rotSumG laneFormF flipFormG rcBitG iotaFG lowTabG highTabG shiftLHG iotaPos
  rho lt_flipG shift_LHG iotaF_reduceG)

variable {c : Ctx} {M : Mem}

/-! ## Values in `E2` -/

theorem ev2_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by simp [ev2, hz]

theorem ev2_one' {one : C2} (h : one.val M = 1) : ev2 M one = 1 := by simp [ev2, h]

/-- A table read with the zero cell as default. -/
theorem ev2_getDz {l : List C2} {L : List E2} (h : l.map (ev2 M) = L) {z : C2} (hz : ev2 M z = 0)
    (k : ℕ) : ev2 M (l.getD k z) = L.getD k 0 := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hz]

theorem getD_map_range (f : ℕ → E2) {n k : ℕ} (hk : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem hs2_mul (a b d : C2) : Hs c M (g2Mul a b d) (fun r ↦ ev2 M r = ev2 M a * ev2 M b + ev2 M d) :=
  hs_mono (hs_g2Mul a b d) fun _ hr ↦ ev2_mul hr

theorem hs2_add (a b : C2) : Hs c M (g2Add a b) (fun r ↦ ev2 M r = ev2 M a + ev2 M b) :=
  hs_mono (hs_g2Add a b) fun _ hr ↦ ev2_add hr

theorem hs2_one (a : C2) : Hs c M (g2One a) (fun r ↦ ev2 M r = 1 + ev2 M a) :=
  hs_mono (hs_g2One a) fun _ hr ↦ by simp [ev2, hr]

theorem hs2_const (k : E2) (a : C2) :
    Hs c M (g2Const (FE2.ringEquivE2.symm k) a) (fun r ↦ ev2 M r = k) :=
  hs_mono (hs_g2Const _ a) fun _ hr ↦ by
    rw [ev2, hr, ← FE2.ringEquivE2_apply, RingEquiv.apply_symm_apply]

theorem hs2_sum : ∀ (s : C2) (cs : List C2),
    Hs c M (g2Sum s cs) (fun r ↦ ev2 M r = ev2 M s + (cs.map (ev2 M)).sum)
  | s, [] => hs_pure (by simp)
  | s, x :: cs => hs_bind (hs2_add s x) fun s' hs' ↦ hs_mono (hs2_sum s' cs) fun r hr ↦ by
    rw [hr, hs', List.map_cons, List.sum_cons, add_assoc]

theorem hs2_dot : ∀ (acc : C2) (l : List (C2 × C2)),
    Hs c M (g2Dot acc l) (fun r ↦ ev2 M r = ev2 M acc + (l.map fun e ↦ ev2 M e.1 * ev2 M e.2).sum)
  | acc, [] => hs_pure (by simp)
  | acc, (a, b) :: l => hs_bind (hs2_mul a b acc) fun s hs ↦ hs_mono (hs2_dot s l) fun r hr ↦ by
    rw [hr, hs, List.map_cons, List.sum_cons]; ring

theorem hs2_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) (fun r ↦ ev2 M r = g a)) →
      Hs c M (mapB f l) (fun rs ↦ rs.map (ev2 M) = l.map g)
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
    hs_bind (hs2_mapB f g l fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) fun rs hrs ↦
      hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

/-- **The `eq` table** of a point, in `E2`. -/
theorem hs_tab {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (pt : List C2) :
    Hs c M (g2EqTab z [one] pt) (fun t ↦ t.map (ev2 M) = eqKernelF (pt.map (ev2 M))) :=
  hs_mono (hs_g2EqTab hz [one] pt) fun _ ht ↦ eqTab_ev2 hone pt ht

/-! ## The projection -/

/-- **The projection** `Σ_c (Σ_{i: mask_i ∋ c} μ_i)·product_c`. -/
def projG (z : C2) (mu prodC : List C2) : BM C2 :=
  mapB (fun c' ↦ g2Sum z ((mu.zip Lvm.rmfeProject).filterMap fun p ↦
    if p.2.testBit c' then some p.1 else none)) (List.range 47) >>= fun P ↦
  g2Dot z ((List.range 47).map fun c' ↦ (P.getD c' z, prodC.getD c' z))

theorem filt_ev2 (c' : ℕ) : ∀ (mu : List C2) (masks : List ℕ),
    ((mu.zip masks).filterMap fun p ↦ if p.2.testBit c' then some p.1 else none).map (ev2 M) =
      ((mu.map (ev2 M)).zip masks).filterMap fun p ↦ if p.2.testBit c' then some p.1 else none
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: mu, k :: ks => by
    by_cases h : k.testBit c' <;> simp [List.filterMap_cons, h, filt_ev2 c' mu ks]

theorem projectedF_eq (cl : KClaim E2) (product : List E2) :
    projectedF cl product = sumF ((List.range 47).map fun c' ↦
      sumF ((cl.mu.zip Lvm.rmfeProject).filterMap fun p ↦
        if p.2.testBit c' then some p.1 else none) * product.getD c' 0) := rfl

theorem hs_projG {z : C2} (hz : z.val M = 0) (mu prodC : List C2) (cl : KClaim E2)
    (hmu : mu.map (ev2 M) = cl.mu) (product : List E2) (hp : prodC.map (ev2 M) = product) :
    Hs c M (projG z mu prodC) (fun r ↦ ev2 M r = projectedF cl product) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs2_mapB _ (fun c' ↦ sumF ((cl.mu.zip Lvm.rmfeProject).filterMap
    fun p ↦ if p.2.testBit c' then some p.1 else none)) _ fun c' _ ↦ hs_mono (hs2_sum z _) fun r hr ↦ by
      rw [hr, hz', zero_add, filt_ev2, hmu, sumF_eq_sum]) fun P hP ↦ hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, List.map_map, projectedF_eq, sumF_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun c' hc ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hP hz', ev2_getDz hp hz', getD_map_range _ (List.mem_range.mp hc)]

/-! ## The iota sums -/

/-- `ι(rc, W) = Σ_i rcBit_i·W(2^i − 1)` from the seven weights `fs`. -/
def iotaG (z : C2) (step seg : ℕ) (fs : List C2) : BM C2 :=
  mapB (fun i ↦ g2Const (FE2.ringEquivE2.symm (rcBitG (rcAt step seg) i)) z) (List.range 7) >>= fun rcs ↦
  g2Dot z ((List.range 7).map fun i ↦ (rcs.getD i z, fs.getD i z))

theorem hs_iotaG {z : C2} (hz : z.val M = 0) (step seg : ℕ) (hs : step < 12) (hg : seg < 2)
    (fs : List C2) (W : List E2) (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ W.getD (iotaPos i) 0) :
    Hs c M (iotaG z step seg fs) (fun r ↦ ev2 M r = iotaFG (rcAt step seg) W) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs2_mapB _ (fun i ↦ (rcBitG (rcAt step seg) i : E2)) _ fun i _ ↦ hs2_const _ z)
    fun rcs hrcs ↦ hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, iotaF_reduceG (rcAt_mem hs hg), sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hrcs hz', ev2_getDz hfs hz', getD_map_range _ (List.mem_range.mp hi),
    getD_map_range _ (List.mem_range.mp hi)]

/-- `ι(rcAtT step, W) = Σ_i rcBit_i·W(2^i − 1)` from the seven weights `fs` (`D = 24, S = 1`). -/
def iotaT (z : C2) (step : ℕ) (fs : List C2) : BM C2 :=
  mapB (fun i ↦ g2Const (FE2.ringEquivE2.symm (rcBitG (rcAtT step) i)) z) (List.range 7) >>= fun rcs ↦
  g2Dot z ((List.range 7).map fun i ↦ (rcs.getD i z, fs.getD i z))

theorem hs_iotaT {z : C2} (hz : z.val M = 0) (step : ℕ) (hs : step < 24)
    (fs : List C2) (W : List E2) (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ W.getD (iotaPos i) 0) :
    Hs c M (iotaT z step fs) (fun r ↦ ev2 M r = iotaFG (rcAtT step) W) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs2_mapB _ (fun i ↦ (rcBitG (rcAtT step) i : E2)) _ fun i _ ↦ hs2_const _ z)
    fun rcs hrcs ↦ hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, iotaF_reduceG (rcAtT_mem hs), sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hrcs hz', ev2_getDz hfs hz', getD_map_range _ (List.mem_range.mp hi),
    getD_map_range _ (List.mem_range.mp hi)]

/-- `ι(rcAtB step seg, W)` from the seven weights `fs` (`D = 3, S = 8`). -/
def iotaSegB (z : C2) (step seg : ℕ) (fs : List C2) : BM C2 :=
  mapB (fun i ↦ g2Const (FE2.ringEquivE2.symm (rcBitG (rcAtB step seg) i)) z) (List.range 7) >>= fun rcs ↦
  g2Dot z ((List.range 7).map fun i ↦ (rcs.getD i z, fs.getD i z))

theorem hs_iotaSegB {z : C2} (hz : z.val M = 0) (step seg : ℕ) (hs : step < 3) (hg : seg < 8)
    (fs : List C2) (W : List E2) (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ W.getD (iotaPos i) 0) :
    Hs c M (iotaSegB z step seg fs) (fun r ↦ ev2 M r = iotaFG (rcAtB step seg) W) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs2_mapB _ (fun i ↦ (rcBitG (rcAtB step seg) i : E2)) _ fun i _ ↦ hs2_const _ z)
    fun rcs hrcs ↦ hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, iotaF_reduceG (rcAtB_mem hs hg), sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hrcs hz', ev2_getDz hfs hz', getD_map_range _ (List.mem_range.mp hi),
    getD_map_range _ (List.mem_range.mp hi)]

/-- **Multi-segment iota sum** `Σ_{m<8} eq(pt.drop P, m) · ι(rcAtB step m, W)`. -/
def iotaMultiG (z one : C2) (P step : ℕ) (pt fs : List C2) : BM C2 :=
  g2EqTab z [one] (pt.drop P) >>= fun segs ↦
  mapB (fun m ↦ iotaSegB z step m fs) (List.range 8) >>= fun iotas ↦
  g2Dot z ((List.range 8).map fun m ↦ (segs.getD m z, iotas.getD m z))

theorem hs_iotaMultiG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (P step : ℕ)
    (hs : step < 3) (pt fs : List C2) (cl : KClaim E2) (hpt : pt.map (ev2 M) = cl.point)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0) :
    Hs c M (iotaMultiG z one P step pt fs) (fun r ↦ ev2 M r = Lvm6.KB.iotaSB P step cl) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs_tab hz hone (pt.drop P)) fun segs hsegs ↦
    hs_bind (hs2_mapB _ (fun m ↦ iotaFG (rcAtB step m) cl.weights) _ fun m hm ↦
      hs_iotaSegB hz step m hs (List.mem_range.mp hm) fs cl.weights hfs) fun iotas hiotas ↦
    hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, iotaSB_eq, sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hsegs hz', ev2_getDz hiotas hz', List.map_drop, hpt,
    getD_map_range _ (List.mem_range.mp hm)]

/-! ## Instance weights and Horner -/

/-- `acc, acc·s, …` (`n` terms). -/
def powG (z s : C2) : C2 → ℕ → BM (List C2)
  | _, 0 => pure []
  | acc, n + 1 => g2Mul acc s z >>= fun nx ↦ powG z s nx n >>= fun rest ↦ pure (acc :: rest)

theorem hs_powG {z : C2} (hz : z.val M = 0) (s : C2) : ∀ (acc : C2) (n : ℕ),
    Hs c M (powG z s acc n) (fun rs ↦ rs.map (ev2 M) = powersFromF (ev2 M acc) (ev2 M s) n)
  | _, 0 => hs_pure rfl
  | acc, n + 1 => hs_bind (hs2_mul acc s z) fun nx hnx ↦ hs_bind (hs_powG hz s nx n) fun rs hrs ↦
      hs_pure (by simp only [List.map_cons, hrs, hnx, ev2_zero hz, add_zero, powersFromF])

/-- **The instance weights** `μ_e = Σ_{b ∈ e} s^b` (`instWeightsF`). -/
def instG (z one s : C2) : BM (List C2) :=
  powG z s one 24 >>= fun pw ↦
  mapB (fun e ↦ g2Sum z ((List.range 24).filterMap fun b ↦ if e.testBit b then some (pw.getD b z) else none))
    Lvm.rmfeEmbed

theorem filtB_ev2 (P : ℕ → Bool) (g : ℕ → C2) (l : List ℕ) :
    (l.filterMap fun b ↦ if P b then some (g b) else none).map (ev2 M) =
      l.filterMap fun b ↦ if P b then some (ev2 M (g b)) else none := by
  rw [List.map_filterMap]
  congr 1
  funext b
  cases P b <;> rfl

theorem hs_instG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (s : C2) :
    Hs c M (instG z one s) (fun mu ↦ mu.map (ev2 M) = instWeightsF (ev2 M s)) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs_powG hz s one 24) fun pw hpw ↦ ?_
  rw [ev2_one' hone] at hpw
  refine hs_mono (hs2_mapB _ (fun e ↦ sumF ((List.range 24).filterMap fun b ↦
    if e.testBit b then some ((powersF (ev2 M s) 24).getD b 0) else none)) _ fun e _ ↦
      hs_mono (hs2_sum z _) fun r hr ↦ ?_) fun mu hmu ↦ ?_
  · rw [hr, hz', zero_add, filtB_ev2, sumF_eq_sum]
    simp only [ev2_getDz hpw hz', powersF]
  · exact hmu.trans rfl

/-- Horner: `polyEvalF cs x`. -/
def hornerG (z x : C2) : List C2 → BM C2
  | [] => pure z
  | a :: cs => hornerG z x cs >>= fun acc ↦ g2Mul acc x a

theorem hs_hornerG {z : C2} (hz : z.val M = 0) (x : C2) : ∀ cs : List C2,
    Hs c M (hornerG z x cs) (fun r ↦ ev2 M r = polyEvalF (cs.map (ev2 M)) (ev2 M x))
  | [] => hs_pure (by simp [polyEvalF, ev2_zero hz])
  | a :: cs => hs_bind (hs_hornerG hz x cs) fun acc hacc ↦ hs_mono (hs2_mul acc x a) fun r hr ↦ by
      rw [hr, hacc]
      simp [polyEvalF]

/-! ## Lane forms and lane weights -/

/-- **Lane `ℓ`'s form** from the lane weights `B` and a rotated-sum table `R` (`laneFormF`). -/
def laneFormG (z : C2) (B : List C2) (R : ℕ → C2) (l : ℕ) : BM C2 :=
  g2Mul (B.getD (Lvm.keccakPi l) z) (R (rho l)) z >>= fun t1 ↦
  g2Dot t1 ((List.range 5).map fun y ↦ (B.getD (Lvm.keccakPi ((l % 5 + 1) % 5 + 5 * y)) z,
    R (rho ((l % 5 + 1) % 5 + 5 * y)))) >>= fun t2 ↦
  g2Dot t2 ((List.range 5).map fun y ↦ (B.getD (Lvm.keccakPi ((l % 5 + 4) % 5 + 5 * y)) z,
    R ((rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64)))

theorem hs_laneFormG {z : C2} (hz : z.val M = 0) (B : List C2) (Bv : List E2)
    (hB : B.map (ev2 M) = Bv) (R : ℕ → C2) (l : ℕ) :
    Hs c M (laneFormG z B R l) (fun r ↦ ev2 M r = laneFormF Bv (fun s ↦ ev2 M (R s)) l) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs2_mul _ _ _) fun t1 ht1 ↦ hs_bind (hs2_dot _ _) fun t2 ht2 ↦
    hs_mono (hs2_dot _ _) fun r hr ↦ ?_
  rw [hr, ht2, ht1, hz', add_zero]
  simp only [laneFormF, sumF_eq_sum, List.map_map, Function.comp_def, ev2_getDz hB hz']

/-- **The next claim's lane weights** `eq_L(ℓ) + β·(eq_L(x+4) + β·eq_L(x+3))` from `eq_L`'s table. -/
def laneWG (z β : C2) (eL : List C2) : BM (List C2) :=
  mapB (fun l ↦ g2Mul β (eL.getD (keccakAlong (64 * l) 3 / 64) z) (eL.getD (keccakAlong (64 * l) 4 / 64) z) >>=
    fun u ↦ g2Mul β u (eL.getD l z)) (List.range 25)

theorem hs_laneWG {z : C2} (hz : z.val M = 0) (β : C2) (pos eL : List C2)
    (heL : eL.map (ev2 M) = eqKernelF ((pos.drop 6).map (ev2 M))) :
    Hs c M (laneWG z β eL) (fun B ↦ B.map (ev2 M) = laneWB (pos.map (ev2 M)) (ev2 M β)) := by
  have hz' := ev2_zero hz
  unfold laneWB
  refine hs2_mapB _ _ _ fun l _ ↦ hs_bind (hs2_mul _ _ _) fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_
  rw [hr, hu, ev2_getDz heL hz', ev2_getDz heL hz', ev2_getDz heL hz', List.map_drop]
  ring

/-! ## The seven iota weights -/

/-- The first claim's weights at `2^i − 1`: `x^(2^i−1)·B(0)`. -/
def firstIotaG (z : C2) (B : List C2) : BM (List C2) :=
  mapB (fun i ↦ g2Const (FE2.ringEquivE2.symm (nF (2 ^ iotaPos i))) z >>= fun k ↦ g2Mul k (B.getD 0 z) z)
    (List.range 7)

theorem hs_firstIotaG {z : C2} (hz : z.val M = 0) (B : List C2) (Bv : List E2) (hB : B.map (ev2 M) = Bv) :
    Hs c M (firstIotaG z B) (fun fs ↦ fs.map (ev2 M) = (List.range 7).map fun i ↦
      (prodWG (fun zz ↦ (nF (2 ^ zz) : E2)) Bv).getD (iotaPos i) 0) :=
  hs2_mapB _ _ _ fun i hi ↦ hs_bind (hs2_const _ z) fun k hk ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ by
    rw [hr, hk, ev2_getDz hB (ev2_zero hz), ev2_zero hz, add_zero, prodWG_iota _ _ (List.mem_range.mp hi)]

/-- A transposed product claim's weights at `2^i − 1`: the flip forms. -/
def ltIotaG (z : C2) (B A : List C2) : BM (List C2) :=
  mapB (fun i ↦ laneFormG z B (fun s ↦ A.getD ((iotaPos i + s) % 64) z) 0) (List.range 7)

theorem hs_ltIotaG {z : C2} (hz : z.val M = 0) (B : List C2) (Bv : List E2) (hB : B.map (ev2 M) = Bv)
    (A : List C2) (a : List E2) (hA : A.map (ev2 M) = eqKernelF a) :
    Hs c M (ltIotaG z B A) (fun fs ↦ fs.map (ev2 M) = (List.range 7).map fun i ↦
      (linearTransposeF (prodWG (eqAtG a) Bv)).getD (iotaPos i) 0) :=
  hs2_mapB _ _ _ fun i hi ↦ hs_mono (hs_laneFormG hz B Bv hB _ 0) fun r hr ↦ by
    rw [hr, lt_flipG _ _ (List.mem_range.mp hi), flipFormG]
    simp only [ev2_getDz hA (ev2_zero hz), eqAtG]

/-! ## The final check's weights -/

/-- The first claim's: `(Σ_ℓ eq_L(ℓ)·B(ℓ))·(Σ_z eq_Z(z)·x^z)`. -/
def firstDotG (z one : C2) (B lp : List C2) : BM C2 :=
  g2EqTab z [one] (lp.drop 6) >>= fun f ↦
  g2Dot z ((List.range 25).map fun l ↦ (f.getD l z, B.getD l z)) >>= fun s1 ↦
  g2EqTab z [one] (lp.take 6) >>= fun e ↦
  mapB (fun zz ↦ g2Const (FE2.ringEquivE2.symm (nF (2 ^ zz))) z) (List.range 64) >>= fun C ↦
  g2Dot z ((List.range 64).map fun zz ↦ (e.getD zz z, C.getD zz z)) >>= fun s2 ↦
  g2Mul s1 s2 z

theorem hs_firstDotG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (B : List C2)
    (Bv : List E2) (hB : B.map (ev2 M) = Bv) (lp : List C2) (hlp : lp.length = 11) :
    Hs c M (firstDotG z one B lp) (fun r ↦ ev2 M r =
      dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits)
        (prodWG (fun zz ↦ (nF (2 ^ zz) : E2)) Bv)) := by
  have hz' := ev2_zero hz
  refine hs_bind (hs_tab hz hone _) fun f hf ↦ hs_bind (hs2_dot _ _) fun s1 hs1 ↦
    hs_bind (hs_tab hz hone _) fun e he ↦
    hs_bind (hs2_mapB _ (fun zz ↦ (nF (2 ^ zz) : E2)) _ fun zz _ ↦ hs2_const _ z) fun C hC ↦
    hs_bind (hs2_dot _ _) fun s2 hs2 ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_
  rw [hr, hs1, hs2, hz', add_zero, zero_add, zero_add, dot_prod (lp := lp.map (ev2 M)) (by simp [hlp]), sumF_eq_sum,
    sumF_eq_sum, List.map_map, List.map_map]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun l _ ↦ ?_)
    simp only [Function.comp_apply]
    rw [ev2_getDz hf hz', ev2_getDz hB hz', List.map_drop]
  · refine congrArg List.sum (List.map_congr_left fun zz hzz ↦ ?_)
    simp only [Function.comp_apply]
    rw [ev2_getDz he hz', ev2_getDz hC hz', getD_map_range _ (List.mem_range.mp hzz), List.map_take]

/-- `L_c(r_l)` (`lowTabG`): the terms off the carry `c` read as `0`. -/
def lowG (z : C2) (ta tb : List C2) (cc rl : ℕ) : BM C2 :=
  g2Dot z ((List.range 8).map fun zz ↦
    (tb.getD zz z, if (zz + rl) / 8 = cc then ta.getD ((zz + rl) % 8) z else z))

/-- `H(k)` (`highTabG`). -/
def highG (z : C2) (ta tb : List C2) (k : ℕ) : BM C2 :=
  g2Dot z ((List.range 8).map fun zz ↦ (tb.getD zz z, ta.getD ((zz + k) % 8) z))

/-- `shift(r) = L₀·H + L₁·H'` (`shiftLHG`). -/
def shiftG (z : C2) (L0 L1 H : List C2) (r : ℕ) : BM C2 :=
  g2Mul (L1.getD (r % 8) z) (H.getD ((r / 8 + 1) % 8) z) z >>= fun t ↦
    g2Mul (L0.getD (r % 8) z) (H.getD (r / 8) z) t

/-- A transposed product claim's: `Σ_ℓ eq_L(ℓ)·laneForm(B, rotSum(eq(lp₀…₅), eq(a)))(ℓ)`. -/
def ltDotG (z one : C2) (B a lp : List C2) : BM C2 :=
  g2EqTab z [one] ((lp.take 6).take 3) >>= fun tbLo ↦ g2EqTab z [one] ((lp.take 6).drop 3) >>= fun tbHi ↦
  g2EqTab z [one] (a.take 3) >>= fun taLo ↦ g2EqTab z [one] (a.drop 3) >>= fun taHi ↦
  mapB (lowG z taLo tbLo 0) (List.range 8) >>= fun L0 ↦ mapB (lowG z taLo tbLo 1) (List.range 8) >>= fun L1 ↦
  mapB (highG z taHi tbHi) (List.range 8) >>= fun H ↦
  mapB (shiftG z L0 L1 H) (List.range 64) >>= fun sh ↦
  g2EqTab z [one] (lp.drop 6) >>= fun f ↦
  mapB (laneFormG z B fun s ↦ sh.getD (s % 64) z) (List.range 25) >>= fun lf ↦
  g2Dot z ((List.range 25).map fun l ↦ (f.getD l z, lf.getD l z))

theorem hs_ltDotG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (B : List C2) (Bv : List E2)
    (hB : B.map (ev2 M) = Bv) (a : List C2) (ha : a.length = 6) (lp : List C2) (hlp : lp.length = 11) :
    Hs c M (ltDotG z one B a lp) (fun r ↦ ev2 M r =
      dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits)
        (linearTransposeF (prodWG (eqAtG (a.map (ev2 M))) Bv))) := by
  have hz' := ev2_zero hz
  have hav : (a.map (ev2 M)).length = 6 := by simp [ha]
  have hbv : ((lp.map (ev2 M)).take 6).length = 6 := by simp [hlp]
  refine hs_bind (hs_tab hz hone _) fun tbLo htbLo ↦ hs_bind (hs_tab hz hone _) fun tbHi htbHi ↦
    hs_bind (hs_tab hz hone _) fun taLo htaLo ↦ hs_bind (hs_tab hz hone _) fun taHi htaHi ↦ ?_
  rw [List.map_take, List.map_take] at htbLo
  rw [List.map_drop, List.map_take] at htbHi
  rw [List.map_take] at htaLo
  rw [List.map_drop] at htaHi
  have hlow : ∀ cc, ∀ rl ∈ List.range 8, Hs c M (lowG z taLo tbLo cc rl)
      (fun r ↦ ev2 M r = lowTabG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) cc rl) := fun cc rl _ ↦
    hs_mono (hs2_dot z _) fun r hr ↦ by
      rw [hr, hz', zero_add, lowTabG, sumF_eq_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
      simp only [Function.comp_apply, apply_ite (ev2 M), ev2_getDz htbLo hz', ev2_getDz htaLo hz', hz',
        mul_ite, mul_zero, eqAtG]
  refine hs_bind (hs2_mapB _ _ _ (hlow 0)) fun L0 hL0 ↦ hs_bind (hs2_mapB _ _ _ (hlow 1)) fun L1 hL1 ↦
    hs_bind (hs2_mapB _ (fun k ↦ highTabG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) k) _ fun k _ ↦
      hs_mono (hs2_dot z _) fun r hr ↦ by
        rw [hr, hz', zero_add, highTabG, sumF_eq_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun zz _ ↦ ?_)
        simp only [Function.comp_apply, ev2_getDz htbHi hz', ev2_getDz htaHi hz', eqAtG]) fun H hH ↦ ?_
  have hL0' : ∀ rl < 8, ev2 M (L0.getD rl z) = lowTabG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) 0 rl :=
    fun rl h ↦ by rw [ev2_getDz hL0 hz', getD_map_range _ h]
  have hL1' : ∀ rl < 8, ev2 M (L1.getD rl z) = lowTabG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) 1 rl :=
    fun rl h ↦ by rw [ev2_getDz hL1 hz', getD_map_range _ h]
  have hH' : ∀ k < 8, ev2 M (H.getD k z) = highTabG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) k :=
    fun k h ↦ by rw [ev2_getDz hH hz', getD_map_range _ h]
  refine hs_bind (hs2_mapB _ (fun r ↦ shiftLHG (a.map (ev2 M)) ((lp.map (ev2 M)).take 6) r) _
    fun r hr ↦ hs_bind (hs2_mul _ _ _) fun t ht ↦ hs_mono (hs2_mul _ _ _) fun u hu ↦ by
      have hr64 : r < 64 := List.mem_range.mp hr
      rw [hu, ht, hz', add_zero, hL0' _ (Nat.mod_lt _ (by norm_num)), hL1' _ (Nat.mod_lt _ (by norm_num)),
        hH' (r / 8) (by omega), hH' _ (Nat.mod_lt _ (by norm_num)), shiftLHG]) fun sh hsh ↦ ?_
  have hsh' : ∀ s, ev2 M (sh.getD (s % 64) z) =
      rotSumG (eqAtG ((lp.map (ev2 M)).take 6)) (eqAtG (a.map (ev2 M))) s := fun s ↦ by
    rw [ev2_getDz hsh hz', getD_map_range _ (Nat.mod_lt s (by norm_num : (64 : ℕ) > 0)),
      ← shift_LHG hav hbv (Nat.mod_lt _ (by norm_num)), rotSum_mod]
  refine hs_bind (hs_tab hz hone _) fun f hf ↦ hs_bind (hs2_mapB _ (fun l ↦ laneFormF Bv
    (rotSumG (eqAtG ((lp.map (ev2 M)).take 6)) (eqAtG (a.map (ev2 M)))) l) _ fun l _ ↦
      hs_mono (hs_laneFormG hz B Bv hB _ l) fun r hr ↦ by
        rw [hr]
        exact congrArg (fun R ↦ laneFormF Bv R l) (funext hsh')) fun lf hlf ↦
    hs_mono (hs2_dot z _) fun r hr ↦ ?_
  rw [hr, hz', zero_add, dot_lt (lp := lp.map (ev2 M)) (by simp [hlp]) (a.map (ev2 M)) Bv, sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l hl ↦ ?_)
  simp only [Function.comp_apply]
  rw [ev2_getDz hf hz', ev2_getDz hlf hz', getD_map_range _ (List.mem_range.mp hl), List.map_drop]

/-! ## An ill-shaped claim -/

/-- An assertion that fails under the gate (`1 ≠ 0`). -/
def failG (claim : ClaimC) (one : C2) (gate : Cell) : BM ClaimC :=
  g2Assert one gate >>= fun _ ↦ pure claim

theorem hsA_failG {claim : ClaimC} {one : C2} {gate : Cell} (hone : one.val M = 1)
    (hg : gate.val M = 1) {P : ClaimC → Prop} : HsA c M (failG claim one gate) P :=
  hsA_bind (hsA_g2Assert one gate hg) fun _ h ↦ absurd (hone.symm.trans h) one_ne_zero

end Lvm6.QK

end ScopeLvm6QKLayKit
