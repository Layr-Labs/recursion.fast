import PackedBundle0212
import Lvm6FormatInner4Ary
import Lvm6PhBTyCheck
import PackedBundle0205
import PackedBundle0208
import PackedBundle0169
import Lvm6VMulB
import PackedBundle0171Part2

section BroadPackedBundle0216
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
  (@List.append Op (List.replicate nh .rd)
    (@List.append Op ([.cap ht wd])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp))
    (@List.append Op ([.rd])
    (@List.append Op ([.rd])
    (@List.append Op (@List.append Op ((.rd :: List.replicate (kq + 1) .smp))
    (@List.append Op ([.opn i])
    ([])))
    (@List.append Op (List.replicate nBind .rd)
    (@List.append Op ([])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (0 + 1) .smp))
    ([]))))))))))))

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
  (@List.append Op ((List.replicate 6 roundOps).flatten)
    (@List.append Op (tailOps2 6 24 32 14 4 0 352)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (tailOps2 4 24 32 10 3 1 272)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (List.replicate (2 ^ 7 + 4) .rd)
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (2 + 1) .smp))
    (@List.append Op ([.opn 2])
    ([]))))))))))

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
end BroadPackedBundle0216

section BroadLvm6VPhiR3
-- New for lvm6 (WP-PHIV, PHI-decision R2/R3): the class evaluator of `Φ_Q` on LAY's layout. A class's instances
-- repeat one template, so the class costs its template once (in cover form, on the low `eq` tables) times
-- `Σ_j eq(x_mid, j)·eq(y_mid, j)`; R2's `W` twins (word `2x` at slot `x`) are summed in closed form over runs.
-- The table is a hint: the start-up check (`ptCheck`) compares its expansion with `entsE` after merging equal
-- indices (characteristic 2 corrections cancel), and then the evaluator is `Φ_Q` (`phiOk_pt`).



/-!
# The class evaluator of `Φ_Q`

* `Q4`: an entry `(c, o, x, y)`; `qv fa fs fw q = c·fa(o)·fs(x)·fw(y)`.
* `FCov.ents`, `flatSumG`, **`gflat_eq`**: the flat cover's sum for any weights `fa`, `fs`, `fw` (no decoding).
* `wPre`, **`wPre_eq`**: `Σ_{x<e} eq(m, x)·eq(b', x)` in closed form; `RCov` (a cover and `W` runs), `rsum_eq`.
* `CTpl` (a class: geometry, templates `t0` same instance, `t1` previous instance, `t2` fixed words), `CTpl.ents`,
  `CTpl.val`, **`class_eq`**.
* `AK` (affine kinds: loop classes, aligned externals), `AK.ents`, `AK.okB`, `AK.valW`, **`AK.valW_eq`**.
* PHIV7: `flushSum`, **`flushSum_eq`** (a sum grouped by runs of equal keys, any order); its uses `sglSumK`
  (singles per `(o, key y)`), `flatSumK`, `rsumK` (empty buckets and run factors skipped), `AK.rowW2`, `AK.valW2`
  (affine lines per `(fx, ek, o, high word part)`), each with an `_eq` lemma to the PHIV5 form.
* The table `PT`, its evaluator and start-up check: `Lvm6VPhiPT`.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Generic cover sums -/

/-- An entry `(c, o, x, y)`. -/
abbrev Q4 := FE2 × ℕ × ℕ × ℕ

/-- An entry's value under the weights. -/
def qv (fa fs fw : ℕ → FE2) (e : Q4) : FE2 := e.1 * (fa e.2.1 * (fs e.2.2.1 * fw e.2.2.2))

/-- The entries of a pair of bucket `β` at slot `x`, cell `c`. -/
def pairQ (β x c : ℕ) : List Q4 :=
  if β % 2 == 1 then [(1, β / 2, x, 2 * c), (xF, β / 2, x, 2 * c + 1)]
  else [(1, β / 2, x, 2 * c + 1), (xF, β / 2, x, 2 * c + 2)]

/-- A flat bucket's entries. -/
def FBk.ents (b : FBk) (β : ℕ) (sl ce : Array ℕ) : List Q4 :=
  (List.range b.gk.size).flatMap fun g => (b.mem g).flatMap fun j =>
    if b.byRow then pairQ β (sl.getD (b.gk.getD g 0) 0) (ce.getD (b.mm.getD j 0) 0)
    else pairQ β (sl.getD (b.mm.getD j 0) 0) (ce.getD (b.gk.getD g 0) 0)

/-- **A flat cover's entries.** -/
def FCov.ents (ft : FCov) : List Q4 :=
  (List.range 8).flatMap (fun β => (ft.bk.getD β default).ents β ft.slots (ft.cells β)) ++
    ft.sgl.toList.map fun s => (s.c, s.o, s.x, s.y)

/-- A table valid for the keys `K` and the weights `f`: every read is `f` of the key (`K.map f` or `#[]`). -/
abbrev TV (V : Array FE2) (K : Array ℕ) (f : ℕ → FE2) : Prop := ∀ k, rd V K f k = f (K.getD k 0)

theorem tv_ite (c : Bool) (K : Array ℕ) (f : ℕ → FE2) : TV (if c = true then K.map f else #[]) K f := by
  intro k
  split
  · exact rd_map K f k
  · simp [rd]

/-- The singles of matrix `o` from `i` on: `Σ c·fs(x)·fw(y)` (products inlined, coefficient `1` skipped). -/
@[specialize] def sglGo (sg : Array CSgl) (fs fw : ℕ → FE2) (o i : ℕ) (acc : FE2) : FE2 :=
  if h : i < sg.size then
    if sg[i].o = o then
      let v := mulE (fs sg[i].x) (fw sg[i].y)
      sglGo sg fs fw o (i + 1) (acc + if sg[i].c = 1 then v else mulE sg[i].c v)
    else sglGo sg fs fw o (i + 1) acc
  else acc
termination_by sg.size - i

/-- **The singles' sum**: per matrix `o < 4` one pass and `fa o` once; matrices from `4` on entry by entry. -/
@[specialize] def sglSum (sg : Array CSgl) (fa fs fw : ℕ → FE2) : FE2 :=
  mulE (fa 0) (sglGo sg fs fw 0 0 0) + mulE (fa 1) (sglGo sg fs fw 1 0 0) + mulE (fa 2) (sglGo sg fs fw 2 0 0) +
    mulE (fa 3) (sglGo sg fs fw 3 0 0) +
    sg.foldl (fun s e => if 4 ≤ e.o then s + e.c * (fa e.o * (fs e.x * fw e.y)) else s) 0

theorem sglGo_eq (sg : Array CSgl) (fs fw : ℕ → FE2) (o : ℕ) : ∀ (d i : ℕ) (acc : FE2), sg.size - i = d →
    sglGo sg fs fw o i acc = acc + (((sg.toList.drop i).filter fun e => e.o = o).map fun e =>
      e.c * (fs e.x * fw e.y)).sum
  | 0, i, acc, hd => by
    rw [sglGo, dif_neg (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, acc, hd => by
    have hi : i < sg.size := by omega
    rw [sglGo, dif_pos hi, List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.filter_cons, mulE_eq]
    by_cases ho : sg[i].o = o
    · rw [if_pos ho, sglGo_eq sg fs fw o d (i + 1) _ (by omega)]
      simp only [ho, decide_true, if_true, List.map_cons, List.sum_cons]
      by_cases hc : sg[i].c = 1
      · rw [if_pos hc, hc, one_mul, add_assoc]
      · rw [if_neg hc, add_assoc]
    · rw [if_neg ho, sglGo_eq sg fs fw o d (i + 1) _ (by omega)]
      simp [ho]

theorem sgl_split (fa fs fw : ℕ → FE2) : ∀ l : List CSgl,
    (l.map fun e => e.c * (fa e.o * (fs e.x * fw e.y))).sum =
      fa 0 * ((l.filter fun e => e.o = 0).map fun e => e.c * (fs e.x * fw e.y)).sum +
      fa 1 * ((l.filter fun e => e.o = 1).map fun e => e.c * (fs e.x * fw e.y)).sum +
      fa 2 * ((l.filter fun e => e.o = 2).map fun e => e.c * (fs e.x * fw e.y)).sum +
      fa 3 * ((l.filter fun e => e.o = 3).map fun e => e.c * (fs e.x * fw e.y)).sum +
      ((l.filter fun e => 4 ≤ e.o).map fun e => e.c * (fa e.o * (fs e.x * fw e.y))).sum
  | [] => by simp
  | e :: l => by
    rw [List.map_cons, List.sum_cons, sgl_split fa fs fw l]
    simp only [List.filter_cons]
    rcases (show e.o = 0 ∨ e.o = 1 ∨ e.o = 2 ∨ e.o = 3 ∨ 4 ≤ e.o by omega) with h | h | h | h | h
    · simp [h]; ring
    · simp [h]; ring
    · simp [h]; ring
    · simp [h]; ring
    · simp [h, show e.o ≠ 0 by omega, show e.o ≠ 1 by omega, show e.o ≠ 2 by omega, show e.o ≠ 3 by omega]
      ring

theorem sglSum_eq (sg : Array CSgl) (fa fs fw : ℕ → FE2) :
    sglSum sg fa fs fw = (sg.toList.map fun e => e.c * (fa e.o * (fs e.x * fw e.y))).sum := by
  have hf : sg.foldl (fun s e => if 4 ≤ e.o then s + e.c * (fa e.o * (fs e.x * fw e.y)) else s) 0 =
      ((sg.toList.filter fun e => 4 ≤ e.o).map fun e => e.c * (fa e.o * (fs e.x * fw e.y))).sum := by
    rw [← Array.foldl_toList]
    generalize sg.toList = l
    suffices ∀ acc, l.foldl (fun s e => if 4 ≤ e.o then s + e.c * (fa e.o * (fs e.x * fw e.y)) else s) acc =
        acc + ((l.filter fun e => 4 ≤ e.o).map fun e => e.c * (fa e.o * (fs e.x * fw e.y))).sum by
      simpa using this 0
    induction l with
    | nil => intro acc; simp
    | cons e l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.filter_cons]
      by_cases h : 4 ≤ e.o
      · simp [h, add_assoc]
      · simp [h]
  conv_rhs => rw [sgl_split fa fs fw sg.toList]
  unfold sglSum
  rw [hf, sglGo_eq _ _ _ _ _ 0 0 rfl, sglGo_eq _ _ _ _ _ 0 0 rfl, sglGo_eq _ _ _ _ _ 0 0 rfl,
    sglGo_eq _ _ _ _ _ 0 0 rfl]
  simp only [mulE_eq, List.drop_zero, zero_add]

/-- The flat cover's sum under any weights (`flatSum` with `fa` for `eq(a, ·)`). -/
@[specialize] def flatSumG (ft : FCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (SV CV OV : Array FE2) : FE2 :=
  (List.range 8).foldl (fun s β =>
    s + fa (β / 2) * ((if β % 2 == 1 then T else 1) *
      (if β % 2 == 1 then bkSum (ft.bk.getD β default) ft.slots ft.als SV CV fs fcv
        else bkSum (ft.bk.getD β default) ft.slots ft.ods SV OV fs fov))) 0 +
    sglSum ft.sgl fa fs fw

section Generic

variable (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2)
  (hal : ∀ c, fw (2 * c) + xF * fw (2 * c + 1) = T * fcv c)
  (hod : ∀ c, fov c = fw (2 * c + 1) + xF * fw (2 * c + 2))

include hal hod in
theorem pairQ_sum (β x c : ℕ) :
    ((pairQ β x c).map (qv fa fs fw)).sum =
      fa (β / 2) * ((if β % 2 == 1 then T else 1) * (fs x * (if β % 2 == 1 then fcv c else fov c))) := by
  unfold pairQ
  rcases Bool.eq_false_or_eq_true (β % 2 == 1) with h | h
  · simp only [h, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv]
    rw [show T * (fs x * fcv c) = fs x * (T * fcv c) by ring, ← hal]
    ring
  · simp only [h, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv]
    rw [hod]
    ring

theorem bk_ents_sum (b : FBk) (β : ℕ) (sl ce : Array ℕ) (q : Q4 → FE2) (C : FE2) (gs gc : ℕ → FE2)
    (SV CV : Array FE2) (hS : TV SV sl gs) (hC : TV CV ce gc)
    (hp : ∀ x c, ((pairQ β x c).map q).sum = C * (gs x * gc c)) :
    ((b.ents β sl ce).map q).sum = C * bkSum b sl ce SV CV gs gc := by
  unfold FBk.ents bkSum
  have hc : ∀ u v, gs u * gc v = gc v * gs u := fun _ _ => mul_comm _ _
  by_cases hb : b.byRow
  · simp only [hb, if_true, sum_map_flatMap, hp, bkGo_zero, hS, hC, List.sum_map_mul_left]
  · simp only [hb, Bool.false_eq_true, if_false, sum_map_flatMap, hp, hc, bkGo_zero, hS, hC, List.sum_map_mul_left]

include hal hod in
/-- **The flat cover's sum** under any weights. -/
theorem gflat_eq (ft : FCov) (SV CV OV : Array FE2) (hS : TV SV ft.slots fs) (hC : TV CV ft.als fcv)
    (hO : TV OV ft.ods fov) :
    flatSumG ft fa T fs fcv fov fw SV CV OV = (ft.ents.map (qv fa fs fw)).sum := by
  unfold flatSumG FCov.ents
  simp only [List.map_append, List.sum_append, sum_map_flatMap, foldl_add_eq, zero_add, List.map_map]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun β _ => ?_)) ?_
  · rcases Bool.eq_false_or_eq_true (β % 2 == 1) with h | h
    · have hp : ∀ x c, ((pairQ β x c).map (qv fa fs fw)).sum = (fa (β / 2) * T) * (fs x * fcv c) := by
        intro x c; rw [pairQ_sum fa T fs fcv fov fw hal hod]; simp only [h, if_true]; ring
      simp only [FCov.cells, h, if_true]
      rw [bk_ents_sum _ β _ _ _ _ fs fcv SV CV hS hC hp]
      ring
    · have hp : ∀ x c, ((pairQ β x c).map (qv fa fs fw)).sum = fa (β / 2) * (fs x * fov c) := by
        intro x c; rw [pairQ_sum fa T fs fcv fov fw hal hod]; simp only [h, Bool.false_eq_true, if_false]; ring
      simp only [FCov.cells, h, Bool.false_eq_true, if_false]
      rw [bk_ents_sum _ β _ _ _ _ fs fov SV OV hS hO hp]
      ring
  · rw [sglSum_eq]; rfl

end Generic

/-! ## `W` runs in closed form -/

/-- `(Σ_{x<e} eq(ms, x)·eq(bs, x), eq(ms, e)·eq(bs, e))`, the lists of equal length, `e ≤ 2^|ms|`. -/
def wPre : List FE2 → List FE2 → ℕ → FE2 × FE2
  | m0 :: ms, b0 :: bs, e =>
    let r := wPre ms bs (e / 2)
    let h0 := (1 + m0) * (1 + b0)
    let h1 := m0 * b0
    ((h0 + h1) * r.1 + (if e % 2 = 1 then h0 * r.2 else 0), (if e % 2 = 1 then h1 else h0) * r.2)
  | _, _, e => (if e = 0 then 0 else 1, 1)

theorem range_add1 (n : ℕ) : List.range (n + 1) = List.range n ++ [n] := List.range_succ

theorem sum_range_pair (ms bs : List FE2) (h0 h1 : FE2) : ∀ q : ℕ,
    ((List.range (2 * q)).map fun x =>
      (if x % 2 = 1 then h1 else h0) * (eqAtF ms (x / 2) * eqAtF bs (x / 2))).sum =
      (h0 + h1) * ((List.range q).map fun x => eqAtF ms x * eqAtF bs x).sum
  | 0 => by simp
  | q + 1 => by
    have e1 : (2 * q) % 2 = 0 := by omega
    have e2 : (2 * q) / 2 = q := by omega
    have e3 : (2 * q + 1) % 2 = 1 := by omega
    have e4 : (2 * q + 1) / 2 = q := by omega
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, range_add1 (2 * q + 1), range_add1 (2 * q), range_add1 q,
      List.map_append, List.map_append, List.sum_append, List.sum_append, sum_range_pair ms bs h0 h1 q,
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, e4, if_true,
      show (0 : ℕ) ≠ 1 from by decide, if_false]
    ring

theorem wPre_eq : ∀ (ms bs : List FE2) (e : ℕ), ms.length = bs.length → e ≤ 2 ^ ms.length →
    wPre ms bs e = (((List.range e).map fun x => eqAtF ms x * eqAtF bs x).sum, eqAtF ms e * eqAtF bs e)
  | [], [], e, _, he => by
    have : e = 0 ∨ e = 1 := by simp at he; omega
    rcases this with rfl | rfl <;> simp [wPre]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | m0 :: ms, b0 :: bs, e, h, he => by
    have hl : ms.length = bs.length := by simpa using h
    have hq : e / 2 ≤ 2 ^ ms.length := by
      simp only [List.length_cons, pow_succ] at he; omega
    rw [wPre, wPre_eq ms bs (e / 2) hl hq]
    have hP : ∀ x, eqAtF (m0 :: ms) x * eqAtF (b0 :: bs) x =
        (if x % 2 = 1 then m0 * b0 else (1 + m0) * (1 + b0)) * (eqAtF ms (x / 2) * eqAtF bs (x / 2)) := by
      intro x; rw [eqAtF_succ, eqAtF_succ]; split_ifs <;> ring
    simp only [hP]
    obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
    · have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      rw [sum_range_pair ms bs]
      simp only [e1, e2, show (0 : ℕ) ≠ 1 from by decide, if_false, add_zero, Prod.mk.injEq, and_self]
    · have e3 : (2 * q + 1) % 2 = 1 := by omega
      have e4 : (2 * q + 1) / 2 = q := by omega
      rw [range_add1 (2 * q), List.map_append, List.sum_append, sum_range_pair ms bs]
      have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      simp only [e1, e2, e3, e4, if_true, show (0 : ℕ) ≠ 1 from by decide, if_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Prod.mk.injEq, and_self]

/-- The per-coordinate factors `((1 + m)(1 + b), m·b)` of `wPre`, computed once. -/
def hzip : List FE2 → List FE2 → List (FE2 × FE2)
  | m0 :: ms, b0 :: bs => (mulE (1 + m0) (1 + b0), mulE m0 b0) :: hzip ms bs
  | _, _ => []

/-- `wPre` off precomputed factors. -/
def wPreH : List (FE2 × FE2) → ℕ → FE2 × FE2
  | h :: hs, e =>
    let r := wPreH hs (e / 2)
    (mulE (h.1 + h.2) r.1 + (if e % 2 = 1 then mulE h.1 r.2 else 0), mulE (if e % 2 = 1 then h.2 else h.1) r.2)
  | [], e => (if e = 0 then 0 else 1, 1)

theorem wPreH_eq : ∀ (ms bs : List FE2) (e : ℕ), wPreH (hzip ms bs) e = wPre ms bs e
  | m0 :: ms, b0 :: bs, e => by
    simp only [hzip, wPreH, wPre, wPreH_eq ms bs, mulE_eq]
  | [], _, e => by simp [hzip, wPreH, wPre]
  | _ :: _, [], e => by simp [hzip, wPreH, wPre]

/-- The entries of a `W` run `[s, e)`: `(1, 3, x, 2x)`, `(X, 3, x, 2x + 1)`. -/
def runEnts (r : ℕ × ℕ) : List Q4 :=
  (List.range' r.1 (r.2 - r.1)).flatMap fun x => [(1, 3, x, 2 * x), (xF, 3, x, 2 * x + 1)]

/-- **A cover with `W` runs.** -/
structure RCov where
  fc : FCov
  wr : Array (ℕ × ℕ)

/-- Its entries. -/
def RCov.ents (rc : RCov) : List Q4 := rc.fc.ents ++ rc.wr.toList.flatMap runEnts

/-- A run's sum: closed form when the lists fit, else entry by entry. -/
def runSum (fa : ℕ → FE2) (T : FE2) (fs fw : ℕ → FE2) (ms bs : List FE2) (r : ℕ × ℕ) : FE2 :=
  if ms.length = bs.length ∧ r.1 ≤ r.2 ∧ r.2 ≤ 2 ^ ms.length then
    fa 3 * (T * ((wPre ms bs r.2).1 - (wPre ms bs r.1).1))
  else ((runEnts r).map (qv fa fs fw)).sum

/-- `Σ_{x∈[s,e)} fs(x)·fcv(x)` entry by entry (short runs). -/
@[specialize] def dirRun (fs fcv : ℕ → FE2) (r : ℕ × ℕ) : FE2 :=
  (List.range' r.1 (r.2 - r.1)).foldl (fun acc x => acc + mulE (fs x) (fcv x)) 0

/-- `runSum` with the factors of `wPre` precomputed; runs of at most 16 slots entry by entry. -/
@[specialize] def runSumH (hz : List (FE2 × FE2)) (fa : ℕ → FE2) (T : FE2) (fs fcv fw : ℕ → FE2) (ms bs : List FE2)
    (r : ℕ × ℕ) : FE2 :=
  if r.2 - r.1 ≤ 16 then mulE (fa 3) (mulE T (dirRun fs fcv r))
  else if ms.length = bs.length ∧ r.1 ≤ r.2 ∧ r.2 ≤ 2 ^ ms.length then
    mulE (fa 3) (mulE T ((wPreH hz r.2).1 - (wPreH hz r.1).1))
  else ((runEnts r).map (qv fa fs fw)).sum

/-- **A run's entries' sum** is `fa 3 · T · Σ_x fs(x)·fcv(x)`. -/
theorem runEnts_sum (fa : ℕ → FE2) (T : FE2) (fs fcv fw : ℕ → FE2)
    (hal : ∀ c, fw (2 * c) + xF * fw (2 * c + 1) = T * fcv c) (r : ℕ × ℕ) :
    ((runEnts r).map (qv fa fs fw)).sum =
      fa 3 * (T * ((List.range' r.1 (r.2 - r.1)).map fun x => fs x * fcv x).sum) := by
  unfold runEnts
  rw [sum_map_flatMap, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv]
  rw [show fa 3 * (T * (fs x * fcv x)) = fa 3 * (fs x * (T * fcv x)) by ring, ← hal]
  ring

/-- **The sum of a cover with runs** (`ms`, `bs`: the runs' slot and twin-cell coordinates). Only the tables read
as members are built (the keys are computed in the group loop). -/
@[specialize] def rsum (rc : RCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (ms bs : List FE2) : FE2 :=
  let needS := rc.fc.bk.any fun b => !b.byRow && decide (0 < b.gk.size)
  let needC := rc.fc.bk.any fun b => b.byRow
  let hz := hzip ms bs
  flatSumG rc.fc fa T fs fcv fov fw (if needS = true then rc.fc.slots.map fs else #[])
      (if needC = true then rc.fc.als.map fcv else #[]) (if needC = true then rc.fc.ods.map fov else #[]) +
    rc.wr.foldl (fun s r => s + runSumH hz fa T fs fcv fw ms bs r) 0

section Runs

variable (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2)
  (hal : ∀ c, fw (2 * c) + xF * fw (2 * c + 1) = T * fcv c)
  (hod : ∀ c, fov c = fw (2 * c + 1) + xF * fw (2 * c + 2))
  (ms bs : List FE2) (hs : ∀ x, fs x = eqAtF ms x) (hc : ∀ c, fcv c = eqAtF bs c)

include hal hs hc in
theorem runSum_eq (r : ℕ × ℕ) : runSum fa T fs fw ms bs r = ((runEnts r).map (qv fa fs fw)).sum := by
  unfold runSum
  split
  · rename_i h
    obtain ⟨hl, h1, h2⟩ := h
    rw [wPre_eq ms bs _ hl h2, wPre_eq ms bs _ hl (le_trans h1 h2)]
    simp only
    have hsplit : List.range r.2 = List.range r.1 ++ List.range' r.1 (r.2 - r.1) := by
      rw [List.range_eq_range', List.range_eq_range']
      have := List.range'_append_1 (s := 0) (m := r.1) (n := r.2 - r.1)
      rw [Nat.zero_add, show r.1 + (r.2 - r.1) = r.2 by omega] at this
      exact this.symm
    rw [hsplit, List.map_append, List.sum_append, add_sub_cancel_left]
    unfold runEnts
    rw [sum_map_flatMap, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv, ← hs, ← hc]
    rw [show T * (fs x * fcv x) = fs x * (T * fcv x) by ring, ← hal]
    ring
  · rfl

include hal hs hc in
theorem runSumH_eq (r : ℕ × ℕ) :
    runSumH (hzip ms bs) fa T fs fcv fw ms bs r = ((runEnts r).map (qv fa fs fw)).sum := by
  unfold runSumH
  split
  · rw [runEnts_sum fa T fs fcv fw hal r, dirRun, foldl_add_eq, zero_add, mulE_eq, mulE_eq]
    simp only [mulE_eq]
  · split
    · rename_i hcond
      have h := runSum_eq fa T fs fcv fw hal ms bs hs hc r
      unfold runSum at h
      rw [if_pos hcond] at h
      rw [← h, wPreH_eq, wPreH_eq, mulE_eq, mulE_eq]
    · rfl

include hal hod hs hc in
theorem rsum_eq (rc : RCov) : rsum rc fa T fs fcv fov fw ms bs = (rc.ents.map (qv fa fs fw)).sum := by
  unfold rsum RCov.ents
  simp only
  rw [gflat_eq fa T fs fcv fov fw hal hod _ _ _ _ (tv_ite _ _ _) (tv_ite _ _ _) (tv_ite _ _ _), List.map_append,
    List.sum_append, sum_map_flatMap, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun r _ => ?_))
  exact runSumH_eq fa T fs fcv fw hal ms bs hs hc r

end Runs

/-! ## Splitting `eq` at aligned blocks -/

theorem eq_split (p : List FE2) (k u v : ℕ) (hk : k ≤ p.length) (hu : u < 2 ^ k) :
    eqAtF p (u + 2 ^ k * v) = eqAtF (p.take k) u * eqAtF (p.drop k) v := by
  have hl : (p.take k).length = k := by simp [hk]
  conv_lhs => rw [← List.take_append_drop k p]
  rw [eqAtF_append, hl, eqAtF_mod (p.take k), hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]

theorem eq_split3 (p : List FE2) (base k L j u : ℕ) (hb : base % 2 ^ (k + L) = 0) (hu : u < 2 ^ k)
    (hj : j < 2 ^ L) (hl : k + L ≤ p.length) :
    eqAtF p (base + j * 2 ^ k + u) =
      eqAtF (p.take k) u * (eqAtF ((p.drop k).take L) j * eqAtF ((p.drop k).drop L) (base / 2 ^ (k + L))) := by
  obtain ⟨q, hq⟩ : 2 ^ (k + L) ∣ base := Nat.dvd_of_mod_eq_zero hb
  have hd : base / 2 ^ (k + L) = q := by rw [hq, Nat.mul_div_cancel_left q (by positivity)]
  have he : base + j * 2 ^ k + u = u + 2 ^ k * (j + 2 ^ L * q) := by rw [hq, pow_add]; ring
  rw [he, eq_split p k u _ (by omega) hu, eq_split (p.drop k) L j q (by simp; omega) hj, hd]

/-! ## Classes -/

/-- **A class**: instance `j < n` at slots `xb + j·2^a + i`, words `yb + j·2^bb + w`; `L` instance bits;
templates `t0` (words of the same instance), `t1` (the previous instance), `t2` (fixed words). -/
structure CTpl where
  xb : ℕ
  a : ℕ
  yb : ℕ
  bb : ℕ
  n : ℕ
  L : ℕ
  t0 : RCov
  t1 : RCov
  t2 : RCov

/-- **A class's entries.** -/
def CTpl.ents (k : CTpl) : List Q4 :=
  (List.range k.n).flatMap (fun j => k.t0.ents.map fun e =>
      (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, k.yb + j * 2 ^ k.bb + e.2.2.2)) ++
    (List.range' 1 (k.n - 1)).flatMap (fun j => k.t1.ents.map fun e =>
      (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, k.yb + (j - 1) * 2 ^ k.bb + e.2.2.2)) ++
    (List.range k.n).flatMap (fun j => k.t2.ents.map fun e => (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, e.2.2.2))

/-- The class check: aligned, fitting, the templates inside their blocks, word blocks of at least two words. -/
def CTpl.okB (k : CTpl) : Bool :=
  decide (k.a + k.L ≤ 20) && decide (k.bb + k.L ≤ 21) && decide (k.n ≤ 2 ^ k.L) &&
    k.xb % 2 ^ (k.a + k.L) == 0 && k.yb % 2 ^ (k.bb + k.L) == 0 &&
    k.t0.ents.all (fun e => decide (e.2.2.1 < 2 ^ k.a) && decide (e.2.2.2 < 2 ^ k.bb)) &&
    k.t1.ents.all (fun e => decide (e.2.2.1 < 2 ^ k.a) && decide (e.2.2.2 < 2 ^ k.bb)) &&
    k.t2.ents.all (fun e => decide (e.2.2.1 < 2 ^ k.a)) && decide (1 ≤ k.bb)

/-- The instance weights `eq(x_mid, j)`. -/
def CTpl.XM (k : CTpl) (m : List FE2) : ℕ → FE2 := eqAtF ((m.drop k.a).take k.L)
/-- The instance weights `eq(y_mid, j)`. -/
def CTpl.YM (k : CTpl) (b : List FE2) : ℕ → FE2 := eqAtF ((b.drop k.bb).take k.L)
/-- The slot block's high weight. -/
def CTpl.XH (k : CTpl) (m : List FE2) : FE2 := eqAtF ((m.drop k.a).drop k.L) (k.xb / 2 ^ (k.a + k.L))
/-- The word block's high weight. -/
def CTpl.YH (k : CTpl) (b : List FE2) : FE2 := eqAtF ((b.drop k.bb).drop k.L) (k.yb / 2 ^ (k.bb + k.L))

/-- `Σ_{j<n} f(j)·g(j)`. -/
def dotN (f g : ℕ → FE2) (n : ℕ) : FE2 := ((List.range n).map fun j => f j * g j).sum

/-- **A class's value** from its parts: the instance weights `XM`, `YM`, the high parts `XH`, `YH`, the template
sums `V0`, `V1`, `V2`. -/
def clsComb (n : ℕ) (XM YM : ℕ → FE2) (XH YH V0 V1 V2 : FE2) : FE2 :=
  XH * (YH * (dotN XM YM n * V0 + ((List.range' 1 (n - 1)).map fun j => XM j * YM (j - 1)).sum * V1) +
    ((List.range n).map XM).sum * V2)

section Class

variable (A : ℕ → FE2) (m b : List FE2) (k : CTpl)

/-- **A class's sum** is its templates' sums on the low `eq` tables times the instance sums. -/
theorem class_eq (hm : k.a + k.L ≤ m.length) (hb : k.bb + k.L ≤ b.length) (hk : k.okB = true) :
    (k.ents.map (qv A (eqAtF m) (eqAtF b))).sum =
      clsComb k.n (k.XM m) (k.YM b) (k.XH m) (k.YH b)
        ((k.t0.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF (b.take k.bb)))).sum)
        ((k.t1.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF (b.take k.bb)))).sum)
        ((k.t2.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF b))).sum) := by
  simp only [CTpl.okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hn⟩, hxb⟩, hyb⟩, h0⟩, h1⟩, h2⟩, _⟩ := hk
  have hj : ∀ j, j < k.n → j < 2 ^ k.L := fun j hj => lt_of_lt_of_le hj hn
  have e0 : (((List.range k.n).flatMap (fun j => k.t0.ents.map fun e =>
      (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, k.yb + j * 2 ^ k.bb + e.2.2.2))).map
        (qv A (eqAtF m) (eqAtF b))).sum =
      ((List.range k.n).map fun j => (k.t0.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF (b.take k.bb)))).sum *
        (k.XM m j * k.YM b j * (k.XH m * k.YH b))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun j hjm => ?_)
    have hjL := hj j (List.mem_range.mp hjm)
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨hx, hy⟩ := h0 e he
    simp only [Function.comp_apply, qv, CTpl.XM, CTpl.YM, CTpl.XH, CTpl.YH]
    rw [eq_split3 m k.xb k.a k.L j _ hxb hx hjL hm, eq_split3 b k.yb k.bb k.L j _ hyb hy hjL hb]
    ring
  have e1 : (((List.range' 1 (k.n - 1)).flatMap (fun j => k.t1.ents.map fun e =>
      (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, k.yb + (j - 1) * 2 ^ k.bb + e.2.2.2))).map
        (qv A (eqAtF m) (eqAtF b))).sum =
      ((List.range' 1 (k.n - 1)).map fun j => (k.t1.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF (b.take k.bb)))).sum *
        (k.XM m j * k.YM b (j - 1) * (k.XH m * k.YH b))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun j hjm => ?_)
    have hjn : j < k.n := by rw [List.mem_range'_1] at hjm; omega
    have hjL := hj j hjn
    have hjL' : j - 1 < 2 ^ k.L := by omega
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨hx, hy⟩ := h1 e he
    simp only [Function.comp_apply, qv, CTpl.XM, CTpl.YM, CTpl.XH, CTpl.YH]
    rw [eq_split3 m k.xb k.a k.L j _ hxb hx hjL hm, eq_split3 b k.yb k.bb k.L (j - 1) _ hyb hy hjL' hb]
    ring
  have e2 : (((List.range k.n).flatMap (fun j => k.t2.ents.map fun e =>
      (e.1, e.2.1, k.xb + j * 2 ^ k.a + e.2.2.1, e.2.2.2))).map (qv A (eqAtF m) (eqAtF b))).sum =
      ((List.range k.n).map fun j => (k.t2.ents.map (qv A (eqAtF (m.take k.a)) (eqAtF b))).sum *
        (k.XM m j * k.XH m)).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun j hjm => ?_)
    have hjL := hj j (List.mem_range.mp hjm)
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have hx := h2 e he
    simp only [Function.comp_apply, qv, CTpl.XM, CTpl.XH]
    rw [eq_split3 m k.xb k.a k.L j _ hxb hx hjL hm]
    ring
  unfold CTpl.ents
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, e0, e1, e2]
  unfold clsComb dotN
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]
  ring

end Class

/-! ## Kernel lookups -/

@[inline] private def mulRPre (v : FE2) (rr ri rrr rri rmx rrmx : UInt64) : FE2 :=
  let vr := v.re.val; let vi := v.im.val
  let rvr := rev64 vr; let rvi := rev64 vi
  let l0 := bmul64 vr rr
  let l1 := bmul64 vi ri
  let lm := bmul64 (vr ^^^ vi) rmx
  let h0 := bmul64 rvr rrr
  let h1 := bmul64 rvi rri
  let hm := bmul64 (rvr ^^^ rvi) rrmx
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨FK.reduce rl rh⟩,
    ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩

private theorem mulRPre_eq (v r : FE2) :
    mulRPre v r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
      (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = mulE v r := rfl

private theorem r3_usize_toNat_ofNat_lt (n : ℕ) (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  exact @USize.toNat_ofNat_of_lt n (Nat.lt_of_lt_of_le h hs)

private theorem r3_usize_toNat_one : (1 : USize).toNat = 1 :=
  r3_usize_toNat_ofNat_lt 1 (by decide)

private def kerStepUGo (out : @& Array FE2) (rr ri rrr rri rmx rrmx : UInt64)
    (i rem : USize) (hi : i.toNat + rem.toNat ≤ out.size) (hO32 : out.size < 1073741824)
    (lo hiArr : Array FE2) : Array FE2 :=
  if h0 : rem == 0 then lo ++ hiArr
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0 (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hsz : (4294967296 : ℕ) ≤ USize.size := USize.le_size
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, r3_usize_toNat_one, Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)]
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := by
      have hlt : rem.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size rem
      rw [USize.toNat_sub, r3_usize_toNat_one,
        show 2 ^ System.Platform.numBits - 1 + rem.toNat = (rem.toNat - 1) + 2 ^ System.Platform.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let v := out.uget i (by omega)
    let t := mulRPre v rr ri rrr rri rmx rrmx
    kerStepUGo out rr ri rrr rri rmx rrmx (i + 1) (rem - 1) (by omega) hO32
      (lo.push (v + t)) (hiArr.push t)
termination_by rem.toNat

private theorem kerStepUGo_eq (out : Array FE2) (r : FE2) (hO32 : out.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hi : i.toNat + rem.toNat = out.size) (lo hiArr : Array FE2),
      rem.toNat = d →
      (kerStepUGo out r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) i rem (le_of_eq hi) hO32 lo hiArr).toList =
        (lo.toList ++ ((out.toList.drop i.toNat).map (· * (1 + r)))) ++
          (hiArr.toList ++ ((out.toList.drop i.toNat).map (· * r)))
  | 0, i, rem, hi, lo, hiArr, hd => by
    have hrz : rem.toNat = 0 := hd
    have h0 : (rem == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [hrz, USize.toNat_zero]))
    rw [kerStepUGo, dite_eq_left h0, Array.toList_append]
    have hi_end : i.toNat = out.size := by omega
    rw [hi_end, List.drop_eq_nil_of_le (by simp)]
    simp
  | d + 1, i, rem, hi, lo, hiArr, hd => by
    have hrem1 : 1 ≤ rem.toNat := by omega
    have h0 : (rem == 0) = false := beq_false_of_ne (fun h => by
      have := congrArg USize.toNat h; rw [USize.toNat_zero] at this; omega)
    have hsz : (4294967296 : ℕ) ≤ USize.size := USize.le_size
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, r3_usize_toNat_one, Nat.mod_eq_of_lt (by change i.toNat + 1 < USize.size; omega)]
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := by
      have hlt : rem.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size rem
      rw [USize.toNat_sub, r3_usize_toNat_one,
        show 2 ^ System.Platform.numBits - 1 + rem.toNat = (rem.toNat - 1) + 2 ^ System.Platform.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [kerStepUGo, dite_eq_right (by simp [h0])]
    dsimp only [Array.uget]
    rw [kerStepUGo_eq out r hO32 d (i + 1) (rem - 1) (by omega) _ _ (by omega)]
    have hil : i.toNat < out.size := by omega
    have hdrop : out.toList.drop i.toNat = out[i.toNat] :: out.toList.drop (i.toNat + 1) := by
      rw [← Array.getElem_toList (xs := out) (i := i.toNat) hil]
      exact List.drop_eq_getElem_cons (by simpa using hil)
    have hvr : out[i.toNat] + mulRPre out[i.toNat] r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = out[i.toNat] * (1 + r) := by
      rw [mulRPre_eq, mulE_eq, mul_add, mul_one]
    have hvr2 : mulRPre out[i.toNat] r.re.val r.im.val (rev64 r.re.val) (rev64 r.im.val)
        (r.re.val ^^^ r.im.val) (rev64 r.re.val ^^^ rev64 r.im.val) = out[i.toNat] * r := by
      rw [mulRPre_eq, mulE_eq]
    rw [hdrop, List.map_cons, List.map_cons, hvr, hvr2, hi1]
    simp [Array.toList_push, List.append_assoc]

/-- One coordinate of the kernel, one product per entry (`v·(1 + r) = v + v·r`). -/
def kerStep (out : Array FE2) (r : FE2) : Array FE2 :=
  if h32 : out.size < 1073741824 then
    let rr := r.re.val; let ri := r.im.val
    let rrr := rev64 rr; let rri := rev64 ri
    have hrem : (0 : USize).toNat + (USize.ofNat out.size).toNat ≤ out.size := by
      rw [USize.toNat_zero, r3_usize_toNat_ofNat_lt out.size (by omega), Nat.zero_add]
    kerStepUGo out rr ri rrr rri (rr ^^^ ri) (rrr ^^^ rri) 0 (USize.ofNat out.size) hrem h32
      (Array.mkEmpty (2 * out.size)) (Array.mkEmpty out.size)
  else
    let t := out.map fun v => mulE v r
    Array.zipWith (· + ·) out t ++ t

/-- **The `eq` kernel** with one product per entry. -/
def kerF (p : List FE2) : Array FE2 := p.foldl kerStep #[1]

theorem zw_aux (r : FE2) : ∀ l : List FE2,
    List.zipWith (· + ·) l (l.map fun v => v * r) = l.map fun v => v * (1 + r)
  | [] => rfl
  | v :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zw_aux r l, mul_add, mul_one]

theorem kerStep_eq (out : Array FE2) (r : FE2) : kerStep out r = out.map (· * (1 + r)) ++ out.map (· * r) := by
  apply Array.ext'
  unfold kerStep
  split
  · rename_i h32
    have heq : (0 : USize).toNat + (USize.ofNat out.size).toNat = out.size := by
      rw [USize.toNat_zero, r3_usize_toNat_ofNat_lt out.size (by omega), Nat.zero_add]
    rw [kerStepUGo_eq out r h32 (USize.ofNat out.size).toNat 0 (USize.ofNat out.size) heq _ _ rfl]
    simp [Array.mkEmpty_eq, USize.toNat_zero]
  · rw [Array.toList_append, Array.toList_zipWith, Array.toList_map, Array.toList_append, Array.toList_map,
      Array.toList_map]
    simp only [mulE_eq]
    rw [zw_aux]

theorem kerF_eq (p : List FE2) : kerF p = eqKernelAF p := by
  have h : kerStep = fun out r => out.map (· * (1 + r)) ++ out.map (· * r) := funext fun out => funext fun r =>
    kerStep_eq out r
  unfold kerF eqKernelAF
  rw [h]

/-- `mkSEq` with the fast kernel. -/
def mkSEqF (ρ : List FE2) : SEq FE2 :=
  ⟨decide (11 ≤ ρ.length), 2 ^ ρ.length, kerF (ρ.take 11), kerF (ρ.drop 11)⟩

theorem mkSEqF_eq (ρ : List FE2) : mkSEqF ρ = mkSEq ρ := by
  unfold mkSEqF mkSEq
  rw [kerF_eq, kerF_eq]

/-- `eq(ρ, i)` off a kernel `K` below `bnd` (`eqAtF` past it). -/
@[inline] def klF (K : Array FE2) (bnd : ℕ) (ρ : List FE2) (i : ℕ) : FE2 :=
  if i < bnd then K.getD i 0 else eqAtF ρ i

theorem klF_eq (K : Array FE2) (bnd : ℕ) (ρ : List FE2) (h : (K = eqKernelAF ρ ∧ bnd = 2 ^ ρ.length) ∨ bnd = 0)
    (i : ℕ) : klF K bnd ρ i = eqAtF ρ i := by
  unfold klF
  split
  · rename_i hi
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [eqKernelAF_getD, if_pos hi]
    · omega
  · rfl

/-- The kernels of the prefixes `ρ.take k` for the `k` in `ks` (others empty), with their bounds. -/
def kerTab (ρ : List FE2) (ks : List ℕ) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k => if k ∈ ks then (kerF (ρ.take k), 2 ^ (ρ.take k).length) else (#[], 0)).toArray

theorem kerTab_ok (ρ : List FE2) (ks : List ℕ) (k : ℕ) :
    ((kerTab ρ ks).getD k (#[], 0)).1 = eqKernelAF (ρ.take k) ∧
        ((kerTab ρ ks).getD k (#[], 0)).2 = 2 ^ (ρ.take k).length ∨ ((kerTab ρ ks).getD k (#[], 0)).2 = 0 := by
  unfold kerTab
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · exact Or.inl ⟨kerF_eq _, rfl⟩
    · exact Or.inr rfl
  · right
    simp [Array.getD, hk]

/-- `eq(ρ.take k, i)` off a kernel table. -/
@[inline] def ktF (kt : Array (Array FE2 × ℕ)) (ρ : List FE2) (k i : ℕ) : FE2 :=
  let t := kt.getD k (#[], 0)
  klF t.1 t.2 (ρ.take k) i

theorem ktF_eq (ρ : List FE2) (ks : List ℕ) (k i : ℕ) : ktF (kerTab ρ ks) ρ k i = eqAtF (ρ.take k) i :=
  klF_eq _ _ _ (kerTab_ok ρ ks k) i

/-- `kerTab` with the prefix-`11` kernel given (`mkSEqF`'s low table: not built twice). -/
def kerTabS (ρ : List FE2) (ks : List ℕ) (K11 : Array FE2) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k =>
    if k ∈ ks then (if k = 11 then K11 else kerF (ρ.take k), 2 ^ (ρ.take k).length) else (#[], 0)).toArray

theorem ktFS_eq (ρ : List FE2) (ks : List ℕ) (K11 : Array FE2) (hK : K11 = kerF (ρ.take 11)) (k i : ℕ) :
    ktF (kerTabS ρ ks K11) ρ k i = eqAtF (ρ.take k) i := by
  apply klF_eq
  unfold kerTabS
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · left
      refine ⟨?_, rfl⟩
      split
      · rename_i h11; subst h11; rw [hK, kerF_eq]
      · exact kerF_eq _
    · exact Or.inr rfl
  · right
    simp [Array.getD, hk]

/-- `Σ_{j<n} f(j)` over the instances. -/
def sumN (f : ℕ → FE2) (n : ℕ) : FE2 := ((List.range n).map f).sum

/-- **`clsComb`, fast**: `Σ_j XM·YM` in closed form (`wPre`); the previous-instance and fixed-word sums on the
instance kernels only when their template sums are not zero. -/
def clsCombF (n : ℕ) (XL YL : List FE2) (XH YH V0 V1 V2 : FE2) : FE2 :=
  let D0 := if XL.length = YL.length ∧ n ≤ 2 ^ XL.length then (wPreH (hzip XL YL) n).1
    else dotN (eqAtF XL) (eqAtF YL) n
  let D1 := if V1 = 0 then 0 else
    let XK := kerF XL
    let YK := kerF YL
    ((List.range' 1 (n - 1)).map fun j =>
      mulE (klF XK (2 ^ XL.length) XL j) (klF YK (2 ^ YL.length) YL (j - 1))).sum
  let D2 := if V2 = 0 then 0 else
    let XK := kerF XL
    sumN (fun j => klF XK (2 ^ XL.length) XL j) n
  mulE XH (mulE YH (mulE D0 V0 + mulE D1 V1) + mulE D2 V2)

theorem clsCombF_eq (n : ℕ) (XL YL : List FE2) (XH YH V0 V1 V2 : FE2) :
    clsCombF n XL YL XH YH V0 V1 V2 = clsComb n (eqAtF XL) (eqAtF YL) XH YH V0 V1 V2 := by
  have hX : ∀ j, klF (kerF XL) (2 ^ XL.length) XL j = eqAtF XL j :=
    fun j => klF_eq _ _ _ (Or.inl ⟨kerF_eq _, rfl⟩) j
  have hY : ∀ j, klF (kerF YL) (2 ^ YL.length) YL j = eqAtF YL j :=
    fun j => klF_eq _ _ _ (Or.inl ⟨kerF_eq _, rfl⟩) j
  have h0 : (if XL.length = YL.length ∧ n ≤ 2 ^ XL.length then (wPreH (hzip XL YL) n).1
      else dotN (eqAtF XL) (eqAtF YL) n) = dotN (eqAtF XL) (eqAtF YL) n := by
    split
    · rename_i h
      rw [wPreH_eq, wPre_eq XL YL n h.1 h.2]
      rfl
    · rfl
  have h1 : (if V1 = 0 then 0 else ((List.range' 1 (n - 1)).map fun j =>
      klF (kerF XL) (2 ^ XL.length) XL j * klF (kerF YL) (2 ^ YL.length) YL (j - 1)).sum) * V1 =
      ((List.range' 1 (n - 1)).map fun j => eqAtF XL j * eqAtF YL (j - 1)).sum * V1 := by
    split
    · rename_i h; rw [h, mul_zero, mul_zero]
    · simp only [hX, hY]
  have h2 : (if V2 = 0 then 0 else sumN (fun j => klF (kerF XL) (2 ^ XL.length) XL j) n) * V2 =
      ((List.range n).map (eqAtF XL)).sum * V2 := by
    split
    · rename_i h; rw [h, mul_zero, mul_zero]
    · simp only [sumN, hX]
  unfold clsCombF clsComb
  simp only [mulE_eq]
  rw [h0, h1, h2]

/-! ## Affine kinds: loop classes and aligned externals (PHIV2) -/

/-- `Σ_{x<2q}` of a function of `x / 2` weighted by the parity of `x`. -/
theorem sum_range_pairG (g : ℕ → FE2) (h0 h1 : FE2) : ∀ q : ℕ,
    ((List.range (2 * q)).map fun x => (if x % 2 = 1 then h1 else h0) * g (x / 2)).sum =
      (h0 + h1) * ((List.range q).map g).sum
  | 0 => by simp
  | q + 1 => by
    have e1 : (2 * q) % 2 = 0 := by omega
    have e2 : (2 * q) / 2 = q := by omega
    have e3 : (2 * q + 1) % 2 = 1 := by omega
    have e4 : (2 * q + 1) / 2 = q := by omega
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, range_add1 (2 * q + 1), range_add1 (2 * q), range_add1 q,
      List.map_append, List.map_append, List.sum_append, List.sum_append, sum_range_pairG g h0 h1 q,
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, e4, if_true,
      show (0 : ℕ) ≠ 1 from by decide, if_false]
    ring

/-- **`eq` sums to `1` over the cube.** -/
theorem eqSum_one : ∀ p : List FE2, ((List.range (2 ^ p.length)).map (eqAtF p)).sum = 1
  | [] => by simp
  | r :: rs => by
    have h := sum_range_pairG (eqAtF rs) (1 + r) r (2 ^ rs.length)
    rw [List.length_cons, pow_succ, mul_comm]
    have hP : ∀ x, eqAtF (r :: rs) x = (if x % 2 = 1 then r else 1 + r) * eqAtF rs (x / 2) := fun x => by
      rw [eqAtF_succ]
    rw [show eqAtF (r :: rs) = (fun x => (if x % 2 = 1 then r else 1 + r) * eqAtF rs (x / 2)) from funext hP, h,
      eqSum_one rs, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `eq` at `x + j·2^a` when the bits `[a, a + L)` of `x` are zero. -/
theorem eq_split3x (p : List FE2) (x a L j : ℕ) (hx : x / 2 ^ a % 2 ^ L = 0) (hj : j < 2 ^ L)
    (hl : a + L ≤ p.length) :
    eqAtF p (x + j * 2 ^ a) =
      eqAtF (p.take a) (x % 2 ^ a) * (eqAtF ((p.drop a).take L) j * eqAtF ((p.drop a).drop L) (x / 2 ^ (a + L))) := by
  obtain ⟨r, hr⟩ : 2 ^ L ∣ x / 2 ^ a := Nat.dvd_of_mod_eq_zero hx
  have hu : x % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  have hxe : x = 2 ^ (a + L) * r + x % 2 ^ a := by
    have := Nat.div_add_mod x (2 ^ a)
    rw [hr, pow_add] at *
    linarith [this]
  have hb : (2 ^ (a + L) * r) % 2 ^ (a + L) = 0 := Nat.mul_mod_right _ _
  have hd : x / 2 ^ (a + L) = r := by
    rw [hxe, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right
      (by norm_num) (by omega))), add_zero]
  have h3 := eq_split3 p (2 ^ (a + L) * r) a L j (x % 2 ^ a) hb hu hj hl
  rw [Nat.mul_div_cancel_left r (by positivity)] at h3
  rw [hd, ← h3]
  congr 1
  omega

/-- `Σ_j Σ_t = Σ_t Σ_j`. -/
theorem sum_swap {α : Type} (f : ℕ → α → FE2) (n : ℕ) : ∀ l : List α,
    ((List.range n).map fun j => (l.map (f j)).sum).sum = (l.map fun t => ((List.range n).map fun j => f j t).sum).sum
  | [] => by simp
  | t :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [← sum_swap f n l, ← List.sum_map_add]

/-- **An affine entry**: coefficient `c`, matrix `o`, word `y`; at instance `j` the word `y` (`fx`: a fixed word)
or `y + j·2^e` (`e = ds[ek]`). -/
structure AE where
  c : FE2
  o : ℕ
  y : ℕ
  fx : Bool
  ek : ℕ
  deriving Inhabited

/-- **An affine kind** (LAY3's loop classes: `n = 2^l` at `a = 0`, words `w + jf` (`e = 0`), `w` (fixed) or
`w + jf·2^e`; a class's aligned externals `d = 3`): `n` instances on the slot bits `[a, a + L)`; per base slot `x`
(a row) its entries, at instance `j` on the slot `x + j·2^a`; word strides `2^e` for `e ∈ ds`. -/
structure AK where
  a : ℕ
  L : ℕ
  n : ℕ
  ds : Array ℕ
  rows : Array (ℕ × Array AE)
  deriving Inhabited

/-- An entry's word stride `log₂`. -/
def AK.e (k : AK) (t : AE) : ℕ := k.ds.getD t.ek 0

/-- An entry's word at instance `j`. -/
def AK.wd (k : AK) (t : AE) (j : ℕ) : ℕ := if t.fx then t.y else t.y + j * 2 ^ k.e t

/-- The entries of a row at instance `j`. -/
def AK.rowEnts (k : AK) (j : ℕ) (r : ℕ × Array AE) : List Q4 :=
  r.2.toList.map fun t => (t.c, t.o, r.1 + j * 2 ^ k.a, k.wd t j)

/-- **The kind's entries.** -/
def AK.ents (k : AK) : List Q4 := (List.range k.n).flatMap fun j => k.rows.toList.flatMap (k.rowEnts j)

/-- **The kind's start-up check**: the instance bits inside the slot point, free in every base slot and every
strided word. -/
def AK.okB (k : AK) : Bool :=
  decide (k.a + k.L ≤ 20) && decide (k.n ≤ 2 ^ k.L) &&
    k.rows.toList.all fun r => r.1 / 2 ^ k.a % 2 ^ k.L == 0 &&
      r.2.toList.all fun t => t.fx || (decide (k.e t + k.L ≤ 21) && t.y / 2 ^ k.e t % 2 ^ k.L == 0)

/-- The instance bits of the slot point. -/
def AK.XL (k : AK) (m : List FE2) : List FE2 := (m.drop k.a).take k.L

/-- A base slot's weight off the instance bits. -/
def AK.MX (k : AK) (m : List FE2) (x : ℕ) : FE2 :=
  eqAtF (m.take k.a) (x % 2 ^ k.a) * eqAtF ((m.drop k.a).drop k.L) (x / 2 ^ (k.a + k.L))

/-- A word's weight off the bits `[e, e + L)`. -/
def AK.WY (k : AK) (b : List FE2) (e y : ℕ) : FE2 :=
  eqAtF (b.take e) (y % 2 ^ e) * eqAtF ((b.drop e).drop k.L) (y / 2 ^ (e + k.L))

/-- `Σ_{j<n} eq(x_mid, j)·eq(y_[e, e+L), j)` in closed form. -/
def AK.D (k : AK) (m b : List FE2) (e : ℕ) : FE2 := (wPreH (hzip (k.XL m) ((b.drop e).take k.L)) k.n).1

/-- `Σ_{j<n} eq(x_mid, j)` (`1` on the full cube). -/
def AK.S (k : AK) (m : List FE2) : FE2 :=
  if k.n = 2 ^ (k.XL m).length then 1 else sumN (eqAtF (k.XL m)) k.n

/-- `c·v`, the product skipped at `c = 1`. -/
@[inline] def cmulE (c v : FE2) : FE2 := if c = 1 then v else mulE c v

theorem cmulE_eq (c v : FE2) : cmulE c v = c * v := by
  unfold cmulE
  split
  · rename_i h; rw [h, one_mul]
  · exact mulE_eq c v

/-- PHIV7: `c = 1` by the words (no `DecidableEq` call). -/
@[inline] def isOne (c : FE2) : Bool := c.re.val == 1 && c.im.val == 0

theorem isOne_eq (c : FE2) (h : isOne c = true) : c = 1 := by
  obtain ⟨⟨r⟩, ⟨i⟩⟩ := c
  simp only [isOne, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- PHIV7: `a·b`, the product skipped when a factor is `1`. -/
@[inline] def mul1 (a b : FE2) : FE2 := if isOne a then b else if isOne b then a else mulE a b

theorem mul1_eq (a b : FE2) : mul1 a b = a * b := by
  unfold mul1
  split
  · rename_i h; rw [isOne_eq a h, one_mul]
  · split
    · rename_i h; rw [isOne_eq b h, mul_one]
    · exact mulE_eq a b

/-- PHIV7: `c·v` for a single's coefficient: skipped at `c = 1`, else the out-of-line product `FE2.mul` (keeps the
singles' loop body small; measured no slower than inlining `mulE` there). -/
@[inline] def cmulO (c v : FE2) : FE2 := if isOne c then v else c * v

theorem cmulO_eq (c v : FE2) : cmulO c v = c * v := by
  unfold cmulO
  split
  · rename_i h; rw [isOne_eq c h, one_mul]
  · rfl

/-! ## PHIV7: grouped sums (flush on a change of group) -/

/-- **The grouped fold** of `es` from `i` on: `inner` sums `g t` over the current run of items `same` as the
representative `r`; at a change `F r inner` goes to `outer` and the item becomes the representative. -/
@[specialize] def flushGo {α : Type} (es : Array α) (same : α → α → Bool) (g : α → FE2) (F : α → FE2 → FE2)
    (i : ℕ) (r : α) (inner outer : FE2) : FE2 :=
  if h : i < es.size then
    if same r es[i] then flushGo es same g F (i + 1) r (inner + g es[i]) outer
    else flushGo es same g F (i + 1) es[i] (g es[i]) (outer + F r inner)
  else outer + F r inner
termination_by es.size - i

/-- **`Σ_t F t (g t)`, grouped**: `F` once per run of `same` items (any order; sorted inputs make few runs). -/
@[specialize] def flushSum {α : Type} (es : Array α) (same : α → α → Bool) (g : α → FE2) (F : α → FE2 → FE2) :
    FE2 :=
  if h : 0 < es.size then flushGo es same g F 1 es[0] (g es[0]) 0 else 0

section Grouped

variable {α : Type} (es : Array α) (same : α → α → Bool) (g : α → FE2) (F : α → FE2 → FE2)
  (hadd : ∀ r x y, F r (x + y) = F r x + F r y) (hsame : ∀ r t, same r t = true → ∀ v, F r v = F t v)

include hadd hsame in
theorem flushGo_eq : ∀ (d i : ℕ) (r : α) (inner outer : FE2), es.size - i = d →
    flushGo es same g F i r inner outer = outer + F r inner + ((es.toList.drop i).map fun t => F t (g t)).sum
  | 0, i, r, inner, outer, hd => by
    rw [flushGo, dif_neg (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | d + 1, i, r, inner, outer, hd => by
    have hi : i < es.size := by omega
    rw [flushGo, dif_pos hi, List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    split
    · rename_i hs
      rw [flushGo_eq d (i + 1) _ _ _ (by omega), hadd, hsame r es[i] hs (g es[i])]
      abel
    · rw [flushGo_eq d (i + 1) _ _ _ (by omega)]
      abel

include hadd hsame in
/-- **The grouped fold is the plain sum**, whatever the order of `es`. -/
theorem flushSum_eq : flushSum es same g F = (es.toList.map fun t => F t (g t)).sum := by
  unfold flushSum
  split
  · rename_i h
    have hc := List.drop_eq_getElem_cons (l := es.toList) (i := 0) (by simpa using h)
    rw [List.drop_zero] at hc
    rw [flushGo_eq es same g F hadd hsame _ 1 _ _ _ rfl, zero_add]
    conv_rhs => rw [hc]
    simp [Array.getElem_toList]
  · rename_i h
    have h0 : es.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
    simp [h0]

end Grouped

/-- PHIV7: **the singles grouped** by matrix `o` and word key `key y`, with `fw y = hw (key y) · lw y`: per single
`c·fs(x)·lw(y)` (one product at `c = 1`), per group `fa(o)·hw(key)` once. -/
@[specialize] def sglSumK (sg : Array CSgl) (fa fs : ℕ → FE2) (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  flushSum sg (fun r t => r.o == t.o && key r.y == key t.y) (fun t => cmulO t.c (mulE (fs t.x) (lw t.y)))
    (fun r v => mulE (fa r.o) (mulE (hw (key r.y)) v))

theorem sglSumK_eq (sg : Array CSgl) (fa fs fw : ℕ → FE2) (key : ℕ → ℕ) (hw lw : ℕ → FE2)
    (h : ∀ y, fw y = hw (key y) * lw y) : sglSumK sg fa fs key hw lw = sglSum sg fa fs fw := by
  unfold sglSumK
  rw [flushSum_eq, sglSum_eq]
  · refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [mulE_eq, cmulO_eq, h]
    ring
  · intro r x y
    simp only [mulE_eq]
    ring
  · intro r t hs v
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [hs.1, hs.2]

theorem bkSum_nil (b : FBk) (SK WK : Array ℕ) (SV WV : Array FE2) (fs fw : ℕ → FE2) (h : b.gk.size = 0) :
    bkSum b SK WK SV WV fs fw = 0 := by
  unfold bkSum
  split <;> rw [bkGo_zero, h] <;> simp

/-- PHIV7: `flatSumG` with the singles grouped (`sglSumK`) and empty buckets skipped. -/
@[specialize] def flatSumK (ft : FCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov : ℕ → FE2) (SV CV OV : Array FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  (List.range 8).foldl (fun s β =>
    if (ft.bk.getD β default).gk.size = 0 then s else
    s + fa (β / 2) * ((if β % 2 == 1 then T else 1) *
      (if β % 2 == 1 then bkSum (ft.bk.getD β default) ft.slots ft.als SV CV fs fcv
        else bkSum (ft.bk.getD β default) ft.slots ft.ods SV OV fs fov))) 0 +
    sglSumK ft.sgl fa fs key hw lw

theorem flatSumK_eq (ft : FCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (SV CV OV : Array FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) (h : ∀ y, fw y = hw (key y) * lw y) :
    flatSumK ft fa T fs fcv fov SV CV OV key hw lw = flatSumG ft fa T fs fcv fov fw SV CV OV := by
  unfold flatSumK flatSumG
  rw [sglSumK_eq _ _ _ fw _ _ _ h]
  congr 1
  refine congrArg (fun f => List.foldl f 0 (List.range 8)) (funext fun s => funext fun β => ?_)
  split
  · rename_i h0
    rw [bkSum_nil _ _ _ _ _ _ _ h0, bkSum_nil _ _ _ _ _ _ _ h0]
    simp
  · rfl

/-- PHIV7: `rsum` with `flatSumK`, and the factors of `wPre` built only when there are `W` runs. -/
@[specialize] def rsumK (rc : RCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (ms bs : List FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) : FE2 :=
  let needS := rc.fc.bk.any fun b => !b.byRow && decide (0 < b.gk.size)
  let needC := rc.fc.bk.any fun b => b.byRow
  let fl := flatSumK rc.fc fa T fs fcv fov (if needS = true then rc.fc.slots.map fs else #[])
    (if needC = true then rc.fc.als.map fcv else #[]) (if needC = true then rc.fc.ods.map fov else #[]) key hw lw
  if rc.wr.size = 0 then fl
  else
    let hz := hzip ms bs
    fl + rc.wr.foldl (fun s r => s + runSumH hz fa T fs fcv fw ms bs r) 0

theorem rsumK_eq (rc : RCov) (fa : ℕ → FE2) (T : FE2) (fs fcv fov fw : ℕ → FE2) (ms bs : List FE2)
    (key : ℕ → ℕ) (hw lw : ℕ → FE2) (h : ∀ y, fw y = hw (key y) * lw y) :
    rsumK rc fa T fs fcv fov fw ms bs key hw lw = rsum rc fa T fs fcv fov fw ms bs := by
  unfold rsumK rsum
  simp only [flatSumK_eq _ _ _ _ _ _ fw _ _ _ _ _ _ h]
  split
  · rename_i h0
    have : rc.wr = #[] := Array.eq_empty_of_size_eq_zero h0
    simp [this]
  · rfl

/-- A row's sum off its slot weight. -/
@[specialize] def AK.rowW (k : AK) (fa fw : ℕ → FE2) (wy : ℕ → ℕ → FE2) (S : FE2) (Dv : Array FE2) (D : ℕ → FE2)
    (es : Array AE) : FE2 :=
  es.foldl (fun s t => s + mulE (cmulE t.c (fa t.o))
    (if t.fx then mulE S (fw t.y) else mulE (rd Dv k.ds D t.ek) (wy t.ek t.y))) 0

/-- **The kind's value** with its weights (`fa` matrices, `fw` fixed words, `mx` base slots, `wy i` the words of
stride `ds[i]`, `S`,
the stride sums `Dv` of `ds`, `D` past it). -/
@[specialize] def AK.valW (k : AK) (fa fw mx : ℕ → FE2) (wy : ℕ → ℕ → FE2) (S : FE2) (Dv : Array FE2)
    (D : ℕ → FE2) : FE2 :=
  k.rows.foldl (fun s r => s + mulE (mx r.1) (k.rowW fa fw wy S Dv D r.2)) 0

/-- PHIV7: **`AK.rowW` grouped**. A strided word's weight splits as `wy i y = wlo i y · whi i (hk i y)` (low bits
and high part). Fixed lines of equal `o`, and strided lines of equal `(o, ek)` and high part `hk`, form a group.
Per line `c·wlo` (fixed words `c·fw`), at most one product; per group `faw(o, ek)·(whi·Σ)` (`faw o i = fa(o)·W_i`,
`W_i` the stride sum) or `fa(o)·(S·Σ)` for fixed words. -/
@[specialize] def AK.rowW2 (fa fw : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) (es : Array AE) : FE2 :=
  flushSum es (fun r t => r.fx == t.fx && r.o == t.o && (t.fx || (r.ek == t.ek && hk r.ek r.y == hk t.ek t.y)))
    (fun t => mul1 t.c (if t.fx then fw t.y else wlo t.ek t.y))
    (fun r v => if r.fx then mulE (fa r.o) (mul1 S v) else mulE (faw r.o r.ek) (mulE (whi r.ek (hk r.ek r.y)) v))

theorem AK.rowW2_eq (k : AK) (fa fw : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wy wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) (Dv : Array FE2) (D : ℕ → FE2) (hw : ∀ i y, wy i y = wlo i y * whi i (hk i y))
    (hfaw : ∀ o i, faw o i = fa o * rd Dv k.ds D i) (es : Array AE) :
    AK.rowW2 fa fw faw wlo hk whi S es = k.rowW fa fw wy S Dv D es := by
  unfold AK.rowW2 AK.rowW
  rw [flushSum_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    by_cases hf : t.fx <;> simp only [hf, if_true, Bool.false_eq_true, if_false, mulE_eq, cmulE_eq, mul1_eq, hw,
      hfaw] <;> ring
  · intro r x y
    split <;> simp only [mulE_eq, mul1_eq] <;> ring
  · intro r t hs v
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hs
    obtain ⟨⟨hfx, ho⟩, hh⟩ := hs
    by_cases hf : t.fx
    · simp only [hfx, hf, ho, if_true]
    · rcases hh with hh | ⟨hek, hh⟩
      · exact absurd hh hf
      · simp only [hfx, hf, ho, Bool.false_eq_true, if_false]
        rw [hh, hek]

/-- PHIV7: `AK.valW` with `rowW2`. -/
@[specialize] def AK.valW2 (k : AK) (fa fw mx : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) : FE2 :=
  k.rows.foldl (fun s r => s + mulE (mx r.1) (AK.rowW2 fa fw faw wlo hk whi S r.2)) 0

theorem AK.valW2_eq (k : AK) (fa fw mx : ℕ → FE2) (faw : ℕ → ℕ → FE2) (wy wlo : ℕ → ℕ → FE2) (hk : ℕ → ℕ → ℕ)
    (whi : ℕ → ℕ → FE2) (S : FE2) (Dv : Array FE2) (D : ℕ → FE2) (hw : ∀ i y, wy i y = wlo i y * whi i (hk i y))
    (hfaw : ∀ o i, faw o i = fa o * rd Dv k.ds D i) :
    k.valW2 fa fw mx faw wlo hk whi S = k.valW fa fw mx wy S Dv D := by
  unfold AK.valW2 AK.valW
  simp only [AK.rowW2_eq k fa fw faw wy wlo hk whi S Dv D hw hfaw]

/-- **The kind's value at a point** (`eq` of the slot and word parts directly). -/
def AK.val (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2) : FE2 :=
  k.valW fa fw (k.MX m) (fun i y => k.WY b (k.ds.getD i 0) y) (k.S m) (k.ds.map (k.D m b)) (k.D m b)

section AKind

variable (k : AK) (fa : ℕ → FE2) (m b : List FE2)

theorem AK.S_eq : k.S m = sumN (eqAtF (k.XL m)) k.n := by
  unfold AK.S
  split
  · rename_i h
    rw [h, sumN, eqSum_one]
  · rfl

theorem AK.D_eq (hm : k.a + k.L ≤ m.length) (e : ℕ) (he : e + k.L ≤ b.length) (hn : k.n ≤ 2 ^ k.L) :
    k.D m b e = dotN (eqAtF (k.XL m)) (eqAtF ((b.drop e).take k.L)) k.n := by
  have h1 : (k.XL m).length = k.L := by simp [AK.XL]; omega
  have h2 : ((b.drop e).take k.L).length = k.L := by simp; omega
  unfold AK.D
  rw [wPreH_eq, wPre_eq _ _ _ (by rw [h1, h2]) (by rw [h1]; exact hn)]
  rfl

/-- **An affine kind is the sum of its entries.** -/
theorem AK.valW_eq (hok : k.okB = true) (hm : m.length = 20) (hb : b.length = 21) (fw mx : ℕ → FE2)
    (wy : ℕ → ℕ → FE2) (S : FE2) (Dv : Array FE2) (D : ℕ → FE2) (hfw : ∀ y, fw y = eqAtF b y)
    (hmx : ∀ x, mx x = k.MX m x) (hwy : ∀ i y, wy i y = k.WY b (k.ds.getD i 0) y) (hS : S = k.S m)
    (hDv : Dv = k.ds.map (k.D m b)) (hD : D = k.D m b) :
    k.valW fa fw mx wy S Dv D = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [AK.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨haL, hn⟩, hrows⟩ := hok
  subst hDv hD hS
  unfold AK.valW AK.ents
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, sum_map_flatMap]
  simp only [sum_map_flatMap]
  rw [sum_swap (fun j r => ((k.rowEnts j r).map (qv fa (eqAtF m) (eqAtF b))).sum)]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  obtain ⟨hx, hes⟩ := hrows r hr
  have hXM : ∀ j, j ∈ List.range k.n → eqAtF m (r.1 + j * 2 ^ k.a) = k.MX m r.1 * eqAtF (k.XL m) j := by
    intro j hj
    rw [eq_split3x m r.1 k.a k.L j hx (lt_of_lt_of_le (List.mem_range.mp hj) hn) (by omega)]
    unfold AK.MX AK.XL
    ring
  unfold AK.rowW AK.rowEnts
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, mulE_eq, hmx, ← List.sum_map_mul_left]
  simp only [List.map_map, Function.comp_def]
  rw [sum_swap (fun j t => qv fa (eqAtF m) (eqAtF b) (t.c, t.o, r.1 + j * 2 ^ k.a, k.wd t j))]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hy := hes t ht
  simp only [Function.comp_apply, mulE_eq, cmulE_eq, rd_map]
  by_cases hf : t.fx
  · simp only [hf, if_true, AK.wd, qv, hfw]
    rw [AK.S_eq k m, sumN, ← List.sum_map_mul_right, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    rw [hXM j hj]
    ring
  · simp only [hf, Bool.false_eq_true, if_false, AK.wd, qv, hwy, false_or] at hy ⊢
    obtain ⟨he, hy0⟩ := hy
    rw [show (k.ds.getD t.ek 0) = k.e t from rfl, AK.D_eq k m b (by omega) _ (by omega) hn, dotN,
      ← List.sum_map_mul_right, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj' : j < 2 ^ k.L := lt_of_lt_of_le (List.mem_range.mp hj) hn
    rw [hXM j hj, eq_split3x b t.y (k.e t) k.L j hy0 hj' (by omega)]
    unfold AK.WY AK.XL
    ring

theorem AK.val_eq (hok : k.okB = true) (hm : m.length = 20) (hb : b.length = 21) :
    k.val fa m b (eqAtF b) = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum :=
  k.valW_eq fa m b hok hm hb _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl

end AKind

/-- (a hint) The affine kind of entries `(o, x, d, w, c, e)` on `n` instances of the slot bits `[a, a + L)`:
`d = 2` the fixed word `w`, else the word `w + j·2^e`; rows by base slot `x`. -/
def AK.ofEnts (a L n : ℕ) (es : List (ℕ × ℕ × ℕ × ℕ × FE2 × ℕ)) : AK := Id.run do
  let ds := (es.filterMap fun e => if e.2.2.1 = 2 then none else some e.2.2.2.2.2).eraseDups.toArray
  let xs := ((es.map (·.2.1)).eraseDups.toArray.qsort (· < ·))
  let mut rows : Array (ℕ × Array AE) := #[]
  for x in xs do
    let r := (es.filter (·.2.1 = x)).map fun e =>
      (⟨e.2.2.2.2.1, e.1, e.2.2.2.1, e.2.2.1 = 2, ds.idxOf e.2.2.2.2.2⟩ : AE)
    rows := rows.push (x, r.toArray)
  return ⟨a, L, n, ds, rows⟩

end Lvm6.V
end BroadLvm6VPhiR3

section BroadLvm6VPhiRK
-- New for lvm6 (ST-4): the row kind `RK`, entries grouped by slot and matrix, E2 cell pairs as one line; a proved builder.


/-!
# The row kind

A cover for any entry list given row by row (`ptOfRowsG`'s rest: rows under no class, class differences):
* `RK`: runs `(x, o, lines)` of equal slot and matrix; a line is one entry `(c, y)` or the cell pair
  `(c, 2y), (c·X, 2y + 1)` (`RL.ents`). **`RK.valW`**: per run `fa(o)·fs(x)·Σ lines`, a pair's weight
  `T·fcv(y)` (one product for two entries, `T` the twin factor); **`RK.valW_eq`**.
* **`rkOf`**: runs of consecutive equal `(o, x)`, pairs of consecutive `(c, 2y), (c·X, 2y + 1)`, both by `foldr`;
  **`rkOf_ents`**: `(rkOf l).ents = l`.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Specification -/

/-- A line: one entry `(c, y)` (`p = false`) or the cell pair `(c, 2y), (c·X, 2y+1)` (`p = true`). -/
structure RL where
  c : FE2
  y : ℕ
  p : Bool
  deriving Inhabited

/-- A line's entries at matrix `o`, slot `x`. -/
def RL.ents (o x : ℕ) (l : RL) : List Q4 :=
  if l.p then [(l.c, o, x, 2 * l.y), (l.c * xF, o, x, 2 * l.y + 1)] else [(l.c, o, x, l.y)]

/-- **The row kind**: runs `(x, o, lines)`. -/
structure RK where
  runs : Array (ℕ × ℕ × Array RL)
  deriving Inhabited

/-- **Its entries.** -/
def RK.ents (k : RK) : List Q4 := k.runs.toList.flatMap fun r => r.2.2.toList.flatMap (RL.ents r.2.1 r.1)

/-- A line's weight (`fw` words, `fcv` cells, `T` the twin factor). -/
@[inline] def RL.val (fw fcv : ℕ → FE2) (T : FE2) (l : RL) : FE2 :=
  let w := if l.p then mulE T (fcv l.y) else fw l.y
  if l.c = 1 then w else mulE l.c w

/-- **Its value**: per run `fa(o)·fs(x)·Σ lines`. -/
@[specialize] def RK.valW (k : RK) (fa fs fw fcv : ℕ → FE2) (T : FE2) : FE2 :=
  k.runs.foldl (fun s r => s + mulE (mulE (fa r.2.1) (fs r.1)) (r.2.2.foldl (fun s l => s + l.val fw fcv T) 0)) 0

/-! ## Value -/

private theorem foldl_sum {α : Type} (f : α → FE2) : ∀ (l : List α) (a : FE2),
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_sum f l, List.map_cons, List.sum_cons, add_assoc]

theorem RL.val_eq (fw fcv : ℕ → FE2) (T : FE2) (hT : ∀ c, fw (2 * c) + xF * fw (2 * c + 1) = T * fcv c)
    (fa fs : ℕ → FE2) (o x : ℕ) (l : RL) :
    ((l.ents o x).map (qv fa fs fw)).sum = fa o * fs x * l.val fw fcv T := by
  have hv : l.val fw fcv T = l.c * (if l.p then T * fcv l.y else fw l.y) := by
    unfold RL.val
    by_cases hc : l.c = 1 <;> by_cases hp : l.p = true <;> simp [hc, hp, mulE_eq]
  rw [hv]
  unfold RL.ents
  split
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv]
    rw [← hT]; ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv]; ring

/-- **The kind's value is the sum over its entries.** -/
theorem RK.valW_eq (k : RK) (fa fs fw fcv : ℕ → FE2) (T : FE2)
    (hT : ∀ c, fw (2 * c) + xF * fw (2 * c + 1) = T * fcv c) :
    k.valW fa fs fw fcv T = (k.ents.map (qv fa fs fw)).sum := by
  unfold RK.valW RK.ents
  rw [← Array.foldl_toList, foldl_sum, zero_add, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [mulE_eq, mulE_eq, ← Array.foldl_toList, foldl_sum, zero_add, sum_map_flatMap, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rw [RL.val_eq fw fcv T hT]

/-! ## The builder -/

/-- One step of the pairing (right to left): `q` joins a following single `(c·X, 2y+1)` into a pair. -/
def rkLineStep (q : Q4) : List RL → List RL
  | l :: ls =>
    if !l.p && q.2.2.2 % 2 == 0 && l.y == q.2.2.2 + 1 && l.c == q.1 * xF then ⟨q.1, q.2.2.2 / 2, true⟩ :: ls
    else ⟨q.1, q.2.2.2, false⟩ :: l :: ls
  | [] => [⟨q.1, q.2.2.2, false⟩]

/-- The lines of a run (`foldr`: compiled without deep recursion). -/
def rkLines (qs : List Q4) : List RL := qs.foldr rkLineStep []

/-- One step of the runs (right to left): `q` joins the following run of equal `(o, x)`. -/
def rkRunStep (q : Q4) : List (ℕ × ℕ × List Q4) → List (ℕ × ℕ × List Q4)
  | r :: rs => if q.2.2.1 == r.1 && q.2.1 == r.2.1 then (r.1, r.2.1, q :: r.2.2) :: rs else (q.2.2.1, q.2.1, [q]) :: r :: rs
  | [] => [(q.2.2.1, q.2.1, [q])]

/-- The runs of equal `(x, o)`. -/
def rkRuns (qs : List Q4) : List (ℕ × ℕ × List Q4) := qs.foldr rkRunStep []

/-- **The row kind of an entry list.** -/
def rkOf (qs : List Q4) : RK := ⟨((rkRuns qs).map fun r => (r.1, r.2.1, (rkLines r.2.2).toArray)).toArray⟩

/-! ## The builder's entries -/

private theorem rkLines_ents (o x : ℕ) : ∀ qs : List Q4, (∀ q ∈ qs, q.2.1 = o ∧ q.2.2.1 = x) →
    (rkLines qs).flatMap (RL.ents o x) = qs
  | [], _ => rfl
  | q :: qs, h => by
    have ih := rkLines_ents o x qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨ho, hx⟩ := h q List.mem_cons_self
    obtain ⟨c, o', x', y⟩ := q
    simp only at ho hx
    subst ho hx
    unfold rkLines at ih ⊢
    rw [List.foldr_cons]
    revert ih
    generalize qs.foldr rkLineStep [] = L
    intro ih
    cases L with
    | nil => simp [rkLineStep, RL.ents] at ih ⊢; exact ih
    | cons l ls =>
      simp only [rkLineStep]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        obtain ⟨⟨⟨hp, hy⟩, hl⟩, hcx⟩ := hc
        have e2 : 2 * (y / 2) = y := by omega
        rw [← ih]
        obtain ⟨lc, ly, lp⟩ := l
        simp only at hp hl hcx
        subst hp hl hcx
        simp [RL.ents, e2]
      · rw [List.flatMap_cons, ← ih]
        simp [RL.ents]

private theorem rkRuns_ents : ∀ qs : List Q4,
    (rkRuns qs).flatMap (fun r => r.2.2) = qs ∧ ∀ r ∈ rkRuns qs, ∀ q ∈ r.2.2, q.2.1 = r.2.1 ∧ q.2.2.1 = r.1
  | [] => by simp [rkRuns]
  | q :: qs => by
    obtain ⟨ih1, ih2⟩ := rkRuns_ents qs
    unfold rkRuns at ih1 ih2 ⊢
    rw [List.foldr_cons]
    revert ih1 ih2
    generalize qs.foldr rkRunStep [] = L
    intro ih1 ih2
    cases L with
    | nil =>
      simp only [List.flatMap_nil] at ih1
      subst ih1
      simp only [rkRunStep, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton, true_and,
        forall_eq]
    | cons r rs =>
      simp only [rkRunStep]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons] at ih1 ⊢
          rw [← ih1]; rfl
        · intro r' hr' q' hq'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · rcases List.mem_cons.1 hq' with rfl | hq'
            · exact ⟨hc.2, hc.1⟩
            · exact ih2 r List.mem_cons_self q' hq'
          · exact ih2 r' (List.mem_cons_of_mem _ hr') q' hq'
      · refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons] at ih1 ⊢
          rw [← ih1]; rfl
        · intro r' hr' q' hq'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · simp only [List.mem_singleton] at hq'; subst hq'; exact ⟨rfl, rfl⟩
          · exact ih2 r' hr' q' hq'

/-- **The builder keeps every entry, in order.** -/
theorem rkOf_ents (qs : List Q4) : (rkOf qs).ents = qs := by
  obtain ⟨h1, h2⟩ := rkRuns_ents qs
  unfold rkOf RK.ents
  simp only [List.flatMap_map]
  conv_rhs => rw [← h1]
  refine List.flatMap_congr fun r hr => ?_
  exact rkLines_ents r.2.1 r.1 r.2.2 (h2 r hr)

end Lvm6.V
end BroadLvm6VPhiRK
