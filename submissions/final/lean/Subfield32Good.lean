-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`): the extractor's facts of shape B's opening (`GWB cl h`, `openGood_B`)
-- and its operations (`opsDB`, `whirPB_follows_opsDB`, `opsDB_eq`, `whirPB_follows`) over `ladPS` and `openPartB P17B`.
import Subfield32Opening
import Lvm6WhirFollow
import Lvm6WhirGW
import Lvm6WhirSL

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
    OpenSemS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2 (2108457 - 6) (commits h) (h.drop N₀)

/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εIB = 2047·2^-139`. -/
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
  exact (((ladSpecUS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (2108457 - 6) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- **MCHG-Merkle adaptive opening soundness**: from one height-26 commitment, `whirPB cl` accepts
only on histories with `GWB cl`, at `εIB = 2046·2^-139`. -/
theorem openGoodA_B (cl : StackClaim6) : Nonempty (ASpec (whirPB cl)
    (fun h ↦ (commits h).length = 1 ∧ ∃ wd0 Wc, (commits h)[0]? = some (26, wd0, Wc))
    (fun b h ↦ b = true → GWB cl h) Lvm6.Params17BS.εIB_enn) := by
  refine ⟨ASpec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ σs₀ l σs b,
      ((commits h₀).length = Lvm6.Subfield32.Deployed.ladB.i + 1 ∧
        (∃ wd0 Wc, (commits h₀)[Lvm6.Subfield32.Deployed.ladB.i]? = some (26, wd0, Wc)) ∧ h₀.length = N) →
      AReach (whirPB cl) h₀ σs₀ l σs → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha, ?_⟩
      have hi : Lvm6.Subfield32.Deployed.ladB.i + 1 = 1 := rfl
      rw [← hp.2.2]; simpa [hi] using hp.1
  exact (((ladASpecUS Lvm6.Subfield32.Deployed.ladB 26 (2108457 - 6) ladB_ok_mchg' (w₀B cl) cl.2 N).mono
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
      (List.replicate (2 ^ 8 + 4) .rd ++ ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ []))))) :=
  follows_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- **The opening's operations at shape B (`A3b-W6+7A` `[26, 25, 24]`)** (3 levels, folds 6/4/4, next heights 25/24,
next widths 32/32, pair OOD groups, bind `.smp` after 260 final scalars, direct terminal check `tail = 0`). -/
def opsDB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 25 32 15 5 0 336 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps2 4 24 32 11 3 1 256 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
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
