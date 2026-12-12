-- Shape B (3-level rate-jump WHIR): the extractor's facts of shape B's opening (`GWB cl h`, `openGood_B`) and its
-- operations (`opsDB`, `whirPB_follows_opsDB`, `opsDB_eq`, `whirPB_follows`) over `ladPB` and `openPartB P17B`.
import Lvm6WOBOpen
import Lvm6FWFollow
import Lvm6FWGW

/-!
# The opening's facts at shape B

* **`GWB cl h`**, **`openGood_B`** (via `ladSpecUB`, matching `whirPB`'s final-level bind `.B`).
* `opsDB` (3 levels: L0/L1 fold 5 with next row width 64, L2 final fold 5 with 261 scalars + `.smp` bind + 4 draws +
  `opn 2` + `sumOps 8`), **`whirPB_follows_opsDB`**, **`opsDB_eq`**, **`whirPB_follows`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

/-- **The extractor's facts at shape B, at a given claim.** -/
def GWB (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧ (whirPB cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2Q Lvm6.ladB (w₀B cl) cl.2 (1061674 - 6) (commits h) (h.drop N₀)

/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εI`. -/
theorem openGood_B (cl : StackClaim6) : Nonempty (Spec (whirPB cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWB cl h) Lvm6.εI 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = Lvm6.ladB.i + 1 ∧ h₀.length = N) →
      (whirPB cl).Reach h₀ l → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : Lvm6.ladB.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecUB Lvm6.ladB (1061674 - 6) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
    le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl


theorem follows_readFsQ (n : ℕ) : Follows (readFs chalE2Q n) (List.replicate n Op.rd) := by
  rw [query_readFs_eq]
  exact follows_readFs n

theorem follows_roundsQ (g n : ℕ) : Follows (roundsP chalE2Q g n) (List.replicate n roundOps).flatten := by
  rw [query_rounds_eq]
  exact follows_roundsP g n

theorem follows_qry (g k : ℕ) : Follows (chalE2Q.query.grp g k) (.rd :: List.replicate (k + 1) .smp) := by
  refine ⟨rfl, fun _ ↦ ⟨rfl, fun c ↦ ?_⟩⟩
  show Follows (if powOKT (queryCut g) c then _ else _) _
  split
  · simpa using follows_drawN (f := fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o := []) (fun _ ↦ rfl) k
  · trivial

theorem follows_tailPQ {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i gO gQ : ℕ) (vals) :
    Follows (tailP L chalE2Q ht wd i gO gQ vals) (tailOps L.nh ht wd L.ko L.kq i) := by
  unfold tailP tailOps
  exact Follows.bind' (follows_readFsQ _) fun _ ↦ Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grp _ _) fun _ ↦
      Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_qry _ _) fun _ ↦
        Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **A mid level in `ladPB`** follows its rounds, its interface and the rest. -/
theorem follows_ladPB_mid {n ℓ n' ℓ' : ℕ} (M : MidLv E2 WtE n ℓ n' ℓ') (rest : Lad E2 WtE n' ℓ')
    (os : List Op) (hrest : ∀ w σ, Follows (ladPB WtE chalE2Q rest w σ) os) (w : WtE.Wt (0 + ℓ))
    (σ : E2) : Follows (ladPB WtE chalE2Q (.mid M rest) w σ) ((List.replicate ℓ roundOps).flatten ++
      (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i ++ os)) :=
  Follows.bind' (follows_roundsQ M.g ℓ) fun _ ↦ Follows.bind' (follows_tailPQ _ _ _ _ _ _ _)
    fun _ ↦ hrest _ _

/-- **The final level in `ladPB`** (at any fold grind `g`) follows its rounds, `2^κ + ℓ` scalars, bind `.smp`,
position group, openings and `κ` tail sumcheck rounds. -/
theorem follows_ladPB_finEI (g : ℕ) (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt (0 + ℓ))
    (σ : E2) :
    Follows (ladPB WtE chalE2Q (.fin (finEOfIG g pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ([.smp] ++ ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ sumOps κ))))) :=
  Follows.bind' (follows_roundsQ g ℓ) fun _ ↦ Follows.bind' (follows_readFsQ (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (o₁ := [Op.smp]) (show Follows chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩) fun _ ↦
    Follows.bind' (follows_qry gq kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ follows_sumP 2 _ _ κ [] _)
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

/-- **The opening's operations at shape B** (3 levels, folds 6/4/5, next widths 32/64, bind `.smp` after 261 final scalars). -/
def opsDB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps 6 22 32 16 6 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 21 64 12 4 1 ++
  ((List.replicate 5 roundOps).flatten ++ (List.replicate 261 .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ sumOps 8))))))))

theorem follows_ladPB_finB (w : WtE.Wt (0 + 5)) (σ : E2) :
    Follows (ladPB WtE chalE2Q (.fin Lvm6.finB) w σ) ((List.replicate 5 roundOps).flatten ++
      (List.replicate 261 .rd ++ ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ sumOps 8))))) := by
  rw [Lvm6.finB_eq]
  exact follows_ladPB_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- `whirPB cl` follows `opsDB`. -/
theorem whirPB_follows_opsDB (cl : (List E2 → E2) × E2) : Follows (whirPB cl) opsDB :=
  follows_ladPB_mid Lvm6.midB0L _ _ (fun _ _ ↦ follows_ladPB_mid Lvm6.midB1 _ _ (fun _ _ ↦
    follows_ladPB_finB _ _) _ _) _ _

/-- The schedule's opening part at shape B is `opsDB`. -/
theorem opsDB_eq : opsOf (levsB P17B) (openPartB P17B) = opsDB := by decide +kernel

/-- **Shape B's opening follows §6.6 of the schedule.** -/
theorem whirPB_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPB cl) (opsOf (levsB P17B) (openPartB P17B)) := by
  rw [opsDB_eq]
  exact whirPB_follows_opsDB cl

end Lvm6.Whir
