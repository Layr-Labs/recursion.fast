/-
  Stage 2D (`EV-HPQ2`): Drop-in WHIR L2 `H-PQ2` interface wrapping `HPQ2Inner`
  hypothesis-free certificates (`whirPPQ2`, `whirSpecPQ2`, `whirSpecUPQ2`, `openBackPQ2`)
  into the exact `Lvm6.Whir` seams expected by `Lvm6RideJoint`, `Lvm6RideChain`,
  `Lvm6RideSched2`, `Lvm6RideFinal`, and `SmallCapsHist2`:
  * `openSpecD_PQ2`, `openSpec6_PQ2 : Stmt.openSpec6 I6 (whirAt whirPPQ2)`
  * `GWDcPQ2`, `openGood_PQ2C : Stmt.openGoodC GWDcPQ2 (whirAt whirPPQ2)`
  * `whirPPQ2_follows : Follows (whirPPQ2 cl) (opsOf levsPQ2 (Ride.itemsOf s66PQ2))`
  * `tPQ2`, `qlen_whirPPQ2 : QLen tPQ2 (whirPPQ2 cl)`
-/
import HPQ2Inner
import Lvm6WhirIface
import Lvm6WhirGW
import Lvm6WhirFollow
import Lvm6LenP18
import Lvm6PQ2Params17

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.Whir.PQ2Iface

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd.Front
open Lvm6 Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Inner17
open Lvm6.Whir.PQ.BLD Lvm6.PQ2Params17
open scoped ENNReal

/-! ## 1. `openSpec6_PQ2` at W1 candidate seam `I6` (`ballD` is L0, untouched) -/

/-- **Deployed H-PQ2 opening in `stackedSpec` form** at W1 Level-0 ball `ballD`. -/
theorem openSpecD_PQ2 (cl : StackClaim6) (hma : MA 22 (w₀ cl).2) :
    Nonempty (Spec (whirPPQ2 cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballD (fun q ↦ cl.Holds 22 q) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0) :=
  ⟨(whirSpecPQ2 cl ⟨rfl, hma⟩).mono (fun h hp ↦ ⟨hp.1, fun U hU hag _ hW ↦
    hp.2 (decD U) ⟨U, ⟨hU, by simpa [ladD_dom, ladD_word, ladD_d] using hag⟩, rfl⟩
      (hholdD cl (commits h) U hU hag hW)⟩)
    (fun _ _ hb ↦ hb) le_rfl le_rfl le_rfl⟩

/-- **T3 `openSpec6`** for `whirAt whirPPQ2` against W1 candidate seam `I6`. -/
theorem openSpec6_PQ2 : Stmt.openSpec6 I6 (whirAt whirPPQ2) :=
  Stmt.openSpec6_whirAt fun sh hk ↦ by
    have hI : I6 sh = ID := ite_eq_left hk
    rw [hI, openKey_M hk]
    intro cl hcl
    exact openSpecD_PQ2 cl (MA_w₀ cl hcl)

/-! ## 2. `GWDcPQ2` & `openGood_PQ2C` (extractor witness facts for `OpenSemPQ`) -/

/-- **Extractor facts for `whirPPQ2`** at a given claim `cl` (`GWDc` counterpart for H-PQ2). -/
def GWDcPQ2 (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  openKey sh = true → ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (whirPPQ2 cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSemPQ (ladPQ2_17 bFmt) (w₀ cl) cl.2 (374305 - 5) (commits h) (h.drop N₀)

/-- **`Stmt.openGoodC GWDcPQ2 (whirAt whirPPQ2)`** from `HPQ2Inner.whirSpecUPQ2`. -/
theorem openGood_PQ2C : Stmt.openGoodC GWDcPQ2 (whirAt whirPPQ2) := by
  intro sh cl
  by_cases hk : openKey sh = true
  · have e : whirAt whirPPQ2 sh cl = whirPPQ2 cl := ite_eq_left hk
    rw [e]
    refine ⟨Spec.atLen fun N ↦ ?_⟩
    have hR : ∀ h₀ l b, ((commits h₀).length = 1 ∧ h₀.length = N) →
        (whirPPQ2 cl).Reach h₀ l → (whirPPQ2 cl).after l = some (.ret b) →
        (whirPPQ2 cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
      fun h₀ l b hp _ ha ↦ by
        refine ⟨?_, ?_⟩
        · rw [← hp.2, List.drop_left]; exact ha
        · rw [← hp.2, List.take_left]; exact hp.1
    exact (((whirSpecUPQ2 cl N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPPQ2 cl).after (h.drop N) = some (.ret b) ∧
        (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
      (fun b h hp hb _ ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl
  · have e : whirAt whirPPQ2 sh cl = .fail := ite_eq_right hk
    rw [e]
    exact ⟨Spec.fail⟩

/-! ## 3. `Follows` for `whirPPQ2` against `opsOf levsPQ2 (Ride.itemsOf s66PQ2)` -/

theorem follows_kRead : Follows Lvm6.K.kRead [.rd] := ⟨rfl, fun _ ↦ rfl⟩

theorem follows_kReads : ∀ n, Follows (Lvm6.K.kReads n) (List.replicate n .rd)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, show Op.rd :: List.replicate n Op.rd =
      [Op.rd] ++ (List.replicate n Op.rd ++ []) by simp]
    exact Follows.bind' follows_kRead fun _ ↦ Follows.bind' (follows_kReads n) fun _ ↦ rfl

theorem follows_require {c : Prop} [Decidable c] : Follows (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require
  split
  · rfl
  · exact trivial

/-- Operations of `tailPQ` at level 1 (`nh=4, ht=17, wd=32, ks=159, na=80, kq=6, i=1`). -/
def tailPQOps (nh ht wd ks na kq i : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.smp] ++ ([.cap ht wd] ++ ([.smp] ++
    ((.rd :: List.replicate (ks + 1) .smp) ++ ([] ++ (List.replicate na .rd ++ ([.smp] ++
      ((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])))))))))

theorem follows_tailPQ {n n' m' : ℕ} (L : TailIface E2 n n' m') (ks na ht wd i gs gQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals) :
    Follows (tailPQ L chalE2 ks na ht wd i gs gQ ok vals) (tailPQOps L.nh ht wd ks na L.kq i) := by
  unfold tailPQ tailPQOps
  exact Follows.bind' (follows_readFs _) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp _ _) fun _ ↦
    Follows.bind' follows_require fun _ ↦
    Follows.bind' (follows_readFs _) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp _ _) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

def scRoundOps : List Op := List.replicate 2 .rd ++ ((.rd :: List.replicate 1 .smp) ++ [])

theorem follows_roundD (st : E2 × List E2) : Follows (roundD st) scRoundOps := by
  unfold roundD scRoundOps
  exact Follows.bind' (follows_readFs 2) fun _ ↦ Follows.bind' (follows_grp 2 0) fun _ ↦ rfl

theorem follows_roundsD : ∀ k st, Follows (roundsD k st) ((List.replicate k scRoundOps).flatten)
  | 0, _ => rfl
  | k + 1, st => by
    rw [List.replicate_succ, List.flatten_cons]
    exact Follows.bind' (follows_roundD st) fun _ ↦ follows_roundsD k _

def innerDOps : List Op :=
  (List.replicate 13 scRoundOps).flatten ++
    (List.replicate 32 .rd ++ ([] ++ ((.rd :: List.replicate 1 .smp) ++ ([] ++
      (List.replicate 15 .rd ++ ([] ++ []))))))

theorem follows_innerD (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)) (σ : E2)
    (s : Fin (159 + 1) → E2) (v : List E2) :
    Follows (innerD w σ s v) innerDOps := by
  unfold innerD innerDOps
  exact Follows.bind' (follows_roundsD 13 _) fun _ ↦
    Follows.bind' (follows_readFs 32) fun _ ↦
    Follows.bind' follows_require fun _ ↦
    Follows.bind' (follows_grp 6 0) fun _ ↦
    Follows.bind' follows_require fun _ ↦
    Follows.bind' (follows_readFs 15) fun _ ↦
    Follows.bind' follows_require fun _ ↦ rfl

def termPQOps (kg nr kq i : ℕ) : List Op :=
  (.rd :: List.replicate (kg + 1) .smp) ++ (List.replicate nr .rd ++ ([] ++ ([.smp] ++
    ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ [])))))

theorem follows_termPQ {WI : WtIface E2} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (s : Fin (ks + 1) → E2) (v : List E2) (b : V.β) :
    Follows (termPQ chalE2 V s v b) (termPQOps V.N.kg V.N.nr V.kq V.i) := by
  unfold termPQ termPQOps
  exact Follows.bind' (follows_grp _ _) fun _ ↦
    Follows.bind' (follows_kReads _) fun _ ↦
    Follows.bind' follows_require fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp _ _) fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)

/-- Explicit operation list of `whirPPQ2`. -/
def opsPQ2 : List Op :=
  (List.replicate 5 roundOps).flatten ++
    (tailOps 5 18 32 16 12 0 ++
      ((List.replicate 4 roundOps).flatten ++
        (tailPQOps 4 17 32 159 80 6 1 ++
          (innerDOps ++ termPQOps 95 256 2 2))))

theorem whirPPQ2_follows_opsPQ2 (cl : (List E2 → E2) × E2) :
    Follows (whirPPQ2 cl) opsPQ2 := by
  unfold whirPPQ2 ladPQ2_17 opsPQ2
  dsimp only [ladPQP, finPQP]
  refine Follows.bind' (follows_roundsP mid0.g 5) fun _ ↦
    Follows.bind' (follows_tailP mid0.L mid0.ht mid0.wd mid0.i mid0.gO mid0.gQ _) fun _ ↦
    Follows.bind' (follows_roundsP mid1PQ_17.g 4) fun _ ↦
    Follows.bind' (follows_tailPQ mid1PQ_17.L 159 80 mid1PQ_17.ht mid1PQ_17.wd mid1PQ_17.i
      mid1PQ_17.gs mid1PQ_17.gQ _ _) fun o1 ↦
    Follows.bind' (follows_innerD _ _ o1.s o1.v) fun _ ↦
    follows_termPQ (V2 bFmt) _ _ _

theorem opsPQ2_eq : opsPQ2 = opsOf levsPQ2 (Ride.itemsOf s66PQ2) := by
  decide +kernel

/-- **`whirPPQ2` follows `opsOf levsPQ2 (itemsOf s66PQ2)`**. -/
theorem whirPPQ2_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPPQ2 cl) (opsOf levsPQ2 (Ride.itemsOf s66PQ2)) := by
  rw [← opsPQ2_eq]
  exact whirPPQ2_follows_opsPQ2 cl

/-! ## 4. Query lengths `QLen tPQ2 (whirPPQ2 cl)` -/

/-- Number of opened positions per level for EV-HPQ2 (`L0=75, L1=46, L2=17`). -/
def tPQ2 : ℕ → ℕ
  | 0 => 75
  | 1 => 46
  | 2 => 17
  | _ => 0

private def isNotOpn : Op → Bool
  | .opn _ => false
  | _ => true

private theorem innerDOps_notOpn : innerDOps.all isNotOpn = true := by decide +kernel

private theorem noOpn_innerDOps : NoOpn innerDOps := by
  intro i hi
  have h := List.all_eq_true.mp innerDOps_notOpn (.opn i) hi
  cases h

private theorem qlen_tailP_aux {T : ℕ → ℕ} {n n' m' : ℕ} (L : TailIface E2 n n' m')
    (ht wd i gO gQ : ℕ) (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (hi : L.t = T i) : QLen T (tailP L chalE2 ht wd i gO gQ vals) := by
  unfold tailP
  refine QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.cap _ _]) ⟨rfl, rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (qlen_of_follows follows_readF (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen T (VerifierProgram.queryOpenings i _) from
      ⟨by rw [List.length_ofFn, hi], fun _ ↦ trivial⟩) fun _ ↦ trivial

private theorem qlen_tailPQ_aux {T : ℕ → ℕ} {n n' m' : ℕ} (L : TailIface E2 n n' m')
    (ks na ht wd i gs gQ : ℕ) (ok : (Fin (ks + 1) → E2) → Bool)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (hi : L.t = T i) :
    QLen T (tailPQ L chalE2 ks na ht wd i gs gQ ok vals) := by
  unfold tailPQ
  refine QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.cap _ _]) ⟨rfl, rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (qlen_of_follows follows_require (fun _ h ↦ nomatch h)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_readFs _) (noOpn_rep _ _ fun _ h ↦ by cases h)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen T (VerifierProgram.queryOpenings i _) from
      ⟨by rw [List.length_ofFn, hi], fun _ ↦ trivial⟩) fun _ ↦ trivial

private theorem qlen_termPQ_aux {T : ℕ → ℕ} {WI : WtIface E2} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (s : Fin (ks + 1) → E2) (v : List E2) (b : V.β) (hi : V.t = T V.i) :
    QLen T (termPQ chalE2 V s v b) := by
  unfold termPQ
  refine QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_kReads _) (noOpn_rep _ _ fun _ h ↦ by cases h)) fun _ ↦
    QLen.bind' (qlen_of_follows follows_require (fun _ h ↦ nomatch h)) fun _ ↦
    QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen T (VerifierProgram.queryOpenings V.i _) from
      ⟨by rw [List.length_ofFn, hi], fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- **Opening queries of `whirPPQ2` open `tPQ2 i` positions at level `i`.** -/
theorem qlen_whirPPQ2 (cl : (List E2 → E2) × E2) : QLen tPQ2 (whirPPQ2 cl) := by
  unfold whirPPQ2 ladPQ2_17
  dsimp only [ladPQP, finPQP]
  exact QLen.bind' (qlen_of_follows (follows_roundsP mid0.g 5) (noOpn_rounds 5)) fun _ ↦
    QLen.bind' (qlen_tailP_aux mid0.L mid0.ht mid0.wd mid0.i mid0.gO mid0.gQ _ rfl) fun _ ↦
    QLen.bind' (qlen_of_follows (follows_roundsP mid1PQ_17.g 4) (noOpn_rounds 4)) fun _ ↦
    QLen.bind' (qlen_tailPQ_aux mid1PQ_17.L 159 80 mid1PQ_17.ht mid1PQ_17.wd mid1PQ_17.i
      mid1PQ_17.gs mid1PQ_17.gQ _ _ rfl) fun o1 ↦
    QLen.bind' (qlen_of_follows (follows_innerD _ _ o1.s o1.v) noOpn_innerDOps) fun _ ↦
    qlen_termPQ_aux (V2 bFmt) _ _ _ rfl

end Lvm6.Whir.PQ2Iface
