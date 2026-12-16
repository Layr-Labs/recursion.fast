-- Shape B (B1, 3-level rate-jump WHIR): the fill block at B1 (`fillIRB`, 602 copies = 12,646 steps)
-- and the front's cells on the `schemeBU` history (`FrontSegB`, `RowsDB`, `fill_frontB`, `frontInB`).
import Lvm6XBSem
import Lvm6WOBGW
import Lvm6FXGFill
import Lvm6XBInd
import Lvm6XBRunS

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block -/

/-- **The two mid-level tails at B1** (next widths 32, 64; L14/L18s: the two-point interface `tailOps2`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2 6 22 32 16 6 0
  | _ => tailOps2 4 21 64 12 4 1

/-- **The 3-level opening's operations at B1** (with final-level bind `.smp` after 261 scalars). -/
def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailsB 1 ++
  ((List.replicate 5 roundOps).flatten ++ (List.replicate (2 ^ 8 + 5) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ sumOps 8))))))))

/-- **The opening's operations `opsDB` are `opsB`.** -/
theorem opsDB_eq' : opsDB = opsB := rfl

/-- Level `i`'s challenge pairs at B1. -/
def ChFB (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndB i, rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts at B1. -/
def HiFB (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndB i, rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

/-- Final scalars (`261 = 2^8 + 5`) at B1 (`SclOK M FDep.s 261 sc`). -/
def SFB (M : Mem) (sc : List E2) : Prop := ∀ k < 261, Lvm6.X.rdE2 M (FDep.s + 2 * k) = sc.getD k 0

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`1032`). -/
def NDB : ℕ := 1032

theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - opsB.length := by decide +kernel

/-- **The requests** at B1: 3 levels × 5 rounds × 2 challenges + 2 mid levels × 5 high parts + 261 final scalars. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 261).map fun k ↦ (NDB + baseDB 2 + 7 * 5 + k, FDep.s + 2 * k))

/-- **The copies** at B1 (`602` word copies). -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block** at B1. -/
def fillIRB : XIR := cpsIR fillTabB

def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

private def reqSrcOKB : Src → Bool
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

/-- Single-pass sorted index lookup into a list, avoiding quadratic `List.getD` kernel reduction. -/
def lookupWalk {α β : Type} [Inhabited α] : ℕ → List α → List (ℕ × β) → List (α × β)
  | _, _, [] => []
  | pos, xs, (i, d) :: rs =>
    let xs' := xs.drop (i - pos)
    (xs'.getD 0 default, d) :: lookupWalk i xs' rs

private def sortedLeB : ℕ → List ℕ → Bool
  | _, [] => true
  | p, x :: xs => decide (p ≤ x) && sortedLeB x xs

theorem lookupWalk_eq {α β : Type} [Inhabited α] :
    ∀ (pos : ℕ) (xs : List α) (rs : List (ℕ × β)),
      sortedLeB pos (rs.map Prod.fst) = true →
      lookupWalk pos xs rs = rs.map fun r => (xs.getD (r.1 - pos) default, r.2)
  | _, _, [], _ => rfl
  | pos, xs, (i, d) :: rs, h => by
    simp only [sortedLeB, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hrest⟩ := h
    simp only [lookupWalk, List.map_cons, List.cons.injEq]
    constructor
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    · rw [lookupWalk_eq i (xs.drop (i - pos)) rs hrest]
      refine List.map_congr_left fun r hr => ?_
      have hge : ∀ (p : ℕ) (l : List ℕ), sortedLeB p l = true → ∀ x ∈ l, p ≤ x := by
        intro p l
        induction l generalizing p with
        | nil => intro _ _ hx; cases hx
        | cons y ys ih =>
          intro hs x hx
          simp only [sortedLeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hs.1
          · exact le_trans hs.1 (ih y hs.2 x hx')
      have hr' : i ≤ r.1 := hge i (rs.map Prod.fst) hrest r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Prod.mk.injEq, and_true]
      have hadd : i - pos + (r.1 - i) = r.1 - pos := by omega
      rw [hadd]

private def reqsB1 : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]

private def reqsB2 : List (ℕ × ℕ) :=
  (List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)

private def reqsB3 : List (ℕ × ℕ) :=
  (List.range 261).map fun k ↦ (NDB + baseDB 2 + 7 * 5 + k, FDep.s + 2 * k)

private theorem reqsB_chunks_ok :
    sortedLeB NDB (reqsB1.map Prod.fst) = true ∧
    sortedLeB NDB (reqsB2.map Prod.fst) = true ∧
    sortedLeB NDB (reqsB3.map Prod.fst) = true := by
  decide +kernel

def reqsBSrcs : List (Src × ℕ) :=
  let tail := srcsB.drop NDB
  lookupWalk NDB tail reqsB1 ++ lookupWalk NDB tail reqsB2 ++ lookupWalk NDB tail reqsB3

theorem reqsBSrcs_eq : reqsBSrcs = reqsB.map fun r => (srcsB.getD r.1 default, r.2) := by
  have step (rs : List (ℕ × ℕ)) (hs : sortedLeB NDB (rs.map Prod.fst) = true) :
      lookupWalk NDB (srcsB.drop NDB) rs = rs.map fun r => (srcsB.getD r.1 default, r.2) := by
    rw [lookupWalk_eq NDB (srcsB.drop NDB) rs hs]
    refine List.map_congr_left fun r hr => ?_
    have hge : ∀ (p : ℕ) (l : List ℕ), sortedLeB p l = true → ∀ x ∈ l, p ≤ x := by
      intro p l
      induction l generalizing p with
      | nil => intro _ _ hx; cases hx
      | cons y ys ih =>
        intro hs' x hx
        simp only [sortedLeB, Bool.and_eq_true, decide_eq_true_eq] at hs'
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hs'.1
        · exact le_trans hs'.1 (ih y hs'.2 x hx')
    have hr' : NDB ≤ r.1 := hge NDB (rs.map Prod.fst) hs r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Prod.mk.injEq, and_true]
    have hadd : NDB + (r.1 - NDB) = r.1 := by omega
    rw [hadd]
  change lookupWalk NDB (srcsB.drop NDB) reqsB1 ++ lookupWalk NDB (srcsB.drop NDB) reqsB2 ++
      lookupWalk NDB (srcsB.drop NDB) reqsB3 = (reqsB1 ++ reqsB2 ++ reqsB3).map _
  rw [step reqsB1 reqsB_chunks_ok.1,
      step reqsB2 reqsB_chunks_ok.2.1,
      step reqsB3 reqsB_chunks_ok.2.2,
      List.map_append, List.map_append]

def fillTabBFast : List (Bool × ℕ × ℕ) := reqsBSrcs.flatMap fun p => cpOf p.1 p.2

theorem fillTabB_eq_fast : fillTabB = fillTabBFast := by
  rw [fillTabBFast, reqsBSrcs_eq, List.flatMap_map, fillTabB]

private theorem reqsB_all_reqOKB_eq : reqsB.all reqOKB = reqsBSrcs.all (fun p => reqSrcOKB p.1) := by
  rw [reqsBSrcs_eq, List.all_map]
  rfl

set_option maxRecDepth 20000 in
theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 602 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  rw [fillTabB_eq_fast, reqsB_all_reqOKB_eq]
  decide +kernel

theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 602 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost at B1**: at most `12,646` steps (`21 * 602 + 4`). -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 12646 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size at B1**: at most `12,646` statements. -/
theorem sizeIR_fillIRB : sizeIR fillIRB ≤ 12646 := by
  have h := sizeIR_cpsIR fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-! ## Events and their sources -/

theorem ev_atB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : EvSrcB S π L (srcsB.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

theorem n0_eqB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Whir.whirPB cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := after_length _ (whirPB_follows_opsDB cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_okB
  rw [List.length_drop] at h1
  rw [opsDB_eq'] at h1
  rw [NDB_eq]
  omega

/-! ## The values the cells receive -/

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

theorem req_smpB (hI : I = (extractorInput c π L).toArray) (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    (hfill : ∀ e ∈ fillTabB, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChB, ∀ a, fmAns (fsQB π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsB) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsB.getD n default) dst, e ∈ fillTabB := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsB.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rdB (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pzB)
    (hf : List.Forall₂ (EvSrcB S π L) srcsB h) (hfill : ∀ e ∈ fillTabB, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsB) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsB.getD n default) dst, e ∈ fillTabB := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsB.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, if_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Values

/-! ## The 3-level front segment & rows -/

def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    XGB.RunMidS midB0 (h.drop NDB) rs0 o0 l1 → XGB.RunMidS Lvm6.midB1 l1 rs1 o1 l2 →
    XGB.RunFinS Lvm6.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0

theorem mem_chB {i k : ℕ} (hi : i < 3) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * k + 5, FDep.ch i k) ∈ reqsB ∧ (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2) ∈ reqsB := by
  unfold reqsB
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

theorem mem_hiB {i k : ℕ} (hi : i < 2) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k) ∈ reqsB := by
  unfold reqsB
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

theorem mem_sB {k : ℕ} (hk : k < 261) : (NDB + baseDB 2 + 7 * 5 + k, FDep.s + 2 * k) ∈ reqsB := by
  unfold reqsB
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)
include hS

theorem chF_ofB {i : ℕ} (hi : i < 3) {rs : List (Rnd E2)} (hl : rs.length = rndB i)
    (hr : ∀ k < rndB i, ∃ c c' : E, h[NDB + baseDB i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[NDB + baseDB i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChFB M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := mem_chB hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
theorem hiF_ofB {i : ℕ} (hi : i < 2) {hs : List E2}
    (hh : ∀ k < rndB i, ∃ x, h[NDB + baseDB i + 7 * rndB i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiFB M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (mem_hiB hi hk) x b1, b2]

include hR in
theorem mid_levelB {n ℓ n' ℓ' : ℕ} (Md : MidLvS E2 WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 2) (hℓ : ℓ = rndB i)
    (hnh : Md.L.nh = rndB i) (hT : (tailOps2 Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = tlDB i)
    {rs : List (Rnd E2)} {o : TailOut2 E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : XGB.RunMidS Md (h.drop (NDB + baseDB i)) rs o l') :
    l' = h.drop (NDB + baseDB (i + 1)) ∧ ChFB M i rs ∧ HiFB M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := mid_segS Md hRun
  subst hℓ
  refine ⟨?_, chF_ofB hS (by omega) e2 e3, hiF_ofB hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show baseDB (i + 1) = baseDB i + 7 * rndB i + tlDB i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

omit hS in
theorem fin_segB {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2}
    (hR : XGB.RunFinS Lvm6.finB (h.drop N) rs sc) :
    rs.length = 5 ∧
    (∀ k < 5, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 261, ∃ x, h[N + 7 * 5 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 35 := (after_length _ (follows_roundsPT Lvm6.finB.Tf 5) h1).trans (length_rounds 5)
  obtain ⟨hlen, hr⟩ := roundsPT_run 5 h1
  have hnf : Lvm6.finB.Fv.nf = 261 := rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 261 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 5 + k = N + (35 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      show 35 + k - 35 = k by omega, List.getElem?_append_left (by omega)]
    exact b1

include hR in
theorem fin_levelB {rs : List (Rnd E2)} {sc : List E2} (hRun : XGB.RunFinS Lvm6.finB (h.drop (NDB + baseDB 2)) rs sc) :
    ChFB M 2 rs ∧ SFB M sc := by
  obtain ⟨e1, e2, e3⟩ := fin_segB hRun
  refine ⟨chF_ofB hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (mem_sB hk) x b1, b2]

include hR in
theorem frontSeg_ofB : FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : XGB.RunMidS midB0 (h.drop (NDB + baseDB 0)) rs0 o0 l1 := by simpa only [baseDB, Nat.add_zero] using r0
  have n0 : midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.midB1.L.nh = rndB 1 := rfl
  have t0 : (tailOps2 midB0.L.nh midB0.ht midB0.wd midB0.L.ko midB0.L.kq midB0.i).length = tlDB 0 := rfl
  have t1 : (tailOps2 Lvm6.midB1.L.nh Lvm6.midB1.ht Lvm6.midB1.wd Lvm6.midB1.L.ko Lvm6.midB1.L.kq Lvm6.midB1.i).length = tlDB 1 := rfl
  obtain ⟨q1, c0, h0⟩ := mid_levelB hS hR midB0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := mid_levelB hS hR Lvm6.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := fin_levelB hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩

end Levels

/-! ## The fill on the front -/

def fillStB (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRB (frontStB (extractorInput c π L))

theorem notin_dstsB {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTabB.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_okB.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem fill_frontB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (Lvm6.Cert.schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzB)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hSt : ¬ StateHit L) :
    Inv (fillStB c π L).M ∧ (fillStB c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStB c π L).M y = rd (frontStB (extractorInput c π L)).M y) ∧
    RowsDB (fillStB c π L).M h ∧ FrontSegB (fillStB c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (Whir.whirPB cl).after (h.drop N₀) = some (.ret b) → N₀ = NDB := by
  obtain ⟨-, -, hfor⟩ := front_histB Φ vk P₂ ok₂ hF hQ hE
  obtain ⟨m1, m2, -, m4⟩ := front_semB (c := c) hs hq ht hSt
  obtain ⟨-, -, r1, r2, -⟩ := front_heapB Φ vk P₂ ok₂ hF hQ hE hs hq ht hSt
  have hsz : 67108864 ≤ (frontStB (extractorInput c π L)).M.size := by
    rw [frontStB, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [mem6B]; omega
  have hfi : fillIRB = cpsIR fillTabB := rfl
  have hfs : fillStB c π L = semXIR (extractorInput c π L).toArray (cpsIR fillTabB)
      (frontStB (extractorInput c π L)) := by rw [fillStB, hfi]
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabB _ m1 hsz
    fill_okB.1 fill_okB.2.1
  rw [hfs]
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (cpsIR fillTabB) (frontStB (extractorInput c π L))).M y =
        rd (frontStB (extractorInput c π L)).M y := fun y hy hy' => f2 y hy (notin_dstsB hy')
  refine ⟨f3, f4.trans m2, hfr, ⟨r1, fun i hi => ?_⟩, ?_, fun cl N₀ b hN => n0_eqB hfor hN⟩
  · obtain ⟨a1, a2, a3, a4⟩ := r2 i hi
    refine ⟨a1, a2, a3, fun p hp t htt => ?_⟩
    rw [← a4 p hp t htt]
    unfold rdK
    have hw : 134217728 ≤ wBB i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
  · exact frontSeg_ofB (fun n dst hr cc he => req_smpB rfl hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdB rfl rfl hs hfor f1 hr he)

theorem frontInB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (Lvm6.Cert.schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzB)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Lvm.FS.Bad L) :
    Inv (fillStB c π L).M ∧ (fillStB c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStB c π L).M y = rd (frontStB (extractorInput c π L)).M y) ∧
    RowsDB (fillStB c π L).M h ∧ FrontSegB (fillStB c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (Whir.whirPB cl).after (h.drop N₀) = some (.ret b) → N₀ = NDB :=
  fill_frontB Φ vk P₂ ok₂ hF hQ hE hs hq ht (notStateHit_of_notBad6 hB)

end Lvm6.XB
