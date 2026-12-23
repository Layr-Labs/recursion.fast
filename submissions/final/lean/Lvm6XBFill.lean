-- Shape B (`M = 22`, `25x24x24-TIGHT-b228`): the fill block (`fillIRB`, 596 copies = 12,520 steps) and
-- shared event/source/cell helpers (`ChFB`, `HiFB`, `SFB`, `NDB`, `reqsB`, `fillTabB`, `fill_okB`,
-- `ev_atB`, `req_smpB`, `req_rdB`, `RowsDB`, `notin_dstsB`).
import Lvm6XBSem
import Lvm6XIndOk18
import Lvm6XBInd
import Lvm6XBRunS

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block (`25x24x24-TIGHT-b228`) -/

/-- The operations of a two-OOD-point mid-level tail (definitionally identical to `Subfield32.Deployed.tailOps2`). -/
def tailOps2B (nh ht wd ko kq i : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])) ++ ([.rd] ++ ([] ++ []))))))))

/-- **The two mid-level tails** (next heights 22, 22; widths 32, 32; `ko = [15, 11]`, `kq = [6, 4]`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 22 32 15 5 0
  | _ => tailOps2B 4 22 32 11 4 1

/-- **The 3-level opening's operations** (fold `[6, 4, 4]`, 260 final scalars + `.smp` bind + 4 draws + `opn 2` + `sumOps 8`). -/
def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailsB 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (3 + 1) .smp) ++ [.opn 2])))))))

/-- Level `i`'s challenge pairs. -/
def ChFB (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndB i, rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts. -/
def HiFB (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndB i, rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

/-- Final scalars (`260 = 2^8 + 4`) (`SclOK M FDep.s 260 sc`). -/
def SFB (M : Mem) (sc : List E2) : Prop := ∀ k < 260, Lvm6.X.rdE2 M (FDep.s + 2 * k) = sc.getD k 0

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`641`). -/
def NDB : ℕ := 641

/-- **Retired leader fact**: the opening starts after `NDB` events. True at the leader's schedule; false at FORMAT-HPQ2's schedule (CN-FMT), so it is kept only as a named `Prop` for the retired leader chain. -/
def NDBEq : Prop := NDB = (opsOf (levsB P17B) (sched6B P17B)).length - opsB.length

/-- **The requests**: 3 levels' `(6+4+4)*2 = 28` challenges + 2 mid levels' `(6+4) = 10` high parts + `260` final scalars. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 260).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** (`596` word copies). -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block**. -/
def fillIRB : XIR := cpsIR fillTabB

def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 596 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  -- The lookups into `srcsB` by one walk each (`Multiproof.Walk.flatMap_getD_walk`, `all_getD_walk`).
  have ht : fillTabB = reqsB.flatMap (fun r => cpOf (srcsB.getD r.1 default) r.2) := rfl
  have hr : reqsB.all reqOKB = reqsB.all (fun r => srcOKAt pzB nChB (srcsB.getD r.1 default)) := rfl
  rw [ht, hr, Multiproof.Walk.flatMap_getD_walk srcsB default (fun r : ℕ × ℕ => r.1) (fun s r => cpOf s r.2) reqsB,
    Multiproof.Walk.all_getD_walk srcsB default (fun r : ℕ × ℕ => r.1) (fun s _ => srcOKAt pzB nChB s) reqsB]
  decide +kernel

theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 596 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost**: at most `12,520` steps (`21 * 596 + 4`). -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 12520 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size**: at most `12,520` statements. -/
theorem sizeIR_fillIRB : sizeIR fillIRB ≤ 12520 := by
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

/-! ## Rows and destination frame -/

def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0

theorem notin_dstsB {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTabB.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_okB.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

end Lvm6.XB
