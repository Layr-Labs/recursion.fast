-- Shape B (`M = 22`, `081-43L-23`): the fill block (`fillIRB`, 596 copies = 12,520 steps) and
-- shared event/source/cell helpers (`ChFB`, `HiFB`, `SFB`, `NDB`, `reqsB`, `fillTabB`, `fill_okB`,
-- `ev_atB`, `req_smpB`, `req_rdB`, `RowsDB`, `notin_dstsB`).
import PackedBundle0286
import Lvm6XFillG
import PackedBundle0273
import PackedBundle0200

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block (`25x24x24-TIGHT-b228`) -/

/-- The operations of a two-OOD-point mid-level tail (definitionally identical to `Subfield32.Deployed.tailOps2`). -/
def tailOps2B (nh ht wd ko kq i nBind : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ [])) ++
      (List.replicate nBind .rd ++ ([] ++ ([.smp] ++ ((.rd :: List.replicate (0 + 1) .smp) ++ []))))))))))

/-- **The two mid-level tails** (`T0-3L-S6D4-Mid` next heights 24, 24; widths 32, 32; `ko = [14, 10]`, `kq = [4, 3]`, `nBind = [352, 272]`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 24 32 14 4 0 352
  | _ => tailOps2B 4 24 32 10 3 1 272

/-- **The 3-level opening's operations** (fold `[6, 4, 4]`, 132 final scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`). -/
def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailsB 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 7 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ [.opn 2])))))))

/-- Level `i`'s challenge pairs. -/
def ChFB (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndB i, rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts. -/
def HiFB (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndB i, rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

/-- Final scalars (`132 = 2^7 + 4`) (`SclOK M FDep.s 132 sc`). -/
def SFB (M : Mem) (sc : List E2) : Prop := ∀ k < 132, Lvm6.X.rdE2 M (FDep.s + 2 * k) = sc.getD k 0

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`699`). -/
def NDB : ℕ := 699

theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - opsB.length := by decide +kernel

/-- **The requests**: 3 levels' `(6+4+4)*2 = 28` challenges + 2 mid levels' `(6+4) = 10` high parts + `132` final scalars. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 132).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** (`340` word copies). -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block**. -/
def fillIRB : XIR := cpsIR fillTabB

def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 340 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  have hge : reqsB.all (fun r => decide (NDB ≤ r.1)) = true := by decide +kernel
  have hlt : (reqsB.map fun r => (r.1 - NDB, r.2)).all
      (fun r => decide (r.1 < (srcsB.drop NDB).length)) = true := by decide +kernel
  have ht : fillTabB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap fun r => cpOf (getTree t r.1 default) r.2 := by
    unfold fillTabB
    rw [flatMap_getD_drop srcsB default NDB cpOf reqsB hge]
    have hmap : reqsB.flatMap (fun r => cpOf ((srcsB.drop NDB).getD (r.1 - NDB) default) r.2) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap (fun r => cpOf ((srcsB.drop NDB).getD r.1 default) r.2) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_getD_tree (srcsB.drop NDB) default cpOf _ hlt]
  have hr : reqsB.all reqOKB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).all fun r => srcOKAt pzB nChB (getTree t r.1 default) := by
    change reqsB.all (fun r => srcOKAt pzB nChB (srcsB.getD r.1 default)) = _
    rw [all_getD_drop srcsB default NDB (srcOKAt pzB nChB) reqsB hge]
    have hmap : reqsB.all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD (r.1 - NDB) default)) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD r.1 default)) := by
      simp only [List.all_map, Function.comp_def]
    rw [hmap, all_getD_tree (srcsB.drop NDB) default (srcOKAt pzB nChB) _ hlt]
  rw [ht, hr]
  decide +kernel

theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 340 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost**: at most `7,144` steps (`21 * 340 + 4`). -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 7144 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size**: at most `7,144` statements. -/
theorem sizeIR_fillIRB : sizeIR fillIRB ≤ 7144 := by
  have h := sizeIR_cpsIR fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-! ## Events and their sources -/

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (n : ℕ) (b : β), l₂[n]? = some b →
      ∃ a, l₁[n]? = some a ∧ R a b
  | _, _, .nil, n, b, h => by simp at h
  | _, _, .cons hab hr, 0, b, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hr, n + 1, b, h => by simpa using forall₂_getElem? hr n b (by simpa using h)

private theorem kOfBytes_decLE (b : List UInt8) : Lvm.FS.kOfBytes b = decLE (b.take 8) := by
  have hlt : ofLE (b.take 8) < 2 ^ 64 := (RecursionFast.ofLE_lt _).trans_le (by
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp))
  unfold Lvm.FS.kOfBytes decLE
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord hlt, ofLE_take, ← Fin.sum_univ_eq_sum_range (fun i => (b.getD i 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  rfl

private theorem wK_packBytes6 (l : List UInt8) {j : ℕ} (hj : j < (packBytes l).length) :
    wK ((packBytes l).getD j 0) = Lvm.FS.kOfBytes (l.drop (8 * j)) := by
  rw [List.getD_eq_getElem _ _ hj, kOfBytes_decLE]
  simp only [packBytes, List.getElem_map, List.getElem_range]
  rfl

private theorem eOfBytes_limb (b : List UInt8) (j : Fin 3) :
    (Lvm.FS.eOfBytes b).limb j = Lvm.FS.kOfBytes (b.drop (8 * j)) := by
  simp only [Lvm.FS.eOfBytes, LeanVM.Parameters.E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

private theorem eOfBytes_limb0 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 0 = Lvm.FS.kOfBytes b := by
  simpa using eOfBytes_limb b 0

private theorem eOfBytes_limb1 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 1 = Lvm.FS.kOfBytes (b.drop 8) := by
  simpa using eOfBytes_limb b 1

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
