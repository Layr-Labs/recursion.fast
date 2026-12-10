-- New for H6 (L2, shape B): the fill block at shape B and the front's cells on the `schemeBU` history (twin of
-- `Lvm6FXGFill`): `fillIRB` copies the opening's round challenges (five at level 0), high parts and final scalars into
-- `FDep`'s cells; `fill_frontB`, `frontInB`.
import Lvm6XBSem
import Lvm6WOBGW
import Lvm6FXGFill
import Lvm6XBInd

/-!
# The fill block and the front's cells at shape B

* `tailsB`, `opsB` (`= opsDB`), `NDB = 2,962`, `tlB`, `baseB`, `reqsB`, `fillTabB`, **`fillIRB`**, `reqOKB`,
  **`fill_okB`** (decided, 230 copies), `cost_fillIRB`, `sizeIR_fillIRB`.
* `ev_atB`, `n0_eqB`, `req_smpB`, `req_rdB`, `ChFB`, `HiFB`, **`FrontSegB`**, **`RowsDB`**, `frontSeg_ofB`,
  **`fillStB`**, **`fill_frontB`**, **`frontInB`**.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block -/

/-- **The tails at shape B**. -/
def tailsB : ℕ → List Op
  | 0 => tailOps 5 22 32 17 8 0
  | 1 => tailOps 4 21 32 13 5 1
  | _ => tailOps 4 20 32 9 3 2

/-- **The opening's operations at shape B.** -/
def opsB : List Op := XG.openOpsOf4 rndB tailsB 68 2 6

/-- **The opening's operations `opsDB` are `opsB`.** -/
theorem opsDB_eq' : opsDB = opsB := rfl

/-- Level `i`'s challenge pairs at shape B. -/
def ChFB (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndB i, rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts at shape B. -/
def HiFB (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndB i, rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at `shape B`. -/
def NDB : ℕ := 1627

/-- `NDB` is the history's events before the opening. -/
theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - opsB.length := by decide +kernel

/-- **The requests** at `shape B`: `(event index, cell)`. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 4).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 68).map fun k ↦ (NDB + baseDB 3 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** at `shape B`. -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block** at `shape B`. -/
def fillIRB : XIR := cpsIR fillTabB

/-- A request's source at `shape B`: a draw inside the chain, or a 16-byte read of π, word-aligned. -/
def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

/-- The decided facts of the copies. -/
theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 230 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  decide +kernel

/-- **The fill block's static facts at `shape B`.** -/
theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 230 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

/-- `wf_fillIRB` (twin at `shape B`). -/
theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
/-- `noLoopT_fillIRB` (twin at `shape B`). -/
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
/-- `outs_fillIRB` (twin at `shape B`). -/
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
/-- `hasOut_fillIRB` (twin at `shape B`). -/
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost at `shape B`**: at most `4,834` steps. -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 4834 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size at `shape B`**: at most `4,834` statements. -/
theorem sizeIR_fillIRB : sizeIR fillIRB ≤ 4834 := by
  have h := sizeIR_cpsIR fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-! ## Events and their sources -/

/-- An event of the `shape B` replay satisfies its source. -/
theorem ev_atB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : EvSrcB S π L (srcsB.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

/-- **The opening starts at `NDB`.** -/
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

/-- A request's cell after the fill, from a draw: the challenge's `E2` lanes. -/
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

/-- A request's cell after the fill, from a read: the scalar's `E2` lanes. -/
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

/-! ## The opening's runs -/

/-! ## The cells, as EXG's levels read them -/

/-- **The front's cells on every decomposition of the opening's log** `h.drop NDB` into the levels' runs. -/
def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
    RunMidE midB0 (h.drop NDB) rs0 o0 l1 → RunMidE Lvm6.midB1 l1 rs1 o1 l2 → RunMidE Lvm6.midB2 l2 rs2 o2 l3 →
    RunFinE Lvm6.finB l3 rs3 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧ ChFB M 3 rs3 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ HiFB M 2 o2.hi ∧ XG.SFH M sc

/-- **The committed rows** at `wBB i` (`front6_heap`'s). -/
def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 4 ∧
    ∀ i < 4, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0

/-- `mem_chB` (twin at `shape B`). -/
theorem mem_chB {i k : ℕ} (hi : i < 4) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * k + 5, FDep.ch i k) ∈ reqsB ∧ (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2) ∈ reqsB := by
  unfold reqsB
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

/-- `mem_hiB` (twin at `shape B`). -/
theorem mem_hiB {i k : ℕ} (hi : i < 3) (hk : k < rndB i) :
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k) ∈ reqsB := by
  unfold reqsB
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

/-- `mem_sB` (twin at `shape B`). -/
theorem mem_sB {k : ℕ} (hk : k < 68) : (NDB + baseDB 3 + 7 * 4 + k, FDep.s + 2 * k) ∈ reqsB := by
  unfold reqsB
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)
include hS

/-- `chF_ofB` (twin at `shape B`). -/
theorem chF_ofB {i : ℕ} (hi : i < 4) {rs : List (Rnd E2)} (hl : rs.length = rndB i)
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
/-- `hiF_ofB` (twin at `shape B`). -/
theorem hiF_ofB {i : ℕ} (hi : i < 3) {hs : List E2}
    (hh : ∀ k < rndB i, ∃ x, h[NDB + baseDB i + 7 * rndB i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiFB M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (mem_hiB hi hk) x b1, b2]

include hR in
/-- **A mid level**: from its run at `NDB + baseDB i`, its cells, and the next level's start. -/
theorem mid_levelB {n ℓ n' ℓ' : ℕ} (Md : MidLv E2 WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 3) (hℓ : ℓ = rndB i)
    (hnh : Md.L.nh = rndB i) (hT : (tailOps Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = tlDB i)
    {rs : List (Rnd E2)} {o : TailOut E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : RunMidE Md (h.drop (NDB + baseDB i)) rs o l') :
    l' = h.drop (NDB + baseDB (i + 1)) ∧ ChFB M i rs ∧ HiFB M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := mid_seg Md hRun
  subst hℓ
  refine ⟨?_, chF_ofB hS (by omega) e2 e3, hiF_ofB hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show baseDB (i + 1) = baseDB i + 7 * rndB i + tlDB i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

omit hS in
theorem fin_segB {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2}
    (hR : RunFinE Lvm6.finB (h.drop N) rs sc) :
    rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 68, ∃ x, h[N + 7 * 4 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 28 := (after_length _ (follows_roundsP Lvm6.finB.g 4) h1).trans length_rounds4
  obtain ⟨hlen, hr⟩ := roundsP_run 4 h1
  have hnf : Lvm6.finB.Fv.nf = 68 := by rw [Lvm6.finB_eq]; rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 68 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 4 + k = N + (28 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      show 28 + k - 28 = k by omega, List.getElem?_append_left (by omega)]
    exact b1

include hR in
/-- `fin_levelB` (twin at `shape B`). -/
theorem fin_levelB {rs : List (Rnd E2)} {sc : List E2} (hRun : RunFinE Lvm6.finB (h.drop (NDB + baseDB 3)) rs sc) :
    ChFB M 3 rs ∧ XG.SFH M sc := by
  obtain ⟨e1, e2, e3⟩ := fin_segB hRun
  refine ⟨chF_ofB hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (mem_sB hk) x b1, b2]

include hR in
/-- **`FrontSegB`** from the requests' cells. -/
theorem frontSeg_ofB : FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  have r0' : RunMidE midB0 (h.drop (NDB + baseDB 0)) rs0 o0 l1 := by simpa only [baseDB, Nat.add_zero] using r0
  have n0 : midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.midB1.L.nh = rndB 1 := rfl
  have n2 : Lvm6.midB2.L.nh = rndB 2 := rfl
  have t0 : (tailOps midB0.L.nh midB0.ht midB0.wd midB0.L.ko midB0.L.kq midB0.i).length = tlDB 0 := rfl
  have t1 : (tailOps Lvm6.midB1.L.nh Lvm6.midB1.ht Lvm6.midB1.wd Lvm6.midB1.L.ko Lvm6.midB1.L.kq Lvm6.midB1.i).length = tlDB 1 := rfl
  have t2 : (tailOps Lvm6.midB2.L.nh Lvm6.midB2.ht Lvm6.midB2.wd Lvm6.midB2.L.ko Lvm6.midB2.L.kq Lvm6.midB2.i).length = tlDB 2 := rfl
  obtain ⟨q1, c0, h0⟩ := mid_levelB hS hR midB0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := mid_levelB hS hR Lvm6.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨q3, c2, h2⟩ := mid_levelB hS hR Lvm6.midB2 (i := 2) (by norm_num) rfl n2 t2 r2
  rw [show (2 + 1 : ℕ) = 3 from rfl] at q3
  rw [q3] at r3
  obtain ⟨c3, s3⟩ := fin_levelB hS hR r3
  exact ⟨c0, c1, c2, c3, h0, h1, h2, s3⟩

end Levels

/-! ## The fill on the front -/

/-- The state after the parse, the front and the fill. -/
def fillStB (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRB (frontStB (extractorInput c π L))

/-- `notin_dstsB` (twin at `shape B`). -/
theorem notin_dstsB {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTabB.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_okB.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- **`fill_frontB`**: after `parseIR ; frontIR6 ; fillIRB` on the tape of an accepted `S` proof of `pz6` bytes, a log
with no state hit and the tape's size facts: `Inv`, no output, the heap outside `[2^25, 2^26)` as the front left it,
the committed rows, the front's cells on every decomposition of the opening's log, and the opening starts at `NDB`. -/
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
    simp only [mem6]; omega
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
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
  · exact frontSeg_ofB (fun n dst hr cc he => req_smpB rfl hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdB rfl rfl hs hfor f1 hr he)

/-- **`frontInB`**: `fill_frontB` under `¬ Bad L` (no state hit). -/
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
