import Lvm6XBClose
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
import Lvm6XBFill
import Subfield32GlueXBInd
import Lvm6XBRunS

section
-- Subfield32GlueXBFill
section
-- Subfield32GlueXBRunS
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open LeanVM.Parameters (E E2 e2OfE)

theorem roundsPT_run {T : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsPT chalE2T T j).after l = some (.ret rs) →
    rs.length = j ∧ ∀ k < j, ∃ c c' : E, l[7 * k + 5]? = some (Ev.sample c) ∧ l[7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    have h3 : rs = [] := VerifierProgram.ret.inj h2
    exact ⟨by simp [h3], fun k hk => absurd hk (by omega)⟩
  | j + 1, l, rs, h => by
    obtain ⟨r, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret hA
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : rs = r :: rs' := VerifierProgram.ret.inj h5
    subst h6
    have hl1 : l₁.length = 7 := after_length _ (Lvm6.Subfield32.Deployed.follows_roundPT T) h1
    obtain ⟨hl, hv⟩ := Lvm6.Subfield32.X.roundsPT_run j h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := roundPT_run h1
      exact ⟨c, c', by rw [List.getElem?_append_left (by omega)]; exact a1,
        by rw [List.getElem?_append_left (by omega)]; exact a2, a3, a4⟩
    | succ k =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := hv k (by omega)
      refine ⟨c, c', ?_, ?_, by simpa using a3, by simpa using a4⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.append_nil]
        exact a1
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.append_nil]
        exact a2

theorem mid_segS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut2 E2 M.L.ko M.L.t n} {l' : List Ev} (hR : Lvm6.Subfield32.XGB.RunMidS M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (Lvm6.Subfield32.Deployed.follows_tailP2 M.L M.ht M.wd M.i M.TO M.TQ (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run ℓ h1
  have hT := tailP2_hi M.L M.ht M.wd M.i M.TO M.TQ (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlen, fun k hk => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop]
    congr 1
    rw [a1, a3]
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hT k hk
    refine ⟨x, ?_, b2⟩
    have hnh : M.L.nh ≤ (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length := by simp [Lvm6.Subfield32.Deployed.tailOps2]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

end Lvm6.Subfield32.X

end

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

open LeanVM.Parameters (E E2 e2OfE)

open Lvm6.X

def tailsB : ℕ → List Op
  | 0 => Lvm6.Subfield32.Deployed.tailOps2 6 22 32 15 5 0
  | _ => Lvm6.Subfield32.Deployed.tailOps2 4 21 32 11 4 1

def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ [.opn 2])))))))

theorem opsDB_eq' : Lvm6.Subfield32.Deployed.opsDB = Lvm6.Subfield32.XB.opsB := rfl

def tlDB (i : ℕ) : ℕ := (Lvm6.Subfield32.XB.tailsB i).length

def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + Lvm6.Subfield32.XB.tlDB i

theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - Lvm6.Subfield32.XB.opsB.length := by decide +kernel

def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5, FDep.ch i k), (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 260).map fun k ↦ (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

def fillTabB : List (Bool × ℕ × ℕ) := Lvm6.Subfield32.XB.reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- F-p2: the requests are `Lvm6.XB.reqsB` (the tails are definitionally `Lvm6.XB.tailsB`). -/
theorem reqsB_eq_XB : Lvm6.Subfield32.XB.reqsB = Lvm6.XB.reqsB := rfl

/-- F-p2: the operations are `Lvm6.XB.opsB`. -/
theorem opsB_eq_XB : Lvm6.Subfield32.XB.opsB = Lvm6.XB.opsB := rfl

theorem fillTab_factsB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2) = true ∧ Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ Lvm6.Subfield32.XB.fillTabB.length = 596 ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  -- F-p2: the same table as `Lvm6.XB.fillTabB`, so `Lvm6.XB.fillTab_factsB`.
  have ht : Lvm6.Subfield32.XB.fillTabB = Lvm6.XB.fillTabB := by
    unfold Lvm6.Subfield32.XB.fillTabB Lvm6.XB.fillTabB
    rw [Lvm6.Subfield32.XB.reqsB_eq_XB]
  rw [ht, Lvm6.Subfield32.XB.reqsB_eq_XB, Lvm6.Subfield32.XB.opsB_eq_XB]
  exact Lvm6.XB.fillTab_factsB

theorem fill_okB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧ (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2).Nodup ∧
    Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ Lvm6.Subfield32.XB.fillTabB.length = 596 := by
  obtain ⟨a, b, c, d, e, f⟩ := Lvm6.Subfield32.XB.fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem n0_eqB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Lvm6.Subfield32.Deployed.whirPB cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := after_length _ (Lvm6.Subfield32.Deployed.whirPB_follows_opsDB cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := Lvm6.Subfield32.XB.fill_okB
  rw [List.length_drop] at h1
  rw [Lvm6.Subfield32.XB.opsDB_eq'] at h1
  rw [Lvm6.Subfield32.XB.NDB_eq]
  omega

def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
    Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

theorem mem_chB {i k : ℕ} (hi : i < 3) (hk : k < rndB i) :
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5, FDep.ch i k) ∈ Lvm6.Subfield32.XB.reqsB ∧ (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6, FDep.ch i k + 2) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

theorem mem_hiB {i k : ℕ} (hi : i < 2) (hk : k < rndB i) :
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

theorem mem_sB {k : ℕ} (hk : k < 260) : (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 4 + k, FDep.s + 2 * k) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)

include hS

theorem chF_ofB {i : ℕ} (hi : i < 3) {rs : List (Rnd E2)} (hl : rs.length = rndB i)
    (hr : ∀ k < rndB i, ∃ c c' : E, h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChFB M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := Lvm6.Subfield32.XB.mem_chB hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
theorem hiF_ofB {i : ℕ} (hi : i < 2) {hs : List E2}
    (hh : ∀ k < rndB i, ∃ x, h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiFB M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (Lvm6.Subfield32.XB.mem_hiB hi hk) x b1, b2]

include hR in
theorem mid_levelB {n ℓ n' ℓ' : ℕ} (Md : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 2) (hℓ : ℓ = rndB i)
    (hnh : Md.L.nh = rndB i) (hT : (Lvm6.Subfield32.Deployed.tailOps2 Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = Lvm6.Subfield32.XB.tlDB i)
    {rs : List (Rnd E2)} {o : TailOut2 E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : Lvm6.Subfield32.XGB.RunMidS Md (h.drop (NDB + Lvm6.Subfield32.XB.baseDB i)) rs o l') :
    l' = h.drop (NDB + Lvm6.Subfield32.XB.baseDB (i + 1)) ∧ ChFB M i rs ∧ HiFB M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := Lvm6.Subfield32.X.mid_segS Md hRun
  subst hℓ
  refine ⟨?_, Lvm6.Subfield32.XB.chF_ofB hS (by omega) e2 e3, Lvm6.Subfield32.XB.hiF_ofB hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show Lvm6.Subfield32.XB.baseDB (i + 1) = Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + Lvm6.Subfield32.XB.tlDB i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

omit hS in
theorem fin_segB {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2}
    (hR : Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB (h.drop N) rs sc) :
    rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 260, ∃ x, h[N + 7 * 4 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 28 := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT Lvm6.Subfield32.Deployed.finB.Tf 4) h1).trans (length_rounds 4)
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run 4 h1
  have hnf : Lvm6.Subfield32.Deployed.finB.Fv.nf = 260 := rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 260 h3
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
theorem fin_levelB {rs : List (Rnd E2)} {sc : List E2} (hRun : Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB (h.drop (NDB + Lvm6.Subfield32.XB.baseDB 2)) rs sc) :
    ChFB M 2 rs ∧ SFB M sc := by
  obtain ⟨e1, e2, e3⟩ := Lvm6.Subfield32.XB.fin_segB hRun
  refine ⟨Lvm6.Subfield32.XB.chF_ofB hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (Lvm6.Subfield32.XB.mem_sB hk) x b1, b2]

include hR in
theorem frontSeg_ofB : Lvm6.Subfield32.XB.FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop (NDB + Lvm6.Subfield32.XB.baseDB 0)) rs0 o0 l1 := by simpa only [Lvm6.Subfield32.XB.baseDB, Nat.add_zero] using r0
  have n0 : Lvm6.Subfield32.XB.midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.Subfield32.Deployed.midB1.L.nh = rndB 1 := rfl
  have t0 : (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.XB.midB0.L.nh Lvm6.Subfield32.XB.midB0.ht Lvm6.Subfield32.XB.midB0.wd Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.kq Lvm6.Subfield32.XB.midB0.i).length = Lvm6.Subfield32.XB.tlDB 0 := rfl
  have t1 : (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.Deployed.midB1.L.nh Lvm6.Subfield32.Deployed.midB1.ht Lvm6.Subfield32.Deployed.midB1.wd Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.kq Lvm6.Subfield32.Deployed.midB1.i).length = Lvm6.Subfield32.XB.tlDB 1 := rfl
  obtain ⟨q1, c0, h0⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.XB.midB0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.Deployed.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := Lvm6.Subfield32.XB.fin_levelB hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩

end Levels

end Lvm6.Subfield32.XB

end

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open Lvm6.X

theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 23) (hz : ∀ p, ∀ t < 21, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 23, ∀ t < 43, rdK M (XGB.wB6 0 + 43 * p + t) = ((cs.getD 0 default).2.2 p).getD (21 + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < 43, rdK M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop 21
  have hrow' : ∀ p, ∀ t < 43, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (21 + t) 0 := fun p t _ ↦ by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate 21 (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases h21 : k < 21
    · rw [hz q k h21, List.getD_append _ _ _ _ (by simp [h21]), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos h21]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD,
        show row q = ((cs.getD 0 default).2.2 q).drop 21 from rfl, List.getElem?_drop,
        show 21 + (k - 21) = k by omega, ← List.getD_eq_getElem?_getD]
  refine ⟨row, (23, (cs.getD 0 default).2.1, fun p ↦ List.replicate 21 0 ++ row p), rfl, fun _ _ ↦ rfl, ?_,
    fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_cons_zero, e, Lvm6.Subfield32.Deployed.laneVal, ↓reduceIte, hc1]
  rw [key _ _ (by omega)]

theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h ℓ : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 2 * 2 ^ ℓ)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (XGB.wB6 i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (XGB.wB6 i) h (0 + ℓ) (Lvm6.Subfield32.Deployed.wordE false i (0 + ℓ) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 2 ^ ℓ := by simpa using bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  simp only [Lvm6.Subfield32.Deployed.wordE, e, Lvm6.Subfield32.Deployed.laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp, show Lvm6.Subfield32.Whir.bitsToNat u = LeanVM.Protocol.Whir.bitsToNat u from rfl]
  rw [show XGB.wB6 i + 2 * (↑p * 2 ^ (0 + ℓ) + bitsToNat u) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u by
      simp only [Nat.zero_add]; ring,
    ← a0, ← a1,
    show XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + (2 * bitsToNat u + 1) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : Lvm6.Subfield32.XB.FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
      Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨Lvm6.Subfield32.XB.rows0_bridgeB (by omega) a1 a3 a4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 22) (ℓ := 4) (by omega) b1 rfl rfl b4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 21) (ℓ := 4) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩

def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 16 - 1 + 6) U ∧
    745553 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 (LeanVM.Protocol.Compile.commits h))).card ∧
    Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2

theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 16 - 1 + 6) U)
    (hA : 745553 - 6 ≤
      (agree (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2) : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.ballDB h ∧ cl.Holds 22 (Lvm6.Subfield32.Deployed.decDB U) := by
  refine ⟨?_, Lvm6.Subfield32.Deployed.hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [Lvm6.Subfield32.Deployed.ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)} (hp : Lvm6.Subfield32.Deployed.IDB.pinned h)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h) (hU : Lvm6.Subfield32.XB.BackB cl h U) :
    pick6 Lvm6.Subfield32.Deployed.IDB h = Lvm6.Subfield32.Deployed.decDB U := by
  obtain ⟨hb, hcl⟩ := Lvm6.Subfield32.XB.back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.IDB.cands h := ht _ hb hcl
  exact Lvm6.Subfield32.Deployed.IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

end Lvm6.Subfield32.XB
