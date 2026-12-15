import Lvm6XBFill
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
import Subfield32GlueXBInd
import Subfield32GlueXBRunS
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
  | 0 => Lvm6.Subfield32.Deployed.tailOps2 6 22 32 16 6 0
  | _ => Lvm6.Subfield32.Deployed.tailOps2 4 21 64 12 4 1

def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 1 ++
  ((List.replicate 5 roundOps).flatten ++ (List.replicate (2 ^ 8 + 5) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 2] ++ sumOps 8))))))))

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
  ((List.range 261).map fun k ↦ (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 5 + k, FDep.s + 2 * k))

def fillTabB : List (Bool × ℕ × ℕ) := Lvm6.Subfield32.XB.reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

private theorem tailsB_eq : Lvm6.Subfield32.XB.tailsB = Lvm6.XB.tailsB := by
  funext i; cases i <;> rfl

private theorem opsB_eq : Lvm6.Subfield32.XB.opsB = Lvm6.XB.opsB := by
  simp only [Lvm6.Subfield32.XB.opsB, Lvm6.XB.opsB, tailsB_eq]

private theorem baseDB_eq : ∀ i, Lvm6.Subfield32.XB.baseDB i = Lvm6.XB.baseDB i
  | 0 => rfl
  | i + 1 => by simp only [Lvm6.Subfield32.XB.baseDB, Lvm6.XB.baseDB, Lvm6.Subfield32.XB.tlDB, Lvm6.XB.tlDB, tailsB_eq, baseDB_eq i]

private theorem reqsB_eq : Lvm6.Subfield32.XB.reqsB = Lvm6.XB.reqsB := by
  simp only [Lvm6.Subfield32.XB.reqsB, Lvm6.XB.reqsB, baseDB_eq]

private theorem fillTabB_eq : Lvm6.Subfield32.XB.fillTabB = Lvm6.XB.fillTabB := by
  simp only [Lvm6.Subfield32.XB.fillTabB, Lvm6.XB.fillTabB, reqsB_eq]

theorem fillTab_factsB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2) = true ∧ Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ Lvm6.Subfield32.XB.fillTabB.length = 602 ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  rw [fillTabB_eq, reqsB_eq, opsB_eq]
  exact Lvm6.XB.fillTab_factsB

theorem fill_okB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧ (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2).Nodup ∧
    Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ Lvm6.Subfield32.XB.fillTabB.length = 602 := by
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

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

end Values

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

theorem mem_sB {k : ℕ} (hk : k < 261) : (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 5 + k, FDep.s + 2 * k) ∈ Lvm6.Subfield32.XB.reqsB := by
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
    rs.length = 5 ∧
    (∀ k < 5, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 261, ∃ x, h[N + 7 * 5 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 35 := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT Lvm6.Subfield32.Deployed.finB.Tf 5) h1).trans (length_rounds 5)
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run 5 h1
  have hnf : Lvm6.Subfield32.Deployed.finB.Fv.nf = 261 := rfl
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
