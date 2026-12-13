import Lvm6XBFill
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXBInd
import Subfield32GlueXFrontIn
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

open LeanVM.Parameters (E E2 e2OfE)

open Lvm6.X

theorem opsDB_eq' : Lvm6.Subfield32.Deployed.opsDB = opsB := rfl

theorem n0_eqB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Lvm6.Subfield32.Deployed.whirPB cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := after_length _ (Lvm6.Subfield32.Deployed.whirPB_follows_opsDB cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_okB
  rw [List.length_drop] at h1
  rw [Lvm6.Subfield32.XB.opsDB_eq'] at h1
  rw [NDB_eq]
  omega

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

end Values

def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.X.RunMidE Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.X.RunMidE Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
    Lvm6.Subfield32.X.RunFinE Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)

include hS

include hR in

theorem mid_levelB {n ℓ n' ℓ' : ℕ} (Md : MidLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 2) (hℓ : ℓ = rndB i)
    (hnh : Md.L.nh = rndB i) (hT : (tailOps Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = tlDB i)
    {rs : List (Rnd E2)} {o : TailOut E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : Lvm6.Subfield32.X.RunMidE Md (h.drop (NDB + baseDB i)) rs o l') :
    l' = h.drop (NDB + baseDB (i + 1)) ∧ ChFB M i rs ∧ HiFB M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := Lvm6.Subfield32.X.mid_seg Md hRun
  subst hℓ
  refine ⟨?_, chF_ofB hS (by omega) e2 e3, hiF_ofB hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show baseDB (i + 1) = baseDB i + 7 * rndB i + tlDB i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

omit hS in

theorem fin_segB {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2}
    (hR : Lvm6.Subfield32.X.RunFinE Lvm6.Subfield32.Deployed.finB (h.drop N) rs sc) :
    rs.length = 5 ∧
    (∀ k < 5, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 261, ∃ x, h[N + 7 * 5 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 35 := (after_length _ (follows_roundsP Lvm6.Subfield32.Deployed.finB.g 5) h1).trans (length_rounds 5)
  obtain ⟨hlen, hr⟩ := roundsP_run 5 h1
  have hnf : Lvm6.Subfield32.Deployed.finB.Fv.nf = 261 := by rw [Lvm6.Subfield32.Deployed.finB_eq]; rfl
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

theorem fin_levelB {rs : List (Rnd E2)} {sc : List E2} (hRun : Lvm6.Subfield32.X.RunFinE Lvm6.Subfield32.Deployed.finB (h.drop (NDB + baseDB 2)) rs sc) :
    ChFB M 2 rs ∧ SFB M sc := by
  obtain ⟨e1, e2, e3⟩ := Lvm6.Subfield32.XB.fin_segB hRun
  refine ⟨chF_ofB hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (mem_sB hk) x b1, b2]

include hR in

theorem frontSeg_ofB : Lvm6.Subfield32.XB.FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : Lvm6.Subfield32.X.RunMidE Lvm6.Subfield32.XB.midB0 (h.drop (NDB + baseDB 0)) rs0 o0 l1 := by simpa only [baseDB, Nat.add_zero] using r0
  have n0 : Lvm6.Subfield32.XB.midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.Subfield32.Deployed.midB1.L.nh = rndB 1 := rfl
  have t0 : (tailOps Lvm6.Subfield32.XB.midB0.L.nh Lvm6.Subfield32.XB.midB0.ht Lvm6.Subfield32.XB.midB0.wd Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.kq Lvm6.Subfield32.XB.midB0.i).length = tlDB 0 := rfl
  have t1 : (tailOps Lvm6.Subfield32.Deployed.midB1.L.nh Lvm6.Subfield32.Deployed.midB1.ht Lvm6.Subfield32.Deployed.midB1.wd Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.kq Lvm6.Subfield32.Deployed.midB1.i).length = tlDB 1 := rfl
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
