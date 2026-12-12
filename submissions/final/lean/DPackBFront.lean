import DPackBChain
import Lvm6XBClose
import CombinedFront
namespace Lvm6.Subfield32.XB.PackB
open Lvm6.XB
open Lvm6.Subfield32.XB
open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X
open Lvm6.Subfield32.Deployed.PackB (synMid)
theorem start_offset {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Lvm6.Subfield32.Deployed.PackB.program cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := after_length _ (Lvm6.Subfield32.Deployed.PackB.follows cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_okB
  rw [List.length_drop] at h1
  rw [Lvm6.Subfield32.XB.opsDB_eq'] at h1
  rw [NDB_eq]
  omega

def Seg (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.X.RunMid synMid (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.X.RunMid Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
    Lvm6.Subfield32.X.RunFinE Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)
include hR hS in
theorem seg_of : Seg M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : Lvm6.Subfield32.X.RunMid synMid (h.drop (NDB + baseDB 0)) rs0 o0 l1 := by simpa only [baseDB, Nat.add_zero] using r0
  have n0 : synMid.L.nh = rndB 0 := rfl
  have n1 : Lvm6.Subfield32.Deployed.midB1.L.nh = rndB 1 := rfl
  have t0 : (tailOps synMid.L.nh synMid.ht synMid.wd synMid.L.ko synMid.L.kq synMid.i).length = tlDB 0 := rfl
  have t1 : (tailOps Lvm6.Subfield32.Deployed.midB1.L.nh Lvm6.Subfield32.Deployed.midB1.ht Lvm6.Subfield32.Deployed.midB1.wd Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.kq Lvm6.Subfield32.Deployed.midB1.i).length = tlDB 1 := rfl
  obtain ⟨q1, c0, h0⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR synMid (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.Deployed.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := Lvm6.Subfield32.XB.fin_levelB hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩
theorem front_heap {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : Seg M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.X.RunMid synMid (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.X.RunMid Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
      Lvm6.Subfield32.X.RunFin Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨Lvm6.Subfield32.XB.rows0_bridgeB (by omega) a1 a3 a4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 22) (ℓ := 4) (by omega) b1 rfl rfl b4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 21) (ℓ := 5) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩


end Lvm6.Subfield32.XB.PackB
