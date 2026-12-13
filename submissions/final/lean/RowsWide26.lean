import Recovery26
import Good26
import Subfield32GlueXBClose
import Ladder26
import Full26
import Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4600000
namespace Wide.Priced
open Lvm6 Lvm.FS
open LeanVM.Protocol.Compile (commits)

open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X hiding dD rndD kapD

def RowsWide (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = ht i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ ht i, ∀ t < occB i, rdK M (Wide.Front.wBBwide i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0
def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    RunMidS midB0 (h.drop NDB) rs0 o0 l1 → RunMidS Lvm6.Subfield32.Deployed.B26.midB1 l1 rs1 o1 l2 →
    RunFinS Lvm6.Subfield32.Deployed.B26.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)

include hS hR in

theorem frontSeg_ofB : FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : RunMidS midB0 (h.drop (NDB + Lvm6.Subfield32.XB.baseDB 0)) rs0 o0 l1 := by simpa only [Lvm6.Subfield32.XB.baseDB, Nat.add_zero] using r0
  have n0 : midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.Subfield32.Deployed.B26.midB1.L.nh = rndB 1 := rfl
  have t0 : (Lvm6.Subfield32.Deployed.tailOps2 midB0.L.nh midB0.ht midB0.wd midB0.L.ko midB0.L.kq midB0.i).length = Lvm6.Subfield32.XB.tlDB 0 := rfl
  have t1 : (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.Deployed.B26.midB1.L.nh Lvm6.Subfield32.Deployed.B26.midB1.ht Lvm6.Subfield32.Deployed.B26.midB1.wd Lvm6.Subfield32.Deployed.B26.midB1.L.ko Lvm6.Subfield32.Deployed.B26.midB1.L.kq Lvm6.Subfield32.Deployed.B26.midB1.i).length = Lvm6.Subfield32.XB.tlDB 1 := rfl
  obtain ⟨q1, c0, h0⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR midB0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.Deployed.B26.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := Lvm6.Subfield32.XB.fin_levelB hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩

end Levels
theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 26) (hz : ∀ p, ∀ t < 18, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 26, ∀ t < 46, rdK M (Lvm6.XGB.wB6 0 + 46 * p + t) = ((cs.getD 0 default).2.2 p).getD (18 + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 26 ∧
      (∀ p < 2 ^ 26, c.2.2 p = List.replicate 18 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs ∧
      ∀ p < 2 ^ 26, ∀ t < 46, rdK M (Lvm6.XGB.wB6 0 + 46 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop 18
  have hrow' : ∀ p, ∀ t < 46, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (18 + t) 0 := fun p t _ ↦ by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate 18 (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases h14 : k < 18
    · rw [hz q k h14, List.getD_append _ _ _ _ (by simp [h14]), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, ite_eq_left h14]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD,
        show row q = ((cs.getD 0 default).2.2 q).drop 18 from rfl, List.getElem?_drop,
        show 18 + (k - 18) = k by omega, ← List.getD_eq_getElem?_getD]
  refine ⟨row, (26, (cs.getD 0 default).2.1, fun p ↦ List.replicate 18 0 ++ row p), rfl, fun _ _ ↦ rfl, ?_,
    fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_cons_zero, e, Lvm6.Subfield32.Deployed.laneVal, ↓reduceIte, hc1]
  rw [key _ _ (by omega)]

theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h ℓ : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 2 * 2 ^ ℓ)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (Wide.Front.wBBwide i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (Wide.Front.wBBwide i) h (0 + ℓ) (Lvm6.Subfield32.Deployed.wordE false i (0 + ℓ) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 2 ^ ℓ := by simpa using bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  simp only [Lvm6.Subfield32.Deployed.wordE, e, Lvm6.Subfield32.Deployed.laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp, show Lvm6.Subfield32.Whir.bitsToNat u = LeanVM.Protocol.Whir.bitsToNat u from rfl]
  rw [show Wide.Front.wBBwide i + 2 * (↑p * 2 ^ (0 + ℓ) + bitsToNat u) = Wide.Front.wBBwide i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u by
      simp only [Nat.zero_add]; ring,
    ← a0, ← a1,
    show Wide.Front.wBBwide i + 2 * 2 ^ ℓ * ↑p + (2 * bitsToNat u + 1) = Wide.Front.wBBwide i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsWide M h) (hS : FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      RunMidS midB0 (h.drop NDB) rs0 o0 l1 → RunMidS Lvm6.Subfield32.Deployed.B26.midB1 l1 rs1 o1 l2 →
      RunFinS Lvm6.Subfield32.Deployed.B26.finB l2 rs2 sc →
      FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨rows0_bridgeB (by omega) a1 a3 a4,
    holdsW_rowsB (i := 1) (h := 23) (ℓ := 4) (by omega) b1 rfl rfl b4,
    holdsW_rowsB (i := 2) (h := 22) (ℓ := 5) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩

def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 17 - 1 + 6) U ∧
    3100005 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 26 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 (LeanVM.Protocol.Compile.commits h))).card ∧
    Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.B26.w₀B cl) U = cl.2

theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 17 - 1 + 6) U)
    (hA : 3100005 - 6 ≤
      (agree (Lvm6.Subfield32.Deployed.domE 26 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.B26.w₀B cl) U = cl.2) : Lvm6.Subfield32.Deployed.B26.decDB U ∈ Lvm6.Subfield32.Deployed.B26.ballDB h ∧ cl.Holds 23 (Lvm6.Subfield32.Deployed.B26.decDB U) := by
  refine ⟨?_, Lvm6.Subfield32.Deployed.B26.hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [Lvm6.Subfield32.Deployed.B26.ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)} (hp : Lvm6.Subfield32.Deployed.B26.IDB.pinned h)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.B26.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.B26.IDB.cands h) (hU : BackB cl h U) :
    pick6 Lvm6.Subfield32.Deployed.B26.IDB h = Lvm6.Subfield32.Deployed.B26.decDB U := by
  obtain ⟨hb, hcl⟩ := back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : Lvm6.Subfield32.Deployed.B26.decDB U ∈ Lvm6.Subfield32.Deployed.B26.IDB.cands h := ht _ hb hcl
  exact Lvm6.Subfield32.Deployed.B26.IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

end Wide.Priced
