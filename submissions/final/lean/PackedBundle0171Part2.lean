import Lvm6MbProg
import LvmFrontMech
import PackedBundle0136Part1
import Std.Data.HashMap
import Std.Data.HashSet
import PackedBundle0172
import Lvm6LeafTree
section
section ScopeLvm6NodeYRegs
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm.Typed
open Lvm6.Ty (TInst6)
def yMem (r : YReg) (y : ℕ) : Bool := decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)
def yDisj (a b : YReg) : Bool := decide (a.base + 2 ^ a.log ≤ b.base ∨ b.base + 2 ^ b.log ≤ a.base)
def yDisjB (rs : List YReg) : Bool := rs.all fun a ↦ rs.all fun b ↦ decide (a = b) || yDisj a b
theorem yDisj_not {a b : YReg} (h : yDisj a b = true) {y : ℕ} (ha : yMem a y = true) (hb : yMem b y = true) :
    False := by
  simp only [yDisj, yMem, decide_eq_true_eq] at h ha hb
  omega
theorem src?_of_mem {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) {r : YReg} (hr : r ∈ Ti.lay.yregs) {y : ℕ}
    (hy : r.base ≤ y ∧ y < r.base + 2 ^ r.log) : Ti.src? y = some r.src := by
  have hp : (fun r : YReg ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) r = true := decide_eq_true hy
  obtain ⟨r', hr'⟩ : ∃ r', Ti.lay.yregs.find? (fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) = some r' := by
    cases h : Ti.lay.yregs.find? (fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) with
    | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp [hp])
    | some r' => exact ⟨r', rfl⟩
  have hm' := List.mem_of_find?_eq_some hr'
  have hp' := List.find?_some hr'
  have he : r' = r := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hd r' hm') r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · exact e
    · exact (yDisj_not e (a := r') (b := r) (y := y) (by simpa [yMem] using hp')
        (by simpa [yMem] using hy)).elim
  unfold TInst6.src?
  rw [hr', he]
  rfl
end Lvm6.Node.Dep
end ScopeLvm6NodeYRegs
section ScopeLvm6PhiCls
set_option autoImplicit false
namespace Lvm6.Phi
open Lvm Lvm.Loop Lvm.Typed Lvm6.LayI
structure CEnt where
  o : ℕ
  i : ℕ
  d : ℕ
  w : ℕ
  c : FE2
  s : ℕ := 0
  deriving Inhabited
structure PCls where
  g : CGeom
  tpl : List CEnt
  deriving Inhabited
end Lvm6.Phi
end ScopeLvm6PhiCls
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.Mb Finset
open scoped ENNReal
section NoQuery
variable {α β : Type}
end NoQuery
section Shift
variable {α : Type} {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax L T : ℝ≥0∞}
end Shift
def colOf (n : ℕ) (f : ℕ → K) : Column n := ⟨Vector.ofFn fun x ↦ f x.val⟩
abbrev L6 : Lvm.M3.Lay := ⟨22, 16⟩
abbrev recOff : ℕ := 45 * 2 ^ 16
def recClaim (c : ClaimE) : Lvm6.StackClaim6 := (fun X ↦ eqAboveG ⟨16, recOff⟩ X * c.1 (X.take 16), c.2)
def claimsOnStack (out : OpenClaimsE) : List Lvm6.StackClaim6 := out.1.map recClaim ++ out.2
theorem boolPt_eq_bitsF : ∀ (μ x : ℕ), Lvm6.boolPt μ x = (bitsF x μ : List E2)
  | 0, _ => rfl
  | μ + 1, x => by
    have h : Lvm6.boolPt (μ + 1) x = (if x % 2 = 1 then 1 else 0) :: Lvm6.boolPt μ (x / 2) := by
      simp only [Lvm6.boolPt, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [Nat.testBit_zero]
      · refine List.map_congr_left fun i _ ↦ ?_
        simp [Function.comp, Nat.testBit_succ]
    rw [h, boolPt_eq_bitsF μ (x / 2)]
    rfl
theorem colOf_getD {n : ℕ} (f : ℕ → K) {x : ℕ} (hx : x < 2 ^ n) : (colOf n f).values.getD x 0 = f x := by
  simp [colOf, Vector.getD, Array.getD, hx]
structure TyInst6 where
  Ti : TInst6
  pw : ℕ → Lvm.FK
  acc : List E2 × E2
  ok : Ti.Ok
  maps : Ti.MapsFit L6
  accLen : acc.1.length = phiVarsE
noncomputable def typedPhase6 (sh : Lvm6.Shape) (i : TyInst6) : VerifierProgram (List Lvm6.StackClaim6) :=
  if sh.M = L6.nuMain then typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStack out)
  else VerifierProgram.fail
end Lvm6.Ty
end
