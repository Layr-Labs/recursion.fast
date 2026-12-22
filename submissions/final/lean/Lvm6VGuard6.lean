import Lvm6NodeTi
import Lvm6NodeDeploy
import Lvm6NodeFinal
import Lvm6VPhiP6

section
-- Lvm6NodeTiQ
section
-- Lvm6GspKsW
-- New for lvm6 (GSP, guard speed): KSA's `KS` word map with its input-region lanes as one window table.
-- `cellOfWord` builds `List.range lanes` for every input region at every word; the guard's `regsOkB` (`2^18` `KS`
-- words) and `ksAliasB` call the map per word. `cowTbl lay` lists the lanes' windows once (input-region order,
-- lane order), and `cellOfWordT` reads the first window holding the word: **`cellOfWordT_eq`**. No statement
-- changes; the deployed instance's field (`tiOfLQ`) carries `ksWT (cowTbl lay)`, equal to `ksWOf lay` (`ksWT_eq`).

/-!
# The `KS` word map on a window table

* `Win`, `winsOf d` (a `K` input region's lanes as windows `[lo, hi)` ↦ cell `c0 + m·(y − lo) + a`), `cowTbl lay`.
* **`cellOfWordT_eq : cellOfWordT (cowTbl lay) y = cellOfWord lay y`**.
* `ksWT T y = ksP.cellTgt (cellOfWordT T y)`; **`ksWT_eq : ksWT (cowTbl lay) = ksWOf lay`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Typed Lvm6.KSP

/-- A window of words `[lo, hi)`; word `y` is cell `c0 + m·(y − lo) + a`. -/
structure Win where
  lo : ℕ
  hi : ℕ
  c0 : ℕ
  m : ℕ
  a : ℕ

/-- Lane `l`'s window of an input region. -/
def winOf (d : DReg) (l : ℕ) : Win :=
  if d.lanes ≤ 1 then ⟨d.bases.headD 0, d.bases.headD 0 + d.n, d.lo, 1, 0⟩
  else ⟨d.laneBases.getD l 0, d.laneBases.getD l 0 + d.n / d.lanes, d.lo, d.lanes, l⟩

/-- The windows of a `K` input region, in lane order (none for an `E` region). -/
def winsOf (d : DReg) : List Win := if d.ty == .K then (List.range (max d.lanes 1)).map (winOf d) else []

/-- **The window table** of the layout's input regions. -/
def cowTbl (lay : Lay) : List Win := lay.inp.flatMap winsOf

/-- Window `w` holds word `y`. -/
def Win.holds (y : ℕ) (w : Win) : Bool := decide (w.lo ≤ y ∧ y < w.hi)

/-- Word `y`'s cell in window `w`. -/
def Win.cell (y : ℕ) (w : Win) : ℕ := w.c0 + w.m * (y - w.lo) + w.a

/-- **`cellOfWord` on the table**: the first window holding the word. -/
def cellOfWordT (T : List Win) (y : ℕ) : ℕ := ((T.find? (Win.holds y)).map (Win.cell y)).getD 0

/-- `cellOfWord`'s value at a region `d` that holds `y`. -/
def cowVal (d : DReg) (y : ℕ) : ℕ :=
  if d.lanes ≤ 1 then d.lo + (y - d.bases.headD 0)
  else
    let l := ((List.range d.lanes).find? fun l ↦ inLane d l y).getD 0
    d.lo + d.lanes * (y - d.laneBases.getD l 0) + l

/-- `cellOfWord`'s region test. -/
def cowP (y : ℕ) (d : DReg) : Bool := d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y

theorem holds_winOf (d : DReg) (l y : ℕ) : (winOf d l).holds y = inLane d l y := by
  unfold winOf inLane Win.holds
  split <;> rfl

theorem winsOf_find (d : DReg) (y : ℕ) :
    ((winsOf d).find? (Win.holds y)).map (Win.cell y) = if cowP y d then some (cowVal d y) else none := by
  unfold winsOf cowP
  by_cases hK : (d.ty == .K) = true
  · simp only [hK, ↓reduceIte, Bool.true_and]
    rw [List.find?_map, Option.map_map]
    have hp : (Win.holds y ∘ winOf d) = fun l ↦ inLane d l y := funext fun l ↦ holds_winOf d l y
    rw [hp]
    by_cases h1 : d.lanes ≤ 1
    · have hm : max d.lanes 1 = 1 := by omega
      rw [hm]
      by_cases hi : inLane d 0 y = true
      · simp [hi, cowVal, h1, Function.comp_def, winOf, Win.cell]
      · simp [hi, Function.comp_def]
    · have hm : max d.lanes 1 = d.lanes := by omega
      rw [hm]
      cases hf : (List.range d.lanes).find? (fun l ↦ inLane d l y) with
      | none =>
        have ha : ((List.range d.lanes).any fun l ↦ inLane d l y) = false := by
          rw [List.find?_eq_none] at hf
          simpa using hf
        simp [ha]
      | some l0 =>
        have ha : ((List.range d.lanes).any fun l ↦ inLane d l y) = true :=
          List.any_eq_true.mpr ⟨l0, List.mem_of_find?_eq_some hf, by have := List.find?_some hf; exact this⟩
        simp only [ha, ↓reduceIte, Option.map_some, Function.comp_apply, Option.some.injEq]
        simp [Win.cell, winOf, h1, cowVal, hf]
  · simp [Bool.eq_false_iff.mpr hK]

theorem flatMap_find (y : ℕ) : ∀ ds : List DReg,
    ((ds.flatMap winsOf).find? (Win.holds y)).map (Win.cell y) = (ds.find? (cowP y)).map (cowVal · y)
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, List.find?_append, List.find?_cons]
    have h := winsOf_find d y
    by_cases hp : cowP y d = true
    · simp only [hp, ↓reduceIte] at h
      cases hw : (winsOf d).find? (Win.holds y) with
      | none => rw [hw] at h; simp at h
      | some w => rw [hw] at h; simp [hp, h]
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte] at h
      have hw : (winsOf d).find? (Win.holds y) = none := by simpa using h
      rw [hw, Option.none_or, flatMap_find y ds, Bool.eq_false_iff.mpr hp]

theorem cellOfWordT_eq (lay : Lay) (y : ℕ) : cellOfWordT (cowTbl lay) y = cellOfWord lay y := by
  rw [cellOfWordT, cowTbl, flatMap_find, cellOfWord]
  cases h : lay.inp.find? (cowP y) with
  | none =>
    have h' : lay.inp.find? (fun d ↦ d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y) = none :=
      h
    rw [h']
    rfl
  | some d =>
    have h' : lay.inp.find? (fun d ↦ d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y) = some d :=
      h
    rw [h']
    rfl

/-- **The deployed `KS` word map on the table.** -/
def ksWT (T : List Win) (y : ℕ) : ℕ := Lvm6.Node.Dep.ksP.cellTgt (cellOfWordT T y)

theorem ksWT_eq (lay : Lay) : ksWT (cowTbl lay) = Lvm6.Node.Dep.ksWOf lay := by
  funext y
  rw [ksWT, cellOfWordT_eq]
  rfl

end Lvm6.Gsp

end

-- New for lvm6 (INT5): the deployed base with the fast build as its field, for compiled code.

/-!
# The deployed `TyBase6`, built fast (`tyBaseOfQ`)

* `tiOfLQ lay`: `tiOfL lay` with `progQ6F lay` and GSP's `KS` map on a window table `ksWT (cowTbl lay)`;
  **`tiOfLQ_eq : tiOfLQ lay = tiOfL lay`** (`progQ6F_eq`, `ksWT_eq`).
* **`tyBaseOfQ lay P`**: its `TyBase6` (`tyBaseOfQ_eq : tyBaseOfQ lay P = tyBaseOf lay P`).
* `tiOfLM lay p`/`tyBaseOfQM lay p h P` take the built program `p = progQ6F lay` as an argument;
  **`progQ6_6 = progQ6F layQ6`** is one load-time constant read by `base6`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Ti

open Lvm6.Node.Dep Lvm6.BF

/-- `tiOfLQ`'s instance on a given program `p` (the deployed base passes the load-time constant `progQ6_6`). -/
def tiOfLM (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) : Ty.TInst6 :=
  ⟨p, lay, regW6 (regTgt lay) lay .com, Lvm6.Gsp.ksWT (Lvm6.Gsp.cowTbl lay), regW6 (regTgt lay) lay .sflat,
    regW6 (regTgt lay) lay .sigma, fun _ ↦ 0⟩

/-- `tiOfL` with the fast build of the program (`progQ6F`). -/
def tiOfLQ (lay : Lvm.Typed.Lay) : Ty.TInst6 := tiOfLM lay (progQ6F lay)

theorem tiOfLQ_eq (lay : Lvm.Typed.Lay) : tiOfLQ lay = tiOfL lay := by
  simp only [tiOfLQ, tiOfLM, tiOfL, progQ6F_eq, Lvm6.Gsp.ksWT_eq]

theorem tiOfLM_eq (lay : Lvm.Typed.Lay) {p : Lvm.Loop.Program} (h : p = progQ6F lay) :
    tiOfLM lay p = tiOfL lay := by
  subst h
  exact tiOfLQ_eq lay

/-- **The deployed base, built fast, on a given build** `p` (`= progQ6F lay`): `tyBaseOf lay P` with
`tiOfLM lay p` as its instance. -/
def tyBaseOfQM (lay : Lvm.Typed.Lay) (p : Lvm.Loop.Program) (h : p = progQ6F lay)
    (P : Lvm6.V.PT) : Lvm6.V.TyBase6 where
  Ti := tiOfLM lay p
  P := P
  bs := regBase6 lay .sflat
  bg := regBase6 lay .sigma
  mapsReg := by rw [tiOfLM_eq lay h]; exact (tyBaseOf lay P).mapsReg

/-- **The deployed base, built fast**: `tyBaseOf lay P` with `tiOfLQ lay` as its instance. -/
def tyBaseOfQ (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) : Lvm6.V.TyBase6 := tyBaseOfQM lay (progQ6F lay) rfl P

/-- Two bases with the same instance, table and stream bases are equal (the other fields are proofs). -/
theorem tyBase6_ext {B B' : Lvm6.V.TyBase6} (hT : B.Ti = B'.Ti) (hP : B.P = B'.P) (hs : B.bs = B'.bs)
    (hg : B.bg = B'.bg) : B = B' := by
  cases B
  cases B'
  cases hT
  cases hP
  cases hs
  cases hg
  rfl

/-- `tyBaseOfQM` is `tyBaseOf`, for every build equal to `progQ6F lay`. -/
theorem tyBaseOfQM_eq (lay : Lvm.Typed.Lay) {p : Lvm.Loop.Program} (h : p = progQ6F lay)
    (P : Lvm6.V.PT) : tyBaseOfQM lay p h P = tyBaseOf lay P :=
  tyBase6_ext (tiOfLM_eq lay h) rfl rfl rfl

/-- **It is `tyBaseOf`.** -/
theorem tyBaseOfQ_eq (lay : Lvm.Typed.Lay) (P : Lvm6.V.PT) : tyBaseOfQ lay P = tyBaseOf lay P :=
  tyBaseOfQM_eq lay rfl P

/-- **The deployed program, built once at load time** (`progQ6F layQ6`). -/
def progQ6_6 : Lvm.Loop.Program := progQ6F Lvm6.Node.LayQ.layQ6

end Lvm6.Node.Ti

end

-- New for lvm6 (ST-6): the deployed guard. NODE3's layout `layQ6` and ST-4's embedded class table `phiP6`, built
-- through INT5's `tyBaseOfQ` (the fast builds as fields; INT7: `tyBaseOfQM` on the shared prefix build `progMb6`);
-- `guard6` is evaluated once per process.

/-!
# The deployed guard (ST-6)

* **`base6`** = `tyBaseOfQ layQ6 phiP6` on the shared load-time prefix build `progMb6` (`tyBaseOfQM`, INT7);
  **`base6_eq`**: it is `tiOf6 phiP6`.
* **`guard6`** = `staticOk6 base6`. `VSF6 base6 sh = VSspec6 base6 sh` is `VSF6_eq base6 sh`.
* **`node6V_base6`**: NODE6's `node6V_tiOf6` at `base6`, from `guard6 = true`.
-/

set_option autoImplicit false

namespace Lvm6.V

/-- **The deployed `TyBase6`**: NODE3's layout and ST-4's embedded class table (untrusted, checked by `phiChk`). -/
def base6 : TyBase6 := Lvm6.Node.Ti.tyBaseOfQM Lvm6.Node.LayQ.layQ6 Lvm6.Node.Ti.progQ6_6 rfl phiP6

theorem base6_eq : base6 = Lvm6.Node.Ti.tiOf6 phiP6 := Lvm6.Node.Ti.tyBaseOfQM_eq _ _ _

/-- **The deployed guard.** -/
def guard6 : Bool := staticOk6 base6

end Lvm6.V

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tiOf6)
open Lvm6.V (TyBase6 staticOk6 inst6 phasesV base6 guard6 base6_eq)
open LeanVM.Parameters

/-- `node6V_tiOf6` at any base equal to `tiOf6 P`. -/
theorem node6V_of_eq {B : TyBase6} {P : Lvm6.V.PT} (e : B = tiOf6 P) (h : staticOk6 B = true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 B h))) (rest6 B h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS := by
  subst e
  exact node6V_tiOf6 P h

/-- **`node6V` on the deployed circuit, from the deployed guard.** -/
theorem node6V_base6 (h : guard6 = true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 base6 h))) (rest6 base6 h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_of_eq base6_eq h

theorem node6V_of_eq_fallback {B : TyBase6} {P : Lvm6.V.PT} (e : B = tiOf6 P) (h : staticOk6 B = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 B h))) (rest6 B h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS := by
  subst e
  exact node6V_tiOf6_fallback P h

theorem node6V_base6_fallback (h : guard6 = true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 base6 h))) (rest6 base6 h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_of_eq_fallback base6_eq h

end Lvm6.Node.Asm
