-- New for every H(0) (Δ5 C4). The H(0) layout's auxiliary blocks and constants by construction (`Lvm6NodeAux` at
-- H(0): the H(0) PoW blocks, the H(0) `BITS` rows, the H(0) QLT table). Additive: no existing definition changes.
import Lvm6NodeAux
import Lvm6NodeBitsH

/-!
# Auxiliary blocks and constants by construction at H(0) (DESIGN-D5 §1.5)

* **`bitsSpecsSH so`**: the H(0) `BITS` classes from `qsig6`'s outputs `so`; `bitsSpecs6H lay` is `bitsSpecsSH` at
  `qsig6`'s outputs at `pSH lay ⟨nK, 0⟩` (`bitsSpecs6H_eq`).
* **`auxOf6H so base`**, **`cstOf6H`**: the exporter's H(0) blocks (the `powAnsH` blocks, then the `BITS` rows in
  `bitsRowsSH` order) and constants (`qltData6F` of the H(0) plan; `cstOf6H_eq`).
* **`auxFacts_of_constrH`**: for a layout with `aux = auxOf6H …` and `cst = cstOf6H`, the H(0) guard's three
  aux/constant facts.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.Q2
open Lvm6.Q (qsig6)

/-- The H(0) `BITS` classes of `qsig6`'s outputs `so`. -/
def bitsSpecsSH (so : SigOut × WalkC) : List BSpec :=
  ((SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++
    posSpecs6H) ++ projectionSpecs6H

theorem bitsSpecs6H_eq (lay : Lay) : bitsSpecs6H lay = bitsSpecsSH (qsig6 sigI sigIl sbC (pSH lay ⟨nK, 0⟩)).1 :=
  rfl

/-- The H(0) `BITS` rows `(S, x)` in order. -/
def bitsRowsSH (so : SigOut × WalkC) : List (BSpec × ℕ) :=
  (bitsSpecsSH so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

/-- **The H(0) auxiliary blocks** at word bases `base`: the `powAnsH` blocks, then the H(0) `BITS` rows. -/
def auxOf6H (so : SigOut × WalkC) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAnsH.length).map fun k ↦ powBlk (powAnsH.getD k (0, 0)).2 (base k) (powAnsH.getD k (0, 0)).1) ++
    ((bitsRowsSH so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAnsH.length + 2 * i)) r.2, outBlk6 r.1 (base (powAnsH.length + 2 * i)) r.2]

/-- **The H(0) constants** (the zero word and the H(0) QLT table, by `qltData6F`). -/
def cstOf6H : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F (Lvm6.Q.planOfH P17H) lay6)]

theorem cstOf6H_eq : cstOf6H = [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH P17H) lay6)] := by
  rw [cstOf6H, Lvm6.Q.qltData6F_eq]

theorem powAuxIn_ofH {lay : Lay} {so : SigOut × WalkC} {base : ℕ → ℕ} (h : lay.aux = auxOf6H so base) :
    ∀ a ∈ powAnsH, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  refine ⟨base k, ?_⟩
  rw [h]
  refine List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  rw [List.getD_eq_getElem _ _ hk]

theorem bitsAuxIn_ofH {lay : Lay} {so : SigOut × WalkC} {base : ℕ → ℕ} (h : lay.aux = auxOf6H so base) :
    ∀ S ∈ bitsSpecsSH so, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRowsSH so :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
  have hz : ((S, x), i) ∈ (bitsRowsSH so).zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp [hix]⟩
  refine ⟨base (powAnsH.length + 2 * i), ?_, ?_⟩ <;> rw [h] <;>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((S, x), i), hz, ?_⟩) <;> simp

/-- **The H(0) guard's three aux/constant facts by construction**: for a layout whose `aux` is `auxOf6H` at
`qsig6`'s outputs at `pSH lay ⟨nK, 0⟩` and whose `cst` is `cstOf6H`. -/
theorem auxFacts_of_constrH {lay : Lay} {base : ℕ → ℕ}
    (ha : lay.aux = auxOf6H (qsig6 sigI sigIl sbC (pSH lay ⟨nK, 0⟩)).1 base) (hc : lay.cst = cstOf6H) :
    (∀ a ∈ powAnsH, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux) ∧
      lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH P17H) lay6)] ∧
      (∀ S ∈ bitsSpecs6H lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux) :=
  ⟨powAuxIn_ofH ha, hc.trans cstOf6H_eq, fun S hS ↦ bitsAuxIn_ofH ha S (bitsSpecs6H_eq lay ▸ hS)⟩

end Lvm6.Node.Dep
